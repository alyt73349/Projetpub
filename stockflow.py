import tkinter as tk
from tkinter import ttk, messagebox, simpledialog, filedialog
import sqlite3
from datetime import datetime, timedelta
import os
import sys
import csv
import hashlib
import uuid
import json
import threading
import time
try:
    import urllib.request
    import urllib.error
    import urllib.parse
    import gzip
    SYNC_AVAILABLE = True
except ImportError:
    # Si ce module manque à l'empaquetage (PyInstaller), on ne doit JAMAIS
    # empêcher StockFlow de démarrer pour autant : la synchro se désactive
    # simplement, tout le reste de l'application fonctionne normalement.
    SYNC_AVAILABLE = False

# --- MULTI-BOUTIQUE (Phase 3) : connexion au serveur central Supabase ---
# Cette clé est volontairement "publique" : elle ne peut QU'AJOUTER des
# données (voir les règles de sécurité RLS côté serveur), jamais en lire.
# La divulguer ne permet pas d'accéder aux données d'une boutique.
SYNC_INTERVAL_SECONDS = 10  # fréquence de vérification de la file d'envoi (aucun trafic réseau si rien à envoyer)
_SYNC_LOCK = threading.Lock()  # un seul envoi à la fois (boucle automatique ou bouton) : évite les doublons
ORDERS_POLL_SECONDS = 15  # fréquence de réception des commandes en ligne
def _json_num(v):
    """Nombre « propre » pour le serveur : 100.0 -> 100 (évite les refus « invalid input syntax for type integer »)."""
    try:
        f = float(v)
        return int(f) if f.is_integer() else f
    except (TypeError, ValueError):
        return v


DIRECTION_IDLE_SECONDS = 1800  # le gérant ressaisit son mot de passe après 30 min d'inactivité
_DIR_LOGIN_LOCK = threading.Lock()  # une seule fenêtre de connexion à la fois
_DIR_TLS = threading.local()  # indicateur « une lecture a échoué » propre à chaque chargement (thread)

# --- CONFIGURATION DES CHEMINS ---
def get_base_path():
    if getattr(sys, 'frozen', False):
        return os.path.dirname(sys.executable)
    return os.path.dirname(os.path.abspath(__file__))


def get_machine_id():
    """Identifiant stable de CE poste Windows (MachineGuid), qui survit à la
    suppression du dossier de l'application et à une réinstallation de l'exe.
    Sert à régénérer automatiquement le MÊME boutique_id après réinstallation,
    au lieu d'en créer un nouveau (ce qui créerait un doublon côté serveur)."""
    try:
        import winreg
        key = winreg.OpenKey(winreg.HKEY_LOCAL_MACHINE, r"SOFTWARE\Microsoft\Cryptography",
                              0, winreg.KEY_READ | winreg.KEY_WOW64_64KEY)
        val, _ = winreg.QueryValueEx(key, "MachineGuid")
        winreg.CloseKey(key)
        if val:
            return val
    except Exception:
        pass
    # Repli (non-Windows, ou registre inaccessible) : identifiant réseau, moins
    # stable mais toujours disponible.
    return str(uuid.getnode())


def resource_path(relative_path):
    """Obtenir le chemin absolu d'une ressource, fonctionne pour le dev et PyInstaller"""
    try:
        # PyInstaller crée un dossier temporaire et stocke le chemin dans _MEIPASS
        base_path = sys._MEIPASS
    except Exception:
        base_path = os.path.abspath(".")
    
    return os.path.join(base_path, relative_path)

BASE_PATH = get_base_path()
DB_PATH = os.path.join(BASE_PATH, "boutique_v6.db")
TICKETS_DIR = os.path.join(BASE_PATH, "Tickets")
RAPPORTS_DIR = os.path.join(BASE_PATH, "Rapports")

for d in [TICKETS_DIR, RAPPORTS_DIR]:
    os.makedirs(d, exist_ok=True)

# --- INITIALISATION BASE DE DONNÉES ---
def init_db():
    conn = sqlite3.connect(DB_PATH)
    cursor = conn.cursor()
    cursor.execute('''CREATE TABLE IF NOT EXISTS products 
                      (barcode TEXT PRIMARY KEY, name TEXT, price REAL, price_wholesale REAL DEFAULT 0, 
                       stock REAL, min_stock REAL, stock_cost REAL DEFAULT 0, is_bulk INTEGER DEFAULT 0, 
                       ratio REAL DEFAULT 1, unit_name TEXT DEFAULT 'unité')''')
    cursor.execute('''CREATE TABLE IF NOT EXISTS history 
                      (id INTEGER PRIMARY KEY AUTOINCREMENT, type TEXT, barcode TEXT, name TEXT, 
                       qty REAL, total REAL, cost REAL DEFAULT 0, date TEXT, ticket_id TEXT, 
                       payment_method TEXT DEFAULT 'CASH', payment_status TEXT DEFAULT 'PAID')''')
    cursor.execute('''CREATE TABLE IF NOT EXISTS contacts 
                      (id INTEGER PRIMARY KEY AUTOINCREMENT, nom TEXT, prenom TEXT, contact TEXT, 
                       role TEXT, date_creation TEXT)''')
    cursor.execute('''CREATE TABLE IF NOT EXISTS settings (key TEXT PRIMARY KEY, value TEXT)''')
    cursor.execute("INSERT OR IGNORE INTO settings VALUES ('currency', 'FCFA')")
    cursor.execute("INSERT OR IGNORE INTO settings VALUES ('min_ticket', '2000')")
    cursor.execute("INSERT OR IGNORE INTO settings VALUES ('shop_name', 'Ma Boutique')")
    # Onglet DIRECTION désactivé par défaut : il ne s'affiche (même pour un compte
    # gérant) qu'une fois activé explicitement depuis les Paramètres (connexion du compte gérant à l'usage).
    cursor.execute("INSERT OR IGNORE INTO settings VALUES ('direction_active', '0')")
    # Sécurité : l'ancienne clé secrète (contourne toutes les protections) ne doit plus rester sur un poste.
    cursor.execute("DELETE FROM settings WHERE key='supabase_secret_key'")
    # Identifiant unique de la boutique (préparation gestion multi-boutiques) :
    # dérivé du poste (voir get_machine_id) et non plus aléatoire, pour qu'une
    # réinstallation complète (dossier supprimé) régénère le MÊME identifiant
    # sur la même machine, au lieu de créer une boutique en double côté serveur.
    cursor.execute("SELECT value FROM settings WHERE key='boutique_id'")
    if not cursor.fetchone():
        deterministic_id = str(uuid.uuid5(uuid.NAMESPACE_DNS, f"stockflow-{get_machine_id()}"))
        cursor.execute("INSERT INTO settings VALUES ('boutique_id', ?)", (deterministic_id,))
    cursor.execute("""CREATE TABLE IF NOT EXISTS credits 
                      (id INTEGER PRIMARY KEY AUTOINCREMENT, ticket_id TEXT, contact_id INTEGER,
                       contact_nom TEXT, montant REAL, date TEXT, rembourse INTEGER DEFAULT 0)""")
    cursor.execute("""CREATE TABLE IF NOT EXISTS ticket_summary
                      (ticket_id TEXT PRIMARY KEY, total_brut REAL, total_remise REAL, total_net REAL, date TEXT)""")
    # Ouverture / clôture de caisse (fond de caisse en début et fin de journée).
    # Une seule session par date : convient à un tiroir-caisse physique unique
    # partagé par les caissiers de la boutique ce jour-là.
    cursor.execute("""CREATE TABLE IF NOT EXISTS cash_sessions
                      (id INTEGER PRIMARY KEY AUTOINCREMENT, date TEXT UNIQUE NOT NULL,
                       ouverture_montant REAL, ouverture_par TEXT, ouverture_date TEXT,
                       fermeture_montant REAL, fermeture_par TEXT, fermeture_date TEXT,
                       ventes_cash REAL, theorique REAL, ecart REAL, note TEXT)""")
    # SÉCURITÉ : comptes utilisateurs avec PIN haché + rôle (gerant / caissier)
    cursor.execute("""CREATE TABLE IF NOT EXISTS users
                      (id INTEGER PRIMARY KEY AUTOINCREMENT, username TEXT UNIQUE,
                       pin_hash TEXT, salt TEXT, role TEXT, date_creation TEXT,
                       actif INTEGER DEFAULT 1)""")
    # SÉCURITÉ : journal d'audit des actions sensibles (qui a fait quoi, et quand)
    cursor.execute("""CREATE TABLE IF NOT EXISTS audit_log
                      (id INTEGER PRIMARY KEY AUTOINCREMENT, date TEXT, username TEXT,
                       action TEXT, detail TEXT)""")

    # ── MULTI-BOUTIQUE (Phase 2) : journal de synchronisation ──
    # Table qui note "quoi a changé" (vente, ajustement de stock, crédit, produit)
    # pour un futur envoi vers un serveur central. Alimentée automatiquement par
    # des déclencheurs SQL : aucune fonction Python existante n'est modifiée,
    # donc aucun risque sur la logique de vente / stock / crédit actuelle.
    cursor.execute("""CREATE TABLE IF NOT EXISTS sync_queue
                      (id INTEGER PRIMARY KEY AUTOINCREMENT, table_name TEXT NOT NULL,
                       row_id TEXT NOT NULL, action TEXT NOT NULL, created_at TEXT NOT NULL,
                       synced INTEGER DEFAULT 0)""")
    cursor.execute("""CREATE TABLE IF NOT EXISTS online_orders
                      (remote_id INTEGER PRIMARY KEY, client_name TEXT, client_phone TEXT, total REAL,
                       status TEXT, created_at TEXT, items_json TEXT, seen INTEGER DEFAULT 0)""")
    sync_triggers = [
        ("trg_sync_history_ai", "history", "NEW.id"),
        ("trg_sync_ticket_summary_ai", "ticket_summary", "NEW.ticket_id"),
        ("trg_sync_credits_ai", "credits", "NEW.id"),
        ("trg_sync_credits_au", "credits", "NEW.id"),
        # AVANT : seule la MODIFICATION d'un produit était synchronisée (trg_..._au).
        # Un produit tout juste créé n'était donc jamais envoyé vers remote_products
        # tant qu'il n'avait pas été modifié au moins une fois -> invisible dans la
        # recherche multi-boutiques de la Direction. Ce déclencheur manquant sur la
        # CRÉATION corrige ça.
        ("trg_sync_products_ai", "products", "NEW.barcode"),
        ("trg_sync_products_au", "products", "NEW.barcode"),
        # Écarts de caisse (cash + virement) -> visibles dans le Mode Direction
        ("trg_sync_cash_sessions_ai", "cash_sessions", "NEW.id"),
        ("trg_sync_cash_sessions_au", "cash_sessions", "NEW.id"),
    ]
    for trg_name, table, row_ref in sync_triggers:
        event = "UPDATE" if trg_name.endswith("_au") else "INSERT"
        action_val = "UPDATE" if event == "UPDATE" else "INSERT"
        cursor.execute(f"""CREATE TRIGGER IF NOT EXISTS {trg_name} AFTER {event} ON {table}
                          BEGIN
                              INSERT INTO sync_queue (table_name, row_id, action, created_at)
                              VALUES ('{table}', {row_ref}, '{action_val}', datetime('now'));
                          END""")

    # Migration : ajouter les nouvelles colonnes si elles n'existent pas
    try:
        cursor.execute("ALTER TABLE products ADD COLUMN price_wholesale REAL DEFAULT 0")
    except:
        pass  # La colonne existe déjà
    try:
        cursor.execute("ALTER TABLE history ADD COLUMN payment_method TEXT DEFAULT 'CASH'")
    except:
        pass
    try:
        cursor.execute("ALTER TABLE history ADD COLUMN payment_status TEXT DEFAULT 'PAID'")
    except:
        pass
    try:
        cursor.execute("ALTER TABLE products ADD COLUMN stock_cost REAL DEFAULT 0")
    except:
        pass  # La colonne existe déjà
    try:
        cursor.execute("ALTER TABLE history ADD COLUMN cost REAL DEFAULT 0")
    except:
        pass  # La colonne existe déjà
    for col in ("virement_ouverture", "virement_fermeture", "virement_theorique", "virement_ecart"):
        try:
            cursor.execute(f"ALTER TABLE cash_sessions ADD COLUMN {col} REAL")
        except:
            pass  # La colonne existe déjà
    conn.commit()
    conn.close()

# --- SÉCURITÉ : HACHAGE DU PIN (jamais de mot de passe en clair en base) ---
def hash_pin(pin, salt=None):
    """Retourne (hash_hex, salt_hex). PBKDF2-HMAC-SHA256, 100 000 itérations."""
    if salt is None:
        salt = os.urandom(16).hex()
    h = hashlib.pbkdf2_hmac('sha256', pin.encode('utf-8'), bytes.fromhex(salt), 100_000).hex()
    return h, salt


def verify_pin(pin, salt, expected_hash):
    h, _ = hash_pin(pin, salt)
    return h == expected_hash


def appliquer_icone(root):
    """Applique l'icône de l'application sur la fenêtre root donnée.
    Doit être appelé immédiatement après tk.Tk() pour garantir l'affichage
    dans la barre des tâches Windows, même après fermeture d'une fenêtre précédente."""
    icon_paths = [
        resource_path("stokfloww.ico"),
        os.path.join(BASE_PATH, "stokfloww.ico"),
        os.path.abspath("stokfloww.ico"),
    ]
    for icon_path in icon_paths:
        if os.path.exists(icon_path):
            try:
                root.iconbitmap(icon_path)
                try:
                    from PIL import Image, ImageTk
                    img = Image.open(icon_path)
                    photo = ImageTk.PhotoImage(img)
                    root.iconphoto(True, photo)
                    # Stocker la référence sur root lui-même pour éviter le garbage collector
                    root._icon_photo = photo
                except Exception:
                    pass
                break
            except Exception:
                continue


class StockApp:
    def __init__(self, root):
        self.root = root
        self.root.withdraw()  # SÉCURITÉ : caché tant que l'utilisateur n'est pas connecté

        self.current_user_id = None
        self.current_username = None
        self.current_role = None
        if not self.run_login_flow():
            self.root.destroy()
            return

        self.root.deiconify()
        self.root.title(f"StockFlow - Gestion de Stock et Ventes  |  {self.current_username} ({self.current_role})")
        _sw, _sh = self.root.winfo_screenwidth(), self.root.winfo_screenheight()
        _w, _h = min(1200, _sw - 20), min(850, _sh - 90)  # reste entièrement visible, barre des tâches comprise
        self.root.geometry(f"{_w}x{_h}+{max(0, (_sw - _w) // 2)}+{max(0, (_sh - _h - 60) // 2)}")
        self.cart = []
        # Variables partagées entre les deux onglets caisse
        self.payment_method    = tk.StringVar(value="CASH")
        self.remise_var        = tk.BooleanVar(value=False)
        self.remise_type       = tk.StringVar(value="pct")
        self.credit_var        = tk.BooleanVar(value=False)
        self.credit_contact_var= tk.StringVar(value="")
        self._credit_values    = []
        self.currency = self.get_setting('currency', 'FCFA')
        
        self.setup_ui()
        self._refresh_caisse_bar()
        self.backup_db()
        self.load_inventory()
        self.load_history()
        self.load_stock_history()
        self.load_contacts()
        self.start_sync_worker()
        self.start_orders_worker()

    def get_setting(self, key, default):
        conn = sqlite3.connect(DB_PATH)
        res = conn.execute("SELECT value FROM settings WHERE key=?", (key,)).fetchone()
        conn.close()
        return res[0] if res else default

    # ── CAISSE DU JOUR (fond de caisse / clôture) ──────────────────────

    def _get_today_cash_session(self):
        today = datetime.now().strftime("%Y-%m-%d")
        conn = sqlite3.connect(DB_PATH)
        conn.row_factory = sqlite3.Row
        row = conn.execute("SELECT * FROM cash_sessions WHERE date=?", (today,)).fetchone()
        conn.close()
        return dict(row) if row else None

    def _refresh_caisse_bar(self):
        session = self._get_today_cash_session()
        if not session:
            self.lbl_caisse_status.config(text="🔴 Caisse non ouverte aujourd'hui", bg="#7f1d1d")
            self.caisse_bar.config(bg="#7f1d1d")
            self.btn_caisse_action.config(text="🔓 Ouvrir la caisse", bg="#059669", fg="white")
        elif session["fermeture_montant"] is None:
            self.lbl_caisse_status.config(
                text=f"🟢 Caisse ouverte — fond de départ : {session['ouverture_montant']:.0f} {self.currency} "
                     f"(par {session['ouverture_par']} à {session['ouverture_date'][11:16]})",
                bg="#14532d")
            self.caisse_bar.config(bg="#14532d")
            self.btn_caisse_action.config(text="🔒 Clôturer la caisse", bg="#dc2626", fg="white")
        else:
            ecart = session["ecart"] or 0
            couleur_ecart = "✅" if abs(ecart) < 1 else ("📉" if ecart < 0 else "📈")
            self.lbl_caisse_status.config(
                text=f"⚪ Caisse clôturée aujourd'hui — écart {couleur_ecart} {ecart:+.0f} {self.currency}",
                bg="#334155")
            self.caisse_bar.config(bg="#334155")
            self.btn_caisse_action.config(text="🔁 Rouvrir (corriger)", bg="#d97706", fg="white")

    def _toggle_caisse_session(self):
        session = self._get_today_cash_session()
        if not session:
            self._open_caisse_dialog()
        elif session["fermeture_montant"] is None:
            self._close_caisse_dialog(session)
        else:
            if not self.is_gerant():
                messagebox.showinfo("Info", "Seul le gérant peut rouvrir une caisse déjà clôturée.")
                return
            if messagebox.askyesno("Rouvrir la caisse",
                                    "Annuler la clôture d'aujourd'hui pour la corriger ?"):
                conn = sqlite3.connect(DB_PATH)
                conn.execute("""UPDATE cash_sessions SET fermeture_montant=NULL, fermeture_par=NULL,
                                 fermeture_date=NULL, ventes_cash=NULL, theorique=NULL, ecart=NULL
                                 WHERE date=?""", (session["date"],))
                conn.commit(); conn.close()
                self._refresh_caisse_bar()

    def _open_caisse_dialog(self):
        win = tk.Toplevel(self.root)
        win.title("Ouverture de caisse")
        win.geometry("360x300")
        win.configure(bg="#f4f6fb")
        win.grab_set()
        try:
            appliquer_icone(win)
        except Exception:
            pass

        tk.Label(win, text="🔓 Ouverture de caisse", font=("Segoe UI", 12, "bold"),
                 bg="#f4f6fb", fg="#1e293b").pack(pady=(15, 5))
        tk.Label(win, text=f"{datetime.now().strftime('%d/%m/%Y')} — {self.current_username}",
                 font=("Segoe UI", 9), bg="#f4f6fb", fg="#64748b").pack()
        tk.Label(win, text="Montant compté dans le tiroir-caisse :", font=("Segoe UI", 9),
                 bg="#f4f6fb", fg="#1e293b").pack(pady=(15, 3))
        entry = tk.Entry(win, font=("Segoe UI", 13, "bold"), justify="center", relief="flat",
                          bd=8, highlightthickness=1, highlightbackground="#e2e8f0")
        entry.pack(padx=30, fill="x")
        entry.focus_set()

        tk.Label(win, text="Solde du compte virement :", font=("Segoe UI", 9),
                 bg="#f4f6fb", fg="#1e293b").pack(pady=(12, 3))
        entry_vir = tk.Entry(win, font=("Segoe UI", 13, "bold"), justify="center", relief="flat",
                              bd=8, highlightthickness=1, highlightbackground="#e2e8f0")
        entry_vir.pack(padx=30, fill="x")

        lbl_err = tk.Label(win, text="", font=("Segoe UI", 8), fg="#dc2626", bg="#f4f6fb")
        lbl_err.pack()

        def valider():
            try:
                montant = float(entry.get().strip().replace(",", "."))
                montant_vir = float(entry_vir.get().strip().replace(",", ".")) if entry_vir.get().strip() else 0
            except ValueError:
                lbl_err.config(text="Entre un nombre valide.")
                return
            now = datetime.now().strftime("%Y-%m-%d %H:%M:%S")
            conn = sqlite3.connect(DB_PATH)
            conn.execute("""INSERT INTO cash_sessions (date, ouverture_montant, ouverture_par, ouverture_date,
                             virement_ouverture) VALUES (?, ?, ?, ?, ?)""",
                         (datetime.now().strftime("%Y-%m-%d"), montant, self.current_username, now, montant_vir))
            conn.commit(); conn.close()
            self._refresh_caisse_bar()
            win.destroy()

        entry.bind("<Return>", lambda e: valider())
        tk.Button(win, text="✅ Ouvrir la caisse", font=("Segoe UI", 10, "bold"), bg="#059669", fg="white",
                  relief="flat", cursor="hand2", padx=10, pady=6, command=valider).pack(pady=15)

    def _close_caisse_dialog(self, session):
        today = session["date"]
        conn = sqlite3.connect(DB_PATH)
        ventes_cash = conn.execute(
            "SELECT COALESCE(SUM(total),0) FROM history WHERE type='VENTE' AND payment_method='CASH' "
            "AND payment_status='PAID' AND date LIKE ?", (f"{today}%",)).fetchone()[0]
        ventes_virement = conn.execute(
            "SELECT COALESCE(SUM(total),0) FROM history WHERE type='VENTE' AND payment_method='VIREMENT' "
            "AND payment_status='PAID' AND date LIKE ?", (f"{today}%",)).fetchone()[0]
        conn.close()
        theorique = (session["ouverture_montant"] or 0) + ventes_cash
        virement_theorique = (session["virement_ouverture"] or 0) + ventes_virement

        win = tk.Toplevel(self.root)
        win.title("Clôture de caisse")
        win.geometry("400x560")
        win.configure(bg="#f4f6fb")
        win.grab_set()
        try:
            appliquer_icone(win)
        except Exception:
            pass

        tk.Label(win, text="🔒 Clôture de caisse", font=("Segoe UI", 12, "bold"),
                 bg="#f4f6fb", fg="#1e293b").pack(pady=(15, 5))
        tk.Label(win, text=f"{datetime.now().strftime('%d/%m/%Y')} — {self.current_username}",
                 font=("Segoe UI", 9), bg="#f4f6fb", fg="#64748b").pack()

        recap = tk.Frame(win, bg="#ffffff", highlightbackground="#e2e8f0", highlightthickness=1)
        recap.pack(fill="x", padx=20, pady=15)
        for label, val in [
            ("Fond de départ", session["ouverture_montant"] or 0),
            ("+ Ventes cash aujourd'hui", ventes_cash),
            ("= Montant théorique attendu", theorique),
            ("Solde virement de départ", session["virement_ouverture"] or 0),
            ("+ Virements aujourd'hui", ventes_virement),
            ("= Solde virement théorique", virement_theorique),
        ]:
            row = tk.Frame(recap, bg="#ffffff")
            row.pack(fill="x", padx=12, pady=4)
            tk.Label(row, text=label, font=("Segoe UI", 9), bg="#ffffff", fg="#475569").pack(side="left")
            tk.Label(row, text=f"{val:.0f} {self.currency}", font=("Segoe UI", 9, "bold"),
                     bg="#ffffff", fg="#1e293b").pack(side="right")

        tk.Label(win, text="Montant réellement compté dans le tiroir :", font=("Segoe UI", 9),
                 bg="#f4f6fb", fg="#1e293b").pack(pady=(5, 3))
        entry = tk.Entry(win, font=("Segoe UI", 13, "bold"), justify="center", relief="flat",
                          bd=8, highlightthickness=1, highlightbackground="#e2e8f0")
        entry.pack(padx=30, fill="x")
        entry.focus_set()

        tk.Label(win, text="Solde réellement constaté sur le compte virement :", font=("Segoe UI", 9),
                 bg="#f4f6fb", fg="#1e293b").pack(pady=(10, 3))
        entry_vir = tk.Entry(win, font=("Segoe UI", 13, "bold"), justify="center", relief="flat",
                              bd=8, highlightthickness=1, highlightbackground="#e2e8f0")
        entry_vir.pack(padx=30, fill="x")

        tk.Label(win, text="Note (optionnel, utile en cas d'écart) :", font=("Segoe UI", 8),
                 bg="#f4f6fb", fg="#64748b").pack(pady=(10, 2))
        entry_note = tk.Entry(win, font=("Segoe UI", 9), relief="flat", bd=6,
                               highlightthickness=1, highlightbackground="#e2e8f0")
        entry_note.pack(padx=30, fill="x")

        lbl_err = tk.Label(win, text="", font=("Segoe UI", 8), fg="#dc2626", bg="#f4f6fb")
        lbl_err.pack()

        def valider():
            try:
                montant = float(entry.get().strip().replace(",", "."))
                montant_vir = float(entry_vir.get().strip().replace(",", ".")) if entry_vir.get().strip() else virement_theorique
            except ValueError:
                lbl_err.config(text="Entre un nombre valide.")
                return
            ecart = montant - theorique
            ecart_vir = montant_vir - virement_theorique
            now = datetime.now().strftime("%Y-%m-%d %H:%M:%S")
            conn = sqlite3.connect(DB_PATH)
            conn.execute("""UPDATE cash_sessions SET fermeture_montant=?, fermeture_par=?, fermeture_date=?,
                             ventes_cash=?, theorique=?, ecart=?, note=?,
                             virement_fermeture=?, virement_theorique=?, virement_ecart=? WHERE date=?""",
                         (montant, self.current_username, now, ventes_cash, theorique, ecart,
                          entry_note.get().strip(), montant_vir, virement_theorique, ecart_vir, today))
            conn.commit(); conn.close()
            self._refresh_caisse_bar()
            win.destroy()
            alertes = []
            if abs(ecart) >= 1:
                alertes.append(f"Cash : {ecart:+.0f} {self.currency} "
                                f"({'excédent' if ecart > 0 else 'manque'})")
            if abs(ecart_vir) >= 1:
                alertes.append(f"Virement : {ecart_vir:+.0f} {self.currency} "
                                f"({'excédent' if ecart_vir > 0 else 'manque'})")
            if alertes:
                messagebox.showwarning("Écart de caisse", "Écart(s) constaté(s) :\n\n" + "\n".join(alertes))

        entry.bind("<Return>", lambda e: valider())
        tk.Button(win, text="✅ Clôturer la caisse", font=("Segoe UI", 10, "bold"), bg="#dc2626", fg="white",
                  relief="flat", cursor="hand2", padx=10, pady=6, command=valider).pack(pady=15)

    def _open_cash_history_window(self):
        win = tk.Toplevel(self.root)
        win.title("Historique de caisse")
        win.geometry("1180x460")
        win.configure(bg="#f4f6fb")
        try:
            appliquer_icone(win)
        except Exception:
            pass

        tk.Label(win, text="📜 Historique des ouvertures / clôtures de caisse", font=("Segoe UI", 12, "bold"),
                 bg="#f4f6fb", fg="#1e293b").pack(anchor="w", padx=15, pady=(12, 5))

        filter_row = tk.Frame(win, bg="#f4f6fb")
        filter_row.pack(fill="x", padx=15, pady=(0, 8))
        _, mode_var, get_dates = self._build_period_selector(filter_row, default_mode="tout")
        tk.Button(filter_row, text="🔍 Filtrer", bg="#4338ca", fg="white", cursor="hand2",
                  font=("Segoe UI", 9, "bold"), relief="flat", padx=10, pady=3,
                  command=lambda: _load()).pack(side="left", padx=10)

        table_frame = tk.Frame(win, bg="#f4f6fb")
        table_frame.pack(fill="both", expand=True, padx=15, pady=(0, 0))
        cols = ("date", "ouvert_par", "ouverture", "ferme_par", "fermeture", "ventes_cash", "theorique", "ecart",
                "vir_ouverture", "vir_fermeture", "vir_theorique", "vir_ecart", "note")
        tree = ttk.Treeview(table_frame, columns=cols, show="headings")
        for c, h, w in zip(cols,
                            ("Date", "Ouvert par", "Ouverture", "Fermé par", "Fermeture",
                             "Ventes cash", "Théorique", "Écart",
                             "Vir. Ouv.", "Vir. Ferm.", "Vir. Théo.", "Vir. Écart", "Note"),
                            (90, 90, 80, 90, 80, 85, 85, 70, 80, 80, 80, 75, 150)):
            tree.heading(c, text=h)
            tree.column(c, width=w)
        tree.tag_configure("ecart", foreground="#dc2626")
        scroll = ttk.Scrollbar(table_frame, orient="vertical", command=tree.yview)
        tree.configure(yscroll=scroll.set)
        tree.pack(fill="both", expand=True, side="left")
        scroll.pack(side="right", fill="y")

        totals_bar = tk.Frame(win, bg="#eef1f8")
        totals_bar.pack(fill="x", side="bottom")
        lbl_totals = tk.Label(totals_bar, text="", font=("Segoe UI", 9, "bold"), bg="#eef1f8", padx=15, pady=8)
        lbl_totals.pack(anchor="w")

        def _load():
            debut, fin = get_dates()  # format "YYYY-MM-DD HH:MM:SS" ou (None, None)
            debut_d = debut[:10] if debut else None
            fin_d = fin[:10] if fin else None

            conn = sqlite3.connect(DB_PATH)
            conn.row_factory = sqlite3.Row
            if debut_d and fin_d:
                rows = conn.execute("SELECT * FROM cash_sessions WHERE date BETWEEN ? AND ? ORDER BY date DESC",
                                     (debut_d, fin_d)).fetchall()
            else:
                rows = conn.execute("SELECT * FROM cash_sessions ORDER BY date DESC").fetchall()
            conn.close()

            tree.delete(*tree.get_children())
            total_ventes_cash = 0
            total_ecart = 0
            total_vir_ecart = 0
            for r in rows:
                ecart = r["ecart"]
                vir_ecart = r["virement_ecart"]
                if r["ventes_cash"] is not None:
                    total_ventes_cash += r["ventes_cash"]
                if ecart is not None:
                    total_ecart += ecart
                if vir_ecart is not None:
                    total_vir_ecart += vir_ecart
                significatif = (ecart is not None and abs(ecart) >= 1) or (vir_ecart is not None and abs(vir_ecart) >= 1)
                tags = ("ecart",) if significatif else ()
                tree.insert("", "end", values=(
                    r["date"],
                    r["ouverture_par"] or "—",
                    f"{r['ouverture_montant']:.0f}" if r["ouverture_montant"] is not None else "—",
                    r["fermeture_par"] or "—",
                    f"{r['fermeture_montant']:.0f}" if r["fermeture_montant"] is not None else "—",
                    f"{r['ventes_cash']:.0f}" if r["ventes_cash"] is not None else "—",
                    f"{r['theorique']:.0f}" if r["theorique"] is not None else "—",
                    f"{ecart:+.0f}" if ecart is not None else "—",
                    f"{r['virement_ouverture']:.0f}" if r["virement_ouverture"] is not None else "—",
                    f"{r['virement_fermeture']:.0f}" if r["virement_fermeture"] is not None else "—",
                    f"{r['virement_theorique']:.0f}" if r["virement_theorique"] is not None else "—",
                    f"{vir_ecart:+.0f}" if vir_ecart is not None else "—",
                    r["note"] or ""), tags=tags)

            ecart_color = "#dc2626" if (abs(total_ecart) >= 1 or abs(total_vir_ecart) >= 1) else "#059669"
            lbl_totals.config(
                text=f"{len(rows)} session(s)  |  Total ventes cash : {total_ventes_cash:.0f} {self.currency}"
                     f"  |  Écart cash cumulé : {total_ecart:+.0f} {self.currency}"
                     f"  |  Écart virement cumulé : {total_vir_ecart:+.0f} {self.currency}",
                fg=ecart_color)

        _load()

    def get_pending_sync_count(self):
        """Nombre de changements en attente d'envoi vers le futur serveur central
        (Phase 2 multi-boutiques). Purement informatif, ne modifie rien."""
        try:
            conn = sqlite3.connect(DB_PATH)
            res = conn.execute("SELECT COUNT(*) FROM sync_queue WHERE synced=0").fetchone()
            conn.close()
            return res[0] if res else 0
        except Exception:
            return 0

    # ── MULTI-BOUTIQUE (Phase 3) : SYNCHRONISATION VERS SUPABASE ──────────
    # Tout ce bloc tourne dans un thread séparé, en arrière-plan. Il ne
    # touche JAMAIS à l'interface ni à la logique de vente : il se contente
    # de lire sync_queue (Phase 2) et d'envoyer une copie des données vers
    # le serveur central. Si Internet est coupé ou lent, la caisse continue
    # de fonctionner normalement — la synchro rattrape son retard plus tard.

    def start_sync_worker(self):
        if not SYNC_AVAILABLE:
            self._sync_log("Synchronisation désactivée : module réseau indisponible dans cet exécutable.")
            return
        t = threading.Thread(target=self._sync_loop, daemon=True)
        t.start()

    def _sync_loop(self):
        # Enregistrement de la boutique (idempotent, sans risque de doublon)
        try:
            self._register_boutique_remote()
        except Exception:
            pass
        while True:
            try:
                self._queue_daily_product_resync()
                self._sync_once()
            except Exception:
                # Toute erreur (réseau, serveur, etc.) est silencieusement
                # ignorée : on retentera au prochain cycle, sans jamais
                # perturber l'utilisateur ni la caisse.
                pass
            threading.Event().wait(SYNC_INTERVAL_SECONDS)

    def _queue_daily_product_resync(self):
        """Une fois par jour, remet tous les produits dans la file d'envoi (rattrapage automatique :
        remplace le clic manuel sur « Resynchroniser tous les produits »)."""
        today = datetime.now().strftime("%Y-%m-%d")
        conn = sqlite3.connect(DB_PATH, timeout=10)
        try:
            row = conn.execute("SELECT value FROM settings WHERE key='products_full_sync_date'").fetchone()
            if row and row[0] == today:
                return
            now = datetime.now().strftime("%Y-%m-%d %H:%M:%S")
            conn.execute(
                "INSERT INTO sync_queue (table_name, row_id, action, created_at, synced) "
                "SELECT 'products', barcode, 'UPDATE', ?, 0 FROM products", (now,))
            conn.execute("INSERT OR REPLACE INTO settings (key, value) VALUES ('products_full_sync_date', ?)", (today,))
            conn.commit()
        finally:
            conn.close()

    # ── COMMANDES EN LIGNE (reçues depuis l'espace client) ─────────────

    def _save_setting_raw(self, key, value):
        conn = sqlite3.connect(DB_PATH, timeout=10)
        try:
            conn.execute("INSERT OR REPLACE INTO settings (key, value) VALUES (?, ?)", (key, value))
            conn.commit()
        finally:
            conn.close()

    def _supabase_rpc_json(self, fn, payload):
        """Appelle une fonction serveur. Retourne (ok, données) ou (False, message d'erreur lisible)."""
        if not SYNC_AVAILABLE:
            return False, "Module réseau indisponible"
        supabase_url = self.get_setting('supabase_url', SUPABASE_URL_DEFAULT).rstrip("/")
        supabase_key = self.get_setting('supabase_anon_key', SUPABASE_ANON_KEY_DEFAULT).strip()
        if not supabase_url or not supabase_key:
            return False, "Serveur non configuré"
        req = urllib.request.Request(
            f"{supabase_url}/rest/v1/rpc/{fn}", data=json.dumps(payload).encode("utf-8"),
            headers={"apikey": supabase_key, "Authorization": f"Bearer {supabase_key}",
                     "Content-Type": "application/json"}, method="POST")
        try:
            with urllib.request.urlopen(req, timeout=15) as resp:
                raw = resp.read().decode("utf-8")
                return True, (json.loads(raw) if raw else None)
        except urllib.error.HTTPError as e:
            try:
                msg = json.loads(e.read().decode("utf-8", errors="ignore")).get("message", f"HTTP {e.code}")
            except Exception:
                msg = f"HTTP {e.code}"
            self._sync_log(f"ÉCHEC rpc {fn} - {msg}")
            return False, msg
        except Exception as e:
            self._sync_log(f"ÉCHEC rpc {fn} - {type(e).__name__}: {e}")
            return False, "Connexion impossible"

    def start_orders_worker(self):
        if not SYNC_AVAILABLE:
            return
        threading.Thread(target=self._orders_loop, daemon=True).start()
        self.root.after(1500, self._refresh_online_orders_ui)

    def _orders_loop(self):
        while True:
            try:
                if self.get_setting('pos_token', '') and not getattr(self, "_orders_unauthorized", False):
                    self._pull_online_orders()
            except Exception:
                pass
            threading.Event().wait(ORDERS_POLL_SECONDS)

    def _pull_online_orders(self):
        """Récupère les commandes de CETTE boutique (le jeton de la caisse ne donne accès qu'à elle)."""
        token = self.get_setting('pos_token', '')
        if not token:
            return
        ok, data = self._supabase_rpc_json("pos_pull_orders", {"p_token": token})
        if not ok:
            if isinstance(data, str) and "non autoris" in data.lower():
                self._orders_unauthorized = True  # jeton révoqué : on arrête d'insister
                try:
                    self.root.after(0, self._refresh_online_orders_ui)
                except Exception:
                    pass
            return
        if not isinstance(data, list):
            return
        nouvelles = 0
        conn = sqlite3.connect(DB_PATH, timeout=10)
        try:
            for o in data:
                rid = o.get("id")
                if rid is None:
                    continue
                items_json = json.dumps(o.get("items") or [], ensure_ascii=False)
                existing = conn.execute("SELECT status FROM online_orders WHERE remote_id=?", (rid,)).fetchone()
                if existing is None:
                    conn.execute(
                        "INSERT INTO online_orders (remote_id, client_name, client_phone, total, status, created_at, items_json, seen) "
                        "VALUES (?,?,?,?,?,?,?,0)",
                        (rid, o.get("client_name"), o.get("client_phone"), o.get("total_amount") or 0,
                         o.get("status"), o.get("created_at"), items_json))
                    if o.get("status") == "EN_ATTENTE":
                        nouvelles += 1
                else:
                    new_status = o.get("status")
                    if existing[0] in ("TRAITEE", "ANNULEE") and new_status not in ("TRAITEE", "ANNULEE"):
                        new_status = existing[0]  # une commande clôturée ne repasse jamais « à traiter »
                    conn.execute("UPDATE online_orders SET status=?, total=?, items_json=? WHERE remote_id=?",
                                 (new_status, o.get("total_amount") or 0, items_json, rid))
            conn.commit()
        finally:
            conn.close()
        try:
            self.root.after(0, lambda n=nouvelles: self._on_online_orders_updated(n))
        except Exception:
            pass

    def _on_online_orders_updated(self, nouvelles):
        if nouvelles:
            try:
                import winsound
                winsound.MessageBeep(winsound.MB_ICONASTERISK)
            except Exception:
                try:
                    self.root.bell()
                except Exception:
                    pass
        self._refresh_online_orders_ui()
        win = getattr(self, "_orders_win", None)
        try:
            if win is not None and win.winfo_exists():
                self._reload_orders_tree()
        except Exception:
            pass

    def _refresh_online_orders_ui(self):
        btn = getattr(self, "btn_online_orders", None)
        if btn is None:
            return
        try:
            if not self.get_setting('pos_token', ''):
                btn.config(text="🛒 Activer les commandes en ligne", bg="#475569")
                return
            if getattr(self, "_orders_unauthorized", False):
                btn.config(text="⚠️ Caisse non autorisée — réactiver", bg="#b91c1c")
                return
            conn = sqlite3.connect(DB_PATH, timeout=10)
            try:
                nouvelles = conn.execute("SELECT COUNT(*) FROM online_orders WHERE status='EN_ATTENTE' AND seen=0").fetchone()[0]
                ouvertes = conn.execute("SELECT COUNT(*) FROM online_orders WHERE status IN ('EN_ATTENTE','PRETE')").fetchone()[0]
            finally:
                conn.close()
            if nouvelles:
                btn.config(text=f"🔔 {nouvelles} nouvelle(s) commande(s) en ligne", bg="#ea580c")
            elif ouvertes:
                btn.config(text=f"🛒 Commandes en ligne ({ouvertes})", bg="#4f46e5")
            else:
                btn.config(text="🛒 Commandes en ligne", bg="#475569")
        except Exception:
            pass

    def _activate_pos_dialog(self):
        code = simpledialog.askstring(
            "Activer les commandes en ligne",
            "Saisissez le code d'activation généré dans l'espace gérant\n(bouton « Activer une caisse ») :",
            parent=self.root)
        if not code or not code.strip():
            return
        label = os.environ.get("COMPUTERNAME") or "Caisse"
        ok, data = self._supabase_rpc_json("pos_activate", {"p_code": code.strip(), "p_label": label})
        if not ok or not isinstance(data, dict) or not data.get("token"):
            messagebox.showerror("Activation", f"Activation impossible : {data if isinstance(data, str) else 'réponse invalide'}")
            return
        local_b = self.get_setting('boutique_id', '')
        if local_b and data.get("boutique_id") and local_b != data["boutique_id"]:
            if not messagebox.askyesno(
                    "Boutique différente",
                    f"Ce code appartient à « {data.get('boutique_nom')} », qui n'est pas la boutique enregistrée sur cette caisse.\n\n"
                    "Continuer quand même ?"):
                return
        self._save_setting_raw('pos_token', data["token"])
        self._save_setting_raw('pos_boutique_nom', str(data.get("boutique_nom") or ""))
        self._orders_unauthorized = False
        messagebox.showinfo("Activation", f"✅ Caisse activée pour « {data.get('boutique_nom')} ».\n"
                                          "Les commandes en ligne apparaîtront ici automatiquement.")
        self._refresh_online_orders_ui()
        threading.Thread(target=self._safe_pull_orders, daemon=True).start()

    def _safe_pull_orders(self):
        try:
            self._pull_online_orders()
        except Exception:
            pass

    def _deactivate_pos(self):
        if not messagebox.askyesno("Désactiver", "Désactiver les commandes en ligne sur cette caisse ?\n"
                                                 "(Un nouveau code d'activation sera nécessaire.)",
                                   parent=getattr(self, "_orders_win", None) or self.root):
            return
        self._save_setting_raw('pos_token', '')
        self._orders_unauthorized = False
        try:
            self._orders_win.destroy()
        except Exception:
            pass
        self._refresh_online_orders_ui()

    ORDER_STATUS_LABELS = {"EN_ATTENTE": "🟠 En attente", "PRETE": "🔵 Prête",
                           "TRAITEE": "✅ Récupérée", "ANNULEE": "❌ Annulée"}
    ORDER_OPEN_STATUSES = ("EN_ATTENTE", "PRETE")
    ORDER_CLOSED_STATUSES = ("TRAITEE", "ANNULEE")  # TRAITEE = « Récupéré » (statut serveur existant)

    @staticmethod
    def _norm_search(text):
        """Minuscules + sans accents, pour une recherche tolérante (« Séydou » == « seydou »)."""
        import unicodedata
        t = unicodedata.normalize("NFD", str(text or "").lower())
        return "".join(c for c in t if unicodedata.category(c) != "Mn")

    def _fmt_order_date(self, created):
        try:
            return datetime.fromisoformat(str(created).replace("Z", "+00:00")).astimezone().strftime("%d/%m/%Y %H:%M")
        except Exception:
            return str(created or "--")

    def open_online_orders(self):
        if not self.get_setting('pos_token', '') or getattr(self, "_orders_unauthorized", False):
            self._activate_pos_dialog()
            return
        win = getattr(self, "_orders_win", None)
        try:
            if win is not None and win.winfo_exists():
                win.lift()
                self._reload_orders_tree()
                return
        except Exception:
            pass
        win = tk.Toplevel(self.root)
        self._orders_win = win
        win.title("🛒 Commandes en ligne — " + (self.get_setting('pos_boutique_nom', '') or "cette boutique"))
        win.geometry("1000x640")

        top = tk.Frame(win)
        top.pack(fill="x", padx=10, pady=8)
        self._orders_info = tk.Label(top, text="", fg="#059669", font=("Segoe UI", 9, "bold"), anchor="w")
        self._orders_info.pack(side="left")
        tk.Button(top, text="Désactiver cette caisse", command=self._deactivate_pos, relief="flat",
                  bg="#eef1f8", fg="#64748b", cursor="hand2").pack(side="right", padx=(8, 0))
        tk.Button(top, text="🔄 Actualiser", command=self._manual_orders_refresh, relief="flat",
                  bg="#eef1f8", cursor="hand2").pack(side="right")

        nb = ttk.Notebook(win)
        nb.pack(fill="both", expand=True, padx=10, pady=(0, 6))
        self._orders_nb = nb
        cols = ("id", "date", "client", "tel", "total", "statut")
        heads = ("N°", "Date", "Client", "Téléphone", "Total", "Statut")
        widths = (60, 150, 220, 140, 120, 130)

        def make_tree(parent):
            frame = tk.Frame(parent)
            sb = ttk.Scrollbar(frame, orient="vertical")
            tr = ttk.Treeview(frame, columns=cols, show="headings", height=9, selectmode="browse",
                              yscrollcommand=sb.set)
            for col, head, w in zip(cols, heads, widths):
                tr.heading(col, text=head)
                tr.column(col, width=w, minwidth=w)
            sb.config(command=tr.yview)
            sb.pack(side="right", fill="y")
            tr.pack(side="left", fill="both", expand=True)
            tr.bind("<<TreeviewSelect>>", self._on_order_select)
            return frame, tr

        # ── Onglet 1 : À traiter ──
        tab_open = tk.Frame(nb)
        nb.add(tab_open, text="  À traiter  ")
        fr_open, self._orders_tree = make_tree(tab_open)
        fr_open.pack(fill="both", expand=True, pady=(6, 0))

        # ── Onglet 2 : Historique (récupérées + annulées) avec recherche ──
        tab_hist = tk.Frame(nb)
        nb.add(tab_hist, text="  Historique  ")
        sbar = tk.Frame(tab_hist)
        sbar.pack(fill="x", pady=(6, 4))
        tk.Label(sbar, text="🔍 Rechercher (client, n°, téléphone, date) :", font=("Segoe UI", 9, "bold")).pack(side="left")
        self._orders_search = tk.StringVar(value="")
        ent = tk.Entry(sbar, textvariable=self._orders_search, font=("Segoe UI", 11), width=26)
        ent.pack(side="left", padx=6)
        self._orders_search_entry = ent
        tk.Button(sbar, text="✖", command=lambda: self._orders_search.set(""), relief="flat",
                  bg="#eef1f8", cursor="hand2").pack(side="left")
        tk.Label(sbar, text="Statut :").pack(side="left", padx=(14, 4))
        self._orders_hist_status = tk.StringVar(value="Tous")
        cb = ttk.Combobox(sbar, textvariable=self._orders_hist_status, state="readonly", width=12,
                          values=("Tous", "Récupérées", "Annulées"))
        cb.pack(side="left")
        self._orders_hist_count = tk.Label(sbar, text="", fg="#64748b")
        self._orders_hist_count.pack(side="right")
        self._orders_search.trace_add("write", lambda *_: self._reload_orders_tree())
        cb.bind("<<ComboboxSelected>>", lambda e: self._reload_orders_tree())
        fr_hist, self._orders_hist_tree = make_tree(tab_hist)
        fr_hist.pack(fill="both", expand=True)

        nb.bind("<<NotebookTabChanged>>", lambda e: (self._on_order_select(), self._update_order_buttons()))

        detail = tk.Frame(win)
        detail.pack(fill="both", padx=10)
        tk.Label(detail, text="Articles commandés", font=("Segoe UI", 9, "bold"), anchor="w").pack(fill="x", pady=(4, 2))
        self._orders_detail = tk.Text(detail, height=7, font=("Consolas", 10), state="disabled", relief="flat", bg="#f8fafc")
        self._orders_detail.pack(fill="both", expand=True)

        bar = tk.Frame(win)
        bar.pack(fill="x", padx=10, pady=(6, 10))
        self._btn_order_load = tk.Button(bar, text="🧾 Charger dans la caisse", command=self._load_order_in_cart, bg="#4f46e5", fg="white",
                  relief="flat", cursor="hand2", padx=10, pady=4, font=("Segoe UI", 9, "bold"))
        self._btn_order_ready = tk.Button(bar, text="🔵 Commande prête", command=lambda: self._set_online_order_status("PRETE"),
                  bg="#0ea5e9", fg="white", relief="flat", cursor="hand2", padx=10, pady=4)
        # « Récupéré » n'apparaît qu'une fois la commande marquée prête
        self._btn_order_picked = tk.Button(bar, text="📦 Récupéré", command=lambda: self._set_online_order_status("TRAITEE"),
                  bg="#10b981", fg="white", relief="flat", cursor="hand2", padx=10, pady=4, font=("Segoe UI", 9, "bold"))
        self._btn_order_cancel = tk.Button(bar, text="❌ Annuler la commande", command=lambda: self._set_online_order_status("ANNULEE"),
                  bg="#e11d48", fg="white", relief="flat", cursor="hand2", padx=10, pady=4)
        self._orders_bar = bar

        win.bind("<Escape>", lambda e: win.destroy())
        self._reload_orders_tree()
        self._update_order_buttons()

    def _active_orders_tree(self):
        nb = getattr(self, "_orders_nb", None)
        try:
            if nb is not None and nb.index(nb.select()) == 1:
                return self._orders_hist_tree
        except Exception:
            pass
        return getattr(self, "_orders_tree", None)

    def _update_order_buttons(self):
        """Affiche seulement les actions possibles pour la commande sélectionnée :
        EN_ATTENTE -> Commande prête ; PRETE -> Récupéré ; ouvertes -> Annuler ; Historique -> aucune."""
        if getattr(self, "_btn_order_load", None) is None:
            return
        for b in (self._btn_order_load, self._btn_order_ready, self._btn_order_picked, self._btn_order_cancel):
            b.pack_forget()
        if self._active_orders_tree() is getattr(self, "_orders_hist_tree", None):
            return
        order = self._selected_online_order()
        status = order["status"] if order else None
        self._btn_order_load.pack(side="left")
        if status == "EN_ATTENTE":
            self._btn_order_ready.pack(side="left", padx=6)
        if status == "PRETE":
            self._btn_order_picked.pack(side="left", padx=6)
        if status in self.ORDER_OPEN_STATUSES:
            self._btn_order_cancel.pack(side="right")

    def _reload_orders_tree(self):
        tree = getattr(self, "_orders_tree", None)
        hist = getattr(self, "_orders_hist_tree", None)
        if tree is None:
            return
        conn = sqlite3.connect(DB_PATH, timeout=10)
        try:
            rows = conn.execute("SELECT remote_id, created_at, client_name, client_phone, total, status "
                                "FROM online_orders ORDER BY remote_id DESC").fetchall()
            conn.execute("UPDATE online_orders SET seen=1 WHERE seen=0")  # la fenêtre est ouverte : alerte vue
            conn.commit()
        finally:
            conn.close()
        open_rows = [r for r in rows if r[5] in self.ORDER_OPEN_STATUSES]
        closed_rows = [r for r in rows if r[5] in self.ORDER_CLOSED_STATUSES]
        closed_rows = self._filter_history_rows(closed_rows)

        def fill(tr, data):
            selected = tr.selection()
            tr.delete(*tr.get_children())
            for rid, created, name, phone, total, status in data:
                tr.insert("", "end", iid=str(rid),
                          values=(rid, self._fmt_order_date(created), name or "", phone or "",
                                  f"{float(total or 0):,.0f} {self.currency}".replace(",", " "),
                                  self.ORDER_STATUS_LABELS.get(status, status or "--")))
            if selected and tr.exists(selected[0]):
                tr.selection_set(selected[0])

        fill(tree, open_rows)
        if hist is not None:
            fill(hist, closed_rows)
            try:
                self._orders_hist_count.config(text=f"{len(closed_rows)} commande(s)")
            except Exception:
                pass
        try:
            self._orders_nb.tab(0, text=f"  À traiter ({len(open_rows)})  ")
        except Exception:
            pass
        self._refresh_online_orders_ui()
        self._on_order_select()
        self._update_order_buttons()

    def _filter_history_rows(self, rows):
        """Filtre de l'Historique : statut + recherche libre (N°, client, téléphone, date),
        insensible à la casse et aux accents. Plusieurs mots = tous doivent correspondre."""
        sv = getattr(self, "_orders_hist_status", None)
        wanted = {"Récupérées": "TRAITEE", "Annulées": "ANNULEE"}.get(sv.get() if sv else "Tous")
        if wanted:
            rows = [r for r in rows if r[5] == wanted]
        q = self._norm_search(getattr(self, "_orders_search", None).get() if getattr(self, "_orders_search", None) else "")
        q = q.replace("#", " ").replace("n°", " ")
        terms = [t for t in q.split() if t]
        if not terms:
            return rows
        out = []
        for r in rows:
            hay = self._norm_search(f"{r[0]} {r[2] or ''} {r[3] or ''} {self._fmt_order_date(r[1])}")
            if all(t in hay for t in terms):
                out.append(r)
        return out

    def _selected_online_order(self):
        tree = self._active_orders_tree()
        if tree is None or not tree.selection():
            return None
        rid = int(tree.selection()[0])
        conn = sqlite3.connect(DB_PATH, timeout=10)
        try:
            r = conn.execute("SELECT remote_id, client_name, client_phone, total, status, items_json "
                             "FROM online_orders WHERE remote_id=?", (rid,)).fetchone()
        finally:
            conn.close()
        if not r:
            return None
        try:
            items = json.loads(r[5] or "[]")
        except Exception:
            items = []
        return {"id": r[0], "client_name": r[1], "client_phone": r[2], "total": r[3], "status": r[4], "items": items}

    def _on_order_select(self, event=None):
        txt = getattr(self, "_orders_detail", None)
        if txt is None:
            return
        order = self._selected_online_order()
        txt.config(state="normal")
        txt.delete("1.0", "end")
        if order:
            for it in order["items"]:
                qty = it.get("qty") or 0
                price = it.get("price") or 0
                line = f"{it.get('name', '?')}"
                txt.insert("end", f"{line[:44]:<46} x{qty:g}   {price * qty:>10,.0f} {self.currency}\n".replace(",", " "))
            txt.insert("end", f"\nClient : {order['client_name']}   Tél : {order['client_phone']}\n")
        txt.config(state="disabled")
        self._update_order_buttons()

    def _manual_orders_refresh(self):
        self._orders_unauthorized = False
        threading.Thread(target=self._safe_pull_orders, daemon=True).start()

    def _set_online_order_status(self, status):
        order = self._selected_online_order()
        win = getattr(self, "_orders_win", None)
        if not order:
            messagebox.showinfo("Commandes", "Sélectionnez d'abord une commande.", parent=win)
            return
        if order["status"] in self.ORDER_CLOSED_STATUSES:
            messagebox.showinfo("Commandes", "Cette commande est déjà clôturée.", parent=win)
            return
        # Cohérence du parcours : EN_ATTENTE -> PRETE -> TRAITEE (Récupéré) ; annulation possible tant que ouverte.
        if status == "TRAITEE" and order["status"] != "PRETE":
            messagebox.showinfo("Commandes", "Marquez d'abord la commande « prête » avant de la déclarer récupérée.", parent=win)
            return
        if status == "PRETE" and order["status"] != "EN_ATTENTE":
            return
        if status == "ANNULEE" and not messagebox.askyesno(
                "Annuler", f"Annuler la commande n°{order['id']} de {order['client_name']} ?", parent=win):
            return
        token = self.get_setting('pos_token', '')

        def _run():
            ok, msg = self._supabase_rpc_json("pos_set_order_status",
                                              {"p_token": token, "p_order_id": order["id"], "p_status": status})

            def _done():
                if ok:
                    self._apply_local_order_status(order["id"], status, order["client_name"])
                else:
                    messagebox.showerror("Commandes", f"Impossible de modifier la commande :\n{msg}", parent=win)
            try:
                self.root.after(0, _done)
            except Exception:
                pass
        threading.Thread(target=_run, daemon=True).start()

    def _apply_local_order_status(self, order_id, status, client_name=""):
        """Enregistre le nouveau statut en local et déplace la commande : une commande récupérée
        ou annulée quitte « À traiter » et apparaît automatiquement dans « Historique »."""
        conn = sqlite3.connect(DB_PATH, timeout=10)
        try:
            conn.execute("UPDATE online_orders SET status=? WHERE remote_id=?", (status, order_id))
            conn.commit()
        finally:
            conn.close()
        self._reload_orders_tree()
        info = getattr(self, "_orders_info", None)
        tree = getattr(self, "_orders_tree", None)
        try:
            if status == "PRETE":
                # reste dans « À traiter », sélectionnée : le bouton « Récupéré » apparaît tout de suite
                if tree is not None and tree.exists(str(order_id)):
                    tree.selection_set(str(order_id))
                    tree.focus(str(order_id))
                self._on_order_select()
                if info is not None:
                    info.config(text=f"🔵 Commande n°{order_id} prête — cliquez sur « Récupéré » à la remise au client.")
            else:
                label = "récupérée" if status == "TRAITEE" else "annulée"
                if info is not None:
                    info.config(text=f"✅ Commande n°{order_id} {label} → transférée dans l'Historique.")
                hist = getattr(self, "_orders_hist_tree", None)
                if hist is not None and hist.exists(str(order_id)):
                    hist.see(str(order_id))
        except Exception:
            pass

    def _load_order_in_cart(self):
        order = self._selected_online_order()
        win = getattr(self, "_orders_win", None)
        if not order:
            messagebox.showinfo("Commandes", "Sélectionnez d'abord une commande.", parent=win)
            return
        if order["status"] in self.ORDER_CLOSED_STATUSES:
            messagebox.showinfo("Commandes", "Cette commande est déjà clôturée.", parent=win)
            return
        if self.cart and not messagebox.askyesno(
                "Panier non vide", "Le panier de la caisse contient déjà des articles.\nLes ajouter à cette commande ?", parent=win):
            return
        manquants, insuffisants = [], []
        conn = sqlite3.connect(DB_PATH, timeout=10)
        try:
            for it in order["items"]:
                barcode = str(it.get("barcode") or "")
                qty = it.get("qty") or 0
                row = conn.execute("SELECT name, stock FROM products WHERE barcode=?", (barcode,)).fetchone()
                if not row:
                    manquants.append(str(it.get("name") or barcode))
                    continue
                if (row[1] or 0) < qty:
                    insuffisants.append(f"{row[0]} (demandé {qty:g}, en stock {row[1] or 0:g})")
                self._add_or_merge_cart({'barcode': barcode, 'name': row[0], 'price': it.get("price") or 0,
                                         'qty': qty, 'real_qty': qty})
        finally:
            conn.close()
        try:
            self.notebook.select(self.tab_caisse)
        except Exception:
            pass
        msg = (f"Commande n°{order['id']} ({order['client_name']}) chargée dans la caisse.\n\n"
               "Encaissez normalement (ticket et stock). Quand la commande est prête, cliquez sur « Commande prête »,\n"
               "puis sur « Récupéré » à la remise au client.")
        if manquants:
            msg += "\n\n⚠️ Produits introuvables dans cette caisse : " + ", ".join(manquants)
        if insuffisants:
            msg += "\n\n⚠️ Stock insuffisant : " + " ; ".join(insuffisants)
        messagebox.showinfo("Commandes", msg, parent=win)

    def _sync_log(self, message):
        """Journal de diagnostic simple, consultable dans le dossier de l'appli
        (fichier sync_debug.log) — utile pour comprendre pourquoi un envoi échoue."""
        try:
            log_path = os.path.join(BASE_PATH, "sync_debug.log")
            with open(log_path, "a", encoding="utf-8") as f:
                f.write(f"{datetime.now().strftime('%Y-%m-%d %H:%M:%S')} - {message}\n")
        except Exception:
            pass

    def _supabase_request(self, path, payload, extra_headers=None):
        """Envoie une requête POST JSON vers Supabase. Retourne True SEULEMENT
        si le serveur a confirmé (2xx). Toute erreur est journalisée et fait
        retenter l'envoi plus tard (la ligne reste marquée "non synchronisée")."""
        if not SYNC_AVAILABLE:
            return False
        supabase_url = self.get_setting('supabase_url', SUPABASE_URL_DEFAULT).rstrip("/")
        supabase_key = self.get_setting('supabase_anon_key', SUPABASE_ANON_KEY_DEFAULT).strip()
        if not supabase_url or not supabase_key:
            return False
        url = f"{supabase_url}{path}"
        headers = {
            "apikey": supabase_key,
            "Authorization": f"Bearer {supabase_key}",
            "Content-Type": "application/json",
        }
        if extra_headers:
            headers.update(extra_headers)
        data = json.dumps(payload).encode("utf-8")
        req = urllib.request.Request(url, data=data, headers=headers, method="POST")
        self._last_net_fail = False
        try:
            with urllib.request.urlopen(req, timeout=15) as resp:
                ok = 200 <= resp.status < 300
                if not ok:
                    self._sync_log(f"ÉCHEC {path} - statut {resp.status}")
                return ok
        except urllib.error.HTTPError as e:
            try:
                body = e.read().decode("utf-8", errors="ignore")
            except Exception:
                body = ""
            if e.code == 409:
                # Conflit = cette ligne (même boutique + même identifiant local)
                # a déjà été envoyée avec succès auparavant. Rien à refaire.
                return True
            self._sync_log(f"ÉCHEC {path} - HTTP {e.code} - {body[:300]}")
            return False
        except Exception as e:
            self._last_net_fail = True  # réseau coupé / délai dépassé : inutile d'insister sur les lignes suivantes
            self._sync_log(f"ÉCHEC {path} - {type(e).__name__}: {e}")
            return False

    def _register_boutique_remote(self):
        boutique_id = self.get_setting('boutique_id', '')
        shop_name = self.get_setting('shop_name', 'Ma Boutique')
        if not boutique_id:
            return
        ok = self._supabase_request("/rest/v1/rpc/register_boutique",
                                     {"p_id": boutique_id, "p_nom": shop_name})
        self._sync_log(f"Enregistrement boutique {boutique_id} -> {'OK' if ok else 'ÉCHEC (voir ligne au-dessus)'}")

    def _sync_once(self):
        boutique_id = self.get_setting('boutique_id', '')
        if not boutique_id:
            return
        if not _SYNC_LOCK.acquire(blocking=False):
            return  # un envoi est déjà en cours : on ne double pas
        try:
            conn = sqlite3.connect(DB_PATH, timeout=10)
            try:
                # 1) Fusionner les mises à jour répétées d'une même ligne (ex. stock modifié à chaque vente) :
                #    on n'envoie que l'état le plus récent.
                conn.execute(
                    "UPDATE sync_queue SET synced=1 WHERE synced=0 "
                    "AND table_name IN ('products','credits','cash_sessions') "
                    "AND id NOT IN (SELECT MAX(id) FROM sync_queue WHERE synced=0 "
                    "AND table_name IN ('products','credits','cash_sessions') GROUP BY table_name, row_id)")
                conn.commit()

                # 2) Vider la file par lots. Une ligne refusée par le serveur est ignorée pour ce passage et
                #    réessayée avec un délai croissant (15 s, 30 s, 1 min ... 15 min max) au lieu de bloquer
                #    les lignes suivantes ou d'être renvoyée toutes les 10 secondes.
                backoff = getattr(self, "_sync_backoff", None)
                if backoff is None:
                    backoff = self._sync_backoff = {}
                now_ts = time.time()
                failed = set()
                net_fails = 0
                consec_fail = 0
                for _ in range(40):  # 40 lots x 50 = 2000 lignes maximum par passage
                    if failed:
                        marks = ",".join("?" * len(failed))
                        rows = conn.execute(
                            "SELECT id, table_name, row_id, action FROM sync_queue "
                            f"WHERE synced=0 AND id NOT IN ({marks}) ORDER BY id LIMIT 50",
                            tuple(failed)).fetchall()
                    else:
                        rows = conn.execute(
                            "SELECT id, table_name, row_id, action FROM sync_queue "
                            "WHERE synced=0 ORDER BY id LIMIT 50").fetchall()
                    if not rows:
                        break
                    for sync_id, table_name, row_id, action in rows:
                        state = backoff.get(sync_id)
                        if state and state[1] > now_ts:
                            failed.add(sync_id)  # refusée récemment : on réessaiera plus tard
                            continue
                        ok = self._sync_one_row(conn, boutique_id, table_name, row_id, action)
                        if ok:
                            conn.execute("UPDATE sync_queue SET synced=1 WHERE id=?", (sync_id,))
                            conn.commit()
                            backoff.pop(sync_id, None)
                            net_fails = 0
                            consec_fail = 0
                        else:
                            failed.add(sync_id)
                            if getattr(self, "_last_net_fail", False):
                                net_fails += 1
                                if net_fails >= 3:
                                    return  # connexion coupée : on reprendra au prochain cycle
                            else:
                                n = (state[0] if state else 0) + 1
                                backoff[sync_id] = (n, now_ts + min(900, 15 * 2 ** (n - 1)))
                                consec_fail += 1
                                if consec_fail >= 10:
                                    return  # le serveur refuse tout : inutile d'insister ce cycle

                # 3) Nettoyage : lignes déjà envoyées depuis plus de 7 jours
                conn.execute("DELETE FROM sync_queue WHERE synced=1 AND created_at < datetime('now','-7 days')")
                conn.commit()
            finally:
                conn.close()
        finally:
            _SYNC_LOCK.release()

    def _sync_one_row(self, conn, boutique_id, table_name, row_id, action):
        if table_name == "history":
            r = conn.execute(
                "SELECT id, type, barcode, name, qty, total, cost, date, ticket_id, payment_method, payment_status "
                "FROM history WHERE id=?", (row_id,)).fetchone()
            if not r:
                return True  # ligne locale supprimée depuis : rien à envoyer
            payload = {
                "p_boutique_id": boutique_id, "p_local_id": r[0], "p_type": r[1], "p_barcode": r[2],
                "p_name": r[3], "p_qty": r[4], "p_total": r[5], "p_cost": r[6], "p_date": r[7],
                "p_ticket_id": None if r[8] is None else str(r[8]),
                "p_payment_method": r[9], "p_payment_status": r[10],
            }
            # Fonction serveur idempotente : renvoyer la même ligne ne crée jamais de doublon
            return self._supabase_request("/rest/v1/rpc/sync_history_insert", payload)

        if table_name == "ticket_summary":
            r = conn.execute(
                "SELECT ticket_id, total_brut, total_remise, total_net, date "
                "FROM ticket_summary WHERE ticket_id=?", (row_id,)).fetchone()
            if not r:
                return True
            payload = {
                "boutique_id": boutique_id, "ticket_id": r[0], "total_brut": r[1],
                "total_remise": r[2], "total_net": r[3], "date": r[4],
            }
            return self._supabase_request("/rest/v1/remote_ticket_summary", payload,
                                           {"Prefer": "return=minimal"})

        if table_name == "credits":
            r = conn.execute(
                "SELECT id, ticket_id, contact_nom, montant, date, rembourse "
                "FROM credits WHERE id=?", (row_id,)).fetchone()
            if not r:
                return True
            payload = {
                "p_boutique_id": boutique_id, "p_local_id": r[0],
                "p_ticket_id": None if r[1] is None else str(r[1]),
                "p_contact_nom": r[2], "p_montant": _json_num(r[3]), "p_date": r[4], "p_rembourse": _json_num(r[5]),
            }
            # Fonction serveur « upsert » : transmet aussi les remboursements
            return self._supabase_request("/rest/v1/rpc/sync_credit_upsert", payload)

        if table_name == "products":
            r = conn.execute(
                "SELECT barcode, name, price, stock, min_stock, COALESCE(stock_cost,0) FROM products WHERE barcode=?",
                (row_id,)).fetchone()
            if not r:
                return True
            payload = {
                "p_boutique_id": boutique_id, "p_barcode": r[0], "p_name": r[1],
                "p_price": _json_num(r[2]), "p_stock": _json_num(r[3]), "p_min_stock": _json_num(r[4]),
                "p_stock_cost": _json_num(r[5]),
            }
            return self._supabase_request("/rest/v1/rpc/sync_product_upsert", payload)

        if table_name == "products_archive":
            # Le produit a déjà été supprimé en LOCAL au moment où cette action a été
            # mise en file : on n'a donc plus qu'à archiver côté serveur (row_id = barcode).
            payload = {"p_boutique_id": boutique_id, "p_barcode": row_id}
            return self._supabase_request("/rest/v1/rpc/archive_product_remote", payload)

        if table_name == "cash_sessions":
            r = conn.execute(
                "SELECT id, date, ouverture_montant, ouverture_par, fermeture_montant, fermeture_par, "
                "ventes_cash, theorique, ecart, virement_ouverture, virement_fermeture, "
                "virement_theorique, virement_ecart, note FROM cash_sessions WHERE id=?", (row_id,)).fetchone()
            if not r:
                return True
            payload = {
                "p_boutique_id": boutique_id, "p_local_id": r[0], "p_date": r[1],
                "p_ouverture_montant": r[2], "p_ouverture_par": r[3], "p_fermeture_montant": r[4],
                "p_fermeture_par": r[5], "p_ventes_cash": r[6], "p_theorique": r[7], "p_ecart": r[8],
                "p_virement_ouverture": r[9], "p_virement_fermeture": r[10], "p_virement_theorique": r[11],
                "p_virement_ecart": r[12], "p_note": r[13],
            }
            return self._supabase_request("/rest/v1/rpc/sync_cash_session_upsert", payload)

        return True  # table inconnue : on ignore proprement plutôt que de bloquer la file

    # ── MULTI-BOUTIQUE (Phase 4) : MODE DIRECTION — lecture seule ─────────
    # Ce bloc lit des données depuis Supabase avec le compte gérant connecté (mot de passe jamais enregistré)
    # (jamais utilisée pour écrire). Aucune donnée locale n'est modifiée ici.

    # ── CONNEXION DU COMPTE GÉRANT (remplace l'ancienne clé secrète) ──────
    # Le mot de passe n'est JAMAIS enregistré. La session reste en mémoire uniquement et expire après
    # DIRECTION_IDLE_SECONDS d'inactivité : le gérant ressaisit alors son mot de passe.

    def _direction_api(self, path, payload, token=None, method="POST", timeout=20, retries=1):
        """Appel HTTP JSON (clé publique + jeton éventuel). Retourne (ok, données | message lisible).
        Réessaie (réseau instable, erreurs 429/5xx) jusqu'à `retries` fois, avec une pause croissante."""
        supabase_url = self.get_setting('supabase_url', SUPABASE_URL_DEFAULT).rstrip("/")
        anon = self.get_setting('supabase_anon_key', SUPABASE_ANON_KEY_DEFAULT).strip()
        headers = {"apikey": anon, "Authorization": f"Bearer {token or anon}", "Content-Type": "application/json"}
        data = json.dumps(payload).encode("utf-8") if payload is not None else None
        last_msg = "Connexion Internet instable : impossible de joindre le serveur."
        for attempt in range(max(1, retries)):
            if attempt:
                time.sleep(min(4, 1.5 * attempt))
            req = urllib.request.Request(f"{supabase_url}{path}", data=data, headers=headers, method=method)
            try:
                with urllib.request.urlopen(req, timeout=timeout) as resp:
                    raw = resp.read().decode("utf-8")
                    return True, (json.loads(raw) if raw else None)
            except urllib.error.HTTPError as e:
                try:
                    body = json.loads(e.read().decode("utf-8", errors="ignore"))
                    msg = body.get("error_description") or body.get("msg") or body.get("message") or f"HTTP {e.code}"
                except Exception:
                    msg = f"HTTP {e.code}"
                if e.code == 429 or e.code >= 500:
                    last_msg = f"Le serveur est momentanément indisponible ({msg})."
                    continue  # erreur passagère : on réessaie
                return False, msg
            except Exception:
                last_msg = "Connexion Internet instable : impossible de joindre le serveur."
        return False, last_msg

    def _direction_login_request(self, email, password):
        ok, data = self._direction_api("/auth/v1/token?grant_type=password",
                                       {"email": email, "password": password}, timeout=30, retries=3)
        if not ok:
            m = str(data)
            return False, ("Email ou mot de passe incorrect." if "invalid" in m.lower() else m)
        token = (data or {}).get("access_token")
        uid = ((data or {}).get("user") or {}).get("id")
        if not token or not uid:
            return False, "Réponse de connexion invalide."
        ok, rows = self._direction_api(f"/rest/v1/profiles?select=role,is_owner,org_id&id=eq.{uid}", None,
                                       token=token, method="GET", timeout=30, retries=3)
        if not ok:  # réseau instable : ce n'est PAS un compte sans droits
            return False, f"Mot de passe correct, mais le profil n'a pas pu être lu : {rows} Réessayez."
        if not rows or rows[0].get("role") != "gerant":
            return False, "Ce compte n'a pas le rôle gérant."
        prof = rows[0]
        boutique_ids = None
        if not prof.get("is_owner"):  # simple gérant : uniquement les boutiques qui lui sont attribuées
            ok, att = self._direction_api(f"/rest/v1/profile_boutiques?select=boutique_id&profile_id=eq.{uid}", None,
                                          token=token, method="GET", timeout=30, retries=3)
            if not ok:
                return False, f"Mot de passe correct, mais vos boutiques n'ont pas pu être lues : {att} Réessayez."
            boutique_ids = [a["boutique_id"] for a in (att or []) if a.get("boutique_id")]
        self._dir_session = {"access": token, "refresh": data.get("refresh_token"),
                             "exp": time.time() + int(data.get("expires_in") or 3600) - 60,
                             "last": time.time(), "email": email, "uid": uid,
                             "is_owner": bool(prof.get("is_owner")), "org_id": prof.get("org_id"),
                             "boutique_ids": boutique_ids}
        return True, None

    def _direction_refresh_token(self):
        s = getattr(self, "_dir_session", None)
        if not s or not s.get("refresh"):
            return False
        ok, data = self._direction_api("/auth/v1/token?grant_type=refresh_token", {"refresh_token": s["refresh"]})
        if not ok or not (data or {}).get("access_token"):
            return False
        s["access"] = data["access_token"]
        s["refresh"] = data.get("refresh_token") or s["refresh"]
        s["exp"] = time.time() + int(data.get("expires_in") or 3600) - 60
        return True

    def _direction_logout(self):
        self._dir_session = None
        self._direction_account_label()

    def _direction_account_label(self):
        lbl = getattr(self, "lbl_direction_account", None)
        if lbl is None:
            return
        try:
            s = getattr(self, "_dir_session", None)
            if s:
                lbl.config(text=f"✅ Connecté : {s['email']}  (déconnexion automatique après "
                                f"{DIRECTION_IDLE_SECONDS // 60} min d'inactivité)", fg="#059669")
            else:
                lbl.config(text="🔒 Non connecté — le mot de passe est demandé à chaque session "
                                "et n'est jamais enregistré sur ce poste.", fg="#64748b")
        except Exception:
            pass

    def _direction_login_dialog(self):
        """Fenêtre email + mot de passe (toujours exécutée dans le thread principal)."""
        win = tk.Toplevel(self.root)
        win.title("Connexion gérant")
        win.resizable(False, False)
        try:
            win.transient(self.root)
        except Exception:
            pass
        frm = tk.Frame(win, padx=20, pady=16)
        frm.pack()
        tk.Label(frm, text="🔐 Connexion du compte gérant", font=("Segoe UI", 11, "bold")).pack(anchor="w")
        tk.Label(frm, text="Le mot de passe n'est jamais enregistré sur ce poste.",
                 font=("Segoe UI", 8), fg="#64748b").pack(anchor="w", pady=(0, 10))
        tk.Label(frm, text="Email", anchor="w").pack(anchor="w")
        e_mail = tk.Entry(frm, width=36)
        e_mail.pack(fill="x", pady=(0, 6))
        e_mail.insert(0, self.get_setting('direction_email', ''))
        tk.Label(frm, text="Mot de passe", anchor="w").pack(anchor="w")
        e_pwd = tk.Entry(frm, width=36, show="•")
        e_pwd.pack(fill="x")
        lbl = tk.Label(frm, text="", fg="#dc2626", wraplength=300, justify="left")
        lbl.pack(anchor="w", pady=(6, 0))
        btn = tk.Button(frm, text="Se connecter", bg="#4f46e5", fg="white", relief="flat", cursor="hand2",
                        padx=12, pady=4, font=("Segoe UI", 9, "bold"))
        btn.pack(fill="x", pady=(10, 0))

        busy = {"on": False}

        def submit(event=None):
            if busy["on"]:
                return
            email, pwd = e_mail.get().strip(), e_pwd.get()
            if not email or not pwd:
                lbl.config(text="Saisissez l'email et le mot de passe.")
                return
            busy["on"] = True
            btn.config(state="disabled", text="Connexion en cours… (réseau lent : patientez)")
            lbl.config(text="")
            holder = {}

            def worker():
                try:
                    holder["r"] = self._direction_login_request(email, pwd)
                except Exception as e:  # ne jamais laisser la fenêtre bloquée
                    holder["r"] = (False, f"Erreur inattendue : {e}")
            th = threading.Thread(target=worker, daemon=True)
            th.start()

            def poll():
                if th.is_alive():
                    win.after(150, poll)
                    return
                busy["on"] = False
                ok, msg = holder.get("r", (False, "Erreur inconnue"))
                try:
                    if ok:
                        try:
                            self._save_setting_raw('direction_email', email)
                        except Exception:
                            pass
                        win.destroy()
                        self._direction_account_label()
                    else:
                        btn.config(state="normal", text="Se connecter")
                        lbl.config(text=msg)
                        e_pwd.delete(0, tk.END)
                        e_pwd.focus_set()
                except tk.TclError:
                    pass  # fenêtre fermée entre-temps
            win.after(150, poll)

        btn.config(command=submit)
        win.bind("<Return>", submit)
        win.bind("<Escape>", lambda e: win.destroy())
        (e_pwd if e_mail.get() else e_mail).focus_set()
        win.grab_set()
        win.wait_window()

    def _direction_token(self):
        """Jeton du gérant (None si la connexion est refusée ou annulée). Peut être appelé depuis un thread :
        la fenêtre de connexion s'ouvre alors toujours dans le thread principal."""
        now = time.time()
        s = getattr(self, "_dir_session", None)
        if s and now - s["last"] > DIRECTION_IDLE_SECONDS:
            self._dir_session = s = None  # inactivité : mot de passe redemandé
        if s and now >= s["exp"] and not self._direction_refresh_token():
            self._dir_session = s = None
        if s:
            s["last"] = now
            return s["access"]
        is_main = threading.current_thread() is threading.main_thread()
        if not _DIR_LOGIN_LOCK.acquire(blocking=not is_main):  # le thread principal ne bloque jamais
            return None
        try:
            s = getattr(self, "_dir_session", None)
            if s and time.time() < s["exp"]:  # un autre thread vient de se connecter
                s["last"] = time.time()
                return s["access"]
            if is_main:
                self._direction_login_dialog()
            else:
                done = threading.Event()

                def _ask():
                    try:
                        self._direction_login_dialog()
                    finally:
                        done.set()
                self.root.after(0, _ask)
                done.wait(timeout=180)
            s = getattr(self, "_dir_session", None)
            return s["access"] if s else None
        finally:
            _DIR_LOGIN_LOCK.release()

    def _direction_headers(self, json_body=False):
        token = self._direction_token()
        if not token:
            return None
        anon = self.get_setting('supabase_anon_key', SUPABASE_ANON_KEY_DEFAULT).strip()
        headers = {"apikey": anon, "Authorization": f"Bearer {token}"}
        if json_body:
            headers["Content-Type"] = "application/json"
        return headers

    def _direction_http(self, path, payload=None, method="GET", timeout=25, raw=False, retries=3):
        """Requête authentifiée par le compte gérant. Retourne le contenu (JSON ou octets) ou None.
        Les LECTURES sont rejouées si le réseau est instable (jamais une écriture)."""
        if not SYNC_AVAILABLE:
            return None
        supabase_url = self.get_setting('supabase_url', SUPABASE_URL_DEFAULT).rstrip("/")
        data = json.dumps(payload).encode("utf-8") if payload is not None else None
        attempts = max(1, retries) if method == "GET" else 1
        for attempt in range(attempts):
            headers = self._direction_headers(json_body=payload is not None)  # peut redemander la connexion
            if not headers:
                return None
            if attempt:
                time.sleep(min(4, 1.5 * attempt))
            req = urllib.request.Request(f"{supabase_url}{path}", data=data, headers=headers, method=method)
            try:
                with urllib.request.urlopen(req, timeout=timeout) as resp:
                    content = resp.read()
                    if raw:
                        return content
                    text = content.decode("utf-8")
                    return json.loads(text) if text else True
            except urllib.error.HTTPError as e:
                if e.code == 401:  # jeton refusé : on tente un renouvellement silencieux, sinon mot de passe redemandé
                    if attempt == 0 and self._direction_refresh_token():
                        continue
                    self._dir_session = None
                    self._sync_log(f"ÉCHEC direction {path} - HTTP 401 (session refusée)")
                    return None
                self._sync_log(f"ÉCHEC direction {path} - HTTP {e.code}")  # 403 etc. : droits insuffisants, PAS une déconnexion
                if e.code == 429 or e.code >= 500:
                    continue
                return None
            except Exception as e:
                self._sync_log(f"ÉCHEC direction {path} - {type(e).__name__}: {e} (essai {attempt + 1}/{attempts})")
        return None

    def _supabase_direction_write(self, path, payload):
        """Action volontaire de la Direction (ex : suppression d'une boutique), avec le compte gérant."""
        return self._direction_http(path, payload=payload, method="POST") is not None

    def _supabase_get(self, path):
        return self._direction_http(path)

    def _direction_boutiques(self):
        """Boutiques visibles par le compte connecté : toute l'entreprise pour un propriétaire, uniquement les boutiques
        attribuées pour un gérant (sinon des boutiques sans droit s'affichaient avec des zéros). None si la lecture échoue."""
        if not self._direction_token():
            return None
        s = getattr(self, "_dir_session", None) or {}
        if s.get("is_owner"):
            org = s.get("org_id")
            if not org:
                return []
            return self._supabase_get(f"/rest/v1/boutiques?select=id,nom&org_id=eq.{org}&order=nom.asc")
        ids = s.get("boutique_ids") or []
        if not ids:
            return []
        return self._supabase_get("/rest/v1/boutiques?select=id,nom&id=in.(" + ",".join(ids) + ")&order=nom.asc")

    def _direction_new_gen(self, key):
        """Numéro de version d'un chargement : si l'utilisateur relance (période, bouton Actualiser), le résultat
        d'un chargement plus ancien qui se termine après est ignoré (il pouvait écraser les bons chiffres)."""
        if not hasattr(self, "_dir_gen"):
            self._dir_gen = {}
        self._dir_gen[key] = self._dir_gen.get(key, 0) + 1
        return self._dir_gen[key]

    def _direction_apply(self, key, gen, update_fn, status_widget=None):
        """À appeler depuis le thread de chargement : n'affiche le résultat que s'il est COMPLET et À JOUR."""
        failed = getattr(_DIR_TLS, "failed", False)
        _DIR_TLS.failed = False

        def _do():
            if getattr(self, "_dir_gen", {}).get(key) != gen:
                return  # un chargement plus récent existe : résultat périmé
            if failed:
                if status_widget is not None:
                    status_widget.config(text="⚠️ Données incomplètes (connexion instable ou session expirée) : "
                                              "rien n'a été modifié. Cliquez sur Actualiser.")
                return
            update_fn()
        try:
            self.root.after(0, _do)
        except Exception:
            pass

    def _supabase_get_all(self, path, page=1000, max_pages=300):
        """Lit TOUTES les lignes d'une requête, page par page : Supabase renvoie au plus 1000 lignes par réponse,
        donc sans cela les totaux de la Direction s'arrêtaient à 1000 lignes. `path` doit contenir un tri
        stable (order=...). Retourne None si une page échoue (jamais de total partiel présenté comme complet)."""
        rows, offset = [], 0
        sep = "&" if "?" in path else "?"
        for _ in range(max_pages):
            chunk = self._supabase_get(f"{path}{sep}limit={page}&offset={offset}")
            if chunk is None:
                _DIR_TLS.failed = True
                return None
            if not isinstance(chunk, list):
                return chunk
            if not chunk:
                break
            rows.extend(chunk)
            offset += len(chunk)  # on avance de ce que le serveur a vraiment renvoyé
        return rows

    def _supabase_secret_post(self, path, payload):
        """Liste du bucket de sauvegardes (compte gérant)."""
        return self._direction_http(path, payload=payload, method="POST")

    def _supabase_download_raw(self, path):
        """Télécharge une sauvegarde (compte gérant)."""
        return self._direction_http(path, timeout=60, raw=True)

    def _open_backup_recovery_window(self):
        win = tk.Toplevel(self.root)
        win.title("Récupérer une sauvegarde")
        win.geometry("520x460")
        win.configure(bg="#f4f6fb")
        try:
            appliquer_icone(win)
        except Exception:
            pass

        tk.Label(win, text="☁️ Sauvegardes disponibles", font=("Segoe UI", 12, "bold"),
                 bg="#f4f6fb", fg="#1e293b").pack(pady=(15, 5))
        tk.Label(win, text="Téléchargement uniquement — ne remplace rien automatiquement.\n"
                            "Pour restaurer : ferme StockFlow sur le poste concerné, puis remplace\n"
                            "manuellement le fichier de base de données par celui téléchargé.",
                 font=("Segoe UI", 8), fg="#64748b", bg="#f4f6fb", justify="left").pack(anchor="w", padx=15)

        top = tk.Frame(win, bg="#f4f6fb")
        top.pack(fill="x", padx=15, pady=(10, 5))
        tk.Label(top, text="Boutique :", bg="#f4f6fb", font=("Segoe UI", 9)).pack(side="left")
        boutique_var = tk.StringVar()
        combo = ttk.Combobox(top, textvariable=boutique_var, state="readonly", width=32)
        combo.pack(side="left", padx=8)
        boutiques_map = {}

        lst = tk.Listbox(win, font=("Segoe UI", 10))
        lst.pack(fill="both", expand=True, padx=15, pady=10)

        lbl_status = tk.Label(win, text="", font=("Segoe UI", 9), fg="#64748b", bg="#f4f6fb",
                               wraplength=480, justify="left")
        lbl_status.pack(anchor="w", padx=15)

        def _load_backups():
            lst.delete(0, tk.END)
            bid = boutiques_map.get(boutique_var.get())
            if not bid:
                return
            lbl_status.config(text="⏳ Chargement de la liste...")

            def _run():
                result = self._supabase_secret_post(
                    "/storage/v1/object/list/backups",
                    {"prefix": f"{bid}/", "limit": 100, "sortBy": {"column": "name", "order": "desc"}}) or []

                def _update():
                    lst.delete(0, tk.END)
                    for obj in result:
                        nom_fichier = obj.get("name")
                        if nom_fichier:
                            lst.insert(tk.END, nom_fichier)
                    lbl_status.config(text=f"{len(result)} sauvegarde(s) trouvée(s) pour cette boutique."
                                            if result else "Aucune sauvegarde trouvée pour cette boutique.")
                self.root.after(0, _update)

            threading.Thread(target=_run, daemon=True).start()

        def _load_boutiques():
            boutiques = self._direction_boutiques()
            if not boutiques:
                lbl_status.config(text="⚠️ Échec de connexion — reconnecte-toi avec ton compte gérant et vérifie la connexion Internet.")
                return
            boutiques_map.clear()
            boutiques_map.update({b["nom"]: b["id"] for b in boutiques})
            combo["values"] = sorted(boutiques_map.keys())
            if boutiques_map:
                combo.current(0)
                _load_backups()

        combo.bind("<<ComboboxSelected>>", lambda e: _load_backups())

        def _download_selected():
            sel = lst.curselection()
            bid = boutiques_map.get(boutique_var.get())
            if not sel or not bid:
                messagebox.showinfo("Info", "Sélectionne une sauvegarde dans la liste.")
                return
            filename = lst.get(sel[0])
            suggested = filename[:-3] if filename.endswith(".gz") else filename
            dest = filedialog.asksaveasfilename(defaultextension=".db",
                                                 filetypes=[("Base de données", "*.db")],
                                                 initialfile=suggested)
            if not dest:
                return
            lbl_status.config(text="⏳ Téléchargement en cours...")

            def _run():
                raw = self._supabase_download_raw(f"/storage/v1/object/authenticated/backups/{bid}/{filename}")
                if raw is None:
                    self.root.after(0, lambda: lbl_status.config(text="⚠️ Échec du téléchargement."))
                    return
                try:
                    data = gzip.decompress(raw) if filename.endswith(".gz") else raw
                    with open(dest, "wb") as f:
                        f.write(data)
                    self.root.after(0, lambda: lbl_status.config(text=f"✅ Sauvegarde enregistrée : {dest}"))
                except Exception as e:
                    self.root.after(0, lambda err=e: lbl_status.config(text=f"⚠️ Erreur : {err}"))

            threading.Thread(target=_run, daemon=True).start()

        tk.Button(win, text="⬇️ Télécharger la sauvegarde sélectionnée", font=("Segoe UI", 10, "bold"),
                  bg="#4338ca", fg="white", relief="flat", cursor="hand2", padx=10, pady=6,
                  command=_download_selected).pack(pady=(0, 15))

        _load_boutiques()

    def _build_period_selector(self, parent, default_mode="mois"):
        """Construit une rangée de filtres de période (radio + champ intervalle) dans `parent`.
        Retourne (row_frame, mode_var, get_dates) où get_dates() renvoie (debut, fin)
        au format 'YYYY-MM-DD HH:MM:SS', ou (None, None) pour le mode 'tout' (pas de filtre)."""
        bg = parent.cget("bg")
        mode_var = tk.StringVar(value=default_mode)
        row = tk.Frame(parent, bg=bg)
        row.pack(fill="x")

        interval_frame = tk.Frame(row, bg=bg)

        def toggle():
            if mode_var.get() == "intervalle":
                interval_frame.pack(side="left", padx=8)
            else:
                interval_frame.pack_forget()

        for txt, val in [("Aujourd'hui", "jour"), ("Ce mois", "mois"),
                          ("Tout l'historique", "tout"), ("Intervalle", "intervalle")]:
            tk.Radiobutton(row, text=txt, variable=mode_var, value=val, bg=bg, activebackground=bg,
                           font=("Segoe UI", 9), command=toggle).pack(side="left", padx=6)

        tk.Label(interval_frame, text="Du :", bg=bg, font=("Segoe UI", 9)).pack(side="left")
        entry_debut = tk.Entry(interval_frame, width=11, justify="center", relief="flat", bd=4, highlightthickness=1)
        entry_debut.insert(0, datetime.now().strftime("%Y-%m-%d"))
        entry_debut.pack(side="left", padx=3)
        tk.Label(interval_frame, text="Au :", bg=bg, font=("Segoe UI", 9)).pack(side="left")
        entry_fin = tk.Entry(interval_frame, width=11, justify="center", relief="flat", bd=4, highlightthickness=1)
        entry_fin.insert(0, datetime.now().strftime("%Y-%m-%d"))
        entry_fin.pack(side="left", padx=3)

        if default_mode == "intervalle":
            interval_frame.pack(side="left", padx=8)

        def get_dates():
            mode = mode_var.get()
            now = datetime.now()
            if mode == "jour":
                d = now.strftime("%Y-%m-%d")
                return f"{d} 00:00:00", f"{d} 23:59:59"
            elif mode == "mois":
                d = now.strftime("%Y-%m")
                return f"{d}-01 00:00:00", f"{d}-31 23:59:59"
            elif mode == "intervalle":
                return f"{entry_debut.get().strip()} 00:00:00", f"{entry_fin.get().strip()} 23:59:59"
            return None, None  # "tout" : pas de filtre de date

        return row, mode_var, get_dates

    def _fetch_remote_history(self, boutique_id=None, debut=None, fin=None, types=None):
        """Récupère les lignes de remote_history, avec filtre optionnel par boutique et par période."""
        select = "select=boutique_id,type,name,qty,total,cost,date,payment_method,payment_status,ticket_id"
        filters = []
        if boutique_id:
            filters.append(f"boutique_id=eq.{boutique_id}")
        if debut:
            filters.append(f"date=gte.{urllib.parse.quote(debut)}")
        if fin:
            filters.append(f"date=lte.{urllib.parse.quote(fin)}")
        if types:  # ex. ("ENTRÉE", "SORTIE") : évite de télécharger des milliers de lignes de vente
            quoted = ",".join(f'"{t}"' for t in types)
            filters.append("type=in." + urllib.parse.quote(f"({quoted})"))
        path = f"/rest/v1/remote_history?{select}"
        if filters:
            path += "&" + "&".join(filters)
        path += "&order=date.desc,id.desc"
        return self._supabase_get_all(path) or []

    def _fetch_remote_ticket_summary(self, boutique_id=None, debut=None, fin=None):
        """Récupère les totaux par ticket (remote_ticket_summary) — une ligne par vente,
        déjà nette de remise, sans les écarts d'arrondi d'un recalcul ligne par ligne."""
        select = "select=boutique_id,ticket_id,total_brut,total_net,date"
        filters = []
        if boutique_id:
            filters.append(f"boutique_id=eq.{boutique_id}")
        if debut:
            filters.append(f"date=gte.{urllib.parse.quote(debut)}")
        if fin:
            filters.append(f"date=lte.{urllib.parse.quote(fin)}")
        path = f"/rest/v1/remote_ticket_summary?{select}"
        if filters:
            path += "&" + "&".join(filters)
        path += "&order=date.desc,boutique_id.asc,ticket_id.asc"
        return self._supabase_get_all(path) or []

    def _fetch_remote_credits(self, boutique_id=None, rembourse=None):
        """Récupère les crédits d'une boutique, filtrables par statut de remboursement."""
        select = "select=boutique_id,ticket_id,contact_nom,montant,rembourse"
        filters = []
        if boutique_id:
            filters.append(f"boutique_id=eq.{boutique_id}")
        if rembourse is not None:
            filters.append(f"rembourse=eq.{int(rembourse)}")
        path = f"/rest/v1/remote_credits?{select}"
        if filters:
            path += "&" + "&".join(filters)
        path += "&order=id.asc"
        return self._supabase_get_all(path) or []

    def _set_direction_tab_visible(self, visible):
        """Affiche ou masque l'onglet DIRECTION sans redémarrer l'application."""
        tabs_actuels = self.notebook.tabs()
        tab_id = str(self.tab_direction)
        if visible:
            if tab_id not in tabs_actuels:
                self.notebook.add(self.tab_direction, text="  🏢 DIRECTION  ")
        else:
            if tab_id in tabs_actuels:
                self.notebook.hide(self.tab_direction)

    def _refresh_direction_access_status(self):
        if not hasattr(self, "lbl_direction_access_status"):
            return
        if self.get_setting('direction_active', '0') == '1':
            self.lbl_direction_access_status.config(text="✅ Onglet Direction activé sur ce poste.", fg="#059669")
        else:
            self.lbl_direction_access_status.config(text="🔒 Onglet Direction désactivé sur ce poste.", fg="#dc2626")

    def _direction_refresh(self):
        self.lbl_direction_status.config(text="⏳ Chargement...")
        debut, fin = self._direction_get_dates()

        gen = self._direction_new_gen(("overview", id(self.lbl_direction_status)))
        def _run():
            _DIR_TLS.failed = False
            boutiques = self._direction_boutiques()
            if boutiques is None:
                self.root.after(0, lambda: self.lbl_direction_status.config(
                    text="⚠️ Échec de connexion — reconnecte-toi avec ton compte gérant et vérifie la connexion Internet."))
                return
            noms = {b["id"]: b["nom"] for b in boutiques}
            # Chiffre d'affaires et nombre de ventes = TICKETS (net de remise) : exactement comme la page gérant.
            # (Avant : on additionnait des lignes d'articles, donc « ventes » comptait des articles, pas des tickets.)
            tickets = self._fetch_remote_ticket_summary(debut=debut, fin=fin)
            mouvements = self._fetch_remote_history(debut=debut, fin=fin, types=("ENTRÉE", "SORTIE"))

            agg = {bid: {"ca": 0, "ventes": 0, "entrees": 0, "sorties": 0} for bid in noms}
            for tk_row in tickets:
                bid = tk_row.get("boutique_id")
                if bid not in agg:
                    agg[bid] = {"ca": 0, "ventes": 0, "entrees": 0, "sorties": 0}
                agg[bid]["ca"] += tk_row.get("total_net") or 0
                agg[bid]["ventes"] += 1
            for h in mouvements:
                bid = h.get("boutique_id")
                if bid not in agg:
                    agg[bid] = {"ca": 0, "ventes": 0, "entrees": 0, "sorties": 0}
                t = h.get("type")
                if t == "ENTRÉE":
                    agg[bid]["entrees"] += h.get("cost") or 0
                elif t == "SORTIE":
                    agg[bid]["sorties"] += h.get("total") or 0

            rows = []
            for bid, v in agg.items():
                nom = noms.get(bid, bid)
                resultat = v["ca"] - v["entrees"] - v["sorties"]
                rows.append((bid, nom, v["ca"], v["ventes"], resultat))
            rows.sort(key=lambda r: r[1].lower())

            def _update():
                self.tree_direction.delete(*self.tree_direction.get_children())
                self._direction_row_bid = {}
                for bid, nom, ca, ventes, resultat in rows:
                    iid = self.tree_direction.insert("", "end", values=(
                        nom, f"{ca:.0f} {self.currency}", ventes, f"{resultat:.0f} {self.currency}"))
                    self._direction_row_bid[iid] = (bid, nom)

                total_ca = sum(r[2] for r in rows)
                total_ventes = sum(r[3] for r in rows)
                total_resultat = sum(r[4] for r in rows)
                self.kpi_dir_ca.config(text=f"{total_ca:.0f} {self.currency}")
                self.kpi_dir_ventes.config(text=str(total_ventes))
                self.kpi_dir_resultat.config(text=f"{total_resultat:.0f} {self.currency}")
                self.kpi_dir_nb.config(text=str(len(rows)))
                self.lbl_direction_status.config(
                    text=f"✅ {len(rows)} boutique(s) — {total_ventes} ticket(s) sur la période, "
                         f"mis à jour à {datetime.now().strftime('%H:%M:%S')}.")
            self._direction_apply(("overview", id(self.lbl_direction_status)), gen, _update, self.lbl_direction_status)

        threading.Thread(target=_run, daemon=True).start()

    def _direction_refresh_cash(self):
        self.lbl_direction_cash_status.config(text="⏳ Chargement...")

        gen = self._direction_new_gen(("cash", id(self.lbl_direction_cash_status)))
        def _run():
            _DIR_TLS.failed = False
            boutiques = self._direction_boutiques()
            if boutiques is None:
                self.root.after(0, lambda: self.lbl_direction_cash_status.config(
                    text="⚠️ Échec de connexion — reconnecte-toi avec ton compte gérant et vérifie la connexion Internet."))
                return
            noms = {b["id"]: b["nom"] for b in boutiques}
            sessions = self._supabase_get_all(
                "/rest/v1/remote_cash_sessions?select=boutique_id,date,ouverture_par,fermeture_par,"
                "ouverture_montant,ventes_cash,theorique,ecart,virement_ouverture,virement_theorique,"
                "virement_ecart,note&order=date.desc,id.desc") or []

            def _update():
                self.tree_direction_cash.delete(*self.tree_direction_cash.get_children())
                total_ecart = 0
                total_vir_ecart = 0
                for s in sessions:
                    nom = noms.get(s.get("boutique_id"), s.get("boutique_id"))
                    ecart = s.get("ecart")
                    vir_ecart = s.get("virement_ecart")
                    if ecart is not None:
                        total_ecart += ecart
                    if vir_ecart is not None:
                        total_vir_ecart += vir_ecart
                    significatif = (ecart is not None and abs(ecart) >= 1) or \
                                   (vir_ecart is not None and abs(vir_ecart) >= 1)
                    tags = ("ecart",) if significatif else ()

                    def fmt(v):
                        return f"{v:.0f}" if v is not None else "—"

                    self.tree_direction_cash.insert("", "end", values=(
                        nom, s.get("date"), s.get("ouverture_par") or "—", s.get("fermeture_par") or "—",
                        fmt(s.get("ouverture_montant")), fmt(s.get("ventes_cash")), fmt(s.get("theorique")),
                        f"{ecart:+.0f}" if ecart is not None else "—",
                        fmt(s.get("virement_ouverture")), fmt(s.get("virement_theorique")),
                        f"{vir_ecart:+.0f}" if vir_ecart is not None else "—",
                        s.get("note") or ""), tags=tags)
                self.lbl_direction_cash_status.config(
                    text=f"✅ {len(sessions)} session(s)  |  Écart cash cumulé : {total_ecart:+.0f} {self.currency}"
                         f"  |  Écart virement cumulé : {total_vir_ecart:+.0f} {self.currency}")
            self._direction_apply(("cash", id(self.lbl_direction_cash_status)), gen, _update, self.lbl_direction_cash_status)

        threading.Thread(target=_run, daemon=True).start()

    def _delete_selected_boutique(self):
        """Supprime définitivement une boutique (et son historique cumulé) de la vue
        consolidée. Nécessite que la fonction SQL delete_boutique existe côté Supabase
        (voir note fournie au propriétaire) — sinon la suppression échoue proprement."""
        sel = self.tree_direction.selection()
        if not sel:
            messagebox.showinfo("Info", "Sélectionne une boutique dans le tableau.")
            return
        data = self._direction_row_bid.get(sel[0])
        if not data:
            return
        bid, nom = data
        if not messagebox.askyesno(
                "Supprimer une boutique",
                f"Supprimer définitivement « {nom} » de la vue consolidée ?\n\n"
                "Cela supprime aussi tout son historique cumulé (ventes, entrées, sorties) "
                "côté serveur. Cette action est IRRÉVERSIBLE.\n\n"
                "Le poste de cette boutique continuera de fonctionner normalement en local, "
                "mais il ne réapparaîtra en Direction que s'il ressynchronise plus tard."):
            return

        self.lbl_direction_status.config(text="⏳ Suppression en cours...")

        def _run():
            ok = self._supabase_direction_write("/rest/v1/rpc/gerant_delete_boutique", {"p_id": bid})

            def _update():
                if ok:
                    self.lbl_direction_status.config(text=f"✅ « {nom} » supprimée.")
                    self._direction_refresh()
                else:
                    self.lbl_direction_status.config(
                        text="❌ Échec de la suppression (compte non gérant, session expirée ou fonction "
                             "gerant_delete_boutique manquante côté Supabase).")
            self.root.after(0, _update)

        threading.Thread(target=_run, daemon=True).start()

    def _open_boutique_detail_report(self, event=None):
        """Rapport détaillé (simplifié et précis) d'UNE boutique, ouvert en double-cliquant
        sur sa ligne dans la vue consolidée DIRECTION."""
        sel = self.tree_direction.selection()
        if not sel:
            return
        data = self._direction_row_bid.get(sel[0])
        if not data:
            return
        bid, nom = data

        win = tk.Toplevel(self.root)
        win.title(f"Rapport — {nom}")
        win.geometry("880x600")
        win.configure(bg="#f4f6fb")
        try:
            appliquer_icone(win)
        except Exception:
            pass

        tk.Label(win, text=f"🏬 {nom}", font=("Segoe UI", 13, "bold"), bg="#f4f6fb", fg="#1e293b").pack(
            anchor="w", padx=15, pady=(12, 0))

        filter_frame = tk.LabelFrame(win, text=" Période ", bg="#ffffff", fg="#1e293b",
                                      font=("Segoe UI", 9, "bold"), padx=14, pady=10,
                                      relief="flat", bd=1, highlightbackground="#e2e8f0", highlightthickness=1)
        filter_frame.pack(fill="x", padx=15, pady=(8, 5))
        _, mode_var, get_dates = self._build_period_selector(filter_frame, default_mode="mois")

        kpi_frame = tk.Frame(win, bg="#f4f6fb")
        kpi_frame.pack(fill="x", padx=15, pady=(5, 5))
        kpi_ca = self._kpi_card(kpi_frame, "CA (Ventes)", "0 FCFA", "#4338ca")
        kpi_ventes = self._kpi_card(kpi_frame, "Nb Ventes", "0", "#0284c7")
        kpi_credit = self._kpi_card(kpi_frame, "Ventes à crédit", "0 FCFA", "#dc2626")
        kpi_entrees = self._kpi_card(kpi_frame, "Coût Entrées Stock", "0 FCFA", "#059669")
        kpi_sorties = self._kpi_card(kpi_frame, "Sorties (pertes)", "0 FCFA", "#ea580c")
        kpi_resultat = self._kpi_card(kpi_frame, "Résultat Net", "0 FCFA", "#111827")

        sub_nb = ttk.Notebook(win)
        sub_nb.pack(fill="both", expand=True, padx=15, pady=(5, 0))
        tab_mvt = tk.Frame(sub_nb, bg="#f4f6fb")
        tab_cash = tk.Frame(sub_nb, bg="#f4f6fb")
        tab_rank = tk.Frame(sub_nb, bg="#f4f6fb")
        tab_evo = tk.Frame(sub_nb, bg="#f4f6fb")
        sub_nb.add(tab_mvt, text="  Mouvements  ")
        sub_nb.add(tab_cash, text="  💰 Caisse  ")
        sub_nb.add(tab_rank, text="  🏆 Classement  ")
        sub_nb.add(tab_evo, text="  📈 Évolution  ")

        table_frame = tk.Frame(tab_mvt, bg="#f4f6fb")
        table_frame.pack(fill="both", expand=True, pady=(8, 5))
        cols = ("date", "type_mvt", "article", "qte", "montant", "paiement")
        tree = ttk.Treeview(table_frame, columns=cols, show="headings")
        for c, h, w in zip(cols, ("Date", "Type", "Article", "Qté", "Montant", "Paiement"),
                            (130, 80, 220, 60, 100, 100)):
            tree.heading(c, text=h)
            tree.column(c, width=w)
        tree.tag_configure("ENTRÉE", foreground="#059669")
        tree.tag_configure("SORTIE", foreground="#ea580c")
        tree.tag_configure("credit", foreground="#dc2626")
        scroll = ttk.Scrollbar(table_frame, orient="vertical", command=tree.yview)
        tree.configure(yscroll=scroll.set)
        tree.pack(fill="both", expand=True, side="left")
        scroll.pack(side="right", fill="y")

        status_lbl = tk.Label(tab_mvt, text="Clique sur Générer pour charger le détail.",
                               font=("Segoe UI", 9), fg="#64748b", bg="#f4f6fb")
        status_lbl.pack(anchor="w", pady=(0, 8))

        # ── Sous-onglet Caisse : historique complet des ouvertures/clôtures
        # de CETTE boutique (fond, ventes cash, théorique, écarts, virement, note).
        cash_top = tk.Frame(tab_cash, bg="#f4f6fb")
        cash_top.pack(fill="x", pady=(8, 0))
        lbl_cash_status = tk.Label(cash_top, text="Clique sur Actualiser pour charger l'historique de caisse.",
                                    font=("Segoe UI", 9), fg="#64748b", bg="#f4f6fb")
        lbl_cash_status.pack(side="left")

        cash_table_frame = tk.Frame(tab_cash, bg="#f4f6fb")
        cash_table_frame.pack(fill="both", expand=True, pady=(8, 5))
        cash_cols = ("date", "ouvert_par", "ferme_par", "fond", "ventes_cash", "theorique", "ecart",
                     "vir_fond", "vir_theorique", "vir_ecart", "note")
        cash_tree = ttk.Treeview(cash_table_frame, columns=cash_cols, show="headings")
        for c, h, w in zip(cash_cols,
                            ("Date", "Ouvert par", "Fermé par", "Fond départ", "Ventes cash", "Théorique",
                             "Écart cash", "Fond virement", "Théo. virement", "Écart virement", "Note"),
                            (85, 80, 80, 85, 85, 85, 80, 90, 90, 90, 140)):
            cash_tree.heading(c, text=h)
            cash_tree.column(c, width=w)
        cash_tree.tag_configure("ecart", foreground="#dc2626")
        cash_scroll = ttk.Scrollbar(cash_table_frame, orient="vertical", command=cash_tree.yview)
        cash_tree.configure(yscroll=cash_scroll.set)
        cash_tree.pack(fill="both", expand=True, side="left")
        cash_scroll.pack(side="right", fill="y")

        def load_cash():
            lbl_cash_status.config(text="⏳ Chargement...")

            gen = self._direction_new_gen(("sessions", id(lbl_cash_status)))
            def _run():
                _DIR_TLS.failed = False
                sessions = self._supabase_get_all(
                    f"/rest/v1/remote_cash_sessions?select=date,ouverture_par,fermeture_par,"
                    f"ouverture_montant,ventes_cash,theorique,ecart,virement_ouverture,virement_theorique,"
                    f"virement_ecart,note&boutique_id=eq.{bid}&order=date.desc,id.desc") or []

                def _update():
                    cash_tree.delete(*cash_tree.get_children())

                    def fmt(v):
                        return f"{v:.0f}" if v is not None else "—"

                    for s in sessions:
                        ecart = s.get("ecart")
                        vir_ecart = s.get("virement_ecart")
                        significatif = (ecart is not None and abs(ecart) >= 1) or \
                                       (vir_ecart is not None and abs(vir_ecart) >= 1)
                        cash_tree.insert("", "end", values=(
                            s.get("date"), s.get("ouverture_par") or "—", s.get("fermeture_par") or "—",
                            fmt(s.get("ouverture_montant")), fmt(s.get("ventes_cash")), fmt(s.get("theorique")),
                            f"{ecart:+.0f}" if ecart is not None else "—",
                            fmt(s.get("virement_ouverture")), fmt(s.get("virement_theorique")),
                            f"{vir_ecart:+.0f}" if vir_ecart is not None else "—",
                            s.get("note") or ""), tags=("ecart",) if significatif else ())
                    lbl_cash_status.config(text=f"✅ {len(sessions)} session(s) de caisse chargée(s).")
                self._direction_apply(("sessions", id(lbl_cash_status)), gen, _update, lbl_cash_status)

            threading.Thread(target=_run, daemon=True).start()

        # ── Sous-onglet Classement : mêmes principes que la version locale
        # (Rapports), avec marge estimée = CA − (quantité vendue × coût unitaire
        # ACTUEL du produit, récupéré depuis remote_products.stock_cost).
        rank_top = tk.Frame(tab_rank, bg="#f4f6fb")
        rank_top.pack(fill="x", pady=(8, 0))
        lbl_rank_status = tk.Label(rank_top, text="Clique sur Actualiser pour charger le classement.",
                                    font=("Segoe UI", 9), fg="#64748b", bg="#f4f6fb")
        lbl_rank_status.pack(side="left")

        rank_table_frame = tk.Frame(tab_rank, bg="#f4f6fb")
        rank_table_frame.pack(fill="both", expand=True, pady=(8, 5))
        rank_cols = ("produit", "qte", "ca", "marge")
        rank_tree = ttk.Treeview(rank_table_frame, columns=rank_cols, show="headings")
        rank_headers = {"produit": "Produit", "qte": "Qté vendue", "ca": "CA généré", "marge": "Marge estimée"}
        for c, w in zip(rank_cols, (260, 110, 130, 130)):
            rank_tree.column(c, width=w, anchor="w" if c == "produit" else "e")
        rank_scroll = ttk.Scrollbar(rank_table_frame, orient="vertical", command=rank_tree.yview)
        rank_tree.configure(yscroll=rank_scroll.set)
        rank_tree.pack(fill="both", expand=True, side="left")
        rank_scroll.pack(side="right", fill="y")
        rank_tree.tag_configure("zero", foreground="#94a3b8")
        tk.Label(tab_rank, text="Marge estimée = CA − (quantité vendue × coût unitaire ACTUEL du produit) — "
                                 "approximative si le coût a changé depuis les ventes.",
                 font=("Segoe UI", 7), fg="#94a3b8", bg="#f4f6fb", wraplength=780, justify="left").pack(anchor="w", pady=(0, 8))

        rank_data_holder = {"rows": []}
        rank_sort = {"col": "ca", "reverse": True}

        def _render_rank():
            rank_tree.delete(*rank_tree.get_children())
            idx = {"produit": 0, "qte": 1, "ca": 2, "marge": 3}[rank_sort["col"]]
            for name, qte, ca, marge in sorted(rank_data_holder["rows"], key=lambda x: x[idx], reverse=rank_sort["reverse"]):
                rank_tree.insert("", "end", values=(
                    name, f"{qte:.1f}", f"{ca:,.0f} {self.currency}", f"{marge:,.0f} {self.currency}"),
                    tags=("zero",) if qte == 0 else ())

        def _sort_rank(col):
            if rank_sort["col"] == col:
                rank_sort["reverse"] = not rank_sort["reverse"]
            else:
                rank_sort["col"], rank_sort["reverse"] = col, True
            _render_rank()

        for c in rank_cols:
            rank_tree.heading(c, text=rank_headers[c], command=lambda c=c: _sort_rank(c))

        def load_rank():
            lbl_rank_status.config(text="⏳ Chargement...")
            debut, fin = get_dates()

            gen = self._direction_new_gen(("rank", id(lbl_rank_status)))
            def _run():
                _DIR_TLS.failed = False
                produits = self._supabase_get_all(
                    f"/rest/v1/remote_products?select=name,stock_cost&boutique_id=eq.{bid}&actif=eq.true&order=id.asc") or []
                ventes = self._fetch_remote_history(boutique_id=bid, debut=debut, fin=fin)
                cout_par_nom = {p.get("name"): p.get("stock_cost") or 0 for p in produits if p.get("name")}
                par_produit = {p.get("name"): [0, 0] for p in produits if p.get("name")}
                for r in ventes:
                    if r.get("type") != "VENTE":
                        continue
                    name = r.get("name") or "?"
                    agg = par_produit.setdefault(name, [0, 0])
                    agg[0] += r.get("qty") or 0
                    agg[1] += r.get("total") or 0

                def _update():
                    rank_data_holder["rows"] = [
                        (name, q, ca, ca - (q * cout_par_nom.get(name, 0)))
                        for name, (q, ca) in par_produit.items()]
                    _render_rank()
                    lbl_rank_status.config(text=f"✅ {len(par_produit)} produit(s).")
                self._direction_apply(("rank", id(lbl_rank_status)), gen, _update, lbl_rank_status)

            threading.Thread(target=_run, daemon=True).start()

        tk.Button(rank_top, text="🔄 Actualiser", font=("Segoe UI", 9, "bold"), bg="#7c3aed", fg="white",
                  relief="flat", cursor="hand2", padx=10, pady=4, command=load_rank).pack(side="right")

        # ── Sous-onglet Évolution : même moteur (_bucket_key / _draw_simple_chart)
        # que la version locale, alimenté par les données distantes de cette boutique.
        # Contenu placé dans un canvas défilant (3 graphiques peuvent dépasser la
        # hauteur visible de la fenêtre) — même principe que l'onglet Paramètres.
        evo_canvas_widget = tk.Canvas(tab_evo, borderwidth=0, highlightthickness=0, bg="#f4f6fb")
        evo_scrollbar = ttk.Scrollbar(tab_evo, orient="vertical", command=evo_canvas_widget.yview)
        evo_scroll_frame = tk.Frame(evo_canvas_widget, bg="#f4f6fb")
        evo_scroll_frame.bind(
            "<Configure>", lambda e: evo_canvas_widget.configure(scrollregion=evo_canvas_widget.bbox("all")))
        evo_canvas_widget.create_window((0, 0), window=evo_scroll_frame, anchor="nw")
        evo_canvas_widget.configure(yscrollcommand=evo_scrollbar.set)
        evo_canvas_widget.pack(side="left", fill="both", expand=True)
        evo_scrollbar.pack(side="right", fill="y")

        def _on_mousewheel_evo(event):
            evo_canvas_widget.yview_scroll(int(-1 * (event.delta / 120)), "units")
        evo_canvas_widget.bind("<Enter>", lambda e: evo_canvas_widget.bind_all("<MouseWheel>", _on_mousewheel_evo))
        evo_canvas_widget.bind("<Leave>", lambda e: evo_canvas_widget.unbind_all("<MouseWheel>"))

        evo_top = tk.Frame(evo_scroll_frame, bg="#f4f6fb")
        evo_top.pack(fill="x", pady=(8, 5), padx=5)
        lbl_evo_status = tk.Label(evo_top, text="Clique sur Actualiser pour charger l'évolution.",
                                   font=("Segoe UI", 9), fg="#64748b", bg="#f4f6fb")
        lbl_evo_status.pack(side="left")

        evo_canvases = []
        for title, color in [("Chiffre d'affaires net", "#4338ca"),
                              ("Nombre de ventes", "#0284c7"),
                              ("Résultat net", "#059669")]:
            card = tk.Frame(evo_scroll_frame, bg="#ffffff", highlightbackground="#e2e8f0", highlightthickness=1)
            card.pack(fill="x", pady=4, padx=5)
            canvas = tk.Canvas(card, width=800, height=130, bg="#ffffff", highlightthickness=0)
            canvas.pack(fill="x", padx=5, pady=5)
            evo_canvases.append((canvas, title, color))

        def load_evo():
            lbl_evo_status.config(text="⏳ Chargement...")
            debut, fin = get_dates()

            gen = self._direction_new_gen(("evo", id(lbl_evo_status)))
            def _run():
                _DIR_TLS.failed = False
                tickets = self._fetch_remote_ticket_summary(boutique_id=bid, debut=debut, fin=fin)
                mouvements = self._fetch_remote_history(boutique_id=bid, debut=debut, fin=fin)

                d0 = datetime.strptime(debut[:10], "%Y-%m-%d")
                d1 = datetime.strptime(fin[:10], "%Y-%m-%d")
                span_days = max((d1 - d0).days, 1)
                granularite = "jour" if span_days <= 60 else ("semaine" if span_days <= 210 else "mois")

                buckets = {}
                for t in tickets:
                    jour = (t.get("date") or "")[:10]
                    if not jour:
                        continue
                    k = self._bucket_key(jour, granularite)
                    b = buckets.setdefault(k, {"ca": 0, "ventes": 0, "entrees": 0, "sorties": 0})
                    b["ca"] += t.get("total_net") or 0
                    b["ventes"] += 1
                for r in mouvements:
                    if r.get("type") not in ("ENTRÉE", "SORTIE"):
                        continue
                    jour = (r.get("date") or "")[:10]
                    if not jour:
                        continue
                    k = self._bucket_key(jour, granularite)
                    b = buckets.setdefault(k, {"ca": 0, "ventes": 0, "entrees": 0, "sorties": 0})
                    if r.get("type") == "ENTRÉE":
                        b["entrees"] += r.get("cost") or 0
                    else:
                        b["sorties"] += r.get("total") or 0

                data = []
                for k in sorted(buckets.keys()):
                    b = buckets[k]
                    data.append((k, b["ca"], b["ventes"], b["ca"] - b["entrees"] - b["sorties"]))

                def _update():
                    for (canvas, title, color), idx in zip(evo_canvases, (1, 2, 3)):
                        chart_data = [(d[0], d[idx]) for d in data]
                        fmt = (lambda v: f"{v:.0f}") if idx == 2 else (lambda v: f"{v:,.0f}")
                        self._draw_simple_chart(canvas, chart_data, title, color, fmt)
                    lbl_evo_status.config(text=f"✅ {len(data)} point(s) de données.")
                self._direction_apply(("evo", id(lbl_evo_status)), gen, _update, lbl_evo_status)

            threading.Thread(target=_run, daemon=True).start()

        tk.Button(evo_top, text="🔄 Actualiser", font=("Segoe UI", 9, "bold"), bg="#0891b2", fg="white",
                  relief="flat", cursor="hand2", padx=10, pady=4, command=load_evo).pack(side="right")

        def load():
            status_lbl.config(text="⏳ Chargement...")
            debut, fin = get_dates()

            gen = self._direction_new_gen(("summary", id(status_lbl)))
            def _run():
                _DIR_TLS.failed = False
                rows = self._fetch_remote_history(boutique_id=bid, debut=debut, fin=fin)
                tickets = self._fetch_remote_ticket_summary(boutique_id=bid, debut=debut, fin=fin)
                credits_impayes = self._fetch_remote_credits(boutique_id=bid, rembourse=0)
                credit_ticket_ids = {c.get("ticket_id") for c in credits_impayes}

                def _update():
                    tree.delete(*tree.get_children())
                    entrees = sorties = 0
                    for r in rows:
                        t = r.get("type")
                        montant = r.get("total") if t != "ENTRÉE" else r.get("cost")
                        tags = [t] if t in ("ENTRÉE", "SORTIE") else []
                        if t == "VENTE" and r.get("ticket_id") in credit_ticket_ids:
                            tags.append("credit")
                        tree.insert("", "end", values=(
                            (r.get("date") or "")[:16], t, r.get("name") or "", r.get("qty") or "",
                            f"{montant or 0:.0f} {self.currency}", r.get("payment_method") or ""), tags=tags)
                        if t == "ENTRÉE":
                            entrees += r.get("cost") or 0
                        elif t == "SORTIE":
                            sorties += r.get("total") or 0

                    # CA / Nb ventes / Crédit calculés depuis remote_ticket_summary
                    # (un ticket = une ligne, déjà net de remise) plutôt qu'en
                    # resommant les lignes d'articles : évite le sur-comptage
                    # (Nb Ventes gonflé par article) et les écarts d'arrondi sur le CA.
                    ca = sum(t.get("total_net") or 0 for t in tickets)
                    ventes = len(tickets)
                    ca_credit = sum(t.get("total_net") or 0 for t in tickets
                                     if t.get("ticket_id") in credit_ticket_ids)

                    kpi_ca.config(text=f"{ca:.0f} {self.currency}")
                    kpi_ventes.config(text=str(ventes))
                    kpi_credit.config(text=f"{ca_credit:.0f} {self.currency}")
                    kpi_entrees.config(text=f"{entrees:.0f} {self.currency}")
                    kpi_sorties.config(text=f"{sorties:.0f} {self.currency}")
                    kpi_resultat.config(text=f"{ca - entrees - sorties:.0f} {self.currency}")
                    status_lbl.config(text=f"✅ {ventes} vente(s), {len(rows)} mouvement(s) chargé(s).")
                self._direction_apply(("summary", id(status_lbl)), gen, _update, status_lbl)

            threading.Thread(target=_run, daemon=True).start()

        tk.Button(filter_frame, text="🔍 Générer", bg="#4338ca", fg="white", cursor="hand2",
                  font=("Segoe UI", 10, "bold"), relief="flat", padx=10, pady=4, command=load).pack(side="left", padx=15)

        load()
        load_cash()
        load_rank()
        load_evo()

    def _open_product_search_window(self):
        """Fenêtre dédiée de recherche produit (nom ou code-barres) sur toutes les
        boutiques. Rouvre la même fenêtre si elle est déjà ouverte, plutôt que d'en
        empiler plusieurs."""
        if self._product_search_win is not None and self._product_search_win.winfo_exists():
            self._product_search_win.lift()
            self.entry_direction_search.focus_set()
            return

        win = tk.Toplevel(self.root)
        win.title("Recherche de produit — toutes boutiques")
        win.geometry("720x520")
        win.configure(bg="#f4f6fb")
        try:
            appliquer_icone(win)
        except Exception:
            pass
        self._product_search_win = win

        tk.Label(win, text="📦 Recherche de produit (toutes boutiques)", font=("Segoe UI", 13, "bold"),
                 bg="#f4f6fb", fg="#1e293b").pack(anchor="w", padx=15, pady=(12, 0))
        tk.Label(win, text="Nom du produit, ou code-barres (scanner directement accepté) :",
                 font=("Segoe UI", 8), fg="#64748b", bg="#f4f6fb").pack(anchor="w", padx=15, pady=(8, 0))

        search_row = tk.Frame(win, bg="#f4f6fb")
        search_row.pack(fill="x", padx=15, pady=(3, 0))
        self.entry_direction_search = tk.Entry(search_row, font=("Segoe UI", 10), relief="flat", bd=6,
                                                highlightthickness=1, highlightbackground="#e2e8f0")
        self.entry_direction_search.pack(side="left", fill="x", expand=True, padx=(0, 8))
        self.entry_direction_search.bind("<Return>", lambda e: self._direction_search_stock())
        tk.Button(search_row, text="🔍 Chercher", font=("Segoe UI", 9, "bold"), bg="#4f46e5", fg="white",
                  relief="flat", cursor="hand2", padx=10, pady=4, command=self._direction_search_stock).pack(side="left")

        self.lbl_direction_stock_status = tk.Label(win, text="Tape un nom ou un code-barres puis Entrée.",
                                                     font=("Segoe UI", 9), fg="#64748b", bg="#f4f6fb")
        self.lbl_direction_stock_status.pack(anchor="w", padx=15, pady=(6, 0))

        table_frame = tk.Frame(win, bg="#f4f6fb")
        table_frame.pack(fill="both", expand=True, padx=15, pady=(8, 15))
        self.tree_direction_stock = ttk.Treeview(table_frame, columns=("boutique", "produit", "stock", "prix"),
                                                  show="headings")
        for col, head in zip(("boutique", "produit", "stock", "prix"), ("Boutique", "Produit", "Stock", "Prix")):
            self.tree_direction_stock.heading(col, text=head)
        scroll = ttk.Scrollbar(table_frame, orient="vertical", command=self.tree_direction_stock.yview)
        self.tree_direction_stock.configure(yscroll=scroll.set)
        self.tree_direction_stock.pack(fill="both", expand=True, side="left")
        scroll.pack(side="right", fill="y")

        self.entry_direction_search.focus_set()

    def _direction_search_stock(self):
        query = self.entry_direction_search.get().strip()
        if not query:
            return
        self.lbl_direction_stock_status.config(text="⏳ Recherche...")

        gen = self._direction_new_gen(("stock", id(self.lbl_direction_stock_status)))
        def _run():
            _DIR_TLS.failed = False
            boutiques = self._direction_boutiques()
            if boutiques is None:
                self.root.after(0, lambda: self.lbl_direction_stock_status.config(
                    text="⚠️ Échec de connexion — reconnecte-toi avec ton compte gérant et vérifie la connexion Internet."))
                return
            noms = {b["id"]: b["nom"] for b in boutiques}
            q = urllib.parse.quote(f"*{query}*", safe="")
            qb = urllib.parse.quote(query, safe="")
            # Recherche par nom OU par code-barres exact (pratique avec un scanner).
            # NB : seules les VALEURS sont encodées ici — surtout ne pas ré-encoder
            # tout le filtre ensuite, sinon les % et parenthèses deviennent illisibles
            # pour Supabase et la requête ne renvoie jamais rien.
            filtre = f"(name.ilike.{q},barcode.eq.{qb})"
            produits = self._supabase_get_all(
                f"/rest/v1/remote_products?select=boutique_id,name,barcode,stock,price&actif=eq.true&or={filtre}&order=id.asc") or []

            # Le plus dispo en premier : utile pour savoir où aller chercher le produit.
            produits.sort(key=lambda p: p.get("stock") or 0, reverse=True)

            def _update():
                self.tree_direction_stock.delete(*self.tree_direction_stock.get_children())
                self.tree_direction_stock.tag_configure("dispo", foreground="#059669")
                self.tree_direction_stock.tag_configure("rupture", foreground="#dc2626")
                total_stock = 0
                for p in produits:
                    nom_b = noms.get(p.get("boutique_id"), p.get("boutique_id"))
                    stock = p.get("stock") or 0
                    total_stock += stock
                    tag = "dispo" if stock > 0 else "rupture"
                    self.tree_direction_stock.insert("", "end", values=(
                        nom_b, p.get("name"), stock, f"{p.get('price')} {self.currency}"), tags=(tag,))
                if not produits:
                    self.lbl_direction_stock_status.config(
                        text=f"Aucun produit trouvé pour « {query} ».", fg="#dc2626")
                else:
                    self.lbl_direction_stock_status.config(
                        text=f"✅ {len(produits)} résultat(s) — {total_stock} unité(s) au total, "
                             f"toutes boutiques confondues.", fg="#059669")
            self._direction_apply(("stock", id(self.lbl_direction_stock_status)), gen, _update, self.lbl_direction_stock_status)

        threading.Thread(target=_run, daemon=True).start()

    # ── SÉCURITÉ : CONNEXION / RÔLES ──────────────────────────────
    def _get_users(self, only_actifs=True):
        conn = sqlite3.connect(DB_PATH)
        q = "SELECT id, username, pin_hash, salt, role, actif FROM users"
        if only_actifs:
            q += " WHERE actif=1"
        q += " ORDER BY username"
        rows = conn.execute(q).fetchall()
        conn.close()
        return rows

    def is_gerant(self):
        return self.current_role == "gerant"

    def log_audit(self, action, detail=""):
        """Enregistre une action sensible dans le journal d'audit (qui, quoi, quand)."""
        import time
        for tentative in range(3):
            conn = None
            try:
                conn = sqlite3.connect(DB_PATH, timeout=15)
                conn.execute(
                    "INSERT INTO audit_log (date, username, action, detail) VALUES (?,?,?,?)",
                    (datetime.now().strftime("%Y-%m-%d %H:%M:%S"), self.current_username or "?", action, detail)
                )
                conn.commit()
                return
            except sqlite3.OperationalError:
                time.sleep(0.1 * (tentative + 1))
            except Exception as e:
                print(f"[audit_log] erreur ({action}): {e}")
                return
            finally:
                if conn:
                    try: conn.close()
                    except: pass

    def require_gerant(self, action_desc="cette action"):
        """Bloque l'action si l'utilisateur connecté n'est pas Gérant."""
        if not self.is_gerant():
            messagebox.showerror("Accès refusé", f"⛔ Réservé au Gérant : {action_desc}.")
            return False
        return True

    def run_login_flow(self):
        """Point d'entrée de la connexion : crée le premier compte Gérant s'il
        n'existe encore aucun utilisateur, sinon affiche l'écran de connexion.
        Retourne True si un utilisateur est connecté, False sinon (fermeture)."""
        users = self._get_users(only_actifs=False)
        if not users:
            return self._first_account_screen()
        return self._login_screen()

    def _first_account_screen(self):
        """Premier lancement : création obligatoire du compte Gérant initial."""
        result = [False]
        win = tk.Toplevel(self.root) if self.root.winfo_exists() else tk.Tk()
        win.title("StockFlow - Création du compte Gérant")
        win.geometry("380x430")
        win.resizable(False, False)
        win.grab_set()
        win.protocol("WM_DELETE_WINDOW", lambda: (win.destroy()))

        tk.Label(win, text="🔐 Bienvenue dans StockFlow", font=("Segoe UI", 13, "bold")).pack(pady=(15, 5))
        tk.Label(win, text="Configurons votre boutique\n(premier lancement)", fg="#64748b").pack(pady=(0, 15))

        tk.Label(win, text="Nom de la boutique :").pack(anchor="w", padx=30)
        e_shop = tk.Entry(win, font=("Segoe UI", 11))
        e_shop.insert(0, self.get_setting('shop_name', 'Ma Boutique'))
        e_shop.pack(fill="x", padx=30, pady=(0, 10))

        tk.Label(win, text="Nom d'utilisateur :").pack(anchor="w", padx=30)
        e_user = tk.Entry(win, font=("Segoe UI", 11))
        e_user.pack(fill="x", padx=30, pady=(0, 10))

        tk.Label(win, text="Code PIN (4 chiffres min.) :").pack(anchor="w", padx=30)
        e_pin = tk.Entry(win, font=("Segoe UI", 11), show="•")
        e_pin.pack(fill="x", padx=30, pady=(0, 10))

        tk.Label(win, text="Confirmer le PIN :").pack(anchor="w", padx=30)
        e_pin2 = tk.Entry(win, font=("Segoe UI", 11), show="•")
        e_pin2.pack(fill="x", padx=30, pady=(0, 10))

        lbl_err = tk.Label(win, text="", fg="#dc2626")
        lbl_err.pack()

        def creer():
            shop = e_shop.get().strip()
            user = e_user.get().strip()
            pin = e_pin.get().strip()
            pin2 = e_pin2.get().strip()
            if not shop:
                lbl_err.config(text="Le nom de la boutique est obligatoire.")
                return
            if not user:
                lbl_err.config(text="Le nom d'utilisateur est obligatoire.")
                return
            if len(pin) < 4 or not pin.isdigit():
                lbl_err.config(text="Le PIN doit contenir au moins 4 chiffres.")
                return
            if pin != pin2:
                lbl_err.config(text="Les deux PIN ne correspondent pas.")
                return
            h, salt = hash_pin(pin)
            conn = sqlite3.connect(DB_PATH)
            try:
                conn.execute("INSERT OR REPLACE INTO settings VALUES ('shop_name', ?)", (shop,))
                cur = conn.execute(
                    "INSERT INTO users (username, pin_hash, salt, role, date_creation, actif) VALUES (?,?,?,?,?,1)",
                    (user, h, salt, "gerant", datetime.now().strftime("%Y-%m-%d %H:%M:%S"))
                )
                conn.commit()
                new_id = cur.lastrowid
            finally:
                conn.close()
            self.current_user_id = new_id
            self.current_username = user
            self.current_role = "gerant"
            result[0] = True
            win.destroy()

        tk.Button(win, text="✅ Créer le compte", command=creer, bg="#059669", fg="white",
                  font=("Segoe UI", 10, "bold")).pack(fill="x", padx=30, pady=(10, 0))

        win.wait_window()
        return result[0]

    def _login_screen(self):
        """Écran de connexion : nom d'utilisateur + PIN, avec verrouillage
        temporaire après plusieurs échecs pour limiter les essais en force brute."""
        result = [False]
        attempts = [0]
        users = self._get_users(only_actifs=True)

        win = tk.Toplevel(self.root) if self.root.winfo_exists() else tk.Tk()
        win.title("StockFlow - Connexion")
        win.geometry("360x300")
        win.resizable(False, False)
        win.grab_set()
        win.protocol("WM_DELETE_WINDOW", lambda: win.destroy())

        tk.Label(win, text="🔐 Connexion", font=("Segoe UI", 13, "bold")).pack(pady=(15, 15))

        tk.Label(win, text="Utilisateur :").pack(anchor="w", padx=30)
        combo_user = ttk.Combobox(win, values=[u[1] for u in users], state="readonly", font=("Segoe UI", 11))
        combo_user.pack(fill="x", padx=30, pady=(0, 10))
        if users:
            combo_user.current(0)

        tk.Label(win, text="Code PIN :").pack(anchor="w", padx=30)
        e_pin = tk.Entry(win, font=("Segoe UI", 11), show="•")
        e_pin.pack(fill="x", padx=30, pady=(0, 10))
        e_pin.focus_set()

        lbl_err = tk.Label(win, text="", fg="#dc2626")
        lbl_err.pack()

        btn_ok = tk.Button(win, text="Se connecter", bg="#4f46e5", fg="white", font=("Segoe UI", 10, "bold"))
        btn_ok.pack(fill="x", padx=30, pady=(10, 0))

        def connecter(event=None):
            uname = combo_user.get()
            pin = e_pin.get().strip()
            match = next((u for u in users if u[1] == uname), None)
            if match and verify_pin(pin, match[3], match[2]):
                self.current_user_id = match[0]
                self.current_username = match[1]
                self.current_role = match[4]
                result[0] = True
                win.destroy()
            else:
                attempts[0] += 1
                e_pin.delete(0, tk.END)
                if attempts[0] >= 5:
                    lbl_err.config(text="Trop d'essais. Fenêtre bloquée 30s.")
                    btn_ok.config(state="disabled")
                    win.after(30_000, lambda: (btn_ok.config(state="normal"), lbl_err.config(text=""), attempts.__setitem__(0, 0)))
                else:
                    lbl_err.config(text="PIN incorrect.")

        btn_ok.config(command=connecter)
        e_pin.bind("<Return>", connecter)

        win.wait_window()
        return result[0]

    # ── SÉCURITÉ : GESTION DES UTILISATEURS (onglet Paramètres, Gérant only) ──
    def load_users(self):
        if not hasattr(self, 'tree_users'):
            return
        for i in self.tree_users.get_children():
            self.tree_users.delete(i)
        for uid, uname, _h, _s, role, actif in self._get_users(only_actifs=False):
            conn = sqlite3.connect(DB_PATH)
            date_c = conn.execute("SELECT date_creation FROM users WHERE id=?", (uid,)).fetchone()
            conn.close()
            statut = "Actif" if actif else "Désactivé"
            self.tree_users.insert("", "end", iid=str(uid),
                                    values=(uname, role, statut, date_c[0] if date_c else ""))

    def add_user_win(self):
        if not self.require_gerant("créer un utilisateur"):
            return
        win = tk.Toplevel(self.root); win.title("Nouvel utilisateur"); win.geometry("340x320"); win.grab_set()

        tk.Label(win, text="Nom d'utilisateur :").pack(anchor="w", padx=20, pady=(15, 0))
        e_user = tk.Entry(win, font=("Segoe UI", 11)); e_user.pack(fill="x", padx=20)

        tk.Label(win, text="Code PIN (4 chiffres min.) :").pack(anchor="w", padx=20, pady=(10, 0))
        e_pin = tk.Entry(win, font=("Segoe UI", 11), show="•"); e_pin.pack(fill="x", padx=20)

        tk.Label(win, text="Confirmer le PIN :").pack(anchor="w", padx=20, pady=(10, 0))
        e_pin2 = tk.Entry(win, font=("Segoe UI", 11), show="•"); e_pin2.pack(fill="x", padx=20)

        tk.Label(win, text="Rôle :").pack(anchor="w", padx=20, pady=(10, 0))
        role_var = tk.StringVar(value="caissier")
        role_row = tk.Frame(win); role_row.pack(anchor="w", padx=20)
        tk.Radiobutton(role_row, text="Caissier", variable=role_var, value="caissier").pack(side="left")
        tk.Radiobutton(role_row, text="Gérant", variable=role_var, value="gerant").pack(side="left", padx=10)

        lbl_err = tk.Label(win, text="", fg="#dc2626"); lbl_err.pack(pady=(5, 0))

        def creer():
            user = e_user.get().strip()
            pin, pin2 = e_pin.get().strip(), e_pin2.get().strip()
            if not user:
                return lbl_err.config(text="Le nom d'utilisateur est obligatoire.")
            if len(pin) < 4 or not pin.isdigit():
                return lbl_err.config(text="Le PIN doit contenir au moins 4 chiffres.")
            if pin != pin2:
                return lbl_err.config(text="Les deux PIN ne correspondent pas.")
            h, salt = hash_pin(pin)
            conn = sqlite3.connect(DB_PATH)
            try:
                conn.execute(
                    "INSERT INTO users (username, pin_hash, salt, role, date_creation, actif) VALUES (?,?,?,?,?,1)",
                    (user, h, salt, role_var.get(), datetime.now().strftime("%Y-%m-%d %H:%M:%S"))
                )
                conn.commit()
            except sqlite3.IntegrityError:
                return lbl_err.config(text="Ce nom d'utilisateur existe déjà.")
            finally:
                conn.close()
            self.load_users()
            win.destroy()
            self.log_audit("CREATION_UTILISATEUR", f"{user} (rôle : {role_var.get()})")

        tk.Button(win, text="✅ Créer", command=creer, bg="#059669", fg="white",
                  font=("Segoe UI", 10, "bold")).pack(fill="x", padx=20, pady=15)

    def reset_pin_win(self):
        if not self.require_gerant("réinitialiser un PIN"):
            return
        sel = self.tree_users.selection()
        if not sel:
            return messagebox.showwarning("Utilisateurs", "Sélectionnez un utilisateur.")
        uid = int(sel[0])

        win = tk.Toplevel(self.root); win.title("Réinitialiser le PIN"); win.geometry("320x220"); win.grab_set()
        tk.Label(win, text="Nouveau PIN (4 chiffres min.) :").pack(anchor="w", padx=20, pady=(15, 0))
        e_pin = tk.Entry(win, font=("Segoe UI", 11), show="•"); e_pin.pack(fill="x", padx=20)
        tk.Label(win, text="Confirmer :").pack(anchor="w", padx=20, pady=(10, 0))
        e_pin2 = tk.Entry(win, font=("Segoe UI", 11), show="•"); e_pin2.pack(fill="x", padx=20)
        lbl_err = tk.Label(win, text="", fg="#dc2626"); lbl_err.pack(pady=(5, 0))

        def valider():
            pin, pin2 = e_pin.get().strip(), e_pin2.get().strip()
            if len(pin) < 4 or not pin.isdigit():
                return lbl_err.config(text="Le PIN doit contenir au moins 4 chiffres.")
            if pin != pin2:
                return lbl_err.config(text="Les deux PIN ne correspondent pas.")
            h, salt = hash_pin(pin)
            conn = sqlite3.connect(DB_PATH)
            uname_row = conn.execute("SELECT username FROM users WHERE id=?", (uid,)).fetchone()
            conn.execute("UPDATE users SET pin_hash=?, salt=? WHERE id=?", (h, salt, uid))
            conn.commit(); conn.close()
            messagebox.showinfo("Utilisateurs", "PIN réinitialisé avec succès.")
            win.destroy()
            self.log_audit("RESET_PIN", uname_row[0] if uname_row else str(uid))

        tk.Button(win, text="✅ Valider", command=valider, bg="#4f46e5", fg="white",
                  font=("Segoe UI", 10, "bold")).pack(fill="x", padx=20, pady=15)

    def toggle_user_actif(self):
        if not self.require_gerant("activer/désactiver un utilisateur"):
            return
        sel = self.tree_users.selection()
        if not sel:
            return messagebox.showwarning("Utilisateurs", "Sélectionnez un utilisateur.")
        uid = int(sel[0])
        if uid == self.current_user_id:
            return messagebox.showerror("Utilisateurs", "Vous ne pouvez pas désactiver votre propre compte connecté.")
        conn = sqlite3.connect(DB_PATH)
        row = conn.execute("SELECT actif, role, username FROM users WHERE id=?", (uid,)).fetchone()
        nouveau = 0 if row[0] else 1
        # Empêcher de désactiver le dernier compte Gérant actif
        if row[1] == "gerant" and nouveau == 0:
            nb_gerants_actifs = conn.execute(
                "SELECT COUNT(*) FROM users WHERE role='gerant' AND actif=1"
            ).fetchone()[0]
            if nb_gerants_actifs <= 1:
                conn.close()
                return messagebox.showerror("Utilisateurs", "Impossible : c'est le dernier compte Gérant actif.")
        conn.execute("UPDATE users SET actif=? WHERE id=?", (nouveau, uid))
        conn.commit(); conn.close()
        self.log_audit("ACTIVATION_UTILISATEUR" if nouveau else "DESACTIVATION_UTILISATEUR", row[2])
        self.load_users()

    def show_audit_log(self):
        """Affiche le journal d'audit (Gérant uniquement)."""
        if not self.require_gerant("consulter le journal d'audit"):
            return
        win = tk.Toplevel(self.root)
        win.title("📜 Journal d'audit")
        win.geometry("780x480")

        top = tk.Frame(win)
        top.pack(fill="x", padx=10, pady=10)
        tk.Label(top, text="Rechercher :", font=("Segoe UI", 9)).pack(side="left")
        e_search = tk.Entry(top, font=("Segoe UI", 10))
        e_search.pack(side="left", fill="x", expand=True, padx=8)

        # Conteneur avec scrollbars horizontale ET verticale
        tree_frame = tk.Frame(win)
        tree_frame.pack(fill="both", expand=True, padx=10, pady=(0, 10))

        scroll_y = ttk.Scrollbar(tree_frame, orient="vertical")
        scroll_x = ttk.Scrollbar(tree_frame, orient="horizontal")

        tree = ttk.Treeview(tree_frame, columns=("date", "user", "action", "detail"),
                            show="headings",
                            yscrollcommand=scroll_y.set,
                            xscrollcommand=scroll_x.set)

        for col, head, w in zip(("date", "user", "action", "detail"),
                                 ("Date", "Utilisateur", "Action", "Détail"), (150, 120, 200, 600)):
            tree.heading(col, text=head)
            tree.column(col, width=w, minwidth=w)

        scroll_y.config(command=tree.yview)
        scroll_x.config(command=tree.xview)

        scroll_y.pack(side="right", fill="y")
        scroll_x.pack(side="bottom", fill="x")
        tree.pack(fill="both", expand=True)

        def charger(filtre=""):
            for i in tree.get_children():
                tree.delete(i)
            conn = sqlite3.connect(DB_PATH)
            if filtre:
                rows = conn.execute(
                    "SELECT date, username, action, detail FROM audit_log "
                    "WHERE username LIKE ? OR action LIKE ? OR detail LIKE ? "
                    "ORDER BY id DESC LIMIT 500",
                    (f"%{filtre}%", f"%{filtre}%", f"%{filtre}%")
                ).fetchall()
            else:
                rows = conn.execute(
                    "SELECT date, username, action, detail FROM audit_log ORDER BY id DESC LIMIT 500"
                ).fetchall()
            conn.close()
            for r in rows:
                tree.insert("", "end", values=r)

        e_search.bind("<KeyRelease>", lambda e: charger(e_search.get().strip()))
        charger()

    def set_setting(self, key, value):
        conn = sqlite3.connect(DB_PATH)
        conn.execute("INSERT OR REPLACE INTO settings VALUES (?, ?)", (key, value))
        conn.commit(); conn.close()
        self.currency = value
        self.update_cart_ui(); self.load_inventory()
        messagebox.showinfo("Config", f"Devise : {value}")

    def setup_ui(self):
        # --- THÈME VISUEL MODERNE (couleurs / typographie uniquement, aucune logique) ---
        APP_BG       = "#f4f6fb"
        CARD_BG      = "#ffffff"
        BORDER       = "#e2e8f0"
        TEXT_PRIMARY = "#1e293b"
        TEXT_MUTED   = "#64748b"
        PRIMARY      = "#4f46e5"
        PRIMARY_DARK = "#4338ca"
        FONT_UI      = "Segoe UI"

        self.root.configure(bg=APP_BG)
        try:
            self.root.option_add("*Font", (FONT_UI, 10))
            self.root.option_add("*TCombobox*Listbox.font", (FONT_UI, 10))
        except Exception:
            pass

        style = ttk.Style()
        style.theme_use('clam')

        # Onglets (Notebook) — état actif clairement visible, look premium
        style.configure("TNotebook", background=APP_BG, borderwidth=0, tabmargins=[6, 8, 6, 0])
        style.configure("TNotebook.Tab", background=BORDER, foreground=TEXT_PRIMARY,
                         font=(FONT_UI, 10, "bold"), padding=[16, 9], borderwidth=0)
        style.map("TNotebook.Tab",
                  background=[("selected", PRIMARY), ("active", "#c7d2fe")],
                  foreground=[("selected", "white"), ("active", TEXT_PRIMARY)])

        # Tableaux (Treeview) — lignes lisibles, en-têtes modernes
        style.configure("Treeview", background=CARD_BG, fieldbackground=CARD_BG,
                         foreground=TEXT_PRIMARY, rowheight=28, borderwidth=0,
                         font=(FONT_UI, 10))
        style.configure("Treeview.Heading", background="#eef1f8", foreground=TEXT_PRIMARY,
                         font=(FONT_UI, 10, "bold"), relief="flat", padding=[8, 8])
        style.map("Treeview.Heading", background=[("active", "#e2e8f0")])
        style.map("Treeview",
                  background=[("selected", PRIMARY)],
                  foreground=[("selected", "white")])
        style.layout("Treeview", [('Treeview.treearea', {'sticky': 'nswe'})])

        # Listes déroulantes
        style.configure("TCombobox", fieldbackground=CARD_BG, background=CARD_BG,
                         foreground=TEXT_PRIMARY, arrowcolor=PRIMARY_DARK, padding=4,
                         font=(FONT_UI, 10))
        style.map("TCombobox", fieldbackground=[("readonly", CARD_BG)],
                  bordercolor=[("focus", PRIMARY)])

        # Barres de défilement discrètes
        style.configure("Vertical.TScrollbar", background=BORDER, troughcolor=APP_BG,
                         bordercolor=APP_BG, arrowcolor=TEXT_MUTED, relief="flat")
        style.configure("Horizontal.TScrollbar", background=BORDER, troughcolor=APP_BG,
                         bordercolor=APP_BG, arrowcolor=TEXT_MUTED, relief="flat")

        style.configure("TFrame", background=APP_BG)
        style.configure("TLabel", background=APP_BG, foreground=TEXT_PRIMARY, font=(FONT_UI, 10))

        self.notebook = ttk.Notebook(self.root)
        # Barre d'état "Caisse du jour" — visible depuis n'importe quel onglet,
        # pour toujours savoir si la caisse est ouverte, et l'ouvrir/la clôturer
        # sans changer d'onglet.
        self.caisse_bar = tk.Frame(self.root, bg="#1e293b")
        self.caisse_bar.pack(fill="x", side="top")
        self.lbl_caisse_status = tk.Label(self.caisse_bar, font=("Segoe UI", 9, "bold"),
                                           bg="#1e293b", fg="white", padx=12, pady=5, anchor="w")
        self.lbl_caisse_status.pack(side="left", fill="x", expand=True)
        self.btn_caisse_action = tk.Button(self.caisse_bar, font=("Segoe UI", 9, "bold"), relief="flat",
                                            cursor="hand2", padx=10, pady=3, command=self._toggle_caisse_session)
        self.btn_caisse_action.pack(side="right", padx=(0, 6), pady=3)
        self.btn_online_orders = tk.Button(self.caisse_bar, text="🛒 Commandes en ligne", font=("Segoe UI", 9, "bold"),
                                            relief="flat", cursor="hand2", padx=10, pady=3, bg="#475569", fg="white",
                                            activebackground="#334155", activeforeground="white",
                                            command=self.open_online_orders)
        self.btn_online_orders.pack(side="right", padx=(0, 6), pady=3)
        self.notebook.pack(fill="both", expand=True, padx=10, pady=10)

        # 1. CAISSE (sous-onglets Détail / Gros)
        self.tab_caisse = tk.Frame(self.notebook, bg="#f4f6fb")
        self.notebook.add(self.tab_caisse, text="  🛒 CAISSE  ")

        self.caisse_mode = tk.StringVar(value="detail")
        caisse_nb = ttk.Notebook(self.tab_caisse)
        caisse_nb.pack(fill="both", expand=True)
        tab_detail = tk.Frame(caisse_nb, bg="#f4f6fb")
        tab_gros   = tk.Frame(caisse_nb, bg="#f4f6fb")
        caisse_nb.add(tab_detail, text="  🏪 Vente Détail  ")
        caisse_nb.add(tab_gros,   text="  📦 Vente Gros  ")

        def on_caisse_tab_change(event):
            idx = caisse_nb.index(caisse_nb.select())
            self.caisse_mode.set("detail" if idx == 0 else "gros")
            try:
                self._sync_options_ui()
                self.calculate_change()
            except Exception:
                pass
            (self.entry_search if idx == 0 else self.entry_search_gros).focus_set()
        caisse_nb.bind("<<NotebookTabChanged>>", on_caisse_tab_change)

        # Construire les deux onglets avec la méthode partagée
        self._build_caisse_tab(tab_detail, mode="detail")
        self._build_caisse_tab(tab_gros,   mode="gros")

        # --- RACCOURCIS CLAVIER ---
        def _raccourci_caisse(fn):
            def handler(event):
                if "CAISSE" in self.notebook.tab(self.notebook.select(), "text").strip():
                    fn()
            return handler

        self.root.bind_all("<F1>", _raccourci_caisse(self.entry_search.focus_set))
        self.root.bind_all("<F2>", _raccourci_caisse(self.entry_received.focus_set))
        self.root.bind_all("<Delete>", _raccourci_caisse(self.remove_cart_item))

        # 2. STOCKS
        self.tab_inv = tk.Frame(self.notebook)
        self.notebook.add(self.tab_inv, text="  📦 INVENTAIRE  ")
        
        # Barre de recherche et filtres
        search_frame = tk.Frame(self.tab_inv, pady=5)
        search_frame.pack(fill="x", padx=10)
        tk.Label(search_frame, text="Rechercher :", font=("Segoe UI", 9)).pack(side="left", padx=5)
        self.entry_search_inv = tk.Entry(search_frame, font=("Segoe UI", 10))
        self.entry_search_inv.pack(side="left", fill="x", expand=True, padx=5)
        self.entry_search_inv.bind("<KeyRelease>", self.filter_inventory)
        tk.Button(search_frame, text="⚠️ Stock Faible", command=self.show_low_stock_only, bg="#d97706", fg="white").pack(side="left", padx=5)
        tk.Button(search_frame, text="Tous", command=self.show_all_products, bg="#64748b", fg="white").pack(side="left", padx=5)
        
        ctrl = tk.Frame(self.tab_inv, pady=10)
        ctrl.pack(fill="x", padx=10)
        tk.Button(ctrl, text="+ Nouveau Produit", command=self.add_product_win, bg="#6366f1", fg="white").pack(side="left", padx=10)
        tk.Button(ctrl, text="Modifier Sélection", command=self.edit_product_win, bg="#d97706", fg="white").pack(side="left", padx=5)
        tk.Button(ctrl, text="Ajuster Stock", command=self.adjust_stock_win, bg="#10b981", fg="white", font=("Segoe UI", 9, "bold")).pack(side="left", padx=5)
        tk.Button(ctrl, text="Supprimer", command=self.delete_product, bg="#dc2626", fg="white").pack(side="left", padx=5)
        tk.Button(ctrl, text="📊 Rapport Stock Faible", command=self.generate_low_stock_report, bg="#dc2626", fg="white").pack(side="left", padx=5)
        tk.Button(ctrl, text="📥 Importer CSV", command=self.import_csv, bg="#0284c7", fg="white", font=("Segoe UI", 9, "bold")).pack(side="left", padx=5)

        # Configuration des colonnes avec tri
        self.tree_inv = ttk.Treeview(self.tab_inv, columns=("c","n","p","s","m","st","u"), show="headings")
        for col, head in zip(("c","n","p","s","m","st","u"), ("Code", "Nom", "Prix Détail", "Stock", "Seuil", "Statut", "Unité")):
            self.tree_inv.heading(col, text=head, command=lambda c=col: self.sort_inventory(c))
            self.tree_inv.column(col, width=120 if col != "n" else 200)
        self.tree_inv.column("st", width=100)
        self.tree_inv.pack(fill="both", expand=True, padx=10)
        self.tree_inv.bind("<Double-1>", self.restock_item)
        
        # Tags pour le style
        self.tree_inv.tag_configure("low_stock", background="#fee2e2", foreground="#991b1b")
        self.tree_inv.tag_configure("critical_stock", background="#fef2f2", foreground="#dc2626")
        self.tree_inv.tag_configure("normal_stock", background="white")

        self.inventory_sort_column = None
        self.inventory_sort_reverse = False

        # Compteur produits
        self.lbl_nb_produits = tk.Label(self.tab_inv, text="", font=("Segoe UI", 9), fg="#64748b")
        self.lbl_nb_produits.pack(anchor="e", padx=15, pady=(0,4))

        # 3. TICKETS (intégré dans l'onglet Rapports - voir _build_rapports_tab)
        # tree_hist sera créé dans _build_rapports_tab

        # 4. HISTORIQUE STOCKS
        self.tab_stock_hist = tk.Frame(self.notebook)
        self.notebook.add(self.tab_stock_hist, text="  📊 HISTORIQUE STOCKS  ")
        
        # Filtres pour l'historique
        filter_frame = tk.Frame(self.tab_stock_hist, pady=5)
        filter_frame.pack(fill="x", padx=10)
        tk.Label(filter_frame, text="Filtrer par type :", font=("Segoe UI", 9)).pack(side="left", padx=5)
        tk.Button(filter_frame, text="Tous", command=self.load_stock_history, bg="#64748b", fg="white").pack(side="left", padx=2)
        tk.Button(filter_frame, text="Entrées", command=lambda: self.load_stock_history("ENTRÉE"), bg="#10b981", fg="white").pack(side="left", padx=2)
        tk.Button(filter_frame, text="Sorties", command=lambda: self.load_stock_history("SORTIE"), bg="#dc2626", fg="white").pack(side="left", padx=2)
        tk.Button(filter_frame, text="Ventes", command=lambda: self.load_stock_history("VENTE"), bg="#6366f1", fg="white").pack(side="left", padx=2)
        
        self.tree_stock_hist = ttk.Treeview(self.tab_stock_hist, columns=("date","type","code","nom","qty","unit","total"), show="headings")
        for col, head in zip(("date","type","code","nom","qty","unit","total"), ("Date", "Type", "Code", "Nom", "Quantité", "Unité", "Coût Net")):
            self.tree_stock_hist.heading(col, text=head)
            self.tree_stock_hist.column(col, width=120 if col not in ("nom", "date") else (200 if col == "nom" else 150))
        self.tree_stock_hist.pack(fill="both", expand=True, padx=10, pady=(10,2))

        tk.Label(self.tab_stock_hist, text="ℹ️ Pour les ventes, 'Coût Net' = montant réel après remise. Pour le détail complet (CA, marges, mouvements), voir l'onglet RAPPORTS.",
                 font=("Segoe UI", 8), fg="#64748b").pack(anchor="w", padx=10, pady=(0,8))
        
        # Tags pour le style
        self.tree_stock_hist.tag_configure("ENTRÉE", background="#d1fae5", foreground="#065f46")
        self.tree_stock_hist.tag_configure("SORTIE", background="#fee2e2", foreground="#991b1b")
        self.tree_stock_hist.tag_configure("VENTE", background="#dbeafe", foreground="#4338ca")

        # 5. CONTACTS
        # ── ONGLET RAPPORTS ──────────────────────────────────────
        self.tab_rapports = tk.Frame(self.notebook, bg="#f4f6fb")
        if self.is_gerant():
            self.notebook.add(self.tab_rapports, text="  📈 RAPPORTS  ")
        self._build_rapports_tab()

        self.tab_contacts = tk.Frame(self.notebook)
        self.notebook.add(self.tab_contacts, text="  👥 CONTACTS  ")
        
        # Contrôles pour les contacts
        contacts_ctrl = tk.Frame(self.tab_contacts, pady=10)
        contacts_ctrl.pack(fill="x", padx=10)
        tk.Button(contacts_ctrl, text="+ Nouveau Contact", command=self.add_contact_win, bg="#6366f1", fg="white").pack(side="left", padx=5)
        tk.Button(contacts_ctrl, text="Modifier", command=self.edit_contact_win, bg="#d97706", fg="white").pack(side="left", padx=5)
        tk.Button(contacts_ctrl, text="Supprimer", command=self.delete_contact, bg="#dc2626", fg="white").pack(side="left", padx=5)
        
        # Barre de recherche
        search_contact_frame = tk.Frame(self.tab_contacts, pady=5)
        search_contact_frame.pack(fill="x", padx=10)
        tk.Label(search_contact_frame, text="Rechercher :", font=("Segoe UI", 9)).pack(side="left", padx=5)
        self.entry_search_contact = tk.Entry(search_contact_frame, font=("Segoe UI", 10))
        self.entry_search_contact.pack(side="left", fill="x", expand=True, padx=5)
        self.entry_search_contact.bind("<KeyRelease>", self.filter_contacts)
        
        tk.Button(contacts_ctrl, text="💰 Solder crédit", command=self.solder_credit_win,
                  bg="#059669", fg="white", font=("Segoe UI", 9, "bold")).pack(side="left", padx=5)

        # Treeview pour les contacts avec colonne dette
        self.tree_contacts = ttk.Treeview(self.tab_contacts,
                                           columns=("nom","prenom","contact","role","dette"),
                                           show="headings")
        for col, head, w in zip(
            ("nom","prenom","contact","role","dette"),
            ("Nom","Prénom","Contact","Rôle","💳 Dette en cours"),
            (150, 130, 130, 120, 160)
        ):
            self.tree_contacts.heading(col, text=head)
            self.tree_contacts.column(col, width=w)
        self.tree_contacts.tag_configure("endette", foreground="#dc2626", font=("Segoe UI", 9, "bold"))
        self.tree_contacts.pack(fill="both", expand=True, padx=10, pady=10)

        # 6. PARAMÈTRES
        APP_BG, CARD_BG, BORDER, TXT, TXT_MUTED = "#f4f6fb", "#ffffff", "#e2e8f0", "#1e293b", "#64748b"
        self.tab_settings = tk.Frame(self.notebook, bg=APP_BG)
        if self.is_gerant():
            self.notebook.add(self.tab_settings, text="  ⚙️ PARAMÈTRES  ")
        
        settings_canvas = tk.Canvas(self.tab_settings, borderwidth=0, highlightthickness=0, bg=APP_BG)
        settings_scrollbar = ttk.Scrollbar(self.tab_settings, orient="vertical", command=settings_canvas.yview)
        settings_frame = tk.Frame(settings_canvas, padx=20, pady=20, bg=APP_BG)

        settings_frame.bind(
            "<Configure>",
            lambda e: settings_canvas.configure(scrollregion=settings_canvas.bbox("all"))
        )
        settings_canvas.create_window((0, 0), window=settings_frame, anchor="nw")
        settings_canvas.configure(yscrollcommand=settings_scrollbar.set)
        settings_canvas.pack(side="left", fill="both", expand=True)
        settings_scrollbar.pack(side="right", fill="y")

        def _on_mousewheel_settings(event):
            settings_canvas.yview_scroll(int(-1 * (event.delta / 120)), "units")
        settings_canvas.bind("<Enter>", lambda e: settings_canvas.bind_all("<MouseWheel>", _on_mousewheel_settings))
        settings_canvas.bind("<Leave>", lambda e: settings_canvas.unbind_all("<MouseWheel>"))

        def _settings_card(title):
            outer = tk.Frame(settings_frame, bg=BORDER)
            outer.pack(fill="x", pady=8)
            inner = tk.Frame(outer, bg=CARD_BG, padx=18, pady=15)
            inner.pack(fill="both", expand=True, padx=1, pady=1)
            tk.Label(inner, text=title, font=("Segoe UI", 11, "bold"), fg=TXT, bg=CARD_BG, anchor="w").pack(anchor="w", pady=(0, 10))
            return inner

        def _styled_entry(parent, **kw):
            return tk.Entry(parent, relief="flat", bd=6, highlightthickness=1,
                             highlightbackground=BORDER, highlightcolor="#4f46e5", fg=TXT, **kw)
        
        # Section Devise
        currency_frame = _settings_card("💱 Devise")
        tk.Label(currency_frame, text="Sélectionner la devise :", font=("Segoe UI", 10, "bold"), fg=TXT, bg=CARD_BG).pack(anchor="w")
        self.currency_var = tk.StringVar(value=self.currency)
        currencies = [("FCFA", "FCFA"), ("EURO", "EUR"), ("DOLLAR", "USD")]
        for text, value in currencies:
            tk.Radiobutton(currency_frame, text=text, variable=self.currency_var, value=value, 
                          bg=CARD_BG, activebackground=CARD_BG, font=("Segoe UI", 10),
                          command=self.update_currency).pack(anchor="w", padx=20)
        
        # Section Ticket
        ticket_frame = _settings_card("🧾 Ticket de caisse")
        tk.Label(ticket_frame, text="Montant minimum pour proposer l'impression du ticket :",
                 font=("Segoe UI", 10, "bold"), fg=TXT, bg=CARD_BG).pack(anchor="w")
        tk.Label(ticket_frame, text="(En dessous de ce montant, le ticket est généré mais l'impression n'est pas proposée)", 
                 font=("Segoe UI", 8), fg=TXT_MUTED, bg=CARD_BG).pack(anchor="w")
        min_ticket_row = tk.Frame(ticket_frame, bg=CARD_BG)
        min_ticket_row.pack(anchor="w", pady=(8, 0))
        self.entry_min_ticket = _styled_entry(min_ticket_row, font=("Segoe UI", 11), width=12, justify="center")
        self.entry_min_ticket.insert(0, self.get_setting('min_ticket', '2000'))
        self.entry_min_ticket.pack(side="left", padx=(0, 8))
        tk.Label(min_ticket_row, text=self.currency, font=("Segoe UI", 10), fg=TXT, bg=CARD_BG).pack(side="left")
        tk.Button(min_ticket_row, text="💾 Enregistrer", font=("Segoe UI", 9, "bold"), bg="#4338ca", fg="white",
                  relief="flat", cursor="hand2", padx=10, pady=3,
                  command=self.save_min_ticket).pack(side="left", padx=(12, 0))
        self.lbl_min_ticket_status = tk.Label(ticket_frame, text="", font=("Segoe UI", 9), fg="#059669", bg=CARD_BG)
        self.lbl_min_ticket_status.pack(anchor="w")

        # Section Nom de la boutique
        shop_frame = _settings_card("🏬 Boutique")
        tk.Label(shop_frame, text="Nom de la boutique :", font=("Segoe UI", 10, "bold"), fg=TXT, bg=CARD_BG).pack(anchor="w")
        shop_row = tk.Frame(shop_frame, bg=CARD_BG)
        shop_row.pack(fill="x", pady=(5,0))
        self.entry_shop_name = _styled_entry(shop_row, font=("Segoe UI", 11), width=30)
        self.entry_shop_name.insert(0, self.get_setting('shop_name', 'Ma Boutique'))
        self.entry_shop_name.pack(side="left", padx=(0,8))
        tk.Button(shop_row, text="💾 Enregistrer", font=("Segoe UI", 9, "bold"), bg="#4338ca", fg="white",
                  relief="flat", cursor="hand2", padx=10, pady=3,
                  command=self.save_shop_name).pack(side="left")
        self.lbl_shop_status = tk.Label(shop_frame, text="", font=("Segoe UI", 9), fg="#059669", bg=CARD_BG)
        self.lbl_shop_status.pack(anchor="w")

        # Identifiant unique de la boutique (lecture seule) — servira à identifier
        # cette boutique lors d'une future synchronisation multi-boutiques.
        tk.Label(shop_frame, text="Identifiant boutique (usage technique) :", font=("Segoe UI", 9),
                 fg=TXT_MUTED, bg=CARD_BG).pack(anchor="w", pady=(10, 2))
        bid_row = tk.Frame(shop_frame, bg=CARD_BG)
        bid_row.pack(fill="x")
        entry_boutique_id = tk.Entry(bid_row, font=("Consolas", 9), fg=TXT_MUTED, relief="flat", bd=4,
                                      highlightthickness=1, highlightbackground=BORDER)
        entry_boutique_id.insert(0, self.get_setting('boutique_id', ''))
        entry_boutique_id.config(state="readonly", readonlybackground=CARD_BG)
        entry_boutique_id.pack(side="left", fill="x", expand=True, padx=(0, 8))

        def _copy_boutique_id():
            self.root.clipboard_clear()
            self.root.clipboard_append(entry_boutique_id.get())
        tk.Button(bid_row, text="📋 Copier", font=("Segoe UI", 9), bg="#eef1f8", fg=TXT,
                  relief="flat", cursor="hand2", padx=8, pady=2, command=_copy_boutique_id).pack(side="left")

        # Restauration manuelle (cas rare : migration vers un nouveau poste, ou
        # remplacement du disque, où l'identifiant automatique ne peut pas être
        # retrouvé). À utiliser seulement si le propriétaire fournit l'ancien ID.
        tk.Label(shop_frame, text="Restaurer un identifiant existant (migration vers un autre poste) :",
                 font=("Segoe UI", 8), fg=TXT_MUTED, bg=CARD_BG).pack(anchor="w", pady=(10, 2))
        restore_row = tk.Frame(shop_frame, bg=CARD_BG)
        restore_row.pack(fill="x")
        entry_restore_bid = tk.Entry(restore_row, font=("Consolas", 9), relief="flat", bd=4,
                                      highlightthickness=1, highlightbackground=BORDER)
        entry_restore_bid.pack(side="left", fill="x", expand=True, padx=(0, 8))

        def _restore_boutique_id():
            new_id = entry_restore_bid.get().strip()
            if not new_id:
                return
            if not messagebox.askyesno(
                    "Restaurer l'identifiant",
                    "Remplacer l'identifiant de CE poste par celui collé ?\n\n"
                    "À faire uniquement si cette boutique doit reprendre l'historique "
                    "d'un identifiant déjà connu du serveur (migration de poste). "
                    "Sinon, laisse l'identifiant automatique en place."):
                return
            conn = sqlite3.connect(DB_PATH)
            conn.execute("INSERT OR REPLACE INTO settings VALUES ('boutique_id', ?)", (new_id,))
            conn.commit(); conn.close()
            entry_boutique_id.config(state="normal")
            entry_boutique_id.delete(0, tk.END)
            entry_boutique_id.insert(0, new_id)
            entry_boutique_id.config(state="readonly")
            entry_restore_bid.delete(0, tk.END)
            self.lbl_shop_status.config(text="✅ Identifiant restauré. Redémarre l'application pour resynchroniser.")

        tk.Button(restore_row, text="♻️ Restaurer", font=("Segoe UI", 9), bg="#d97706", fg="white",
                  relief="flat", cursor="hand2", padx=8, pady=2, command=_restore_boutique_id).pack(side="left")

        # Compteur du journal de synchronisation (Phase 2/3 multi-boutiques)
        sync_row = tk.Frame(shop_frame, bg=CARD_BG)
        sync_row.pack(fill="x", pady=(8, 0))
        self.lbl_sync_status = tk.Label(sync_row, text=f"📡 {self.get_pending_sync_count()} changement(s) en attente de synchronisation",
                                         font=("Segoe UI", 8), fg=TXT_MUTED, bg=CARD_BG)
        self.lbl_sync_status.pack(side="left")

        def _refresh_sync_label():
            try:
                if not self.lbl_sync_status.winfo_exists():
                    return
                n = self.get_pending_sync_count()
                self.lbl_sync_status.config(
                    text="✅ Tout est synchronisé" if n == 0
                    else f"📡 {n} changement(s) en attente — envoi automatique en cours")
                self.lbl_sync_status.after(5000, _refresh_sync_label)
            except Exception:
                pass
        self.lbl_sync_status.after(5000, _refresh_sync_label)

        def _force_sync():
            self.lbl_sync_status.config(text="⏳ Synchronisation en cours...")
            def _run():
                try:
                    self._register_boutique_remote()
                    self._sync_once()
                except Exception as e:
                    self._sync_log(f"ÉCHEC synchro manuelle - {type(e).__name__}: {e}")
                restant = self.get_pending_sync_count()
                texte = (f"📡 {restant} changement(s) en attente de synchronisation"
                         if restant == 0 else
                         f"⚠️ {restant} changement(s) toujours en échec — voir sync_debug.log")
                self.root.after(0, lambda: self.lbl_sync_status.config(text=texte))
            threading.Thread(target=_run, daemon=True).start()

        tk.Button(sync_row, text="🔄 Synchroniser maintenant", font=("Segoe UI", 8), bg="#eef1f8", fg=TXT,
                  relief="flat", cursor="hand2", padx=6, pady=1, command=_force_sync).pack(side="left", padx=8)

        # Rattrapage : les produits créés AVANT le correctif du déclencheur de
        # création n'ont jamais été envoyés vers remote_products. Ce bouton les
        # remet tous dans la file de synchronisation, une bonne fois pour toutes.
        def _resync_all_products():
            if not messagebox.askyesno(
                    "Resynchroniser les produits",
                    "Remettre TOUS les produits de cette boutique dans la file de "
                    "synchronisation (utile une seule fois après une mise à jour) ?"):
                return
            conn = sqlite3.connect(DB_PATH)
            barcodes = [r[0] for r in conn.execute("SELECT barcode FROM products").fetchall()]
            now = datetime.now().strftime("%Y-%m-%d %H:%M:%S")
            conn.executemany(
                "INSERT INTO sync_queue (table_name, row_id, action, created_at) VALUES ('products', ?, 'UPDATE', ?)",
                [(b, now) for b in barcodes])
            conn.commit(); conn.close()
            self.lbl_sync_status.config(
                text=f"📡 {self.get_pending_sync_count()} changement(s) en attente de synchronisation")

        tk.Button(sync_row, text="📦 Resynchroniser tous les produits", font=("Segoe UI", 8), bg="#eef1f8", fg=TXT,
                  relief="flat", cursor="hand2", padx=6, pady=1, command=_resync_all_products).pack(side="left", padx=(0, 8))

        # Section Connexion serveur (Supabase) — modifiable sans reconstruire l'exécutable
        server_frame = _settings_card("🔗 Connexion serveur (multi-boutiques)")

        tk.Label(server_frame, text="URL du projet Supabase :", font=("Segoe UI", 9), fg=TXT_MUTED, bg=CARD_BG).pack(anchor="w")
        self.entry_supabase_url = _styled_entry(server_frame, font=("Segoe UI", 10))
        self.entry_supabase_url.insert(0, self.get_setting('supabase_url', SUPABASE_URL_DEFAULT))
        self.entry_supabase_url.pack(fill="x", pady=(2, 8))

        tk.Label(server_frame, text="Clé publique (publishable key) :", font=("Segoe UI", 9), fg=TXT_MUTED, bg=CARD_BG).pack(anchor="w")
        self.entry_supabase_key = _styled_entry(server_frame, font=("Segoe UI", 10))
        self.entry_supabase_key.insert(0, self.get_setting('supabase_anon_key', SUPABASE_ANON_KEY_DEFAULT))
        self.entry_supabase_key.pack(fill="x", pady=(2, 8))

        self.lbl_server_status = tk.Label(server_frame, text="", font=("Segoe UI", 9), fg="#059669", bg=CARD_BG)

        def _save_supabase_config():
            url = self.entry_supabase_url.get().strip()
            key = self.entry_supabase_key.get().strip()
            conn = sqlite3.connect(DB_PATH)
            conn.execute("INSERT OR REPLACE INTO settings VALUES ('supabase_url', ?)", (url,))
            conn.execute("INSERT OR REPLACE INTO settings VALUES ('supabase_anon_key', ?)", (key,))
            conn.commit(); conn.close()
            self.lbl_server_status.config(text="✅ Connexion enregistrée !")
            self.root.after(2500, lambda: self.lbl_server_status.config(text=""))

        tk.Button(server_frame, text="💾 Enregistrer la connexion", font=("Segoe UI", 9, "bold"), bg="#4338ca", fg="white",
                  relief="flat", cursor="hand2", padx=10, pady=4, command=_save_supabase_config).pack(anchor="w")
        self.lbl_server_status.pack(anchor="w", pady=(4, 0))

        # Section Utilisateurs (SÉCURITÉ : gestion des comptes et rôles)
        users_frame = _settings_card("👤 Utilisateurs & accès")
        tk.Label(users_frame, text="Comptes ayant accès à l'application :", font=("Segoe UI", 10, "bold"), fg=TXT, bg=CARD_BG).pack(anchor="w")

        users_ctrl = tk.Frame(users_frame, bg=CARD_BG)
        users_ctrl.pack(fill="x", pady=(8, 5))
        tk.Button(users_ctrl, text="+ Nouvel utilisateur", command=self.add_user_win, relief="flat", cursor="hand2",
                  bg="#6366f1", fg="white", font=("Segoe UI", 9, "bold"), padx=8, pady=3).pack(side="left", padx=(0, 5))
        tk.Button(users_ctrl, text="🔑 Réinitialiser le PIN", command=self.reset_pin_win, relief="flat", cursor="hand2",
                  bg="#d97706", fg="white", font=("Segoe UI", 9, "bold"), padx=8, pady=3).pack(side="left", padx=5)
        tk.Button(users_ctrl, text="🚫 Activer / Désactiver", command=self.toggle_user_actif, relief="flat", cursor="hand2",
                  bg="#dc2626", fg="white", font=("Segoe UI", 9, "bold"), padx=8, pady=3).pack(side="left", padx=5)
        tk.Button(users_ctrl, text="📜 Journal d'audit", command=self.show_audit_log, relief="flat", cursor="hand2",
                  bg="#1f2937", fg="white", font=("Segoe UI", 9, "bold"), padx=8, pady=3).pack(side="left", padx=5)

        self.tree_users = ttk.Treeview(users_frame, columns=("username", "role", "statut", "date"),
                                        show="headings", height=6)
        for col, head, w in zip(("username", "role", "statut", "date"),
                                 ("Utilisateur", "Rôle", "Statut", "Créé le"), (150, 100, 100, 150)):
            self.tree_users.heading(col, text=head)
            self.tree_users.column(col, width=w)
        self.tree_users.pack(fill="both", expand=True, pady=(5, 0))
        self.load_users()

        # Section Accès à l'onglet DIRECTION : activation par bouton (connexion du compte gérant à l'usage),
        # et désactivation possible même pour un compte gérant (verrou indépendant du rôle).
        if self.is_gerant():
            direction_access_frame = _settings_card("🏢 Accès à l'onglet Direction")
            self.lbl_direction_access_status = tk.Label(
                direction_access_frame, font=("Segoe UI", 9, "bold"), bg=CARD_BG)
            self.lbl_direction_access_status.pack(anchor="w", pady=(0, 8))

            tk.Label(direction_access_frame,
                     text="Active l'onglet DIRECTION sur ce poste. Les données sont lues avec le compte gérant : l'email et "
                          "le mot de passe sont demandés à l'ouverture (jamais enregistrés sur le poste).",
                     font=("Segoe UI", 8), fg=TXT_MUTED, bg=CARD_BG, wraplength=820, justify="left").pack(anchor="w")

            def _activate_direction_tab():
                conn = sqlite3.connect(DB_PATH)
                conn.execute("INSERT OR REPLACE INTO settings VALUES ('direction_active', '1')")
                conn.commit(); conn.close()
                self._set_direction_tab_visible(True)
                self._refresh_direction_access_status()

            tk.Button(direction_access_frame, text="🔓 Activer l'onglet Direction", font=("Segoe UI", 9, "bold"),
                      bg="#059669", fg="white", relief="flat", cursor="hand2", padx=10, pady=3,
                      command=_activate_direction_tab).pack(anchor="w", pady=(6, 0))

            def _deactivate_direction_tab():
                if not messagebox.askyesno("Désactiver Direction",
                                            "Masquer l'onglet DIRECTION sur ce poste ?\n"
                                            "Vous pourrez le réactiver depuis les Paramètres."):
                    return
                self._dir_session = None
                conn = sqlite3.connect(DB_PATH)
                conn.execute("INSERT OR REPLACE INTO settings VALUES ('direction_active', '0')")
                conn.commit(); conn.close()
                self._set_direction_tab_visible(False)
                self._refresh_direction_access_status()

            tk.Button(direction_access_frame, text="🔒 Désactiver l'onglet Direction sur ce poste",
                      font=("Segoe UI", 9, "bold"), bg="#dc2626", fg="white", relief="flat", cursor="hand2",
                      padx=10, pady=3, command=_deactivate_direction_tab).pack(anchor="w", pady=(10, 0))

            self._refresh_direction_access_status()

        # 7. DIRECTION (Phase 4 multi-boutiques) — vue consolidée en LECTURE SEULE,
        # visible uniquement par le Gérant, ET seulement une fois l'accès activé
        # (voir carte "Accès à l'onglet Direction" ci-dessus, dans les Paramètres).
        self.tab_direction = tk.Frame(self.notebook, bg=APP_BG)
        if self.is_gerant() and self.get_setting('direction_active', '0') == '1':
            self.notebook.add(self.tab_direction, text="  🏢 DIRECTION  ")

        direction_frame = tk.Frame(self.tab_direction, bg=APP_BG, padx=20, pady=15)
        direction_frame.pack(fill="both", expand=True)

        key_card = tk.LabelFrame(direction_frame, text=" 🔐 Compte gérant ", bg=CARD_BG, fg=TXT,
                                  font=("Segoe UI", 9, "bold"), padx=15, pady=10, relief="flat", bd=1,
                                  highlightbackground=BORDER, highlightthickness=1)
        key_card.pack(fill="x", pady=(0, 10))
        self.lbl_direction_account = tk.Label(key_card, font=("Segoe UI", 9), bg=CARD_BG, anchor="w", justify="left")
        self.lbl_direction_account.pack(side="left", fill="x", expand=True)

        def _dir_connect():
            if self._direction_token():
                self._direction_account_label()
                self._direction_refresh()

        tk.Button(key_card, text="Se déconnecter", font=("Segoe UI", 9), bg="#e2e8f0", fg=TXT, relief="flat",
                  cursor="hand2", padx=8, pady=2, command=self._direction_logout).pack(side="right")
        tk.Button(key_card, text="🔑 Se connecter", font=("Segoe UI", 9, "bold"), bg="#4338ca", fg="white",
                  relief="flat", cursor="hand2", padx=8, pady=2, command=_dir_connect).pack(side="right", padx=(0, 8))
        self._direction_account_label()

        overview_card = tk.LabelFrame(direction_frame, text=" 📊 Vue consolidée — toutes boutiques ", bg=CARD_BG, fg=TXT,
                                       font=("Segoe UI", 9, "bold"), padx=15, pady=10, relief="flat", bd=1,
                                       highlightbackground=BORDER, highlightthickness=1)
        overview_card.pack(fill="both", expand=True, pady=(0, 10))

        # Sélecteur de période : la même vue consolidée sert de rapport cumulé
        # (toutes boutiques additionnées) pour la période choisie.
        period_row, self.direction_mode, self._direction_get_dates = self._build_period_selector(
            overview_card, default_mode="tout")

        top_row = tk.Frame(overview_card, bg=CARD_BG)
        top_row.pack(fill="x", pady=(8, 0))
        self.lbl_direction_status = tk.Label(top_row, text="Clique sur Actualiser pour charger les données.",
                                              font=("Segoe UI", 9), fg=TXT_MUTED, bg=CARD_BG,
                                              wraplength=460, justify="left")
        self.lbl_direction_status.pack(side="left")
        tk.Button(top_row, text="🔄 Actualiser", font=("Segoe UI", 9, "bold"), bg="#059669", fg="white",
                  relief="flat", cursor="hand2", padx=10, pady=4, command=self._direction_refresh).pack(side="right")
        tk.Button(top_row, text="📦 Recherche de produit", font=("Segoe UI", 9, "bold"), bg="#4f46e5", fg="white",
                  relief="flat", cursor="hand2", padx=10, pady=4,
                  command=self._open_product_search_window).pack(side="right", padx=(0, 8))
        tk.Button(top_row, text="☁️ Récupérer une sauvegarde", font=("Segoe UI", 9, "bold"), bg="#0284c7", fg="white",
                  relief="flat", cursor="hand2", padx=10, pady=4,
                  command=self._open_backup_recovery_window).pack(side="right", padx=(0, 8))

        # KPI de la vue globale (rapport cumulé toutes boutiques)
        kpi_dir = tk.Frame(overview_card, bg=CARD_BG)
        kpi_dir.pack(fill="x", pady=(8, 4))
        self.kpi_dir_ca = self._kpi_card(kpi_dir, "CA cumulé (toutes boutiques)", "0 FCFA", "#4338ca")
        self.kpi_dir_ventes = self._kpi_card(kpi_dir, "Nb Ventes cumulées", "0", "#0284c7")
        self.kpi_dir_resultat = self._kpi_card(kpi_dir, "Résultat cumulé", "0 FCFA", "#059669")
        self.kpi_dir_nb = self._kpi_card(kpi_dir, "Nb boutiques", "0", "#8b5cf6")

        tk.Label(overview_card, text="💡 Double-cliquez sur une boutique pour voir son rapport détaillé.",
                 font=("Segoe UI", 8, "italic"), fg=TXT_MUTED, bg=CARD_BG).pack(anchor="w", pady=(2, 0))

        del_row = tk.Frame(overview_card, bg=CARD_BG)
        del_row.pack(fill="x", pady=(4, 0))
        tk.Button(del_row, text="🗑️ Supprimer la boutique sélectionnée", font=("Segoe UI", 9, "bold"),
                  bg="#dc2626", fg="white", relief="flat", cursor="hand2", padx=10, pady=3,
                  command=self._delete_selected_boutique).pack(side="left")

        self.tree_direction = ttk.Treeview(overview_card, columns=("boutique", "ca", "ventes", "resultat"),
                                            show="headings", height=8)
        for col, head in zip(("boutique", "ca", "ventes", "resultat"),
                              ("Boutique", "CA (période)", "Nb Ventes", "Résultat approx.")):
            self.tree_direction.heading(col, text=head)
        self.tree_direction.pack(fill="both", expand=True, pady=(10, 0))
        self.tree_direction.bind("<Double-1>", self._open_boutique_detail_report)
        self._direction_row_bid = {}
        self._product_search_win = None

        cash_card = tk.LabelFrame(direction_frame, text=" 💰 Écarts de caisse — toutes boutiques ", bg=CARD_BG, fg=TXT,
                                   font=("Segoe UI", 9, "bold"), padx=15, pady=10, relief="flat", bd=1,
                                   highlightbackground=BORDER, highlightthickness=1)
        cash_card.pack(fill="both", expand=True, pady=(0, 10))

        cash_top = tk.Frame(cash_card, bg=CARD_BG)
        cash_top.pack(fill="x")
        self.lbl_direction_cash_status = tk.Label(cash_top, text="Clique sur Actualiser pour charger les écarts de caisse.",
                                                   font=("Segoe UI", 9), fg=TXT_MUTED, bg=CARD_BG,
                                                   wraplength=460, justify="left")
        self.lbl_direction_cash_status.pack(side="left")
        tk.Button(cash_top, text="🔄 Actualiser", font=("Segoe UI", 9, "bold"), bg="#059669", fg="white",
                  relief="flat", cursor="hand2", padx=10, pady=4, command=self._direction_refresh_cash).pack(side="right")

        self.tree_direction_cash = ttk.Treeview(
            cash_card, columns=("boutique", "date", "ouvert_par", "ferme_par", "fond", "ventes_cash",
                                 "theorique", "ecart", "vir_fond", "vir_theorique", "vir_ecart", "note"),
            show="headings", height=6)
        for col, head, w in zip(
                ("boutique", "date", "ouvert_par", "ferme_par", "fond", "ventes_cash",
                 "theorique", "ecart", "vir_fond", "vir_theorique", "vir_ecart", "note"),
                ("Boutique", "Date", "Ouvert par", "Fermé par", "Fond départ", "Ventes cash",
                 "Théorique", "Écart cash", "Fond virement", "Théo. virement", "Écart virement", "Note"),
                (110, 85, 80, 80, 85, 85, 85, 80, 90, 90, 90, 140)):
            self.tree_direction_cash.heading(col, text=head)
            self.tree_direction_cash.column(col, width=w)
        self.tree_direction_cash.tag_configure("ecart", foreground="#dc2626")
        self.tree_direction_cash.pack(fill="both", expand=True, pady=(10, 0))

    # ── REMISE ──────────────────────────────────────────────────
    def _build_caisse_tab(self, parent, mode="detail"):
        """Construit un onglet caisse complet (Détail ou Gros) dans le parent donné."""
        bg = "#f4f6fb"
        bg_rp = "#eef1f8"

        # Partie gauche : recherche + panier
        lp = tk.Frame(parent, bg=bg, padx=20, pady=20)
        lp.pack(side="left", fill="both", expand=True)

        tk.Label(lp, text="Rechercher (Code ou Nom) :", font=("Segoe UI", 10, "bold"), bg=bg).pack(anchor="w")
        entry = tk.Entry(lp, font=("Segoe UI", 18), bd=2)
        entry.pack(fill="x", pady=10)
        entry.bind("<Return>", self.add_to_cart_logic)

        tree = ttk.Treeview(lp, columns=("n","p","q","t","s"), show="headings")
        for col, head in zip(("n","p","q","t","s"), ("Article","Prix","Qté","Total","Stock Restant")):
            tree.heading(col, text=head)
            tree.column(col, width=120 if col != "n" else 200)
        tree.pack(fill="both", expand=True)
        tree.bind("<Double-1>", self.edit_cart_item)

        btn_f = tk.Frame(lp, bg=bg)
        btn_f.pack(fill="x", pady=(4,0))
        tk.Button(btn_f, text="✏️ Modifier article", command=self.edit_cart_item,
                  bg="#d97706", fg="white", font=("Segoe UI", 9, "bold")).pack(side="left", padx=(0,5))
        tk.Button(btn_f, text="🗑️ Supprimer article", command=self.remove_cart_item,
                  bg="#dc2626", fg="white", font=("Segoe UI", 9, "bold")).pack(side="left")

        # Partie droite : paiement
        rp = tk.Frame(parent, bg=bg_rp, width=350, padx=20, pady=20)
        rp.pack(side="right", fill="y")
        # Boutons du bas packés EN PREMIER : ils restent visibles même si remise/crédit/écran réduit
        # (sinon, avec la mise à l'échelle Windows ou un petit écran, VALIDER sortait de la fenêtre).
        tk.Button(rp, text="Vider Panier", command=self.clear_cart).pack(side="bottom", fill="x")
        tk.Button(rp, text="VALIDER & TICKET", bg="#059669", fg="white",
                  font=("Segoe UI", 12, "bold"), height=2, command=self.process_sale).pack(side="bottom", fill="x", pady=10)
        tk.Label(rp, text="TOTAL À PAYER", font=("Segoe UI", 12), bg=bg_rp).pack()
        lbl_total = tk.Label(rp, text=f"0 {self.currency}", font=("Segoe UI", 30, "bold"), bg=bg_rp, fg="#4338ca")
        lbl_total.pack(pady=(8, 10))

        calc = tk.LabelFrame(rp, text=" Paiement ", bg=bg_rp, padx=10, pady=10)
        calc.pack(fill="x", pady=10)

        tk.Label(calc, text="Type de paiement :", bg=bg_rp, font=("Segoe UI", 9, "bold")).pack(anchor="w", pady=(0,5))
        pmt_frame = tk.Frame(calc, bg=bg_rp)
        pmt_frame.pack(fill="x")
        tk.Radiobutton(pmt_frame, text="💰 Cash", variable=self.payment_method, value="CASH",
                       bg=bg_rp, font=("Segoe UI", 10)).pack(side="left", padx=5)
        tk.Radiobutton(pmt_frame, text="💳 Virement", variable=self.payment_method, value="VIREMENT",
                       bg=bg_rp, font=("Segoe UI", 10)).pack(side="left", padx=5)

        # Remise
        remise_row = tk.Frame(calc, bg=bg_rp)
        remise_row.pack(fill="x", pady=(8,0))
        tk.Checkbutton(remise_row, text="Remise", variable=self.remise_var, bg=bg_rp,
                       font=("Segoe UI", 9, "bold"), command=self.toggle_remise).pack(side="left")
        remise_f = tk.Frame(calc, bg=bg_rp)
        remise_f._anchor = remise_row  # le champ s'affiche JUSTE sous sa case (pas tout en bas, où il était rogné)
        remise_inner = tk.Frame(remise_f, bg=bg_rp)
        remise_inner.pack(fill="x")
        tk.Radiobutton(remise_inner, text="%", variable=self.remise_type, value="pct",
                       bg=bg_rp, font=("Segoe UI", 9), command=self.calculate_change).pack(side="left")
        tk.Radiobutton(remise_inner, text="Montant", variable=self.remise_type, value="fixed",
                       bg=bg_rp, font=("Segoe UI", 9), command=self.calculate_change).pack(side="left")
        entry_remise = tk.Entry(remise_inner, font=("Segoe UI", 11), width=8, justify="center")
        entry_remise.insert(0, "0")
        entry_remise.pack(side="left", padx=5)
        entry_remise.bind("<KeyRelease>", lambda e, m=mode: self._on_remise_typed(m))

        # Crédit
        credit_row = tk.Frame(calc, bg=bg_rp)
        credit_row.pack(fill="x", pady=(6,0))
        tk.Checkbutton(credit_row, text="Vente à crédit", variable=self.credit_var, bg=bg_rp,
                       font=("Segoe UI", 9, "bold"), command=self.toggle_credit).pack(side="left")
        credit_f = tk.Frame(calc, bg=bg_rp)
        credit_f._anchor = credit_row
        tk.Label(credit_f, text="Client :", bg=bg_rp, font=("Segoe UI", 9)).pack(side="left")
        combo_credit = ttk.Combobox(credit_f, textvariable=self.credit_contact_var,
                                          font=("Segoe UI", 9), width=18, state="readonly")
        combo_credit.pack(side="left", padx=4)

        tk.Label(calc, text="Argent reçu :", bg=bg_rp).pack(anchor="w", pady=(10,0))
        entry_received = tk.Entry(calc, font=("Segoe UI", 16), justify="center")
        entry_received.pack(fill="x", pady=5)
        entry_received.bind("<KeyRelease>", self.calculate_change)
        lbl_change = tk.Label(calc, text=f"0 {self.currency}", font=("Segoe UI", 16, "bold"), bg=bg_rp, fg="#dc2626")
        lbl_change.pack()
        lbl_total_remise = tk.Label(calc, text="", font=("Segoe UI", 9), bg=bg_rp, fg="#8b5cf6")
        lbl_total_remise.pack()

        # (les boutons VALIDER & TICKET et Vider Panier sont créés plus haut, attachés en bas du panneau)

        # Stocker les références selon le mode
        if mode == "detail":
            self.entry_search   = entry
            self.tree_cart      = tree
            self.lbl_total      = lbl_total
            self.entry_received = entry_received
            self.lbl_change     = lbl_change
            self.lbl_total_remise = lbl_total_remise
            self.remise_frame   = remise_f
            self.credit_frame   = credit_f
            self.entry_remise   = entry_remise
            self.combo_credit   = combo_credit
        else:
            self.entry_search_gros = entry
            self.tree_cart_gros    = tree
            self.lbl_total_gros    = lbl_total
            self.entry_received_gros = entry_received
            self.lbl_change_gros   = lbl_change
            self.lbl_total_remise_gros = lbl_total_remise
            self.remise_frame_gros = remise_f
            self.credit_frame_gros = credit_f
            self.entry_remise_gros = entry_remise
            self.combo_credit_gros = combo_credit

    def _active(self, name):
        """CORRECTIF BUG 3 : retourne le widget de l'onglet caisse actuellement
        actif (Détail ou Gros) pour un nom de champ donné (ex: 'entry_received',
        'entry_remise', 'lbl_change', 'remise_frame', 'credit_frame', 'combo_credit').
        Avant ce correctif, ces actions lisaient/écrivaient toujours les widgets
        du Détail, même quand on travaillait dans l'onglet Gros."""
        suffix = "_gros" if (getattr(self, 'caisse_mode', None) and self.caisse_mode.get() == "gros") else ""
        return getattr(self, name + suffix, getattr(self, name))

    def _caisse_suffixes(self):
        """Les deux onglets caisse (Détail, Gros) partagent le même panier et les mêmes
        variables (remise/crédit/paiement) : toute modification doit donc être répercutée
        sur LES DEUX onglets, sinon la case cochée dans l'un apparaît cochée dans l'autre
        sans que son champ soit affiché (cause du « remise/crédit ne fonctionne pas »)."""
        return ("", "_gros")

    def _show_option_frame(self, frame, visible):
        if frame is None:
            return
        if visible:
            anchor = getattr(frame, "_anchor", None)
            if anchor is not None:
                frame.pack(fill="x", pady=(2, 0), after=anchor)
            else:
                frame.pack(fill="x", pady=(2, 0))
        else:
            frame.pack_forget()

    def _sync_options_ui(self):
        """Aligne l'affichage des champs Remise / Crédit des deux onglets sur l'état partagé."""
        for suf in self._caisse_suffixes():
            self._show_option_frame(getattr(self, "remise_frame" + suf, None), self.remise_var.get())
            self._show_option_frame(getattr(self, "credit_frame" + suf, None), self.credit_var.get())

    def toggle_remise(self):
        if not self.remise_var.get():
            for suf in self._caisse_suffixes():
                e = getattr(self, "entry_remise" + suf, None)
                if e is not None:
                    e.delete(0, tk.END)
                    e.insert(0, "0")
        self._sync_options_ui()
        self.calculate_change()

    def _on_remise_typed(self, mode):
        """Recopie la valeur saisie dans le champ de l'autre onglet, puis recalcule."""
        src = getattr(self, "entry_remise_gros" if mode == "gros" else "entry_remise", None)
        dst = getattr(self, "entry_remise" if mode == "gros" else "entry_remise_gros", None)
        if src is not None and dst is not None and dst.get() != src.get():
            dst.delete(0, tk.END)
            dst.insert(0, src.get())
        self.calculate_change()

    def get_remise_amount(self):
        """Montant de remise en FCFA, borné entre 0 et le total brut (une remise ne peut
        être ni négative ni supérieure au panier). Lit le champ de l'onglet actif."""
        if not self.remise_var.get():
            return 0
        try:
            raw = str(self._active('entry_remise').get() or "0").replace(",", ".").replace(" ", "")
            val = float(raw)
        except (ValueError, TypeError):
            return 0
        total_brut = sum(i['price'] * i['qty'] for i in self.cart)
        if val <= 0 or total_brut <= 0:
            return 0
        if self.remise_type.get() == "pct":
            val = min(val, 100)
            return round(total_brut * val / 100)
        return min(round(val), round(total_brut))

    # ── CRÉDIT ──────────────────────────────────────────────────
    def toggle_credit(self):
        if self.credit_var.get():
            self.load_contacts_for_combo()
            if not self._credit_values:
                messagebox.showwarning(
                    "Vente à crédit",
                    "Aucun client enregistré.\nCréez d'abord le client dans l'onglet Contacts, "
                    "puis recochez « Vente à crédit ».")
                self.credit_var.set(False)
        self._sync_options_ui()

    def load_contacts_for_combo(self):
        conn = sqlite3.connect(DB_PATH)
        rows = conn.execute("SELECT id, nom, prenom FROM contacts ORDER BY nom").fetchall()
        conn.close()
        values = [f"{r[0]}|{(r[1] or '').strip()} {(r[2] or '').strip()}".rstrip() for r in rows]
        self._credit_values = values
        # Alimenter les deux combos (Détail + Gros) s'ils existent, pour que le
        # crédit fonctionne quel que soit l'onglet utilisé pour la vente.
        for attr in ('combo_credit', 'combo_credit_gros'):
            combo = getattr(self, attr, None)
            if combo is not None:
                combo['values'] = values
                if values and self.credit_contact_var.get() not in values:
                    combo.current(0)

    # ── PARAMÈTRES : nom boutique + thermique ───────────────────
    def save_shop_name(self):
        name = self.entry_shop_name.get().strip()
        if name:
            self.set_setting('shop_name', name)
            self.lbl_shop_status.config(text="✅ Nom enregistré !")
            self.root.after(2000, lambda: self.lbl_shop_status.config(text=""))

    def save_thermo_settings(self):
        self.set_setting('thermo_width', self.thermo_width_var.get())
        self.lbl_thermo_status.config(text="✅ Paramètre enregistré !")
        self.root.after(2000, lambda: self.lbl_thermo_status.config(text=""))

    # ── SAUVEGARDE AUTOMATIQUE QUOTIDIENNE ──────────────────────
    def backup_db(self):
        try:
            import shutil
            backup_dir = os.path.join(BASE_PATH, "Backup")
            os.makedirs(backup_dir, exist_ok=True)
            today = datetime.now().strftime("%Y-%m-%d")
            backup_file = os.path.join(backup_dir, f"backup_{today}.db")
            if not os.path.exists(backup_file):
                shutil.copy2(DB_PATH, backup_file)
            # Garder seulement les 7 derniers jours
            backups = sorted([f for f in os.listdir(backup_dir) if f.startswith("backup_") and f.endswith(".db")])
            while len(backups) > 7:
                os.remove(os.path.join(backup_dir, backups.pop(0)))
            # Envoi vers Supabase Storage (Phase 5) : retenté à chaque lancement
            # tant que la sauvegarde du jour n'est pas confirmée envoyée — pour
            # ne pas rater l'envoi si Internet était coupé au moment de la création.
            if SYNC_AVAILABLE and self.get_setting('last_backup_upload', '') != today:
                threading.Thread(target=self._upload_backup_to_supabase,
                                  args=(backup_file, today), daemon=True).start()
        except:
            pass

    def _upload_backup_to_supabase(self, backup_file_path, day):
        """Envoie la sauvegarde locale complète (.db) vers Supabase Storage.
        Ne bloque jamais l'application : tourne dans son propre thread, et
        toute erreur reste silencieuse (juste journalisée) — la caisse et le
        reste de StockFlow ne dépendent jamais de cet envoi."""
        boutique_id = self.get_setting('boutique_id', '')
        if not boutique_id:
            return
        supabase_url = self.get_setting('supabase_url', SUPABASE_URL_DEFAULT).rstrip("/")
        supabase_key = self.get_setting('supabase_anon_key', SUPABASE_ANON_KEY_DEFAULT).strip()
        filename = os.path.basename(backup_file_path) + ".gz"
        object_path = f"{boutique_id}/{filename}"
        url = f"{supabase_url}/storage/v1/object/backups/{object_path}"
        try:
            with open(backup_file_path, "rb") as f:
                data = gzip.compress(f.read())
        except Exception as e:
            self._sync_log(f"ÉCHEC lecture/compression sauvegarde locale - {type(e).__name__}: {e}")
            return
        headers = {
            "apikey": supabase_key,
            "Authorization": f"Bearer {supabase_key}",
            "Content-Type": "application/gzip",
        }
        req = urllib.request.Request(url, data=data, headers=headers, method="POST")
        try:
            with urllib.request.urlopen(req, timeout=60) as resp:
                if 200 <= resp.status < 300:
                    self._mark_backup_uploaded(day)
                    self._supabase_request("/rest/v1/rpc/cleanup_old_backups",
                                            {"p_boutique_id": boutique_id, "p_keep_days": 30})
        except urllib.error.HTTPError as e:
            if e.code == 409:
                # Déjà envoyée aujourd'hui (ex: relance rapide de l'appli) : c'est réglé.
                self._mark_backup_uploaded(day)
                return
            body = ""
            try:
                body = e.read().decode("utf-8", errors="ignore")
            except Exception:
                pass
            self._sync_log(f"ÉCHEC envoi sauvegarde - HTTP {e.code} - {body[:300]}")
        except Exception as e:
            self._sync_log(f"ÉCHEC envoi sauvegarde - {type(e).__name__}: {e}")

    def _mark_backup_uploaded(self, day):
        try:
            conn = sqlite3.connect(DB_PATH)
            conn.execute("INSERT OR REPLACE INTO settings VALUES ('last_backup_upload', ?)", (day,))
            conn.commit(); conn.close()
        except Exception:
            pass

    # ── TICKET THERMIQUE ────────────────────────────────────────
    def generate_thermal_ticket(self, tid, now, items, total_brut, remise, total_net, 
                                 payment_method, recu, monnaie, credit_nom="", is_credit=False):
        width = int(self.get_setting('thermo_width', '32'))
        shop = self.get_setting('shop_name', 'Ma Boutique')
        sep = "=" * width
        sep2 = "-" * width

        def center(txt):
            return txt.center(width)

        def line(label, value):
            space = width - len(label) - len(str(value))
            if space < 1: space = 1
            return label + " " * space + str(value)

        lines = [
            sep,
            center(shop),
            sep,
            f"Ticket : #{tid}",
            f"Date   : {now}",
            sep2,
        ]
        for i in items:
            label = i['name'][:width-12]
            val = f"x{i['qty']} {i['price']*i['qty']:,.0f}"
            space = width - len(label) - len(val)
            lines.append(label + " " * max(1, space) + val)

        lines.append(sep2)
        lines.append(line("TOTAL BRUT", f"{total_brut:,.0f} {self.currency}"))
        if remise > 0:
            lines.append(line("REMISE", f"-{remise:,.0f} {self.currency}"))
        lines.append(line("TOTAL NET", f"{total_net:,.0f} {self.currency}"))
        lines.append(line("Paiement", payment_method))
        if not is_credit:
            lines.append(line("Reçu", f"{recu:,.0f} {self.currency}"))
            lines.append(line("Monnaie", f"{abs(monnaie):,.0f} {self.currency}"))
        else:
            lines.append(line("CRÉDIT", credit_nom))
        lines += [sep, center("Merci de votre visite !"), sep, ""]
        return "\n".join(lines)

    # ── ONGLET RAPPORTS ─────────────────────────────────────────
    def _build_rapports_tab(self):
        f = self.tab_rapports

        # Filtres
        filter_frame = tk.LabelFrame(f, text=" Période ", bg="#ffffff", fg="#1e293b",
                                      font=("Segoe UI", 9, "bold"), padx=14, pady=10,
                                      relief="flat", bd=1, highlightbackground="#e2e8f0", highlightthickness=1)
        filter_frame.pack(fill="x", padx=15, pady=(10,5))

        self.rapport_mode = tk.StringVar(value="jour")
        modes = [("Aujourd'hui", "jour"), ("Ce mois", "mois"), ("Intervalle", "intervalle")]
        for txt, val in modes:
            tk.Radiobutton(filter_frame, text=txt, variable=self.rapport_mode, value=val,
                           bg="#ffffff", activebackground="#ffffff", font=("Segoe UI", 10),
                           command=self.toggle_rapport_filters).pack(side="left", padx=10)

        self.interval_frame = tk.Frame(filter_frame, bg="#ffffff")
        tk.Label(self.interval_frame, text="Du :", bg="#ffffff", font=("Segoe UI", 9)).pack(side="left")
        self.entry_date_debut = tk.Entry(self.interval_frame, font=("Segoe UI", 10), width=12, justify="center",
                                          relief="flat", bd=4, highlightthickness=1,
                                          highlightbackground="#e2e8f0", highlightcolor="#4f46e5")
        self.entry_date_debut.insert(0, datetime.now().strftime("%Y-%m-%d"))
        self.entry_date_debut.pack(side="left", padx=3)
        tk.Label(self.interval_frame, text="Au :", bg="#ffffff", font=("Segoe UI", 9)).pack(side="left")
        self.entry_date_fin = tk.Entry(self.interval_frame, font=("Segoe UI", 10), width=12, justify="center",
                                        relief="flat", bd=4, highlightthickness=1,
                                        highlightbackground="#e2e8f0", highlightcolor="#4f46e5")
        self.entry_date_fin.insert(0, datetime.now().strftime("%Y-%m-%d"))
        self.entry_date_fin.pack(side="left", padx=3)

        tk.Button(filter_frame, text="🔍 Générer", bg="#4338ca", fg="white", cursor="hand2",
                  font=("Segoe UI", 10, "bold"), relief="flat", padx=10, pady=4, command=self.load_rapport).pack(side="left", padx=15)
        tk.Button(filter_frame, text="📄 Exporter TXT", bg="#0284c7", fg="white", cursor="hand2",
                  font=("Segoe UI", 10, "bold"), relief="flat", padx=10, pady=4, command=self.export_rapport_txt).pack(side="left", padx=5)
        tk.Button(filter_frame, text="📜 Historique caisse", bg="#334155", fg="white", cursor="hand2",
                  font=("Segoe UI", 10, "bold"), relief="flat", padx=10, pady=4, command=self._open_cash_history_window).pack(side="left", padx=5)
        tk.Button(filter_frame, text="🏆 Classement produits", bg="#7c3aed", fg="white", cursor="hand2",
                  font=("Segoe UI", 10, "bold"), relief="flat", padx=10, pady=4, command=self._open_product_ranking_window).pack(side="left", padx=5)
        tk.Button(filter_frame, text="📈 Évolution", bg="#0891b2", fg="white", cursor="hand2",
                  font=("Segoe UI", 10, "bold"), relief="flat", padx=10, pady=4, command=self._open_evolution_window).pack(side="left", padx=5)

        # KPIs ligne 1 : ventes
        kpi_frame = tk.Frame(f, bg="#f4f6fb")
        kpi_frame.pack(fill="x", padx=15, pady=(5,2))

        self.kpi_ca = self._kpi_card(kpi_frame, "Chiffre d'affaires (Net)", "0 FCFA", "#4338ca")
        self.kpi_ventes = self._kpi_card(kpi_frame, "Nb Ventes", "0", "#0284c7")
        self.kpi_top = self._kpi_card(kpi_frame, "Top produit", "-", "#8b5cf6")
        self.kpi_credit = self._kpi_card(kpi_frame, "Ventes à crédit", "0 FCFA", "#dc2626")

        # KPIs ligne 2 : mouvements stock + résultat
        kpi_frame2 = tk.Frame(f, bg="#f4f6fb")
        kpi_frame2.pack(fill="x", padx=15, pady=(2,5))

        self.kpi_entrees = self._kpi_card(kpi_frame2, "Coût Entrées Stock", "0 FCFA", "#059669")
        self.kpi_sorties = self._kpi_card(kpi_frame2, "Coût Sorties (pertes)", "0 FCFA", "#ea580c")
        self.kpi_remise = self._kpi_card(kpi_frame2, "Total Remises", "0 FCFA", "#d97706")
        self.kpi_resultat = self._kpi_card(kpi_frame2, "Résultat Net", "0 FCFA", "#111827")

        # ── TABLEAU PRINCIPAL FUSIONNÉ ────────────────────────────
        table_frame = tk.Frame(f, bg="#f4f6fb")
        table_frame.pack(fill="both", expand=True, padx=15, pady=5)

        cols = ("date", "ticket", "type_mvt", "article", "qte", "brut", "net", "paiement", "credit")
        self.tree_rapport = ttk.Treeview(table_frame, columns=cols, show="headings")
        headers = ("Date", "Ticket", "Type", "Détail", "Qté", "Total Brut", "Total Net", "Paiement", "Crédit")
        widths  = (110,    75,       70,      160,        45,    95,           95,         75,          80)
        for c, h, w in zip(cols, headers, widths):
            self.tree_rapport.heading(c, text=h)
            self.tree_rapport.column(c, width=w)
        self.tree_rapport.tag_configure("credit", foreground="#dc2626")
        self.tree_rapport.tag_configure("ENTRÉE", foreground="#059669")
        self.tree_rapport.tag_configure("SORTIE", foreground="#ea580c")
        self.tree_rapport.bind("<Double-1>", self._rapport_open_ticket)

        scroll_r = ttk.Scrollbar(table_frame, orient="vertical", command=self.tree_rapport.yview)
        self.tree_rapport.configure(yscroll=scroll_r.set)
        self.tree_rapport.pack(fill="both", expand=True, side="left")
        scroll_r.pack(side="right", fill="y")

        # Barre d'actions sous le tableau
        action_frame = tk.Frame(f, bg="#f4f6fb")
        action_frame.pack(fill="x", padx=15, pady=(2, 8))

        self.show_credit_only = tk.BooleanVar(value=False)
        tk.Checkbutton(action_frame, text="Ventes à crédit uniquement",
                       variable=self.show_credit_only, bg="#f4f6fb", font=("Segoe UI", 9),
                       command=self.load_rapport).pack(side="left")
        tk.Button(action_frame, text="🖨️ Imprimer ticket",
                  bg="#4f46e5", fg="white", font=("Segoe UI", 9, "bold"), relief="flat", cursor="hand2",
                  command=self.print_selected_rapport_ticket).pack(side="left", padx=10)
        tk.Button(action_frame, text="📂 Ouvrir ticket",
                  bg="#0284c7", fg="white", font=("Segoe UI", 9, "bold"), relief="flat", cursor="hand2",
                  command=self._rapport_open_ticket).pack(side="left", padx=5)
        tk.Button(action_frame, text="💰 Solder ce crédit",
                  bg="#059669", fg="white", font=("Segoe UI", 9, "bold"), relief="flat", cursor="hand2",
                  command=self.solder_credit_depuis_rapport).pack(side="left", padx=5)
    def _kpi_card(self, parent, label, value, color):
        outer = tk.Frame(parent, bg="#e2e8f0")
        outer.pack(side="left", expand=True, fill="both", padx=5)
        card = tk.Frame(outer, bg=color, padx=16, pady=12, relief="flat")
        card.pack(fill="both", expand=True, padx=1, pady=1)
        tk.Label(card, text=label, bg=color, fg="white", font=("Segoe UI", 8, "bold")).pack(anchor="w")
        lbl = tk.Label(card, text=value, bg=color, fg="white", font=("Segoe UI", 15, "bold"))
        lbl.pack(anchor="w", pady=(4, 0))
        return lbl

    def toggle_rapport_filters(self):
        if self.rapport_mode.get() == "intervalle":
            self.interval_frame.pack(side="left", padx=5)
        else:
            self.interval_frame.pack_forget()

    def _get_rapport_dates(self):
        mode = self.rapport_mode.get()
        now = datetime.now()
        if mode == "jour":
            d = now.strftime("%Y-%m-%d")
            return f"{d} 00:00:00", f"{d} 23:59:59"
        elif mode == "mois":
            d = now.strftime("%Y-%m")
            return f"{d}-01 00:00:00", f"{d}-31 23:59:59"
        else:
            debut = self.entry_date_debut.get().strip()
            fin = self.entry_date_fin.get().strip()
            return f"{debut} 00:00:00", f"{fin} 23:59:59"

    def _open_product_ranking_window(self):
        debut, fin = self._get_rapport_dates()

        win = tk.Toplevel(self.root)
        win.title("Classement produits")
        win.geometry("640x480")
        win.configure(bg="#f4f6fb")
        try:
            appliquer_icone(win)
        except Exception:
            pass

        tk.Label(win, text=f"🏆 Classement produits  ({debut[:10]} → {fin[:10]})",
                 font=("Segoe UI", 12, "bold"), bg="#f4f6fb", fg="#1e293b").pack(anchor="w", padx=15, pady=(15, 2))
        tk.Label(win, text="Clique sur un en-tête de colonne pour trier. Les produits sans aucune vente sur "
                            "cette période apparaissent aussi (utile pour repérer le stock qui ne bouge pas).",
                 font=("Segoe UI", 8), fg="#64748b", bg="#f4f6fb", wraplength=600, justify="left").pack(anchor="w", padx=15, pady=(0, 8))

        table_frame = tk.Frame(win, bg="#f4f6fb")
        table_frame.pack(fill="both", expand=True, padx=15)
        cols = ("produit", "qte", "ca", "marge")
        tree = ttk.Treeview(table_frame, columns=cols, show="headings")
        headers = {"produit": "Produit", "qte": "Qté vendue", "ca": "CA généré", "marge": "Marge estimée"}
        for c, w in zip(cols, (260, 110, 130, 130)):
            tree.column(c, width=w, anchor="w" if c == "produit" else "e")
        scroll = ttk.Scrollbar(table_frame, orient="vertical", command=tree.yview)
        tree.configure(yscroll=scroll.set)
        tree.pack(fill="both", expand=True, side="left")
        scroll.pack(side="right", fill="y")

        tk.Label(win, text="Marge estimée = CA − (quantité vendue × coût unitaire ACTUEL du produit). "
                            "Si le coût a changé depuis la vente, c'est une approximation, pas un calcul exact.",
                 font=("Segoe UI", 7), fg="#94a3b8", bg="#f4f6fb", wraplength=600, justify="left").pack(
            anchor="w", padx=15, pady=(4, 10))

        conn = sqlite3.connect(DB_PATH)
        data = conn.execute("""
            SELECT p.name,
                   COALESCE(SUM(CASE WHEN h.type='VENTE' THEN h.qty ELSE 0 END), 0) AS qte,
                   COALESCE(SUM(CASE WHEN h.type='VENTE' THEN h.total ELSE 0 END), 0) AS ca,
                   p.stock_cost
            FROM products p
            LEFT JOIN history h ON h.barcode = p.barcode AND h.date BETWEEN ? AND ?
            GROUP BY p.barcode
        """, (debut, fin)).fetchall()
        conn.close()

        rows = []
        for name, qte, ca, cost in data:
            cost = cost or 0
            marge = ca - (qte * cost)
            rows.append((name, qte, ca, marge))

        sort_state = {"col": "ca", "reverse": True}

        def _render():
            tree.delete(*tree.get_children())
            col, reverse = sort_state["col"], sort_state["reverse"]
            idx = {"produit": 0, "qte": 1, "ca": 2, "marge": 3}[col]
            for r in sorted(rows, key=lambda x: x[idx], reverse=reverse):
                name, qte, ca, marge = r
                tags = ("zero",) if qte == 0 else ()
                tree.insert("", "end", values=(
                    name, f"{qte:.1f}", f"{ca:,.0f} {self.currency}", f"{marge:,.0f} {self.currency}"
                ), tags=tags)
            tree.tag_configure("zero", foreground="#94a3b8")

        def _sort_by(col):
            if sort_state["col"] == col:
                sort_state["reverse"] = not sort_state["reverse"]
            else:
                sort_state["col"] = col
                sort_state["reverse"] = True
            _render()

        for c in cols:
            tree.heading(c, text=headers[c], command=lambda c=c: _sort_by(c))

        _render()

    # ── ÉVOLUTION (graphiques) : Canvas Tkinter fait maison, sans dépendance ──

    def _bucket_key(self, day_str, granularite):
        d = datetime.strptime(day_str, "%Y-%m-%d")
        if granularite == "jour":
            return day_str
        elif granularite == "semaine":
            monday = d - timedelta(days=d.weekday())
            return monday.strftime("%Y-%m-%d")
        else:  # mois
            return d.strftime("%Y-%m")

    def _compute_evolution_data(self, debut, fin):
        """Retourne (granularite, [(label, ca, ventes, resultat), ...]) trié par date.
        Agrège automatiquement par semaine ou par mois si la période est longue,
        pour garder un graphique lisible (évite des dizaines de points illisibles)."""
        d0 = datetime.strptime(debut[:10], "%Y-%m-%d")
        d1 = datetime.strptime(fin[:10], "%Y-%m-%d")
        span_days = max((d1 - d0).days, 1)
        granularite = "jour" if span_days <= 60 else ("semaine" if span_days <= 210 else "mois")

        conn = sqlite3.connect(DB_PATH)
        ventes_par_jour = conn.execute(
            "SELECT substr(date,1,10) AS jour, COALESCE(SUM(total_net),0), COUNT(*) "
            "FROM ticket_summary WHERE date BETWEEN ? AND ? GROUP BY jour", (debut, fin)).fetchall()
        mouv_par_jour = conn.execute(
            "SELECT substr(date,1,10) AS jour, "
            "COALESCE(SUM(CASE WHEN type='ENTRÉE' THEN cost ELSE 0 END),0), "
            "COALESCE(SUM(CASE WHEN type='SORTIE' THEN total ELSE 0 END),0) "
            "FROM history WHERE date BETWEEN ? AND ? AND type IN ('ENTRÉE','SORTIE') GROUP BY jour",
            (debut, fin)).fetchall()
        conn.close()

        buckets = {}
        for jour, ca, nb in ventes_par_jour:
            k = self._bucket_key(jour, granularite)
            b = buckets.setdefault(k, {"ca": 0, "ventes": 0, "entrees": 0, "sorties": 0})
            b["ca"] += ca
            b["ventes"] += nb
        for jour, entrees, sorties in mouv_par_jour:
            k = self._bucket_key(jour, granularite)
            b = buckets.setdefault(k, {"ca": 0, "ventes": 0, "entrees": 0, "sorties": 0})
            b["entrees"] += entrees
            b["sorties"] += sorties

        result = []
        for k in sorted(buckets.keys()):
            b = buckets[k]
            resultat = b["ca"] - b["entrees"] - b["sorties"]
            result.append((k, b["ca"], b["ventes"], resultat))
        return granularite, result

    def _draw_simple_chart(self, canvas, data, title, color, value_fmt=None):
        """Dessine un graphique en courbe simple sur un Canvas, sans dépendance externe."""
        value_fmt = value_fmt or (lambda v: f"{v:,.0f}")
        canvas.delete("all")
        w = int(canvas["width"]); h = int(canvas["height"])
        pad_l, pad_r, pad_t, pad_b = 60, 15, 22, 26
        plot_w = max(w - pad_l - pad_r, 10)
        plot_h = max(h - pad_t - pad_b, 10)
        canvas.create_text(8, 11, anchor="w", text=title, font=("Segoe UI", 9, "bold"), fill="#1e293b")
        if not data:
            canvas.create_text(w / 2, h / 2, text="Aucune donnée sur cette période",
                                fill="#94a3b8", font=("Segoe UI", 9))
            return
        labels = [d[0] for d in data]
        values = [d[1] for d in data]
        vmax = max(max(values), 0)
        vmin = min(min(values), 0)
        if vmax == vmin:
            vmax = vmin + 1
        n = len(values)

        def x_of(i):
            return pad_l + (i * (plot_w / (n - 1)) if n > 1 else plot_w / 2)

        def y_of(v):
            return pad_t + plot_h - ((v - vmin) / (vmax - vmin) * plot_h)

        canvas.create_line(pad_l, pad_t, pad_l, pad_t + plot_h, fill="#e2e8f0")
        canvas.create_line(pad_l, y_of(0), pad_l + plot_w, y_of(0), fill="#e2e8f0")
        canvas.create_text(pad_l - 6, pad_t, anchor="e", text=value_fmt(vmax), font=("Segoe UI", 7), fill="#64748b")
        canvas.create_text(pad_l - 6, pad_t + plot_h, anchor="e", text=value_fmt(vmin), font=("Segoe UI", 7), fill="#64748b")

        if n > 1:
            pts = []
            for i, v in enumerate(values):
                pts.extend([x_of(i), y_of(v)])
            canvas.create_line(*pts, fill=color, width=2)
        for i, v in enumerate(values):
            canvas.create_oval(x_of(i) - 2.5, y_of(v) - 2.5, x_of(i) + 2.5, y_of(v) + 2.5, fill=color, outline="")

        label_every = max(1, n // 7)
        for i, lbl in enumerate(labels):
            if i % label_every == 0 or i == n - 1:
                canvas.create_text(x_of(i), pad_t + plot_h + 12, text=lbl[5:] if len(lbl) > 7 else lbl,
                                    font=("Segoe UI", 7), fill="#64748b")

    def _open_evolution_window(self):
        debut, fin = self._get_rapport_dates()
        granularite, data = self._compute_evolution_data(debut, fin)

        win = tk.Toplevel(self.root)
        win.title("Évolution")
        win.geometry("760x620")
        win.configure(bg="#f4f6fb")
        try:
            appliquer_icone(win)
        except Exception:
            pass

        gran_txt = {"jour": "par jour", "semaine": "par semaine (lundi)", "mois": "par mois"}[granularite]
        tk.Label(win, text=f"📈 Évolution {gran_txt}  ({debut[:10]} → {fin[:10]})",
                 font=("Segoe UI", 12, "bold"), bg="#f4f6fb", fg="#1e293b").pack(anchor="w", padx=15, pady=(15, 2))
        if granularite != "jour":
            tk.Label(win, text="Période longue : regroupement automatique pour garder le graphique lisible.",
                     font=("Segoe UI", 8), fg="#64748b", bg="#f4f6fb").pack(anchor="w", padx=15, pady=(0, 5))

        for title, idx, color in [("Chiffre d'affaires net", 1, "#4338ca"),
                                   ("Nombre de ventes", 2, "#0284c7"),
                                   ("Résultat net", 3, "#059669")]:
            card = tk.Frame(win, bg="#ffffff", highlightbackground="#e2e8f0", highlightthickness=1)
            card.pack(fill="x", padx=15, pady=6)
            canvas = tk.Canvas(card, width=720, height=150, bg="#ffffff", highlightthickness=0)
            canvas.pack(fill="x", padx=5, pady=5)
            chart_data = [(d[0], d[idx]) for d in data]
            fmt = (lambda v: f"{v:,.0f}") if idx != 2 else (lambda v: f"{v:.0f}")
            win.after(50, lambda c=canvas, cd=chart_data, t=title, col=color, f=fmt:
                      self._draw_simple_chart(c, cd, t, col, f))

    def _get_selected_ticket_path(self):
        sel = self.tree_rapport.selection()
        if not sel:
            messagebox.showinfo("Info", "Sélectionnez une ligne dans le tableau.")
            return None
        tags = self.tree_rapport.item(sel[0])['tags']
        tid = None
        for t in tags:
            if str(t).startswith("tid_"):
                tid = str(t)[4:]
                break
        if not tid:
            messagebox.showinfo("Info", "Impossible de retrouver le ticket.")
            return None
        ticket_path = os.path.join(TICKETS_DIR, f"Ticket_{tid}.txt")
        if not os.path.exists(ticket_path):
            messagebox.showerror("Erreur", f"Fichier ticket introuvable :\n{ticket_path}")
            return None
        return ticket_path

    def _rapport_open_ticket(self, event=None):
        path = self._get_selected_ticket_path()
        if path:
            os.startfile(path)

    def print_selected_rapport_ticket(self):
        path = self._get_selected_ticket_path()
        if path:
            self.print_ticket_direct(path)

    def load_rapport(self):
        for row in self.tree_rapport.get_children():
            self.tree_rapport.delete(row)
        debut, fin = self._get_rapport_dates()
        conn = sqlite3.connect(DB_PATH)

        # Toutes les lignes de mouvement (VENTE + ENTRÉE + SORTIE)
        all_rows = conn.execute(
            "SELECT date, type, ticket_id, name, qty, total, payment_method, cost FROM history WHERE date BETWEEN ? AND ? ORDER BY date DESC",
            (debut, fin)
        ).fetchall()

        ventes_rows = [r for r in all_rows if r[1] == "VENTE"]
        entree_rows = [r for r in all_rows if r[1] == "ENTRÉE"]
        sortie_rows = [r for r in all_rows if r[1] == "SORTIE"]

        # Credits non soldés
        credits_ids = set(r[0] for r in conn.execute("SELECT ticket_id FROM credits WHERE rembourse=0").fetchall())

        # ticket_summary pour brut/net réels des ventes
        tids = list(set(r[2] for r in ventes_rows))
        summary_map = {}
        if tids:
            placeholders = ','.join('?' * len(tids))
            for s in conn.execute(f"SELECT ticket_id, total_brut, total_net FROM ticket_summary WHERE ticket_id IN ({placeholders})", tids).fetchall():
                summary_map[s[0]] = (s[1], s[2])

        conn.close()

        credit_only = self.show_credit_only.get()
        ca_net = 0; ca_brut = 0
        nb_ventes = set(); top = {}; ca_credit = 0

        # ── VENTES : une ligne par TICKET (le détail article par article est
        # déjà disponible dans Historique Stocks — pas la peine de le dupliquer ici) ──
        ticket_info = {}  # tid -> {"date", "pmt", "nb_lignes"}
        for date, type_h, tid, name, qty, total, pmt, cost in ventes_rows:
            is_credit = tid in credits_ids
            if credit_only and not is_credit:
                continue
            if tid not in ticket_info:
                ticket_info[tid] = {"date": date, "pmt": pmt, "nb_lignes": 0}
            ticket_info[tid]["nb_lignes"] += 1
            top[name] = top.get(name, 0) + total

        for tid, info in sorted(ticket_info.items(), key=lambda kv: kv[1]["date"], reverse=True):
            is_credit = tid in credits_ids
            t_brut, t_net = summary_map.get(tid, (0, 0))
            credit_label = "💳 Crédit" if is_credit else ""
            tag = ("credit",) if is_credit else ()
            nb_art = info["nb_lignes"]
            self.tree_rapport.insert("", "end", values=(
                info["date"][:16], f"#{tid[-6:]}", "Vente",
                f"{nb_art} article{'s' if nb_art > 1 else ''}", "",
                f"{t_brut:,.0f} {self.currency}",
                f"{t_net:,.0f} {self.currency}",
                info["pmt"], credit_label
            ), tags=(*tag, f"tid_{tid}"))
            ca_net += t_net
            ca_brut += t_brut
            if is_credit:
                ca_credit += t_net
            nb_ventes.add(tid)

        # ── ENTRÉES / SORTIES (mouvements de stock, masqués si filtre crédit actif) ──
        total_entrees = 0
        total_sorties_cout = 0
        if not credit_only:
            for date, type_h, tid, name, qty, total, pmt, cost in entree_rows:
                montant = cost if cost else 0
                total_entrees += montant
                self.tree_rapport.insert("", "end", values=(
                    date[:16], "-", "➕ Entrée", name, f"{qty:.1f}",
                    f"{montant:,.0f} {self.currency}", "-", "-", ""
                ), tags=("ENTRÉE",))
            for date, type_h, tid, name, qty, total, pmt, cost in sortie_rows:
                montant = cost if cost else 0
                total_sorties_cout += montant
                self.tree_rapport.insert("", "end", values=(
                    date[:16], "-", "➖ Sortie", name, f"{qty:.1f}",
                    f"{montant:,.0f} {self.currency}", "-", "-", ""
                ), tags=("SORTIE",))

        ca_remise = max(0, ca_brut - ca_net)
        resultat_net = ca_net - total_entrees - total_sorties_cout

        top_produit = max(top, key=top.get) if top else "-"
        self.kpi_ca.config(text=f"{ca_net:,.0f} {self.currency}")
        self.kpi_ventes.config(text=str(len(nb_ventes)))
        self.kpi_top.config(text=top_produit[:18] if top_produit != "-" else "-")
        self.kpi_credit.config(text=f"{ca_credit:,.0f} {self.currency}")
        self.kpi_entrees.config(text=f"{total_entrees:,.0f} {self.currency}")
        self.kpi_sorties.config(text=f"{total_sorties_cout:,.0f} {self.currency}")
        self.kpi_remise.config(text=f"{ca_remise:,.0f} {self.currency}")
        self.kpi_resultat.config(text=f"{resultat_net:,.0f} {self.currency}")
        self.kpi_resultat.master.config(bg="#059669" if resultat_net >= 0 else "#dc2626")
        self.kpi_resultat.config(bg="#059669" if resultat_net >= 0 else "#dc2626")

        # Stocker pour export
        self._ca_brut = ca_brut
        self._ca_net = ca_net
        self._ca_remise = ca_remise
        self._total_entrees = total_entrees
        self._total_sorties = total_sorties_cout
        self._resultat_net = resultat_net

    def export_rapport_txt(self):
        debut, fin = self._get_rapport_dates()
        rows = self.tree_rapport.get_children()
        if not rows:
            messagebox.showinfo("Export", "Aucune donnée à exporter.")
            return
        shop = self.get_setting('shop_name', 'Ma Boutique')
        w = 64
        sep = "=" * w
        sep2 = "-" * w

        def col(a, b, c=""):
            return f"{str(a):<26} {str(b):>17} {str(c):>17}"

        lines = [
            sep,
            f"  RAPPORT COMPLET — {shop}".center(w),
            f"  Période : {debut[:10]} → {fin[:10]}".center(w),
            sep,
            "",
            "--- MOUVEMENTS (Ventes / Entrées / Sorties) ---",
            col("Article", "Total Brut", "Total Net"),
            sep2,
        ]
        for row in rows:
            vals = self.tree_rapport.item(row)['values']
            # vals: date, ticket, type_mvt, article, qte, brut, net, paiement, credit
            type_mvt = str(vals[2])
            art = f"[{type_mvt}] {str(vals[3])[:18]}"[:30]
            lines.append(col(f"{art} x{vals[4]}", vals[5], vals[6]))

        ca_brut = getattr(self, '_ca_brut', 0)
        ca_net = getattr(self, '_ca_net', 0)
        ca_remise = getattr(self, '_ca_remise', 0)
        total_entrees = getattr(self, '_total_entrees', 0)
        total_sorties = getattr(self, '_total_sorties', 0)
        resultat_net = getattr(self, '_resultat_net', 0)

        lines += [
            sep,
            "  --- CHIFFRE D'AFFAIRES ---",
            col("TOTAL BRUT (Ventes)",  f"{ca_brut:,.0f} {self.currency}", ""),
            col("TOTAL REMISES",        f"-{ca_remise:,.0f} {self.currency}", ""),
            col("TOTAL NET (Encaissé)", "", f"{ca_net:,.0f} {self.currency}"),
            sep2,
            "  --- MOUVEMENTS DE STOCK ---",
            f"  Coût Entrées Stock   : {total_entrees:,.0f} {self.currency}",
            f"  Coût Sorties (pertes): {total_sorties:,.0f} {self.currency}",
            sep2,
            "  --- RÉSULTAT ---",
            f"  Nb Ventes            : {self.kpi_ventes.cget('text')}",
            f"  Top Produit          : {self.kpi_top.cget('text')}",
            f"  Ventes à crédit      : {self.kpi_credit.cget('text')}",
            f"  RÉSULTAT NET         : {resultat_net:,.0f} {self.currency}  ({'Bénéfice' if resultat_net >= 0 else 'Perte'})",
            sep,
        ]
        fname = os.path.join(BASE_PATH, "Rapports", f"rapport_{debut[:10]}_{fin[:10]}.txt")
        os.makedirs(os.path.join(BASE_PATH, "Rapports"), exist_ok=True)
        with open(fname, "w", encoding="utf-8") as f:
            f.write("\n".join(lines))
        if messagebox.askyesno("Export réussi", f"✅ Rapport sauvegardé !\n{fname}\n\nOuvrir le fichier ?"):
            os.startfile(fname)

    # --- LOGIQUE CAISSE ---
    def calculate_change(self, event=None):
        # CORRECTIF BUG 3 : on cible toujours les widgets de l'onglet caisse
        # actif (Détail ou Gros) au lieu des champs du Détail codés en dur.
        lbl_total = self._active('lbl_total')
        lbl_change = self._active('lbl_change')
        lbl_total_remise = self._active('lbl_total_remise')
        entry_received = self._active('entry_received')
        try:
            total_brut = sum(i['price'] * i['qty'] for i in self.cart)
            remise = self.get_remise_amount()
            total_net = max(0, total_brut - remise)
            received = float(entry_received.get() or 0)
            change = received - total_net
            lbl_total.config(text=f"{total_net:,.0f} {self.currency}")
            lbl_change.config(text=f"{change:,.0f} {self.currency}", fg="#059669" if change >= 0 else "#dc2626")
            if remise > 0:
                lbl_total_remise.config(text=f"(Remise : -{remise:,.0f} {self.currency})")
            else:
                lbl_total_remise.config(text="")
        except:
            lbl_change.config(text=f"0 {self.currency}", fg="#dc2626")

    def ask_quantity(self, title, product_name, max_qty, is_float=False, step=1.0, default=1.0):
        """Dialogue quantité custom : valeur par défaut 1, touches ↑↓, Entrée pour valider."""
        result = [None]
        win = tk.Toplevel(self.root)
        win.title(title)
        win.resizable(False, False)
        win.configure(bg="#111827")
        # Centrer et construire AVANT grab_set pour éviter fenêtre noire
        win.geometry("320x220")
        win.update_idletasks()
        # Centrer manuellement
        sw = win.winfo_screenwidth()
        sh = win.winfo_screenheight()
        x = (sw - 320) // 2
        y = (sh - 220) // 2
        win.geometry(f"320x220+{x}+{y}")

        # Header
        tk.Label(win, text=product_name, bg="#4338ca", fg="white",
                 font=("Segoe UI", 10, "bold"), pady=8, wraplength=300).pack(fill="x")

        body = tk.Frame(win, bg="#111827", padx=20, pady=10)
        body.pack(fill="both", expand=True)

        tk.Label(body, text=f"Stock disponible : {max_qty:.2f}" if is_float else f"Stock disponible : {int(max_qty)}",
                 bg="#111827", fg="#94a3b8", font=("Segoe UI", 9)).pack()

        # Champ quantité
        if default != 1.0:
            default_val = f"{default:.2f}" if is_float else str(int(default))
        else:
            default_val = "1.00" if is_float else "1"
        qty_var = tk.StringVar(value=default_val)
        frame_entry = tk.Frame(body, bg="#111827")
        frame_entry.pack(pady=8)

        btn_minus = tk.Button(frame_entry, text="▼", bg="#1f2937", fg="white",
                              font=("Segoe UI", 12, "bold"), relief="flat", width=3)
        btn_minus.pack(side="left", padx=4)

        entry = tk.Entry(frame_entry, textvariable=qty_var, font=("Segoe UI", 16, "bold"),
                         justify="center", width=8, bg="#1e293b", fg="#eef1f8",
                         insertbackground="white", relief="flat")
        entry.pack(side="left", ipady=6)

        btn_plus = tk.Button(frame_entry, text="▲", bg="#1f2937", fg="white",
                             font=("Segoe UI", 12, "bold"), relief="flat", width=3)
        btn_plus.pack(side="left", padx=4)

        lbl_err = tk.Label(body, text="", fg="#f87171", bg="#111827", font=("Segoe UI", 8))
        lbl_err.pack()

        # grab_set APRÈS que les widgets sont créés
        win.update_idletasks()
        win.grab_set()
        entry.focus_set()
        entry.select_range(0, tk.END)

        def get_val():
            try:
                return float(qty_var.get()) if is_float else int(qty_var.get())
            except:
                return None

        def set_val(v):
            if is_float:
                qty_var.set(f"{v:.2f}" if step < 1 else f"{v:.1f}")
            else:
                qty_var.set(str(int(v)))

        def increment(delta):
            v = get_val()
            if v is None: v = 1.0 if is_float else 1
            new_v = v + delta
            min_v = 0.01 if is_float else 1
            new_v = max(min_v, min(new_v, max_qty))
            set_val(new_v)
            lbl_err.config(text="")

        def valider(event=None):
            v = get_val()
            if v is None:
                lbl_err.config(text="❌ Valeur invalide")
                return
            min_v = 0.01 if is_float else 1
            if v < min_v:
                lbl_err.config(text=f"❌ Minimum : {min_v}")
                return
            if v > max_qty:
                lbl_err.config(text=f"❌ Maximum : {max_qty:.2f}" if is_float else f"❌ Maximum : {int(max_qty)}")
                return
            result[0] = v
            win.destroy()

        def on_key(event):
            if event.keysym == "Up":
                increment(step)
                return "break"
            elif event.keysym == "Down":
                increment(-step)
                return "break"
            elif event.keysym == "Return":
                valider()
                return "break"
            elif event.keysym == "Escape":
                win.destroy()
                return "break"

        btn_plus.config(command=lambda: increment(step))
        btn_minus.config(command=lambda: increment(-step))
        entry.bind("<Key>", on_key)

        tk.Button(body, text="✅ Valider", command=valider, bg="#4f46e5", fg="white",
                  font=("Segoe UI", 10, "bold"), relief="flat", pady=5).pack(fill="x")

        win.protocol("WM_DELETE_WINDOW", win.destroy)
        win.wait_window()
        return result[0]

    def _add_or_merge_cart(self, item):
        """Ajoute au panier. Si même barcode+nom existe déjà, additionne la quantité."""
        for existing in self.cart:
            if existing['barcode'] == item['barcode'] and existing['name'] == item['name']:
                existing['qty'] += item['qty']
                existing['real_qty'] += item['real_qty']
                self.update_cart_ui()
                return
        self.cart.append(item)
        self.update_cart_ui()

    def add_to_cart_logic(self, event):
        mode_actif = getattr(self, 'caisse_mode', None)
        is_gros = mode_actif and mode_actif.get() == "gros"
        if is_gros and hasattr(self, 'entry_search_gros'):
            val = self.entry_search_gros.get().strip()
            self.entry_search_gros.delete(0, tk.END)
        else:
            val = self.entry_search.get().strip()
            self.entry_search.delete(0, tk.END)
        if not val: return
        # BUG FIX : forcer la valeur en string pour ne pas perdre les zéros initiaux (ex: "0123")
        val_str = str(val)
        val_lower = val_str.lower()
        conn = sqlite3.connect(DB_PATH)
        # Recherche : code barre exact EN STRING (préserve les zéros) ou nom partiel
        res = conn.execute("SELECT * FROM products WHERE barcode=? OR LOWER(name) LIKE ?",
                          (val_str, f"%{val_lower}%")).fetchone()
        # Si pas trouvé, essayer insensible à la casse pour le code barre
        if not res:
            res = conn.execute("SELECT * FROM products WHERE LOWER(barcode)=? OR LOWER(name) LIKE ?",
                              (val_lower, f"%{val_lower}%")).fetchone()
        conn.close()

        if res:
            # (barcode, name, price, price_wholesale, stock, min_stock, stock_cost, is_bulk, ratio, unit_name)
            barcode = str(res[0])  # BUG FIX : toujours string pour préserver les zéros
            n = res[1]
            p_detail = res[2]                              # prix détail
            p_gros = res[3] if len(res) > 3 else 0        # prix gros
            s = res[4]
            m = res[5]
            bulk = res[7] if len(res) > 7 else 0
            ratio = res[8] if len(res) > 8 else 1
            unit = res[9] if len(res) > 9 else "unité"

            # Vérification du stock disponible
            if s <= 0:
                messagebox.showerror("Stock", f"❌ '{n}' est épuisé !\nStock disponible : {s:.0f} {unit}")
                return

            # Avertissement si stock faible
            if m > 0 and s < m:
                messagebox.showwarning("Stock faible", f"⚠️ Attention : Stock faible pour '{n}'\nStock actuel : {s:.0f} {unit}\nSeuil minimum : {m:.0f} {unit}")

            if bulk:
                # CORRECTIF BUG 1 : dans l'onglet Détail, on ne demande plus
                # Sac/Détail -> on ajoute directement 1 unité (vente rapide).
                # Le choix Sac/Détail ne reste que pour l'onglet Gros.
                is_gros_mode_bulk = getattr(self, 'caisse_mode', None) and self.caisse_mode.get() == "gros"
                if not is_gros_mode_bulk:
                    if 1 <= s:
                        self._add_or_merge_cart({'barcode':barcode, 'name':f"{n} ({unit})", 'price':p_detail, 'qty':1, 'real_qty':1})
                    else:
                        messagebox.showerror("Stock", f"❌ '{n}' est épuisé !")
                else:
                    mode_sac = messagebox.askyesno("Unité", f"Vendre '{n}' par :\n[OUI] = Sac ({ratio:.0f}{unit})\n[NON] = Détail ({unit})\n\nStock disponible : {s:.1f} {unit}")
                    if mode_sac:
                        p_sac = p_gros if p_gros and p_gros > 0 else p_detail
                        max_sacs = int(s // ratio)
                        if max_sacs < 1:
                            messagebox.showerror("Stock", f"Stock insuffisant pour un sac complet !\nDisponible : {s:.1f} {unit}")
                            return
                        q = self.ask_quantity(f"Vente en Sac — {n}", f"{n}  |  Prix sac : {p_sac*ratio:.0f} {self.currency}", max_sacs, is_float=False, step=1)
                        if q and (q * ratio) <= s:
                            self._add_or_merge_cart({'barcode':barcode, 'name':f"{n} (Gros/Sac)", 'price':p_sac*ratio, 'qty':q, 'real_qty':q*ratio})
                    else:
                        if 1 <= s:
                            self._add_or_merge_cart({'barcode':barcode, 'name':f"{n} ({unit})", 'price':p_detail, 'qty':1, 'real_qty':1})
                        else:
                            messagebox.showerror("Stock", f"❌ '{n}' est épuisé !")
            else:
                is_gros_mode = getattr(self, 'caisse_mode', None) and self.caisse_mode.get() == "gros"
                if is_gros_mode:
                    # Mode GROS : prix gros auto + fenêtre quantité toujours
                    p = p_gros if p_gros and p_gros > 0 else p_detail
                    label_mode = "Gros" if p_gros and p_gros > 0 else "Détail"
                    q = self.ask_quantity(f"Quantité Gros — {n}", f"{n}  |  Prix : {p:.0f} {self.currency}", int(s), is_float=False, step=1)
                    if q and q <= s:
                        self._add_or_merge_cart({'barcode':barcode, 'name':f"{n} ({label_mode})", 'price':p, 'qty':q, 'real_qty':q})
                elif p_gros and p_gros > 0:
                    # Mode DÉTAIL avec prix gros → demander Gros ou Détail
                    mode_gros = messagebox.askyesno("Type de vente", f"Vendre '{n}' en :\n[OUI] = Gros (prix : {p_gros:.0f} {self.currency})\n[NON] = Détail (prix : {p_detail:.0f} {self.currency})")
                    p = p_gros if mode_gros else p_detail
                    label_mode = "Gros" if mode_gros else "Détail"
                    q = self.ask_quantity(f"Quantité — {n}", f"{n}  |  Prix : {p:.0f} {self.currency}", int(s), is_float=False, step=1)
                    if q and q <= s:
                        self._add_or_merge_cart({'barcode':barcode, 'name':f"{n} ({label_mode})", 'price':p, 'qty':q, 'real_qty':q})
                else:
                    # Mode DÉTAIL sans prix gros → 1 unité directe
                    if s >= 1:
                        self._add_or_merge_cart({'barcode':barcode, 'name':n, 'price':p_detail, 'qty':1, 'real_qty':1})
                    else:
                        messagebox.showerror("Stock", f"❌ '{n}' est épuisé !")
            self.entry_search.delete(0, tk.END)
        else: 
            # Afficher un message plus informatif avec suggestions
            conn = sqlite3.connect(DB_PATH)
            suggestions = conn.execute("SELECT name, barcode FROM products WHERE LOWER(name) LIKE ? OR LOWER(barcode) LIKE ? LIMIT 5", 
                                      (f"%{val.lower()}%", f"%{val.lower()}%")).fetchall()
            conn.close()
            
            msg = f"Produit non trouvé : '{val}'"
            if suggestions:
                msg += "\n\nProduits similaires trouvés :\n"
                for name, code in suggestions:
                    msg += f"  • {name} (Code: {code})\n"
                msg += "\nEssayez de rechercher avec le nom ou le code complet."
            else:
                msg += "\n\nAucun produit similaire trouvé.\nVérifiez l'orthographe ou créez un nouveau produit."
            messagebox.showwarning("Produit non trouvé", msg)

    def update_cart_ui(self):
        for i in self.tree_cart.get_children(): self.tree_cart.delete(i)
        # CORRECTIF BUG 2 : tree_cart_gros n'était jamais vidé -> les lignes
        # s'empilaient (produit "ajouté 2 fois" ou plus) à chaque rafraîchissement.
        if hasattr(self, 'tree_cart_gros'):
            for i in self.tree_cart_gros.get_children(): self.tree_cart_gros.delete(i)
        total = sum(i['price'] * i['qty'] for i in self.cart)
        conn = sqlite3.connect(DB_PATH)
        
        for i in self.cart:
            # Récupérer le stock actuel
            product = conn.execute("SELECT stock, unit_name FROM products WHERE barcode=?", (str(i['barcode']).strip(),)).fetchone()
            if product:
                remaining_stock = product[0] - i['real_qty']
                unit = product[1]
                stock_display = f"{remaining_stock:.1f} {unit}" if remaining_stock >= 0 else "❌ Épuisé"
            else:
                stock_display = "N/A"
            
            vals = (i['name'], f"{i['price']:.0f}", i['qty'], f"{i['price']*i['qty']:.0f}", stock_display)
            self.tree_cart.insert("", "end", values=vals)
            if hasattr(self, 'tree_cart_gros'):
                self.tree_cart_gros.insert("", "end", values=vals)

        conn.close()
        self.lbl_total.config(text=f"{total:,.0f} {self.currency}")
        if hasattr(self, 'lbl_total_gros'):
            self.lbl_total_gros.config(text=f"{total:,.0f} {self.currency}")
        self.calculate_change()

    def process_sale(self):
        if not self.cart: return

        # FIX 1 : Agréger les quantités par barcode pour détecter la survente
        # (même article scanné plusieurs fois → somme des real_qty)
        qty_par_barcode = {}
        nom_par_barcode = {}
        for i in self.cart:
            bc = str(i['barcode']).strip()
            qty_par_barcode[bc] = qty_par_barcode.get(bc, 0) + i['real_qty']
            nom_par_barcode[bc] = i['name']

        conn = sqlite3.connect(DB_PATH)
        cur = conn.cursor()
        stock_issues = []

        for bc, qty_totale in qty_par_barcode.items():
            try:
                product = cur.execute("SELECT stock, name FROM products WHERE barcode=?", (bc,)).fetchone()
                if product:
                    if product[0] < qty_totale:
                        stock_issues.append(f"{nom_par_barcode[bc]}: Stock disponible {product[0]:.1f}, demandé {qty_totale:.1f}")
                else:
                    stock_issues.append(f"{nom_par_barcode[bc]}: Produit introuvable (code: {bc})")
            except Exception as e:
                stock_issues.append(f"Erreur vérification stock ({bc}): {e}")
        conn.close()

        if stock_issues:
            messagebox.showerror("Stock insuffisant", "❌ Certains produits n'ont plus assez de stock :\n\n" + "\n".join(stock_issues))
            return

        # FIX 2 : Ticket ID unique avec microsecondes pour éviter les collisions
        tid = datetime.now().strftime("%Y%m%d%H%M%S%f")[:18]
        now = datetime.now().strftime("%Y-%m-%d %H:%M:%S")
        payment_method = self.payment_method.get()
        payment_status = "PAID"
        total_brut = sum(i['price'] * i['qty'] for i in self.cart)
        remise = self.get_remise_amount()
        total_net = max(0, total_brut - remise)

        # Vente à crédit
        is_credit = self.credit_var.get()
        credit_nom = ""
        credit_contact_id = None
        if is_credit:
            sel = self.credit_contact_var.get()
            try:
                credit_contact_id = int(sel.split("|")[0])
                credit_nom = sel.split("|", 1)[1] if "|" in sel else sel
            except (ValueError, IndexError, AttributeError):
                messagebox.showerror("Crédit", "Veuillez sélectionner un client pour la vente à crédit.")
                return
            # Une vente à crédit n'est PAS encaissée : statut UNPAID, donc exclue du cash/virement
            # de la clôture de caisse (qui ne compte que payment_status='PAID'). Elle passe en
            # CASH/PAID quand le crédit est soldé (voir solder_credit_*).
            payment_status = "UNPAID"

        try:
            recu = float(self._active('entry_received').get() or 0)
        except:
            recu = 0
        monnaie = recu - total_net

        low_stock_warnings = []
        conn = sqlite3.connect(DB_PATH)
        try:
            cur = conn.cursor()
            # Répartir la remise proportionnellement sur chaque article
            # Répartition exacte : la dernière ligne absorbe l'écart d'arrondi, pour que
            # la somme des lignes == total_net (sinon rapports et ticket divergent).
            ratio_remise = (total_net / total_brut) if total_brut > 0 else 1
            reste_net = round(total_net)
            for idx_i, i in enumerate(self.cart):
                barcode_clean = str(i['barcode']).strip()
                if idx_i == len(self.cart) - 1:
                    total_article_net = reste_net
                else:
                    total_article_net = round(i['price'] * i['qty'] * ratio_remise, 0)
                    reste_net -= total_article_net
                cur.execute("UPDATE products SET stock = stock - ? WHERE barcode = ?", (i['real_qty'], barcode_clean))
                cur.execute("INSERT INTO history (type, barcode, name, qty, total, date, ticket_id, payment_method, payment_status) VALUES (?,?,?,?,?,?,?,?,?)",
                            ("VENTE", barcode_clean, i['name'], i['real_qty'], total_article_net, now, tid, payment_method, payment_status))
                product_info = cur.execute("SELECT stock, min_stock, unit_name FROM products WHERE barcode=?", (barcode_clean,)).fetchone()
                if product_info and product_info[1] > 0 and product_info[0] < product_info[1]:
                    low_stock_warnings.append(f"{i['name']}: Stock restant {product_info[0]:.1f} {product_info[2]} (seuil: {product_info[1]:.1f})")

            if is_credit and credit_contact_id:
                cur.execute("INSERT INTO credits (ticket_id, contact_id, contact_nom, montant, date, rembourse) VALUES (?,?,?,?,?,0)",
                            (tid, credit_contact_id, credit_nom, total_net, now))

            cur.execute("INSERT OR REPLACE INTO ticket_summary (ticket_id, total_brut, total_remise, total_net, date) VALUES (?,?,?,?,?)",
                        (tid, total_brut, remise, total_net, now))
            conn.commit()
        except Exception as e:
            conn.rollback()
            messagebox.showerror("Erreur", f"Erreur lors de l'enregistrement de la vente :\n{e}")
            return
        finally:
            conn.close()

        # SÉCURITÉ : journal d'audit des remises importantes et des ventes à crédit
        if total_brut > 0 and remise > 0 and (remise / total_brut) >= 0.20:
            self.log_audit("REMISE_IMPORTANTE", f"Ticket {tid} : -{remise:,.0f} {self.currency} sur {total_brut:,.0f} {self.currency} ({remise/total_brut*100:.0f}%)")
        if is_credit:
            self.log_audit("VENTE_A_CREDIT", f"Ticket {tid} : {total_net:,.0f} {self.currency} pour {credit_nom}")

        # Générer ticket thermique
        ticket_txt = self.generate_thermal_ticket(
            tid, now[:16], self.cart, total_brut, remise, total_net,
            payment_method, recu, monnaie, credit_nom, is_credit
        )
        ticket_path = os.path.join(TICKETS_DIR, f"Ticket_{tid}.txt")
        with open(ticket_path, "w", encoding="utf-8") as f:
            f.write(ticket_txt)

        # Réinitialiser
        self.cart = []
        self.reset_payment_state()
        self.update_cart_ui()
        self.load_inventory()
        self.load_history()
        self.load_stock_history()
        self.load_rapport()  # Rafraîchir les rapports automatiquement
        warning_msg = ""
        if low_stock_warnings:
            warning_msg = "\n\n⚠️ Stock faible :\n" + "\n".join(low_stock_warnings)

        min_ticket = float(self.get_setting('min_ticket', '2000') or '2000')
        if total_net >= min_ticket:
            if messagebox.askyesno("Vente terminée", f"✅ Vente terminée !{warning_msg}\n\n🖨️ Imprimer le ticket ?"):
                self.print_ticket_direct(ticket_path)
        else:
            messagebox.showinfo("Vente terminée", f"✅ Vente terminée !{warning_msg}")
    # --- MODIFICATION ET STOCKS ---
    def load_inventory(self, filter_text=""):
        for i in self.tree_inv.get_children(): self.tree_inv.delete(i)
        conn = sqlite3.connect(DB_PATH)
        query = "SELECT * FROM products"
        params = []
        if filter_text:
            query += " WHERE barcode LIKE ? OR name LIKE ?"
            params = [f"%{filter_text}%", f"%{filter_text}%"]
        query += " ORDER BY name"
        
        for r in conn.execute(query, params).fetchall():
            # Structure actuelle complète (10 colonnes) :
            # barcode, name, price, price_wholesale, stock, min_stock, stock_cost, is_bulk, ratio, unit_name
            if len(r) >= 10:
                barcode, name, price, price_wholesale, stock, min_stock, stock_cost, is_bulk, ratio, unit = r
            elif len(r) >= 9:
                # Ancienne structure sans stock_cost
                barcode, name, price, price_wholesale, stock, min_stock, is_bulk, ratio, unit = r[:9]
                stock_cost = 0
            elif len(r) >= 8:
                # Structure très ancienne (sans prix de gros, etc.)
                barcode, name, price, stock, min_stock, is_bulk, ratio, unit = r[:8]
                price_wholesale = 0
                stock_cost = 0
            else:
                continue  # Ligne invalide
            
            # Formatage du stock
            if is_bulk:
                stock_txt = f"{int(stock//ratio)} sacs + {stock%ratio:.1f}{unit}"
            else:
                stock_txt = f"{stock:.0f} {unit}"
            
            # Détermination du statut
            if stock <= 0:
                status = "❌ Épuisé"
                tag = "critical_stock"
            elif min_stock > 0 and stock < min_stock:
                status = "⚠️ Stock faible"
                tag = "low_stock"
            else:
                status = "✅ OK"
                tag = "normal_stock"
            
            # Formatage du seuil
            min_stock_txt = f"{min_stock:.0f} {unit}" if min_stock > 0 else "-"
            
            # S'assurer que le barcode est toujours une chaîne de caractères
            barcode_str = str(barcode)
            item = self.tree_inv.insert("", "end", values=(
                barcode_str, name, f"{price:.0f} {self.currency}", stock_txt, 
                min_stock_txt, status, unit
            ), tags=(tag,))
        conn.close()

        # CORRECTIF BUG 4 : le compteur n'était jamais mis à jour ici
        # (le seul appel existant se faisait avant même la création du label).
        if hasattr(self, 'lbl_nb_produits'):
            nb = len(self.tree_inv.get_children())
            self.lbl_nb_produits.config(text=f"📦 {nb} produit(s) affiché(s)")

    def filter_inventory(self, event=None):
        filter_text = self.entry_search_inv.get().strip()
        self.load_inventory(filter_text)
    
    def show_low_stock_only(self):
        # Réafficher tous les produits d'abord
        self.load_inventory(self.entry_search_inv.get().strip())
        # Puis masquer ceux avec stock normal
        for i in self.tree_inv.get_children():
            item = self.tree_inv.item(i)
            tags = item['tags']
            if "normal_stock" in tags:
                self.tree_inv.detach(i)
    
    def show_all_products(self):
        self.entry_search_inv.delete(0, tk.END)
        self.load_inventory()
    
    def sort_inventory(self, column):
        items = [(self.tree_inv.set(item, column), item) for item in self.tree_inv.get_children('')]
        
        # Trier selon le type de colonne
        try:
            if column in ("p", "s", "m"):  # Colonnes numériques
                items.sort(key=lambda t: float(t[0].split()[0]) if t[0] and t[0] != "-" else 0, reverse=self.inventory_sort_reverse)
            else:  # Colonnes textuelles
                items.sort(key=lambda t: t[0].lower() if t[0] else "", reverse=self.inventory_sort_reverse)
        except:
            items.sort(key=lambda t: t[0].lower() if t[0] else "", reverse=self.inventory_sort_reverse)
        
        # Réorganiser les items
        for index, (val, item) in enumerate(items):
            self.tree_inv.move(item, '', index)
        
        self.inventory_sort_reverse = not self.inventory_sort_reverse

    def add_product_win(self):
        self.product_editor(None)

    def edit_product_win(self):
        sel = self.tree_inv.selection()
        if not sel: return messagebox.showwarning("Modif", "Sélectionnez un produit")
        # Récupérer le code barre depuis la colonne "c" (index 0)
        item_values = self.tree_inv.item(sel[0])['values']
        if not item_values or len(item_values) == 0:
            messagebox.showerror("Erreur", "Impossible de récupérer les informations du produit")
            return
        # BUG FIX : Tkinter convertit "01" en entier 1 dans le treeview
        # On recherche le vrai barcode dans la DB pour récupérer les zéros initiaux
        barcode_raw = str(item_values[0]).strip()
        if not barcode_raw:
            messagebox.showerror("Erreur", "Code barre invalide")
            return
        conn = sqlite3.connect(DB_PATH)
        exists = conn.execute("SELECT barcode FROM products WHERE barcode=?", (barcode_raw,)).fetchone()
        if not exists:
            # Tkinter a tronqué un zéro initial : chercher les codes qui se terminent par ce chiffre
            like_result = conn.execute("SELECT barcode FROM products WHERE barcode LIKE ?", (f"%{barcode_raw}",)).fetchone()
            if like_result:
                barcode_raw = like_result[0]
        conn.close()
        self.product_editor(barcode_raw)

    def product_editor(self, barcode):
        if not self.require_gerant("ajouter ou modifier un produit"):
            return
        win = tk.Toplevel(self.root)
        win.title("Éditeur de Produit")
        win.resizable(False, False)
        # Structure: barcode, name, price, price_wholesale, stock, min_stock, stock_cost, is_bulk, ratio, unit_name
        data = ["", "", "0", "0", "0", "0", "0", 0, 1, "PC"]
        if barcode:
            conn = sqlite3.connect(DB_PATH)
            # S'assurer que le barcode est toujours une chaîne de caractères
            barcode_clean = str(barcode).strip()
            # Essayer d'abord avec le barcode tel quel
            result = conn.execute("SELECT * FROM products WHERE barcode=?", (barcode_clean,)).fetchone()
            # Si pas trouvé, essayer avec une recherche insensible à la casse
            if not result:
                result = conn.execute("SELECT * FROM products WHERE LOWER(barcode)=?", (barcode_clean.lower(),)).fetchone()
            # Si toujours pas trouvé, essayer de chercher par nom si le barcode ressemble à un nom
            if not result:
                result = conn.execute("SELECT * FROM products WHERE name=?", (barcode_clean,)).fetchone()
            
            if result:
                data = list(result)
                # S'assurer que le barcode dans data[0] est bien une chaîne
                data[0] = str(data[0])
            else:
                messagebox.showerror("Erreur", f"Produit non trouvé avec le code : '{barcode_clean}'\n\nVérifiez que le produit existe dans l'inventaire.")
                conn.close()
                win.destroy()
                return
            conn.close()

        # --- Champs principaux du produit ---
        ents = {}

        # Code barre
        tk.Label(win, text="Code Barre").pack()
        e_code = tk.Entry(win)
        e_code.insert(0, str(data[0]))
        e_code.pack()
        if barcode:
            # On ne permet pas de modifier le code barre d'un produit existant
            e_code.config(state="disabled")
        ents["barcode"] = e_code

        # Désignation
        tk.Label(win, text="Désignation").pack()
        e_name = tk.Entry(win)
        e_name.insert(0, str(data[1]))
        e_name.pack()
        ents["name"] = e_name

        # Champ coût du stock (pour le stock initial) – placé juste après la désignation
        cost_frame = tk.LabelFrame(win, text="Coût du Stock", padx=15, pady=10)
        cost_frame.pack(fill="x", padx=10, pady=5)
        tk.Label(cost_frame, text=f"Coût unitaire du stock ({self.currency}) :", font=("Segoe UI", 9)).pack(anchor="w")
        e_cost = tk.Entry(cost_frame, font=("Segoe UI", 11))
        # Structure: barcode[0], name[1], price[2], price_wholesale[3], stock[4], min_stock[5], stock_cost[6], is_bulk[7], ratio[8], unit_name[9]
        stock_cost_val = data[6] if len(data) > 6 else "0"
        e_cost.insert(0, str(stock_cost_val))
        e_cost.pack(fill="x", pady=5)
        tk.Label(cost_frame, text="Coût total du stock initial = quantité × coût unitaire", font=("Segoe UI", 8), fg="#64748b").pack(anchor="w")

        # Structure: barcode[0], name[1], price[2], price_wholesale[3], stock[4], min_stock[5], stock_cost[6], is_bulk[7], ratio[8], unit_name[9]
        bulk_v = tk.IntVar(value=data[7] if len(data) > 7 else 0)
        bulk_cb = tk.Checkbutton(win, text="Vendre en Gros (Sacs/Vrac)", variable=bulk_v)
        bulk_cb.pack()
        
        # Champ prix de gros (visible seulement si vente en gros est coché)
        price_wholesale_frame = tk.Frame(win)
        tk.Label(price_wholesale_frame, text="Prix de Gros :").pack(side="left")
        e_wholesale = tk.Entry(price_wholesale_frame, font=("Segoe UI", 10))
        price_wholesale_val = data[3] if len(data) > 3 else "0"
        e_wholesale.insert(0, str(price_wholesale_val))
        e_wholesale.pack(side="left", padx=5, fill="x", expand=True)
        
        def toggle_wholesale_price(*args):
            if bulk_v.get():
                price_wholesale_frame.pack(fill="x", padx=10, pady=5, after=bulk_cb)
            else:
                price_wholesale_frame.pack_forget()
        
        bulk_v.trace_add("write", toggle_wholesale_price)  # trace("w") supprimé dans Tcl/Tk 9 (Python 3.14)
        toggle_wholesale_price()  # Appel initial pour afficher/masquer selon l'état
        
        # Prix de détail
        tk.Label(win, text="Prix Détail").pack()
        e_price = tk.Entry(win)
        e_price.insert(0, str(data[2]))
        e_price.pack()
        ents["price"] = e_price

        # Stock total
        tk.Label(win, text="Stock Total (en kg/pc)").pack()
        e_stock = tk.Entry(win)
        e_stock.insert(0, str(data[4]))
        e_stock.pack()
        ents["stock"] = e_stock

        # Seuil alerte
        tk.Label(win, text="Seuil Alerte").pack()
        e_min = tk.Entry(win)
        e_min.insert(0, str(data[5]))
        e_min.pack()
        ents["min_stock"] = e_min

        # PC par Lot et unité
        tk.Label(win, text="PC par sac :").pack()
        e_r = tk.Entry(win)
        e_r.insert(0, str(data[8] if len(data) > 8 else 1))
        e_r.pack()

        tk.Label(win, text="Unité :").pack()
        e_u = tk.Entry(win)
        e_u.insert(0, data[9] if len(data) > 9 else "PC")
        e_u.pack()

        def save():
            audits_en_attente = []  # SÉCURITÉ : on reporte les log_audit après le commit
            try:
                conn = sqlite3.connect(DB_PATH)
                now = datetime.now().strftime("%Y-%m-%d %H:%M:%S")
                
                if barcode:
                    # Modification d'un produit existant
                    barcode_clean = str(barcode).strip()
                    # Structure: barcode, name, price, price_wholesale, stock, min_stock, stock_cost, is_bulk, ratio, unit_name
                    old_stock = data[4] if len(data) > 4 else 0
                    old_price = data[2] if len(data) > 2 else 0
                    new_stock = float(ents["stock"].get())
                    if abs(new_stock - (old_stock or 0)) > 0.001 and not self._stock_value_ok(
                            abs(new_stock - (old_stock or 0)), float(e_cost.get()) if e_cost.get().strip() else 0):
                        conn.close()
                        return
                    new_price = float(ents["price"].get())
                    new_name = ents["name"].get()
                    price_wholesale = float(e_wholesale.get()) if bulk_v.get() and e_wholesale.get().strip() else 0
                    stock_cost = float(e_cost.get()) if e_cost.get().strip() else 0
                    
                    conn.execute("UPDATE products SET name=?, price=?, price_wholesale=?, stock=?, min_stock=?, stock_cost=?, is_bulk=?, ratio=?, unit_name=? WHERE barcode=?",
                                 (new_name, float(ents["price"].get()), price_wholesale, new_stock, float(ents["min_stock"].get()), stock_cost, bulk_v.get(), float(e_r.get()), e_u.get(), barcode_clean))
                    
                    # SÉCURITÉ : journal d'audit si le prix change (log différé après commit)
                    try:
                        if abs(float(old_price) - new_price) > 0.001:
                            audits_en_attente.append(("MODIF_PRIX", f"{new_name} (code {barcode_clean}) : {old_price} → {new_price} {self.currency}"))
                    except (TypeError, ValueError):
                        pass

                    # Si le stock a changé, enregistrer dans l'historique
                    stock_diff = new_stock - old_stock
                    if abs(stock_diff) > 0.001:  # Éviter les ajustements infinitésimaux
                        if stock_diff > 0:
                            # Calculer le coût total de l'entrée
                            cost_total = stock_diff * stock_cost if stock_cost > 0 else 0
                            conn.execute("INSERT INTO history (type, barcode, name, qty, total, cost, date) VALUES (?,?,?,?,?,?,?)",
                                        ("ENTRÉE", barcode_clean, new_name, stock_diff, 0, cost_total, now))
                        else:
                            conn.execute("INSERT INTO history (type, barcode, name, qty, total, cost, date) VALUES (?,?,?,?,?,?,?)",
                                        ("SORTIE", barcode_clean, new_name, abs(stock_diff), 0, 0, now))
                        audits_en_attente.append(("AJUSTEMENT_STOCK_MANUEL", f"{new_name} (code {barcode_clean}) : {old_stock} → {new_stock}"))
                else:
                    # Création d'un nouveau produit
                    new_barcode = ents["barcode"].get().strip()
                    new_name = ents["name"].get()
                    new_stock = float(ents["stock"].get())
                    if new_stock > 0 and not self._stock_value_ok(
                            new_stock, float(e_cost.get()) if e_cost.get().strip() else 0):
                        conn.close()
                        return
                    
                    if not new_barcode:
                        messagebox.showerror("Erreur", "Le code barre est obligatoire")
                        conn.close()
                        return
                    
                    price_wholesale = float(e_wholesale.get()) if bulk_v.get() and e_wholesale.get().strip() else 0
                    stock_cost = float(e_cost.get()) if e_cost.get().strip() else 0
                    conn.execute(
                        "INSERT INTO products (barcode, name, price, price_wholesale, stock, min_stock, stock_cost, is_bulk, ratio, unit_name) "
                        "VALUES (?,?,?,?,?,?,?,?,?,?)",
                        (
                            new_barcode,
                            new_name,
                            float(ents["price"].get()),
                            price_wholesale,
                            new_stock,
                            float(ents["min_stock"].get()),
                            stock_cost,
                            bulk_v.get(),
                            float(e_r.get()),
                            e_u.get()
                        )
                    )
                    
                    # Si un stock initial est défini, enregistrer comme ENTRÉE dans l'historique
                    if new_stock > 0:
                        cost_total = new_stock * stock_cost if stock_cost > 0 else 0
                        conn.execute(
                            "INSERT INTO history (type, barcode, name, qty, total, cost, date) VALUES (?,?,?,?,?,?,?)",
                            ("ENTRÉE", new_barcode, new_name, new_stock, 0, cost_total, now)
                        )
                    audits_en_attente.append(("CREATION_PRODUIT", f"{new_name} (code {new_barcode}) - prix {ents['price'].get()} {self.currency}"))
                
                conn.commit()
                conn.close()
                # SÉCURITÉ : on écrit le journal d'audit seulement une fois la transaction
                # produit terminée (conn fermée) -> sinon la connexion de log_audit se
                # heurtait au verrou d'écriture de "conn" et échouait silencieusement.
                for action, detail in audits_en_attente:
                    self.log_audit(action, detail)
                self.load_inventory()
                self.load_stock_history()
                win.destroy()
            except ValueError as e:
                messagebox.showerror("Erreur", f"Erreur de saisie : {str(e)}\nVérifiez que tous les champs numériques sont corrects.")
            except Exception as e:
                messagebox.showerror("Erreur", f"Erreur lors de l'enregistrement : {str(e)}")
        tk.Button(win, text="Enregistrer", bg="green", fg="white", command=save).pack(pady=10)

    def delete_product(self):
        if not self.require_gerant("supprimer un produit"):
            return
        sel = self.tree_inv.selection()
        if not sel: return
        if messagebox.askyesno("Suppr", "Supprimer ce produit ?"):
            # BUG FIX : récupérer le vrai barcode depuis la DB (zéros initiaux)
            raw = str(self.tree_inv.item(sel[0])['values'][0]).strip()
            conn = sqlite3.connect(DB_PATH)
            real = conn.execute("SELECT barcode FROM products WHERE barcode=?", (raw,)).fetchone()
            if not real:
                real = conn.execute("SELECT barcode FROM products WHERE barcode LIKE ?", (f"%{raw}",)).fetchone()
            nom_produit = None
            if real:
                row = conn.execute("SELECT name FROM products WHERE barcode=?", (real[0],)).fetchone()
                nom_produit = row[0] if row else None
                conn.execute("DELETE FROM products WHERE barcode=?", (real[0],))
                # Suppression LOCALE réelle, mais côté serveur (autres boutiques /
                # Direction) on ARCHIVE seulement (actif=false) au lieu de supprimer :
                # ça évite un DELETE distant à sécuriser, et garde intact l'historique
                # des ventes déjà remontées pour ce produit.
                conn.execute(
                    "INSERT INTO sync_queue (table_name, row_id, action, created_at) VALUES "
                    "('products_archive', ?, 'ARCHIVE', ?)",
                    (real[0], datetime.now().strftime("%Y-%m-%d %H:%M:%S")))
            conn.commit(); conn.close(); self.load_inventory()
            if real:
                self.log_audit("SUPPRESSION_PRODUIT", f"{nom_produit} (code {real[0]})")

    def restock_item(self, event):
        sel = self.tree_inv.selection()
        if not sel: return
        item_values = self.tree_inv.item(sel[0])['values']
        # BUG FIX : récupérer le vrai barcode depuis la DB
        raw = str(item_values[0]).strip()
        conn = sqlite3.connect(DB_PATH)
        real = conn.execute("SELECT barcode FROM products WHERE barcode=?", (raw,)).fetchone()
        if not real:
            real = conn.execute("SELECT barcode FROM products WHERE barcode LIKE ?", (f"%{raw}",)).fetchone()
        conn.close()
        barcode = real[0] if real else raw
        self.adjust_stock_win(barcode)

    def adjust_stock_win(self, barcode=None):
        # Si aucun code barre fourni, récupérer la sélection
        if not barcode:
            sel = self.tree_inv.selection()
            if not sel:
                messagebox.showwarning("Ajustement", "Sélectionnez un produit dans l'inventaire")
                return
            item_values = self.tree_inv.item(sel[0])['values']
            raw = str(item_values[0]).strip()
            conn2 = sqlite3.connect(DB_PATH)
            real2 = conn2.execute("SELECT barcode FROM products WHERE barcode=?", (raw,)).fetchone()
            if not real2:
                real2 = conn2.execute("SELECT barcode FROM products WHERE barcode LIKE ?", (f"%{raw}",)).fetchone()
            conn2.close()
            barcode = real2[0] if real2 else raw
        
        # Récupérer les informations du produit
        conn = sqlite3.connect(DB_PATH)
        # Nettoyer le code barre (enlever les espaces)
        barcode_clean = str(barcode).strip() if barcode else ""
        product = conn.execute("SELECT * FROM products WHERE barcode=?", (barcode_clean,)).fetchone()
        
        # Si pas trouvé, essayer avec LOWER pour être sûr
        if not product:
            product = conn.execute("SELECT * FROM products WHERE LOWER(barcode)=?", (barcode_clean.lower(),)).fetchone()
        
        conn.close()
        
        if not product:
            messagebox.showerror("Erreur", f"Produit non trouvé avec le code : '{barcode}'\n\nVérifiez que le produit existe dans l'inventaire.")
            return
        
        # Adapter au schéma actuel de la table products (jusqu'à 10 colonnes)
        # (barcode, name, price, price_wholesale, stock, min_stock, stock_cost, is_bulk, ratio, unit_name)
        if len(product) >= 10:
            _, name, price, price_wholesale, current_stock, min_stock, stock_cost, is_bulk, ratio, unit = product
        elif len(product) >= 8:
            # Anciennes structures : on récupère au moins ce dont on a besoin
            _, name, price, current_stock, min_stock, is_bulk, ratio, unit = product[:8]
            price_wholesale = 0
            stock_cost = 0
        else:
            messagebox.showerror("Erreur", "Structure de produit invalide dans la base de données.")
            return
        
        # Créer la fenêtre d'ajustement
        APP_BG, CARD_BG, BORDER, TXT, TXT_MUTED = "#f4f6fb", "#ffffff", "#e2e8f0", "#1e293b", "#64748b"
        win = tk.Toplevel(self.root)
        win.title("Ajustement de Stock")
        win.geometry("460x620")
        win.resizable(False, True)
        win.minsize(460, 500)
        win.configure(bg=APP_BG)

        # ── Boutons fixes en BAS (packés en premier pour rester visibles) ──
        btn_frame = tk.Frame(win, pady=8, bg=APP_BG)
        btn_frame.pack(side="bottom", fill="x", padx=20)

        # ── Zone scrollable pour le contenu ──
        canvas = tk.Canvas(win, borderwidth=0, highlightthickness=0, bg=APP_BG)
        scrollbar = ttk.Scrollbar(win, orient="vertical", command=canvas.yview)
        scroll_frame = tk.Frame(canvas, bg=APP_BG)

        scroll_frame.bind(
            "<Configure>",
            lambda e: canvas.configure(scrollregion=canvas.bbox("all"))
        )
        canvas.create_window((0, 0), window=scroll_frame, anchor="nw")
        canvas.configure(yscrollcommand=scrollbar.set)
        canvas.pack(side="left", fill="both", expand=True)
        scrollbar.pack(side="right", fill="y")

        def _on_mousewheel(event):
            canvas.yview_scroll(int(-1 * (event.delta / 120)), "units")
        canvas.bind_all("<MouseWheel>", _on_mousewheel)
        win.bind("<Destroy>", lambda e: canvas.unbind_all("<MouseWheel>"))

        # Alias pour que tout le contenu aille dans scroll_frame
        content_win = scroll_frame

        def _card(title):
            card = tk.LabelFrame(content_win, text=title, padx=15, pady=10, bg=CARD_BG, fg=TXT,
                                  font=("Segoe UI", 9, "bold"), relief="flat", bd=1,
                                  highlightbackground=BORDER, highlightthickness=1)
            card.pack(fill="x", padx=20, pady=8)
            return card

        def _styled_entry(parent, **kw):
            return tk.Entry(parent, relief="flat", bd=6, highlightthickness=1,
                             highlightbackground=BORDER, highlightcolor="#4f46e5", fg=TXT, **kw)

        # Informations du produit
        info_frame = _card("Informations Produit")
        
        tk.Label(info_frame, text=f"Produit : {name}", font=("Segoe UI", 10, "bold"), bg=CARD_BG, fg=TXT).pack(anchor="w")
        tk.Label(info_frame, text=f"Code : {barcode}", bg=CARD_BG, fg=TXT_MUTED).pack(anchor="w")
        tk.Label(info_frame, text=f"Stock actuel : {current_stock:.2f} {unit}", font=("Segoe UI", 10), bg=CARD_BG, fg=TXT).pack(anchor="w", pady=(5,0))
        if min_stock > 0:
            status_color = "#dc2626" if current_stock < min_stock else "#059669"
            tk.Label(info_frame, text=f"Seuil minimum : {min_stock:.2f} {unit}", fg=status_color, bg=CARD_BG).pack(anchor="w")
            if current_stock < min_stock:
                deficit = min_stock - current_stock
                tk.Label(info_frame, text=f"⚠️ Manque : {deficit:.2f} {unit}", fg="#dc2626", bg=CARD_BG, font=("Segoe UI", 9, "bold")).pack(anchor="w")
        
        # Type d'ajustement
        adjust_frame = _card("Type d'Ajustement")
        
        adjust_type = tk.StringVar(value="ENTRÉE")
        tk.Radiobutton(adjust_frame, text="➕ Ajouter du stock (ENTRÉE)", variable=adjust_type, value="ENTRÉE", 
                      font=("Segoe UI", 10), fg="#10b981", bg=CARD_BG, activebackground=CARD_BG).pack(anchor="w", pady=5)
        tk.Radiobutton(adjust_frame, text="➖ Retirer du stock (SORTIE)", variable=adjust_type, value="SORTIE", 
                      font=("Segoe UI", 10), fg="#dc2626", bg=CARD_BG, activebackground=CARD_BG).pack(anchor="w", pady=5)
        
        # Quantité
        qty_frame = _card("Quantité")
        
        tk.Label(qty_frame, text=f"Quantité ({unit}) :", font=("Segoe UI", 9), bg=CARD_BG, fg=TXT_MUTED).pack(anchor="w")
        entry_qty = _styled_entry(qty_frame, font=("Segoe UI", 14), justify="center")
        entry_qty.pack(fill="x", pady=5)
        entry_qty.focus()
        
        # Champ coût unitaire du stock
        price_frame = _card("Coût unitaire du stock")
        
        tk.Label(price_frame, text=f"Coût unitaire du stock ({self.currency}) :", font=("Segoe UI", 9), bg=CARD_BG, fg=TXT_MUTED).pack(anchor="w")
        entry_price_unit = _styled_entry(price_frame, font=("Segoe UI", 14), justify="center")
        # Pré-remplir avec le coût unitaire du stock enregistré (stock_cost)
        entry_price_unit.insert(0, str(stock_cost) if stock_cost and stock_cost > 0 else "0")
        entry_price_unit.pack(fill="x", pady=5)
        tk.Label(price_frame, text="Ce coût est utilisé pour calculer la valeur dans les rapports (pas le prix de gros).", font=("Segoe UI", 8), fg=TXT_MUTED, bg=CARD_BG, wraplength=380).pack(anchor="w")
        
        lbl_valeur_stock = tk.Label(price_frame, text="Valeur : 0 " + self.currency, font=("Segoe UI", 9, "bold"), fg="#10b981", bg=CARD_BG)
        lbl_valeur_stock.pack(anchor="w")
        
        # Afficher le nouveau stock prévu
        lbl_new_stock = tk.Label(qty_frame, text="", font=("Segoe UI", 9), fg=TXT_MUTED, bg=CARD_BG)
        lbl_new_stock.pack(anchor="w")
        
        def update_preview(event=None):
            try:
                qty = float(entry_qty.get()) if entry_qty.get() else 0
                try:
                    prix_unit = float(entry_price_unit.get()) if entry_price_unit.get() else 0
                except:
                    prix_unit = 0
                valeur = qty * prix_unit
                if adjust_type.get() == "ENTRÉE":
                    new_stock = current_stock + qty
                    lbl_new_stock.config(text=f"Nouveau stock prévu : {new_stock:.2f} {unit}", fg="#10b981")
                    lbl_valeur_stock.config(text=f"Valeur ajoutée au stock : {valeur:,.0f} {self.currency} (coût unitaire × qté)", fg="#10b981")
                else:
                    new_stock = current_stock - qty
                    if new_stock < 0:
                        lbl_new_stock.config(text=f"⚠️ Stock négatif : {new_stock:.2f} {unit}", fg="#dc2626")
                    else:
                        lbl_new_stock.config(text=f"Nouveau stock prévu : {new_stock:.2f} {unit}", fg="#dc2626")
                    lbl_valeur_stock.config(text=f"Valeur retirée du stock : {valeur:,.0f} {self.currency} (coût unitaire × qté)", fg="#dc2626")
            except:
                lbl_new_stock.config(text="")
        
        entry_qty.bind("<KeyRelease>", update_preview)
        entry_price_unit.bind("<KeyRelease>", update_preview)
        adjust_type.trace_add("write", lambda *args: update_preview())  # idem Tcl/Tk 9
        
        # Boutons (définis en haut de la fenêtre, packés en side=bottom)
        
        def validate():
            try:
                qty = float(entry_qty.get())
                if qty <= 0:
                    messagebox.showerror("Erreur", "La quantité doit être supérieure à 0")
                    return
                
                try:
                    prix_unit = float(entry_price_unit.get()) if entry_price_unit.get().strip() else 0
                except ValueError:
                    prix_unit = 0
                
                valeur_stock = qty * prix_unit  # valeur calculée avec le prix unitaire d'achat
                if not self._stock_value_ok(qty, prix_unit):
                    return
                
                type_adj = adjust_type.get()
                conn = sqlite3.connect(DB_PATH)
                now = datetime.now().strftime("%Y-%m-%d %H:%M:%S")
                
                if type_adj == "ENTRÉE":
                    new_stock = current_stock + qty
                    # Mettre à jour le stock ET le coût unitaire du stock (stock_cost)
                    if prix_unit > 0:
                        conn.execute("UPDATE products SET stock = ?, stock_cost = ? WHERE barcode=?", (new_stock, prix_unit, barcode))
                    else:
                        conn.execute("UPDATE products SET stock = ? WHERE barcode=?", (new_stock, barcode))
                    conn.execute(
                        "INSERT INTO history (type, barcode, name, qty, total, cost, date) VALUES (?,?,?,?,?,?,?)",
                        ("ENTRÉE", barcode, name, qty, valeur_stock, valeur_stock, now)
                    )
                else:  # SORTIE
                    if qty > current_stock:
                        conn.close()
                        messagebox.showerror("Erreur", f"Stock insuffisant !\nStock disponible : {current_stock:.2f} {unit}\nQuantité demandée : {qty:.2f} {unit}")
                        return
                    new_stock = current_stock - qty
                    conn.execute("UPDATE products SET stock = ? WHERE barcode=?", (new_stock, barcode))
                    conn.execute(
                        "INSERT INTO history (type, barcode, name, qty, total, cost, date) VALUES (?,?,?,?,?,?,?)",
                        ("SORTIE", barcode, name, qty, valeur_stock, valeur_stock, now)
                    )
                
                conn.commit()
                conn.close()

                # LOG AUDIT : ajustement de stock via fenêtre dédiée
                self.log_audit(
                    "AJUSTEMENT_STOCK",
                    f"{name} (code {barcode}) : {type_adj} {qty:.2f} {unit} "
                    f"| Stock {current_stock:.2f} → {new_stock:.2f}"
                    + (f" | Coût : {prix_unit:,.0f} {self.currency}/u" if prix_unit > 0 else "")
                )

                # Vérifier si le stock est maintenant au-dessus du seuil
                if min_stock > 0:
                    if new_stock >= min_stock and current_stock < min_stock:
                        messagebox.showinfo("Stock", f"✅ Stock restauré au-dessus du seuil minimum !\nNouveau stock : {new_stock:.2f} {unit}")
                    elif new_stock < min_stock and current_stock >= min_stock:
                        messagebox.showwarning("Stock", f"⚠️ Stock maintenant en dessous du seuil minimum !\nNouveau stock : {new_stock:.2f} {unit}\nSeuil : {min_stock:.2f} {unit}")

                self.load_inventory()
                self.load_stock_history()
                valeur_msg = f"\nValeur du stock ajusté : {valeur_stock:,.0f} {self.currency}\n(Coût unitaire : {prix_unit:,.0f} {self.currency} × {qty:.2f} {unit})" if prix_unit > 0 else ""
                messagebox.showinfo("Succès", f"✅ Stock ajusté avec succès !\nNouveau stock : {new_stock:.2f} {unit}{valeur_msg}")
                win.destroy()
            except ValueError:
                messagebox.showerror("Erreur", "Veuillez entrer une quantité valide")
            except Exception as e:
                messagebox.showerror("Erreur", f"Erreur lors de l'ajustement : {str(e)}")
        
        tk.Button(btn_frame, text="✅ Valider", command=validate, bg="#059669", fg="white", relief="flat", cursor="hand2",
                 font=("Segoe UI", 11, "bold"), width=15, height=2).pack(side="left", padx=5)
        tk.Button(btn_frame, text="Annuler", command=win.destroy, bg="#64748b", fg="white", relief="flat", cursor="hand2",
                 font=("Segoe UI", 11), width=15, height=2).pack(side="left", padx=5)
        
        # Permettre la validation avec Entrée
        entry_qty.bind("<Return>", lambda e: validate())
        win.transient(self.root)
        win.grab_set()

    # --- HISTORIQUE & RAPPORTS ---
    def load_history(self):
        if not hasattr(self, 'tree_hist'):
            return  # tree_hist pas encore créé (ordre init)
        for i in self.tree_hist.get_children(): self.tree_hist.delete(i)
        conn = sqlite3.connect(DB_PATH)
        res = conn.execute("SELECT ticket_id, date, SUM(total) FROM history WHERE type='VENTE' GROUP BY ticket_id ORDER BY date DESC").fetchall()
        for r in res: self.tree_hist.insert("", "end", values=(r[0], r[1], f"{r[2]:.0f} {self.currency}"))
        conn.close()

    def load_stock_history(self, filter_type=None):
        for i in self.tree_stock_hist.get_children(): self.tree_stock_hist.delete(i)
        conn = sqlite3.connect(DB_PATH)

        query = """SELECT h.date, h.type, h.barcode, h.name, h.qty, p.unit_name, h.total, h.cost, h.ticket_id
                   FROM history h
                   LEFT JOIN products p ON h.barcode = p.barcode"""

        params = []
        if filter_type:
            query += " WHERE h.type = ?"
            params = [filter_type]

        query += " ORDER BY h.date DESC, h.id DESC LIMIT 500"

        rows = conn.execute(query, params).fetchall()

        # Récupérer brut/net par ticket pour répartir le net sur chaque article vendu
        tids = list(set(r[8] for r in rows if r[1] == "VENTE" and r[8]))
        summary_map = {}
        if tids:
            placeholders = ','.join('?' * len(tids))
            for s in conn.execute(f"SELECT ticket_id, total_brut, total_net FROM ticket_summary WHERE ticket_id IN ({placeholders})", tids).fetchall():
                summary_map[s[0]] = (s[1], s[2])

        conn.close()

        for r in rows:
            date, type_h, code, name, qty, unit, total, cost, tid = r
            unit = unit or "unité"

            try:
                date_obj = datetime.strptime(date, "%Y-%m-%d %H:%M:%S")
                date_display = date_obj.strftime("%d/%m/%Y %H:%M")
            except:
                date_display = date

            qty_display = f"{qty:.2f}"
            if type_h == "VENTE":
                # Répartir le net du ticket (après remise) proportionnellement à cette ligne
                t_brut, t_net = summary_map.get(tid, (None, None))
                if t_brut and t_brut > 0:
                    ratio = t_net / t_brut
                    cout_net_article = round(total * ratio, 0)
                    total_display = f"{cout_net_article:,.0f} {self.currency}"
                else:
                    # Pas de ticket_summary (ancienne vente) : on affiche le brut tel quel
                    total_display = f"{total:,.0f} {self.currency}" if total and total > 0 else "-"
            elif type_h == "ENTRÉE":
                total_display = f"{cost:,.0f} {self.currency}" if cost and cost > 0 else "-"
            elif type_h == "SORTIE":
                total_display = f"{cost:,.0f} {self.currency}" if cost and cost > 0 else "-"
            else:
                total_display = "-"

            type_display = {
                "ENTRÉE": "➕ ENTRÉE",
                "SORTIE": "➖ SORTIE",
                "VENTE": "💰 VENTE"
            }.get(type_h, type_h)

            self.tree_stock_hist.insert("", "end", values=(
                date_display, type_display, code or "-", name or "-",
                qty_display, unit, total_display
            ), tags=(type_h,))

        conn.close()

    def import_csv(self):
        """Importer des produits depuis un fichier CSV."""
        if not self.require_gerant("importer un fichier CSV"):
            return
        filepath = filedialog.askopenfilename(
            title="Importer un fichier CSV",
            filetypes=[("Fichiers CSV", "*.csv"), ("Tous les fichiers", "*.*")]
        )
        if not filepath:
            return

        try:
            with open(filepath, newline='', encoding='utf-8-sig') as f:
                reader = csv.DictReader(f)
                headers = [h.strip().lower() for h in reader.fieldnames or []]
                
                # Vérification des colonnes obligatoires
                required = ['barcode', 'name', 'price']
                missing = [r for r in required if r not in headers]
                if missing:
                    messagebox.showerror("Erreur CSV", 
                        f"Colonnes obligatoires manquantes : {', '.join(missing)}\n\n"
                        f"Colonnes trouvées : {', '.join(reader.fieldnames or [])}\n\n"
                        f"Colonnes attendues : barcode, name, price\n"
                        f"Colonnes optionnelles : price_wholesale, stock, min_stock, stock_cost, is_bulk, ratio, unit_name")
                    return

                conn = sqlite3.connect(DB_PATH)
                added = 0
                updated = 0
                errors = 0

                for i, row in enumerate(reader, 2):
                    try:
                        row = {k.strip().lower(): v.strip() for k, v in row.items()}
                        barcode    = str(row.get('barcode', '')).strip()
                        name       = row.get('name', '').strip()
                        price      = float(row.get('price', 0) or 0)

                        if not barcode or not name:
                            errors += 1
                            continue

                        price_w    = float(row.get('price_wholesale', 0) or 0)
                        stock      = float(row.get('stock', 0) or 0)
                        min_stock  = float(row.get('min_stock', 0) or 0)
                        stock_cost = float(row.get('stock_cost', 0) or 0)
                        is_bulk    = int(row.get('is_bulk', 0) or 0)
                        ratio      = float(row.get('ratio', 1) or 1)
                        unit_name  = row.get('unit_name', 'unité').strip() or 'unité'

                        now = datetime.now().strftime("%Y-%m-%d %H:%M:%S")
                        existing = conn.execute("SELECT barcode, stock FROM products WHERE barcode=?", (barcode,)).fetchone()
                        if existing:
                            old_stock = existing[1] or 0
                            conn.execute("""UPDATE products SET name=?, price=?, price_wholesale=?,
                                           stock=?, min_stock=?, stock_cost=?, is_bulk=?, ratio=?, unit_name=?
                                           WHERE barcode=?""",
                                         (name, price, price_w, stock, min_stock, stock_cost, is_bulk, ratio, unit_name, barcode))
                            # Enregistrer la différence de stock dans l'historique
                            stock_diff = stock - old_stock
                            if abs(stock_diff) > 0.001:
                                if stock_diff > 0:
                                    cost_total = stock_diff * stock_cost if stock_cost > 0 else 0
                                    conn.execute(
                                        "INSERT INTO history (type, barcode, name, qty, total, cost, date) VALUES (?,?,?,?,?,?,?)",
                                        ("ENTRÉE", barcode, name, stock_diff, 0, cost_total, now)
                                    )
                                else:
                                    conn.execute(
                                        "INSERT INTO history (type, barcode, name, qty, total, cost, date) VALUES (?,?,?,?,?,?,?)",
                                        ("SORTIE", barcode, name, abs(stock_diff), 0, 0, now)
                                    )
                            updated += 1
                        else:
                            conn.execute("""INSERT INTO products 
                                           (barcode, name, price, price_wholesale, stock, min_stock, stock_cost, is_bulk, ratio, unit_name)
                                           VALUES (?,?,?,?,?,?,?,?,?,?)""",
                                         (barcode, name, price, price_w, stock, min_stock, stock_cost, is_bulk, ratio, unit_name))
                            # Enregistrer le stock initial comme ENTRÉE
                            if stock > 0:
                                cost_total = stock * stock_cost if stock_cost > 0 else 0
                                conn.execute(
                                    "INSERT INTO history (type, barcode, name, qty, total, cost, date) VALUES (?,?,?,?,?,?,?)",
                                    ("ENTRÉE", barcode, name, stock, 0, cost_total, now)
                                )
                            added += 1
                    except Exception:
                        errors += 1

                conn.commit()
                conn.close()
                self.load_inventory()
                self.load_stock_history()

                msg = f"✅ Import terminé :\n\n  • {added} produit(s) ajouté(s)\n  • {updated} produit(s) mis à jour\n  • {errors} ligne(s) ignorée(s)"
                messagebox.showinfo("Import CSV", msg)
                self.log_audit("IMPORT_CSV", f"Fichier {os.path.basename(filepath)} : {added} ajouté(s), {updated} mis à jour, {errors} erreur(s)")

        except Exception as e:
            messagebox.showerror("Erreur", f"Impossible de lire le fichier :\n{e}")

    def generate_low_stock_report(self):
        conn = sqlite3.connect(DB_PATH)
        products = conn.execute("SELECT * FROM products WHERE min_stock > 0 AND stock < min_stock OR stock <= 0 ORDER BY stock ASC").fetchall()
        conn.close()
        
        if not products:
            messagebox.showinfo("Stock", "✅ Aucun produit en stock faible !")
            return
        
        date_str = datetime.now().strftime("%Y-%m-%d")
        p = os.path.join(RAPPORTS_DIR, f"Rapport_Stock_Faible_{date_str}.txt")
        
        with open(p, "w", encoding="utf-8") as f:
            f.write("="*60 + "\n")
            f.write(f"RAPPORT DE STOCK FAIBLE\n")
            f.write(f"Date : {datetime.now().strftime('%Y-%m-%d %H:%M:%S')}\n")
            f.write("="*60 + "\n\n")
            
            critical = []
            low = []
            
            for r in products:
                # Structure actuelle complète (10 colonnes) :
                # barcode, name, price, price_wholesale, stock, min_stock, stock_cost, is_bulk, ratio, unit_name
                if len(r) >= 10:
                    barcode, name, price, price_wholesale, stock, min_stock, stock_cost, is_bulk, ratio, unit = r
                elif len(r) >= 9:
                    # Ancienne structure sans stock_cost
                    barcode, name, price, price_wholesale, stock, min_stock, is_bulk, ratio, unit = r[:9]
                    stock_cost = 0
                elif len(r) >= 8:
                    # Structure très ancienne (sans prix de gros, etc.)
                    barcode, name, price, stock, min_stock, is_bulk, ratio, unit = r[:8]
                    price_wholesale = 0
                    stock_cost = 0
                else:
                    continue  # Ligne invalide
                
                if stock <= 0:
                    critical.append((name, stock, min_stock, unit, "❌ ÉPUISÉ"))
                elif min_stock > 0 and stock < min_stock:
                    low.append((name, stock, min_stock, unit, "⚠️ FAIBLE"))
            
            if critical:
                f.write("🔴 PRODUITS ÉPUISÉS :\n")
                f.write("-"*60 + "\n")
                for name, stock, min_stock, unit, status in critical:
                    f.write(f"{status} {name:<30} | Stock: {stock:.0f} {unit} | Seuil: {min_stock:.0f} {unit}\n")
                f.write("\n")
            
            if low:
                f.write("🟠 PRODUITS EN STOCK FAIBLE :\n")
                f.write("-"*60 + "\n")
                for name, stock, min_stock, unit, status in low:
                    deficit = min_stock - stock
                    f.write(f"{status} {name:<30} | Stock: {stock:.0f} {unit} | Seuil: {min_stock:.0f} {unit} | Manque: {deficit:.0f} {unit}\n")
                f.write("\n")
            
            f.write("="*60 + "\n")
            f.write(f"TOTAL PRODUITS À RÉAPPROVISIONNER : {len(products)}\n")
            f.write("="*60 + "\n")
        
        os.startfile(p)
        messagebox.showinfo("Rapport", f"Rapport généré : {len(products)} produit(s) en stock faible")
    
    def generate_full_report(self):
        m = datetime.now().strftime("%Y-%m")
        conn = sqlite3.connect(DB_PATH); logs = conn.execute("SELECT * FROM history WHERE date LIKE ?", (f"{m}%",)).fetchall()
        p = os.path.join(RAPPORTS_DIR, f"Rapport_{m}.txt")
        with open(p, "w", encoding="utf-8") as f:
            f.write(f"RAPPORT MENSUEL {m}\n" + "="*40 + "\n")
            ca = 0
            for l in logs:
                f.write(f"[{l[6]}] {l[1]:<8} | {l[3]:<15} | {l[4]:<5} | {l[5]:>8.0f}\n")
                if l[1] == "VENTE": ca += l[5]
            f.write("="*40 + f"\nTOTAL CA : {ca:,.0f} {self.currency}")
        conn.close(); os.startfile(p)

    # --- RAPPORT (Vue Mensuelle / Vue Générale) ---
    def get_report_data(self, month=None, year=None):
        """Récupère les données du rapport selon la période (month/year). Si month et year sont None = Vue Générale."""
        conn = sqlite3.connect(DB_PATH)
        
        if month is not None and year is not None:
            date_filter = f"{year}-{month:02d}%"
            date_cond = " AND date LIKE ?"
            params = [date_filter]
        else:
            date_cond = ""
            params = []
        
        # Entrées (type ENTRÉE) : détail et coût total
        q_entrees = """SELECT date, name, qty, cost FROM history WHERE type = 'ENTRÉE' """ + date_cond + " ORDER BY date ASC"
        entrees = conn.execute(q_entrees, params).fetchall()
        total_entrees = sum((e[3] or 0) for e in entrees)
        
        # Sorties / Ventes (type VENTE et SORTIE) : détail et total
        q_sorties = """SELECT date, name, qty, total, type, cost FROM history WHERE type IN ('VENTE', 'SORTIE') """ + date_cond + " ORDER BY date ASC"
        sorties = conn.execute(q_sorties, params).fetchall()
        # Chiffre d'affaires = somme des total des VENTE uniquement
        total_ventes = sum((s[3] or 0) for s in sorties if s[4] == "VENTE")
        total_sorties_display = total_ventes  # pour affichage "total sorties" = CA
        
        conn.close()
        
        return {
            "entrees": entrees,
            "sorties": sorties,
            "total_entrees": total_entrees,
            "total_sorties": total_sorties_display,
            "chiffre_affaires": total_ventes,
            "cout_entrees": total_entrees,
            "resultat_net": total_ventes - total_entrees,
        }

    def open_report_dialog(self):
        """Ouvre la fenêtre de rapport avec choix Vue Mensuelle / Vue Générale."""
        win = tk.Toplevel(self.root)
        win.title("Rapport - StockFlow")
        win.geometry("1000x700")
        win.minsize(800, 550)
        win.transient(self.root)
        
        main = tk.Frame(win, padx=15, pady=15, bg="#f4f6fb")
        main.pack(fill="both", expand=True)
        
        # --- Zone de sélection ---
        choice_frame = tk.LabelFrame(main, text="  Type de rapport  ", font=("Segoe UI", 10, "bold"), bg="#f4f6fb", padx=15, pady=10)
        choice_frame.pack(fill="x", pady=(0, 15))
        
        view_mode = tk.StringVar(value="mensuel")
        
        def on_view_change(*args):
            is_mensuel = view_mode.get() == "mensuel"
            month_combo.configure(state="readonly" if is_mensuel else "disabled")
            year_combo.configure(state="readonly" if is_mensuel else "disabled")
            refresh_report()
        
        r1 = tk.Radiobutton(choice_frame, text="Vue Mensuelle", variable=view_mode, value="mensuel", command=on_view_change, bg="#f4f6fb", font=("Segoe UI", 10))
        r1.pack(side="left", padx=(0, 25))
        
        month_label = tk.Label(choice_frame, text="Mois :", bg="#f4f6fb")
        month_label.pack(side="left", padx=(15, 5))
        month_combo = ttk.Combobox(choice_frame, values=[f"{i:02d}" for i in range(1, 13)], width=4, state="readonly")
        month_combo.set(datetime.now().strftime("%m"))
        month_combo.pack(side="left", padx=2)
        
        year_label = tk.Label(choice_frame, text="Année :", bg="#f4f6fb")
        year_label.pack(side="left", padx=(15, 5))
        year_combo = ttk.Combobox(choice_frame, values=[str(y) for y in range(datetime.now().year, datetime.now().year - 10, -1)], width=6, state="readonly")
        year_combo.set(str(datetime.now().year))
        year_combo.pack(side="left", padx=2)
        
        r2 = tk.Radiobutton(choice_frame, text="Vue Générale (tous les mois cumulés)", variable=view_mode, value="general", command=on_view_change, bg="#f4f6fb", font=("Segoe UI", 10))
        r2.pack(side="left", padx=(25, 0))
        
        # --- Zone rapport : Entrées / Sorties ---
        report_frame = tk.Frame(main, bg="#f4f6fb")
        report_frame.pack(fill="both", expand=True, pady=(0, 15))
        
        # Deux colonnes : Entrées | Sorties
        left_col = tk.Frame(report_frame, bg="#f4f6fb")
        left_col.pack(side="left", fill="both", expand=True, padx=(0, 10))
        right_col = tk.Frame(report_frame, bg="#f4f6fb")
        right_col.pack(side="left", fill="both", expand=True, padx=(10, 0))
        
        # Entrées
        tk.Label(left_col, text="Détail des Entrées", font=("Segoe UI", 10, "bold"), bg="#f4f6fb", fg="#065f46").pack(anchor="w")
        tree_entrees = ttk.Treeview(left_col, columns=("date", "nom", "qty", "montant"), show="headings", height=12)
        for col, head in [("date", "Date"), ("nom", "Désignation"), ("qty", "Qté"), ("montant", "Coût")]:
            tree_entrees.heading(col, text=head)
            tree_entrees.column(col, width=90 if col != "nom" else 180)
        tree_entrees.pack(fill="both", expand=True, pady=5)
        lbl_total_entrees = tk.Label(left_col, text="Total Entrées : 0 " + self.currency, font=("Segoe UI", 10, "bold"), bg="#f4f6fb", fg="#065f46")
        lbl_total_entrees.pack(anchor="w")
        
        # Sorties
        tk.Label(right_col, text="Détail des Sorties (Ventes)", font=("Segoe UI", 10, "bold"), bg="#f4f6fb", fg="#4338ca").pack(anchor="w")
        tree_sorties = ttk.Treeview(right_col, columns=("date", "nom", "qty", "montant", "type"), show="headings", height=12)
        for col, head in [("date", "Date"), ("nom", "Désignation"), ("qty", "Qté"), ("montant", "Montant"), ("type", "Type")]:
            tree_sorties.heading(col, text=head)
            tree_sorties.column(col, width=70 if col not in ("nom", "montant") else (180 if col == "nom" else 90))
        tree_sorties.column("type", width=60)
        tree_sorties.pack(fill="both", expand=True, pady=5)
        lbl_total_sorties = tk.Label(right_col, text="Total Sorties (CA) : 0 " + self.currency, font=("Segoe UI", 10, "bold"), bg="#f4f6fb", fg="#4338ca")
        lbl_total_sorties.pack(anchor="w")
        
        # --- Analyse de performance ---
        anal_frame = tk.LabelFrame(main, text="  Analyse de performance  ", font=("Segoe UI", 10, "bold"), bg="#eef1f8", padx=15, pady=12)
        anal_frame.pack(fill="x", pady=(0, 10))
        
        lbl_cout = tk.Label(anal_frame, text="Coût Total des Entrées : 0 " + self.currency, font=("Segoe UI", 10), bg="#eef1f8")
        lbl_cout.pack(anchor="w")
        lbl_ca = tk.Label(anal_frame, text="Chiffre d'Affaires : 0 " + self.currency, font=("Segoe UI", 10), bg="#eef1f8")
        lbl_ca.pack(anchor="w")
        lbl_net = tk.Label(anal_frame, text="Résultat Net : —", font=("Segoe UI", 11, "bold"), bg="#eef1f8")
        lbl_net.pack(anchor="w", pady=(5, 0))
        
        def refresh_report():
            for i in tree_entrees.get_children():
                tree_entrees.delete(i)
            for i in tree_sorties.get_children():
                tree_sorties.delete(i)
            
            month = None
            year = None
            if view_mode.get() == "mensuel":
                try:
                    month = int(month_combo.get())
                    year = int(year_combo.get())
                except (ValueError, TypeError):
                    month = datetime.now().month
                    year = datetime.now().year
            
            data = self.get_report_data(month=month, year=year)
            
            # Remplir Entrées
            for e in data["entrees"]:
                date_fmt = e[0][:10] if e[0] else "-"
                try:
                    date_obj = datetime.strptime(e[0], "%Y-%m-%d %H:%M:%S")
                    date_fmt = date_obj.strftime("%d/%m/%Y")
                except Exception:
                    pass
                tree_entrees.insert("", "end", values=(date_fmt, (e[1] or "-")[:40], f"{e[2]:.2f}", f"{(e[3] or 0):,.0f}"))
            
            # Remplir Sorties
            for s in data["sorties"]:
                date_fmt = s[0][:10] if s[0] else "-"
                try:
                    date_obj = datetime.strptime(s[0], "%Y-%m-%d %H:%M:%S")
                    date_fmt = date_obj.strftime("%d/%m/%Y")
                except Exception:
                    pass
                type_display = "VENTE" if s[4] == "VENTE" else "SORTIE"
                if s[4] == "VENTE":
                    montant = s[3] or 0
                else:
                    montant = s[5] or 0  # coût de la sortie manuelle
                tree_sorties.insert("", "end", values=(date_fmt, (s[1] or "-")[:40], f"{s[2]:.2f}", f"{montant:,.0f}", type_display))
            
            # Totaux
            lbl_total_entrees.config(text=f"Total Entrées : {data['total_entrees']:,.0f} {self.currency}")
            lbl_total_sorties.config(text=f"Total Sorties (CA) : {data['total_sorties']:,.0f} {self.currency}")
            
            # Analyse
            lbl_cout.config(text=f"Coût Total des Entrées : {data['cout_entrees']:,.0f} {self.currency}")
            lbl_ca.config(text=f"Chiffre d'Affaires : {data['chiffre_affaires']:,.0f} {self.currency}")
            net = data["resultat_net"]
            if net >= 0:
                lbl_net.config(text=f"Résultat Net : Bénéfice de {net:,.0f} {self.currency}", fg="#059669")
            else:
                lbl_net.config(text=f"Résultat Net : Perte de {abs(net):,.0f} {self.currency}", fg="#dc2626")
        
        month_combo.bind("<<ComboboxSelected>>", lambda e: refresh_report())
        year_combo.bind("<<ComboboxSelected>>", lambda e: refresh_report())
        
        def print_report():
            """Génère un fichier texte du rapport actuel et l'envoie à l'imprimante."""
            month = None
            year = None
            if view_mode.get() == "mensuel":
                try:
                    month = int(month_combo.get())
                    year = int(year_combo.get())
                except (ValueError, TypeError):
                    month = datetime.now().month
                    year = datetime.now().year
            
            data = self.get_report_data(month=month, year=year)
            
            if month is not None and year is not None:
                period_label = f"{year}-{month:02d}"
                title = f"RAPPORT MENSUEL - {period_label}"
            else:
                period_label = "General"
                title = "RAPPORT GÉNÉRAL (tous les mois cumulés)"
            
            lines = []
            lines.append("=" * 60)
            lines.append(f"  StockFlow - {title}")
            lines.append(f"  Généré le {datetime.now().strftime('%d/%m/%Y %H:%M')}")
            lines.append("=" * 60)
            lines.append("")
            lines.append("--- DÉTAIL DES ENTRÉES ---")
            lines.append("-" * 60)
            for e in data["entrees"]:
                date_fmt = e[0][:10] if e[0] else "-"
                try:
                    date_obj = datetime.strptime(e[0], "%Y-%m-%d %H:%M:%S")
                    date_fmt = date_obj.strftime("%d/%m/%Y")
                except Exception:
                    pass
                name = (e[1] or "-")[:50]
                lines.append(f"  {date_fmt}  |  {name:<50}  |  {e[2]:.2f}  |  {(e[3] or 0):,.0f} {self.currency}")
            lines.append("-" * 60)
            lines.append(f"  Total Entrées : {data['total_entrees']:,.0f} {self.currency}")
            lines.append("")
            lines.append("--- DÉTAIL DES SORTIES (VENTES) ---")
            lines.append("-" * 60)
            for s in data["sorties"]:
                date_fmt = s[0][:10] if s[0] else "-"
                try:
                    date_obj = datetime.strptime(s[0], "%Y-%m-%d %H:%M:%S")
                    date_fmt = date_obj.strftime("%d/%m/%Y")
                except Exception:
                    pass
                name = (s[1] or "-")[:50]
                type_display = "VENTE" if s[4] == "VENTE" else "SORTIE"
                if s[4] == "VENTE":
                    montant = s[3] or 0
                else:
                    montant = s[5] or 0  # coût de la sortie manuelle
                lines.append(f"  {date_fmt}  |  {name:<50}  |  {s[2]:.2f}  |  {montant:,.0f} {self.currency}  |  {type_display}")
            lines.append("-" * 60)
            lines.append(f"  Total Sorties (CA) : {data['total_sorties']:,.0f} {self.currency}")
            lines.append("")
            lines.append("--- ANALYSE DE PERFORMANCE ---")
            lines.append("-" * 60)
            lines.append(f"  Coût Total des Entrées : {data['cout_entrees']:,.0f} {self.currency}")
            lines.append(f"  Chiffre d'Affaires : {data['chiffre_affaires']:,.0f} {self.currency}")
            net = data["resultat_net"]
            if net >= 0:
                lines.append(f"  Résultat Net : Bénéfice de {net:,.0f} {self.currency}")
            else:
                lines.append(f"  Résultat Net : Perte de {abs(net):,.0f} {self.currency}")
            lines.append("=" * 60)
            
            filename = f"Rapport_{period_label}_{datetime.now().strftime('%Y%m%d_%H%M')}.txt"
            filepath = os.path.join(RAPPORTS_DIR, filename)
            with open(filepath, "w", encoding="utf-8") as f:
                f.write("\n".join(lines))
            
            try:
                os.startfile(filepath, "print")
                messagebox.showinfo("Impression", "Le rapport a été envoyé à l'imprimante.")
            except Exception as ex:
                messagebox.showerror("Impression", f"Impossible d'imprimer : {ex}\n\nLe rapport a été enregistré :\n{filepath}")
        
        # Premier chargement
        refresh_report()
        
        # Boutons Imprimer et Fermer
        btn_frame = tk.Frame(main, bg="#f4f6fb")
        btn_frame.pack(pady=(10, 0))
        tk.Button(btn_frame, text="🖨️ Imprimer le rapport", command=print_report, bg="#4f46e5", fg="white", font=("Segoe UI", 10, "bold"), padx=15, pady=5).pack(side="left", padx=5)
        tk.Button(btn_frame, text="Fermer", command=win.destroy, bg="#64748b", fg="white", padx=15, pady=5).pack(side="left", padx=5)

    def open_ticket_file(self, event=None):
        sel = self.tree_hist.selection()
        if not sel:
            messagebox.showwarning("Ticket", "Sélectionnez un ticket dans la liste.")
            return
        path = os.path.join(TICKETS_DIR, f"Ticket_{self.tree_hist.item(sel[0])['values'][0]}.txt")
        if os.path.exists(path):
            os.startfile(path)
        else:
            messagebox.showerror("Ticket", f"Fichier introuvable :\n{path}")

    def print_ticket_direct(self, ticket_path):
        """Imprime directement un ticket à partir de son chemin"""
        if not os.path.exists(ticket_path):
            messagebox.showerror("Impression", "Fichier de ticket introuvable.")
            return
        try:
            os.startfile(ticket_path, "print")
        except Exception as e:
            messagebox.showerror("Impression", f"Impossible d'imprimer le ticket : {e}")
    
    def print_ticket_file(self):
        sel = self.tree_hist.selection()
        if not sel:
            messagebox.showwarning("Impression", "Sélectionnez un ticket à imprimer.")
            return
        ticket_id = self.tree_hist.item(sel[0])['values'][0]
        path = os.path.join(TICKETS_DIR, f"Ticket_{ticket_id}.txt")
        self.print_ticket_direct(path)

    def get_selected_cart_index(self):
        """Retourne l'index (int) de la ligne sélectionnée dans le panier, ou None.
        CORRECTIF : regarde l'arbre du panier de l'onglet actuellement actif
        (Détail ou Gros) — auparavant on ne regardait que celui du Détail, donc
        Modifier/Supprimer ne marchaient jamais depuis l'onglet Gros."""
        tree = self._active('tree_cart')
        sel = tree.selection()
        if not sel:
            messagebox.showwarning("Panier", "Sélectionnez d'abord un article dans le panier.")
            return None
        all_items = tree.get_children()
        return list(all_items).index(sel[0])

    def edit_cart_item(self, event=None):
        """Double-clic ou bouton Modifier : change la quantité d'un article du panier."""
        idx = self.get_selected_cart_index()
        if idx is None:
            return
        item = self.cart[idx]

        # Calculer le stock max disponible (stock réel + qté déjà dans le panier)
        conn = sqlite3.connect(DB_PATH)
        product = conn.execute(
            "SELECT stock, unit_name, is_bulk FROM products WHERE barcode=?",
            (str(item['barcode']).strip(),)
        ).fetchone()
        conn.close()

        if product:
            stock_dispo = product[0] + item['real_qty']  # remettre ce qui est déjà dans le panier
            unit = product[1]
            is_bulk = product[2]
        else:
            stock_dispo = item['qty'] * 10
            unit = "unité"
            is_bulk = 0

        is_float = isinstance(item['real_qty'], float) and not item['real_qty'].is_integer()
        max_qty = stock_dispo if not is_bulk else stock_dispo
        step = 0.5 if is_float else 1

        new_qty = self.ask_quantity(
            f"Modifier — {item['name']}",
            f"{item['name']}  |  Prix : {item['price']:.0f} {self.currency}",
            max_qty,
            is_float=is_float,
            step=step,
            default=float(item['qty'])
        )

        if new_qty is not None:
            self.cart[idx]['qty'] = new_qty
            self.cart[idx]['real_qty'] = new_qty
            self.update_cart_ui()

    def remove_cart_item(self, event=None):
        """Supprime l'article sélectionné du panier."""
        idx = self.get_selected_cart_index()
        if idx is None:
            return
        nom = self.cart[idx]['name']
        if messagebox.askyesno("Supprimer", f"Retirer « {nom} » du panier ?"):
            del self.cart[idx]
            self.update_cart_ui()

    def _stock_value_ok(self, qty, unit_cost=0, parent=None):
        """Garde-fou de bon sens sur les mouvements de stock : une faute de frappe
        (ex. 1222222222222222 au lieu de 12) faussait tous les rapports et le résultat
        cumulé de la Direction. Refuse l'absurde, demande confirmation pour l'inhabituel."""
        import math
        try:
            qty = float(qty); unit_cost = float(unit_cost or 0)
        except (TypeError, ValueError):
            return False
        valeur = qty * unit_cost
        if not math.isfinite(qty) or not math.isfinite(valeur):
            messagebox.showerror("Quantité invalide", "La quantité ou le coût saisi n'est pas un nombre valide.", parent=parent)
            return False
        if abs(qty) > 1_000_000_000 or abs(valeur) > 1_000_000_000_000:
            messagebox.showerror(
                "Valeur irréaliste",
                f"Quantité : {qty:,.0f}\nValeur : {valeur:,.0f} {self.currency}\n\n"
                "Ce montant est trop grand pour être réel : probable faute de frappe.\n"
                "Corrigez la saisie.", parent=parent)
            return False
        if abs(qty) > 100_000 or abs(valeur) > 10_000_000:
            return messagebox.askyesno(
                "Confirmer une grande valeur",
                f"Quantité : {qty:,.0f}\nValeur : {valeur:,.0f} {self.currency}\n\n"
                "Cette valeur est inhabituellement élevée.\nEst-ce bien correct ?", parent=parent)
        return True

    def reset_payment_state(self):
        """CORRECTIF BUG 3 : réinitialise l'état de paiement en réutilisant les
        Variables Tk existantes (.set()) au lieu d'en recréer de nouvelles.
        Recréer les Variables cassait le lien avec les Radiobutton/Checkbutton
        déjà construits (ils restaient attachés à l'ancienne Variable), ce qui
        rendait Remise/Crédit/Paiement inopérants après le premier "Vider Panier"
        ou la première vente. Vide aussi les champs "reçu" des DEUX onglets
        (Détail et Gros)."""
        self.payment_method.set("CASH")
        self.remise_var.set(False)
        self.remise_type.set("pct")
        self.credit_var.set(False)
        self.credit_contact_var.set("")
        for attr in ('entry_received', 'entry_received_gros'):
            w = getattr(self, attr, None)
            if w is not None:
                w.delete(0, tk.END)
        for attr in ('entry_remise', 'entry_remise_gros'):
            w = getattr(self, attr, None)
            if w is not None:
                w.delete(0, tk.END)
                w.insert(0, "0")
        self._sync_options_ui()
        for attr in ('lbl_change', 'lbl_change_gros'):
            w = getattr(self, attr, None)
            if w is not None:
                w.config(text=f"0 {self.currency}")
        for attr in ('lbl_total_remise', 'lbl_total_remise_gros'):
            w = getattr(self, attr, None)
            if w is not None:
                w.config(text="")

    def clear_cart(self):
        self.cart = []
        self.reset_payment_state()
        self.update_cart_ui()

    # --- GESTION CONTACTS ---
    def load_contacts(self, filter_text=""):
        for i in self.tree_contacts.get_children(): self.tree_contacts.delete(i)
        conn = sqlite3.connect(DB_PATH)
        query = "SELECT id, nom, prenom, contact, role FROM contacts"
        params = []
        if filter_text:
            query += " WHERE nom LIKE ? OR prenom LIKE ? OR contact LIKE ? OR role LIKE ?"
            params = [f"%{filter_text}%", f"%{filter_text}%", f"%{filter_text}%", f"%{filter_text}%"]
        query += " ORDER BY nom, prenom"
        dettes = {r[0]: r[1] for r in conn.execute(
            "SELECT contact_id, SUM(montant) FROM credits WHERE rembourse=0 GROUP BY contact_id"
        ).fetchall()}
        for r in conn.execute(query, params).fetchall():
            id_contact, nom, prenom, contact, role = r
            dette = dettes.get(id_contact, 0)
            dette_label = f"{dette:,.0f} {self.currency}" if dette > 0 else ""
            tag = ("endette", str(id_contact)) if dette > 0 else (str(id_contact),)
            self.tree_contacts.insert("", "end",
                values=(nom, prenom, contact, role, dette_label), tags=tag)
        conn.close()

    def filter_contacts(self, event=None):
        filter_text = self.entry_search_contact.get().strip()
        self.load_contacts(filter_text)

    def add_contact_win(self):
        self.contact_editor(None)

    def edit_contact_win(self):
        sel = self.tree_contacts.selection()
        if not sel: return messagebox.showwarning("Modif", "Sélectionnez un contact")
        tags = self.tree_contacts.item(sel[0])['tags']
        contact_id = int([t for t in tags if str(t).isdigit()][-1])
        self.contact_editor(contact_id)

    def contact_editor(self, contact_id):
        win = tk.Toplevel(self.root)
        win.title("Éditeur de Contact")
        win.resizable(False, False)
        win.configure(bg="#f4f6fb")

        data = ["", "", "", ""]
        if contact_id:
            conn = sqlite3.connect(DB_PATH)
            result = conn.execute("SELECT nom, prenom, contact, role FROM contacts WHERE id=?", (contact_id,)).fetchone()
            if result:
                data = list(result)
            conn.close()

        CARD_BG, BORDER, TXT, PRIMARY = "#ffffff", "#e2e8f0", "#1e293b", "#4f46e5"
        form = tk.Frame(win, bg=CARD_BG, padx=24, pady=18)
        form.pack(fill="both", expand=True)

        fields = ["Nom", "Prénom", "Contact", "Rôle"]
        ents = []
        for i, f in enumerate(fields):
            tk.Label(form, text=f, font=("Segoe UI", 9, "bold"), fg=TXT, bg=CARD_BG, anchor="w").pack(fill="x", pady=(8, 2))
            e = tk.Entry(form, font=("Segoe UI", 11), relief="flat", bd=6,
                         highlightthickness=1, highlightbackground=BORDER, highlightcolor=PRIMARY, fg=TXT)
            e.insert(0, str(data[i]))
            e.pack(fill="x")
            ents.append(e)

        def save():
            try:
                conn = sqlite3.connect(DB_PATH)
                now = datetime.now().strftime("%Y-%m-%d %H:%M:%S")
                
                if contact_id:
                    conn.execute("UPDATE contacts SET nom=?, prenom=?, contact=?, role=? WHERE id=?",
                                (ents[0].get().strip(), ents[1].get().strip(), ents[2].get().strip(), ents[3].get().strip(), contact_id))
                else:
                    conn.execute("INSERT INTO contacts (nom, prenom, contact, role, date_creation) VALUES (?,?,?,?,?)",
                                (ents[0].get().strip(), ents[1].get().strip(), ents[2].get().strip(), ents[3].get().strip(), now))
                
                conn.commit()
                conn.close()
                self.load_contacts()
                win.destroy()
                messagebox.showinfo("Succès", "Contact enregistré avec succès !")
            except Exception as e:
                messagebox.showerror("Erreur", f"Erreur lors de l'enregistrement : {str(e)}")
        
        tk.Button(form, text="✅ Enregistrer", bg="#059669", fg="white", font=("Segoe UI", 11, "bold"),
                  relief="flat", cursor="hand2", pady=8, command=save).pack(fill="x", pady=(18, 6))
        tk.Button(form, text="Annuler", bg="#eef1f8", fg="#1e293b", font=("Segoe UI", 10),
                  relief="flat", cursor="hand2", command=win.destroy).pack(fill="x")


    def solder_credit_win(self):
        """Fenêtre pour solder les crédits d'un contact."""
        sel = self.tree_contacts.selection()
        if not sel:
            messagebox.showwarning("Solder", "Sélectionnez un contact dans la liste.")
            return
        tags = self.tree_contacts.item(sel[0])['tags']
        contact_id = int([t for t in tags if str(t).isdigit()][-1])

        conn = sqlite3.connect(DB_PATH)
        credits = conn.execute(
            "SELECT id, ticket_id, montant, date FROM credits WHERE contact_id=? AND rembourse=0 ORDER BY date",
            (contact_id,)
        ).fetchall()
        contact_info = conn.execute("SELECT nom, prenom FROM contacts WHERE id=?", (contact_id,)).fetchone()
        conn.close()

        if not credits:
            messagebox.showinfo("Solder", "Ce contact n'a aucun crédit en cours.")
            return

        nom_contact = f"{contact_info[0]} {contact_info[1]}" if contact_info else "Inconnu"
        total_du = sum(c[2] for c in credits)

        win = tk.Toplevel(self.root)
        win.title(f"Solder les crédits — {nom_contact}")
        win.geometry("560x480")
        win.resizable(False, False)

        tk.Label(win, text=f"💳 Crédits en cours — {nom_contact}",
                 font=("Segoe UI", 12, "bold"), fg="#4338ca").pack(pady=(15, 5))
        tk.Label(win, text=f"Total dû : {total_du:,.0f} {self.currency}",
                 font=("Segoe UI", 11), fg="#dc2626").pack(pady=(0, 10))

        frame_list = tk.Frame(win, bd=1, relief="sunken")
        frame_list.pack(fill="both", expand=True, padx=15, pady=5)

        tree = ttk.Treeview(frame_list, columns=("sel","ticket","date","montant"), show="headings", height=10)
        tree.heading("sel", text="✔")
        tree.heading("ticket", text="Ticket")
        tree.heading("date", text="Date")
        tree.heading("montant", text="Montant")
        tree.column("sel", width=30, anchor="center")
        tree.column("ticket", width=120)
        tree.column("date", width=140)
        tree.column("montant", width=130, anchor="e")
        tree.pack(fill="both", expand=True)

        check_vars = {}
        for cid, tid, montant, date in credits:
            tree.insert("", "end", iid=str(cid),
                        values=("☑", f"#{tid[-6:]}", date[:16], f"{montant:,.0f} {self.currency}"))
            check_vars[str(cid)] = True

        lbl_sel = tk.Label(win, text=f"Sélection : {total_du:,.0f} {self.currency}",
                           font=("Segoe UI", 10), fg="#059669")
        lbl_sel.pack()

        credits_dict = {str(c[0]): c[2] for c in credits}

        def toggle(event):
            item = tree.identify_row(event.y)
            if not item: return
            check_vars[item] = not check_vars.get(item, True)
            vals = list(tree.item(item)["values"])
            vals[0] = "☑" if check_vars[item] else "☐"
            tree.item(item, values=vals)
            total_sel = sum(credits_dict[k] for k, v in check_vars.items() if v)
            lbl_sel.config(text=f"Sélection : {total_sel:,.0f} {self.currency}")

        tree.bind("<ButtonRelease-1>", toggle)

        def confirmer():
            ids_a_solder = [int(k) for k, v in check_vars.items() if v]
            if not ids_a_solder:
                messagebox.showwarning("Solder", "Aucun crédit sélectionné.")
                return
            total_sel = sum(credits_dict[str(i)] for i in ids_a_solder)
            nb = len(ids_a_solder)
            if not messagebox.askyesno("Confirmer",
                f"Solder {nb} crédit(s) pour\n{total_sel:,.0f} {self.currency} ?\n\nAction irréversible."):
                return
            now = datetime.now().strftime("%Y-%m-%d %H:%M:%S")
            conn2 = sqlite3.connect(DB_PATH)
            conn2.execute(
                f"UPDATE credits SET rembourse=1 WHERE id IN ({','.join('?'*nb)})",
                ids_a_solder
            )
            conn2.execute(
                "INSERT INTO history (type, barcode, name, qty, total, cost, date) VALUES (?,?,?,?,?,?,?)",
                ("SOLDE CRÉDIT", "", nom_contact, nb, total_sel, 0, now)
            )
            # Mettre à jour payment_method et régénérer les tickets pour chaque crédit soldé
            width = int(self.get_setting('thermo_width', '32'))
            def line_ticket(label, value):
                space = width - len(label) - len(str(value))
                if space < 1: space = 1
                return label + " " * space + str(value)
            for cid_sol in ids_a_solder:
                cid_str = str(cid_sol)
                # Récupérer le ticket_id pour ce crédit
                row = conn2.execute("SELECT ticket_id, montant FROM credits WHERE id=?", (cid_sol,)).fetchone()
                if row:
                    ticket_id_sol, montant_sol = row
                    conn2.execute(
                        "UPDATE history SET payment_method='CASH', payment_status='PAID' WHERE ticket_id=?",
                        (ticket_id_sol,)
                    )
                    # Régénérer le fichier ticket
                    ticket_path = os.path.join(TICKETS_DIR, f"Ticket_{ticket_id_sol}.txt")
                    if os.path.exists(ticket_path):
                        with open(ticket_path, "r", encoding="utf-8") as f:
                            content = f.read()
                        recu_line    = line_ticket("Reçu",    f"{montant_sol:,.0f} {self.currency}")
                        monnaie_line = line_ticket("Monnaie", f"0 {self.currency}")
                        solde_note   = f"[Soldé le {now[:10]}]"
                        new_lines = []
                        for line in content.split("\n"):
                            if line.strip().startswith("CRÉDIT"):
                                new_lines.append(recu_line)
                                new_lines.append(monnaie_line)
                                new_lines.append(solde_note)
                            else:
                                new_lines.append(line)
                        with open(ticket_path, "w", encoding="utf-8") as f:
                            f.write("\n".join(new_lines))
            conn2.commit()
            conn2.close()
            messagebox.showinfo("Succès", f"✅ {nb} crédit(s) soldé(s)\n{total_sel:,.0f} {self.currency} encaissé(s)")
            self.load_contacts()
            self.load_rapport()
            win.destroy()
            self.log_audit("SOLDE_CREDIT", f"{nom_contact} : {nb} crédit(s), {total_sel:,.0f} {self.currency}")

        btn_frame = tk.Frame(win)
        btn_frame.pack(pady=10)
        tk.Button(btn_frame, text="✅ Confirmer le solde", command=confirmer,
                  bg="#059669", fg="white", font=("Segoe UI", 11, "bold"), padx=12, pady=6).pack(side="left", padx=8)
        tk.Button(btn_frame, text="Annuler", command=win.destroy,
                  bg="#64748b", fg="white", font=("Segoe UI", 10), padx=10, pady=6).pack(side="left")

    def solder_credit_depuis_rapport(self):
        """Solder le crédit du ticket sélectionné dans l'onglet Rapport."""
        sel = self.tree_rapport.selection()
        if not sel:
            messagebox.showinfo("Info", "Sélectionnez une ligne de crédit dans le tableau.")
            return
        tags = self.tree_rapport.item(sel[0])['tags']
        tid = None
        for t in tags:
            if str(t).startswith("tid_"):
                tid = str(t)[4:]
                break
        if not tid:
            messagebox.showinfo("Info", "Impossible de retrouver le ticket.")
            return

        conn = sqlite3.connect(DB_PATH)
        credit = conn.execute(
            "SELECT id, contact_id, contact_nom, montant FROM credits WHERE ticket_id=? AND rembourse=0",
            (tid,)
        ).fetchone()
        conn.close()

        if not credit:
            messagebox.showinfo("Crédit", "Ce ticket n'a pas de crédit en cours (déjà soldé ou paiement comptant).")
            return

        cid, contact_id, contact_nom, montant = credit
        if not messagebox.askyesno("Solder le crédit",
                f"Solder le crédit de {contact_nom} ?\n\n"
                f"Ticket : #{tid[-6:]}\n"
                f"Montant : {montant:,.0f} {self.currency}\n\n"
                f"Le ticket sera mis à jour comme paiement CASH."):
            return

        now = datetime.now().strftime("%Y-%m-%d %H:%M:%S")
        conn = sqlite3.connect(DB_PATH)
        # 1. Marquer le crédit comme remboursé
        conn.execute("UPDATE credits SET rembourse=1 WHERE id=?", (cid,))
        # 2. Mettre à jour payment_method dans history pour ce ticket → CASH
        conn.execute("UPDATE history SET payment_method='CASH', payment_status='PAID' WHERE ticket_id=?", (tid,))
        # 3. Enregistrer dans l'historique
        conn.execute(
            "INSERT INTO history (type, barcode, name, qty, total, cost, date) VALUES (?,?,?,?,?,?,?)",
            ("SOLDE CRÉDIT", "", contact_nom, 1, montant, 0, now)
        )
        conn.commit()

        # 4. Régénérer le fichier ticket en remplaçant CRÉDIT par Reçu/Monnaie
        ticket_path = os.path.join(TICKETS_DIR, f"Ticket_{tid}.txt")
        if os.path.exists(ticket_path):
            with open(ticket_path, "r", encoding="utf-8") as f:
                content = f.read()
            # Remplacer la ligne CRÉDIT par Reçu + Monnaie (reçu = montant exact, monnaie = 0)
            width = int(self.get_setting('thermo_width', '32'))
            def line_ticket(label, value):
                space = width - len(label) - len(str(value))
                if space < 1: space = 1
                return label + " " * space + str(value)
            recu_line  = line_ticket("Reçu",    f"{montant:,.0f} {self.currency}")
            monnaie_line = line_ticket("Monnaie", f"0 {self.currency}")
            solde_note = f"[Soldé le {now[:10]}]"
            # Remplacer la ligne qui contient "CRÉDIT" par les nouvelles lignes
            new_lines = []
            for line in content.split("\n"):
                if line.strip().startswith("CRÉDIT"):
                    new_lines.append(recu_line)
                    new_lines.append(monnaie_line)
                    new_lines.append(solde_note)
                else:
                    new_lines.append(line)
            with open(ticket_path, "w", encoding="utf-8") as f:
                f.write("\n".join(new_lines))

        conn.close()
        messagebox.showinfo("Succès", f"✅ Crédit soldé !\n{montant:,.0f} {self.currency} encaissé.\nTicket mis à jour.")
        self.load_contacts()
        self.load_rapport()

    def delete_contact(self):
        if not self.require_gerant("supprimer un contact"):
            return
        sel = self.tree_contacts.selection()
        if not sel: return
        tags = self.tree_contacts.item(sel[0])['tags']
        contact_id = int([t for t in tags if str(t).isdigit()][-1])

        # FIX 4 : vérifier si le contact a des crédits non soldés avant suppression
        conn = sqlite3.connect(DB_PATH)
        try:
            credits_ouverts = conn.execute(
                "SELECT COUNT(*), SUM(montant) FROM credits WHERE contact_id=? AND rembourse=0",
                (contact_id,)
            ).fetchone()
            nb_credits = credits_ouverts[0] or 0
            montant_credits = credits_ouverts[1] or 0
        except Exception as e:
            print(f"Erreur vérification crédits: {e}")
            nb_credits = 0
            montant_credits = 0
        finally:
            conn.close()

        if nb_credits > 0:
            confirm = messagebox.askyesno(
                "⚠️ Crédit en cours",
                f"Ce contact a {nb_credits} crédit(s) non soldé(s) "
                f"pour un total de {montant_credits:,.0f} {self.currency}.\n\n"
                f"Supprimer quand même ce contact ?\n"
                f"(Les crédits resteront en base mais sans contact associé)"
            )
            if not confirm:
                return
        else:
            if not messagebox.askyesno("Supprimer", "Supprimer ce contact ?"):
                return

        conn = sqlite3.connect(DB_PATH)
        try:
            row = conn.execute("SELECT nom, prenom FROM contacts WHERE id=?", (contact_id,)).fetchone()
            conn.execute("DELETE FROM contacts WHERE id=?", (contact_id,))
            conn.commit()
        except Exception as e:
            messagebox.showerror("Erreur", f"Impossible de supprimer le contact :\n{e}")
        finally:
            conn.close()
        self.load_contacts()
        if row:
            self.log_audit("SUPPRESSION_CONTACT", f"{row[0]} {row[1]}")

    # --- GESTION PARAMÈTRES ---
    def update_currency(self):
        new_currency = self.currency_var.get()
        self.set_setting('currency', new_currency)
        self.currency = new_currency
        self.update_cart_ui()
        self.load_inventory()
        messagebox.showinfo("Paramètres", f"Devise mise à jour : {new_currency}")

    def save_min_ticket(self):
        try:
            val = float(self.entry_min_ticket.get().strip().replace(" ", "").replace(",", "."))
            if val < 0:
                raise ValueError
            self.set_setting('min_ticket', str(int(val)))
            self.lbl_min_ticket_status.config(text=f"✅ Enregistré : {int(val):,} {self.currency}", fg="#059669")
            self.root.after(3000, lambda: self.lbl_min_ticket_status.config(text=""))
        except ValueError:
            self.lbl_min_ticket_status.config(text="❌ Valeur invalide (entrez un nombre positif)", fg="#dc2626")


# ═══════════════════════════════════════════════════════════════
# SYSTÈME DE LICENCE FINAL (COMPOSITE, ANTI-TRICHE SQLITE & ALERTES)
# ═══════════════════════════════════════════════════════════════
if __name__ == "__main__":
    import ctypes
    import hashlib
    import uuid
    import platform
    import sqlite3
    from datetime import datetime

    SECRET = "STOCKFLOW_SECRET_2024_BF"

    def get_machine_id():
        try:
            mac = uuid.getnode()
            hostname = platform.node()
            raw = f"{mac}-{hostname}-{SECRET}"
            machine_hash = hashlib.sha256(raw.encode()).hexdigest()[:16].upper()
            return f"{machine_hash[0:4]}-{machine_hash[4:8]}-{machine_hash[8:12]}-{machine_hash[12:16]}"
        except:
            return "ERREUR-ID"

    def extraire_et_verifier(cle_saisie, machine_id):
        """Décode la date au début de la clé et vérifie la signature SHA-256."""
        try:
            parties = cle_saisie.split("-")
            if len(parties) < 2: 
                return False, "Format de clé invalide.", None
            
            date_exp_str = parties[0]
            signature_saisie = "-".join(parties[1:])
            
            # Recalcul de validation de sécurité
            raw = f"{machine_id}-{date_exp_str}-{SECRET}-VALIDE"
            h = hashlib.sha256(raw.encode()).hexdigest()[:15].upper()
            signature_attendue = f"{h[0:5]}-{h[5:10]}-{h[10:15]}"
            
            if signature_saisie != signature_attendue:
                return False, "Clé invalide pour cette machine.", None
                
            date_exp = datetime.strptime(date_exp_str, "%Y%m%d")
            return True, "Ok", date_exp
        except:
            return False, "Erreur lors du traitement de la clé.", None

    def verifier_antidate_sqlite():
        """Sécurité Option 2 : Enregistre le temps dans la BDD pour bloquer le recul de l'horloge."""
        maintenant = datetime.now()
        timestamp_actuel = maintenant.timestamp()
        
        try:
            conn = sqlite3.connect(DB_PATH)
            cursor = conn.cursor()
            
            # Crée la table de sécurité si inexistante
            cursor.execute("""
                CREATE TABLE IF NOT EXISTS system_config (
                    cle TEXT PRIMARY KEY,
                    valeur TEXT
                )
            """)
            
            cursor.execute("SELECT valeur FROM system_config WHERE cle = 'last_exec'")
            row = cursor.fetchone()
            
            if row:
                timestamp_stocke = float(row[0])
                date_derniere_fois = datetime.fromtimestamp(timestamp_stocke)
                
                # TRICHE DÉTECTÉE : L'horloge Windows est en arrière par rapport au passé du magasin
                if maintenant < date_derniere_fois:
                    conn.close()
                    return False
            
            # Sauvegarde de la date d'utilisation actuelle
            cursor.execute("INSERT OR REPLACE INTO system_config (cle, valeur) VALUES ('last_exec', ?)", (str(timestamp_actuel),))
            conn.commit()
            conn.close()
            return True
        except:
            return True

    def verifier_licence():
        """Analyse globale de la licence et de l'horloge."""
        licence_file = os.path.join(BASE_PATH, "licence.key")
        machine_id = get_machine_id()

        if not os.path.exists(licence_file):
            return False, "Licence introuvable.", None

        try:
            with open(licence_file, "r") as f:
                cle_stockee = f.read().strip().upper()

            valide, msg, date_exp = extraire_et_verifier(cle_stockee, machine_id)
            if not valide: 
                return False, msg, None
            
            # SÉCURITÉ DATE PLANCHER : Bloque si le PC est réglé avant l'année de sortie du logiciel (2026)
            if datetime.now() < datetime(2026, 1, 1):
                return False, "Erreur système : L'horloge de votre ordinateur est incorrecte (date dans le passé).", None

            # 1. Vérification de l'expiration
            if datetime.now() > date_exp:
                return False, f"La licence a expiré le {date_exp.strftime('%d/%m/%Y')}.", None
                
            # 2. Vérification du recul d'horloge
            if not verifier_antidate_sqlite():
                return False, "Erreur Système : L'horloge de votre système a été modifiée ou reculée.", None
                
            return True, "Licence valide", date_exp
        except:
            return False, "Erreur fichier licence.", None

    def fenetre_activation():
        """Interface d'activation simplifiée (2 champs visibles uniquement)."""
        machine_id = get_machine_id()
        win = tk.Tk()
        win.title("StockFlow - Activation")
        win.geometry("460x360")
        win.resizable(False, False)
        win.configure(bg="#111827")
        
        try: win.iconbitmap(resource_path("stokfloww.ico"))
        except: pass
            
        win.eval('tk::PlaceWindow . center')

        header = tk.Frame(win, bg="#4338ca", height=55)
        header.pack(fill="x")
        tk.Label(header, text="🔐 Activation StockFlow", bg="#4338ca", fg="white", font=("Segoe UI", 12, "bold")).pack(pady=15)

        body = tk.Frame(win, bg="#111827", padx=30, pady=20)
        body.pack(fill="both", expand=True)

        # 1er Élément : ID Machine avec bouton Copier
        tk.Label(body, text="Votre ID Machine (à envoyer au vendeur) :", bg="#111827", fg="#94a3b8", font=("Segoe UI", 9)).pack(anchor="w")
        id_frame = tk.Frame(body, bg="#1e293b", padx=10, pady=10)
        id_frame.pack(fill="x", pady=5)
        
        lbl_id = tk.Label(id_frame, text=machine_id, bg="#1e293b", fg="#38bdf8", font=("Courier", 13, "bold"))
        lbl_id.pack(side="left")

        def copier_id():
            win.clipboard_clear()
            win.clipboard_append(machine_id)
            btn_copier.config(text="✅ Copié !")
            win.after(1500, lambda: btn_copier.config(text="📋 Copier"))

        btn_copier = tk.Button(id_frame, text="📋 Copier", command=copier_id, bg="#1f2937", fg="white", font=("Segoe UI", 9), relief="flat", bd=0, padx=10)
        btn_copier.pack(side="right")

        # 2ème Élément : Zone de saisie pour la Clé
        tk.Label(body, text="Entrez votre clé de licence :", bg="#111827", fg="#e2e8f0", font=("Segoe UI", 10, "bold")).pack(anchor="w", pady=(20, 5))
        entry_cle = tk.Entry(body, font=("Courier", 12), justify="center", bg="#1e293b", fg="#eef1f8", insertbackground="white", relief="flat", bd=0)
        entry_cle.pack(fill="x", ipady=10)

        lbl_status = tk.Label(body, text="", bg="#111827", font=("Segoe UI", 9))
        lbl_status.pack(pady=5)

        resultat = [False]

        def valider():
            cle = entry_cle.get().strip().upper()
            valide, msg, date_exp = extraire_et_verifier(cle, machine_id)
            if valide:
                if datetime.now() > date_exp:
                    lbl_status.config(text=f"❌ Cette clé a expiré le {date_exp.strftime('%d/%m/%Y')}", fg="#f87171")
                else:
                    with open(os.path.join(BASE_PATH, "licence.key"), "w") as f:
                        f.write(cle)
                    
                    # Enregistrement du point initial dans la base SQLite
                    try:
                        conn = sqlite3.connect(DB_PATH)
                        cursor = conn.cursor()
                        cursor.execute("CREATE TABLE IF NOT EXISTS system_config (cle TEXT PRIMARY KEY, valeur TEXT)")
                        cursor.execute("INSERT OR REPLACE INTO system_config (cle, valeur) VALUES ('last_exec', ?)", (str(datetime.now().timestamp()),))
                        conn.commit()
                        conn.close()
                    except:
                        pass
                        
                    resultat[0] = True
                    win.destroy()
            else:
                lbl_status.config(text=f"❌ {msg}", fg="#f87171")

        tk.Button(body, text="Activer le logiciel", command=valider, bg="#4f46e5", fg="white", font=("Segoe UI", 11, "bold"), relief="flat", pady=8).pack(fill="x", pady=10)

        win.mainloop()
        return resultat[0]


    # ── LOGIQUE DE DÉMARRAGE DE L'APPLICATION ─────────────────────
    try: ctypes.windll.shell32.SetCurrentProcessExplicitAppUserModelID('stockflow.boutique.v1')
    except: pass

    # Exécution de la vérification de licence
    licence_ok, msg_licence, date_expiration = verifier_licence()

    if licence_ok:
        init_db()
        root = tk.Tk()
        appliquer_icone(root)  # ← icône appliquée avant tout le reste
        
        # NOTIFICATION D'EXPIRATION : Calcul du nombre de jours restants avant la fin de validité
        jours_restants = (date_expiration - datetime.now()).days
        if 0 <= jours_restants <= 7:
            # Si la date approche (7 jours ou moins), on affiche un avertissement sans bloquer
            messagebox.showwarning(
                "📅 Expiration proche de votre licence", 
                f"Attention : Votre clé de licence StockFlow se termine dans {jours_restants} jours.\n"
                f"Elle expirera définitivement le {date_expiration.strftime('%d/%m/%Y')}.\n\n"
                f"Pensez à contacter votre vendeur pour renouveler votre accès."
            )
            
        app = StockApp(root)
        root.mainloop()
    else:
        # Si aucune licence valide n'est trouvée (ou si triche détectée), on tente l'activation
        if fenetre_activation():
            init_db()
            root = tk.Tk()
            appliquer_icone(root)  # ← icône appliquée avant tout le reste
            app = StockApp(root)
            root.mainloop()
        else:
            # Si le client quitte la fenêtre d'activation sans clé valide
            root_initial = tk.Tk()
            root_initial.withdraw()
            messagebox.showerror("Accès refusé", msg_licence if msg_licence else "L'application requiert une licence valide.")
            root_initial.destroy()