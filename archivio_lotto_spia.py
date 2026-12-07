#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
ARCHIVIO LOTTO & SPIA - archivio storico delle estrazioni del Lotto italiano + analisi della spia

Pagine: Archivio grafico (scorrimento avanti/indietro, spia verde, numeri frequenti blu), Elenco tabella,
Spia (ricerca a due periodi, scanner delle spie, verifica su tutte le ruote), Previsione ambo/terno
(dal tuo lotto_spia_moderno), Importa CSV, Aggiorna online, Controllo date, Statistiche, Impostazioni.

Installazione (una volta sola):
    pip install PySide6 numpy requests beautifulsoup4 lxml matplotlib

Avvio:
    python3 archivio_lotto.py

File creati accanto allo script:
    archivio_lotto.db   database SQLite
    fonti.json          elenco dei siti per l'aggiornamento online (modificabile)
    backup/             copie di sicurezza del database
    archivio_lotto.log  registro degli eventi

Formato CSV letto (e scritto in esportazione):
    Concorso;Data;BA_1;...;BA_5;CA_1;...;NZ_5     (una riga per data, 11 ruote)
    Legge anche il formato "lungo" senza intestazione: Data;Sigla;Nome ruota;N1..N5
"""
import sys
import os
import io
import re
import csv
import json
import time
import shutil
import sqlite3
import logging
from logging.handlers import RotatingFileHandler
from contextlib import closing
import math
import bisect
import html as htmllib
from itertools import combinations
from collections import Counter
from datetime import datetime, date, timedelta

import numpy as np

BASE_DIR = os.path.dirname(os.path.abspath(__file__))
DB_FILE = os.path.join(BASE_DIR, "archivio_lotto.db")
LOG_FILE = os.path.join(BASE_DIR, "archivio_lotto.log")
BACKUP_DIR = os.path.join(BASE_DIR, "backup")
FONTI_FILE = os.path.join(BASE_DIR, "fonti.json")

RUOTE = ["BA", "CA", "FI", "GE", "MI", "NA", "PA", "RM", "TO", "VE", "NZ"]
NOMI_RUOTE = {"BA": "Bari", "CA": "Cagliari", "FI": "Firenze", "GE": "Genova",
              "MI": "Milano", "NA": "Napoli", "PA": "Palermo", "RM": "Roma",
              "TO": "Torino", "VE": "Venezia", "NZ": "Nazionale"}
NOME_A_SIGLA = {v.upper(): k for k, v in NOMI_RUOTE.items()}
GIORNI = ["lun", "mar", "mer", "gio", "ven", "sab", "dom"]
MESI = {"gennaio": 1, "febbraio": 2, "marzo": 3, "aprile": 4, "maggio": 5,
        "giugno": 6, "luglio": 7, "agosto": 8, "settembre": 9, "ottobre": 10,
        "novembre": 11, "dicembre": 12}

logger = logging.getLogger("archivio_lotto")


def setup_log():
    logger.setLevel(logging.INFO)
    if not logger.handlers:
        h = RotatingFileHandler(LOG_FILE, maxBytes=500_000, backupCount=3, encoding="utf-8")
        h.setFormatter(logging.Formatter("%(asctime)s %(levelname)s %(message)s"))
        logger.addHandler(h)


# ======================================================================
#  DATABASE
# ======================================================================
def get_conn():
    return sqlite3.connect(DB_FILE, timeout=30)


def init_db():
    with closing(get_conn()) as c:
        esiste = c.execute("SELECT sql FROM sqlite_master WHERE type='table' AND name='estrazioni'").fetchone()
        if esiste:
            cols = {r[1] for r in c.execute("PRAGMA table_info(estrazioni)")}
            if "posizione" not in cols or "DATA TEXT UNIQUE" in (esiste[0] or "").upper():
                backup_db()
                c.execute("ALTER TABLE estrazioni RENAME TO estrazioni_vecchie")
                _crea_tabella(c)
                vecchie = {r[1] for r in c.execute("PRAGMA table_info(estrazioni_vecchie)")}
                if {"data", "ruota", "numero"} <= vecchie:
                    conc = "concorso" if "concorso" in vecchie else "NULL"
                    c.execute(f"INSERT OR IGNORE INTO estrazioni (data, concorso, ruota, posizione, numero) "
                              f"SELECT data, {conc}, ruota, 1, numero FROM estrazioni_vecchie")
                c.execute("DROP TABLE estrazioni_vecchie")
        else:
            _crea_tabella(c)
        c.execute("""CREATE TABLE IF NOT EXISTS log_modifiche (
                        id INTEGER PRIMARY KEY AUTOINCREMENT,
                        data_originale TEXT, data_corretta TEXT, motivo TEXT,
                        timestamp TIMESTAMP DEFAULT CURRENT_TIMESTAMP,
                        annullata INTEGER DEFAULT 0)""")
        cols_log = {r[1] for r in c.execute("PRAGMA table_info(log_modifiche)")}
        if "annullata" not in cols_log:
            c.execute("ALTER TABLE log_modifiche ADD COLUMN annullata INTEGER DEFAULT 0")
        c.execute("CREATE INDEX IF NOT EXISTS idx_estr_data ON estrazioni(data)")
        c.commit()


def _crea_tabella(c):
    c.execute("""CREATE TABLE IF NOT EXISTS estrazioni (
                    id INTEGER PRIMARY KEY AUTOINCREMENT,
                    concorso INTEGER,
                    data TEXT NOT NULL,
                    ruota TEXT NOT NULL,
                    numero INTEGER NOT NULL,
                    posizione INTEGER NOT NULL DEFAULT 1,
                    fonte_origine TEXT DEFAULT 'CSV',
                    verificato BOOLEAN DEFAULT 0,
                    timestamp_import TIMESTAMP DEFAULT CURRENT_TIMESTAMP,
                    UNIQUE(data, ruota, posizione))""")


def backup_db():
    """Copia il database in backup/ (conserva le ultime 15 copie)."""
    if not os.path.exists(DB_FILE):
        return None
    os.makedirs(BACKUP_DIR, exist_ok=True)
    nome = f"archivio_lotto_{datetime.now():%Y%m%d_%H%M%S}.db"
    dest = os.path.join(BACKUP_DIR, nome)
    shutil.copy2(DB_FILE, dest)
    vecchi = sorted(f for f in os.listdir(BACKUP_DIR) if f.startswith("archivio_lotto_"))
    for f in vecchi[:-15]:
        try:
            os.remove(os.path.join(BACKUP_DIR, f))
        except OSError:
            pass
    logger.info("Backup creato: %s", dest)
    return dest


SQL_NUOVE = ("INSERT OR IGNORE INTO estrazioni "
             "(data, concorso, ruota, posizione, numero, fonte_origine, verificato) VALUES (?,?,?,?,?,?,?)")
SQL_UPSERT = ("INSERT INTO estrazioni (data, concorso, ruota, posizione, numero, fonte_origine, verificato) "
              "VALUES (?,?,?,?,?,?,?) ON CONFLICT(data, ruota, posizione) DO UPDATE SET "
              "numero=excluded.numero, concorso=COALESCE(excluded.concorso, concorso), "
              "fonte_origine=excluded.fonte_origine, verificato=excluded.verificato")


def salva_records(records, modo="Aggiungi solo nuove", progress=None):
    """records: (data, concorso, ruota, posizione, numero, fonte, verificato). Ritorna i numeri scritti."""
    if not records:
        return 0
    backup_db()
    with closing(get_conn()) as c:
        if modo == "Sostituisci tutto":
            c.execute("DELETE FROM estrazioni")
        base = c.total_changes
        sql = SQL_NUOVE if modo == "Aggiungi solo nuove" else SQL_UPSERT
        blocco = 20000
        for i in range(0, len(records), blocco):
            c.executemany(sql, records[i:i + blocco])
            if progress:
                progress(int(min(i + blocco, len(records)) * 100 / len(records)), "Salvataggio nel database…")
        c.commit()
        return c.total_changes - base


def ultima_data():
    with closing(get_conn()) as c:
        r = c.execute("SELECT MAX(data) FROM estrazioni").fetchone()
        return r[0] if r else None


def riepilogo_db():
    with closing(get_conn()) as c:
        r = c.execute("SELECT COUNT(DISTINCT data), MIN(data), MAX(data) FROM estrazioni").fetchone()
        return {"date": r[0] or 0, "prima": r[1], "ultima": r[2]}


def carica_archivio():
    """Ritorna (per_data, concorsi): per_data[data][ruota] = [n1..n5]; concorsi[data] = numero."""
    with closing(get_conn()) as c:
        rows = c.execute("SELECT data, concorso, ruota, posizione, numero FROM estrazioni "
                         "ORDER BY data, ruota, posizione").fetchall()
    per_data, concorsi = {}, {}
    for d, cn, r, _p, n in rows:
        per_data.setdefault(d, {}).setdefault(r, []).append(n)
        if cn is not None:
            concorsi[d] = cn
    return per_data, concorsi


def esporta_csv(path):
    per_data, concorsi = carica_archivio()
    intest = ["Concorso", "Data"] + [f"{r}_{k}" for r in RUOTE for k in range(1, 6)]
    with open(path, "w", encoding="utf-8", newline="") as f:
        w = csv.writer(f, delimiter=";")
        w.writerow(intest)
        for d in sorted(per_data):
            riga = [concorsi.get(d, ""), d]
            for r in RUOTE:
                nums = per_data[d].get(r, [])
                riga += [(nums[k] if k < len(nums) else "") for k in range(5)]
            w.writerow(riga)
    return len(per_data)


# ======================================================================
#  DATE
# ======================================================================
FORMATI_DATA = ("%Y-%m-%d", "%d/%m/%Y", "%d-%m-%Y", "%d.%m.%Y", "%Y/%m/%d", "%Y%m%d")


def parse_data(s):
    """Ritorna (data_iso, invertita). Se giorno e mese sono scambiati (AAAA-GG-MM con GG>12)
    li rimette a posto e segnala invertita=True. Se non e' una data: (None, False)."""
    s = (str(s) if s is not None else "").strip()
    if not s:
        return None, False
    for f in FORMATI_DATA:
        try:
            return datetime.strptime(s, f).strftime("%Y-%m-%d"), False
        except ValueError:
            pass
    m = re.fullmatch(r"(\d{4})[-/](\d{1,2})[-/](\d{1,2})", s)
    if m:
        y, a, b = map(int, m.groups())
        try:
            return date(y, b, a).isoformat(), True
        except ValueError:
            pass
    return None, False


def scambia_giorno_mese(iso):
    """2026-03-11 -> 2026-11-03 (None se impossibile)."""
    try:
        y, m, d = map(int, iso.split("-"))
        return date(y, d, m).isoformat()
    except (ValueError, TypeError):
        return None


def formatta_data(iso):
    try:
        d = date.fromisoformat(iso)
        return f"{GIORNI[d.weekday()]} {d:%d/%m/%Y}"
    except (ValueError, TypeError):
        return str(iso)


def controlla_date():
    """Ritorna una lista di problemi: dict(tipo, data, dettaglio, nuova, certa)."""
    problemi = []
    with closing(get_conn()) as c:
        righe = c.execute("SELECT data, MAX(concorso) FROM estrazioni GROUP BY data ORDER BY data").fetchall()
        doppi = c.execute("SELECT concorso, GROUP_CONCAT(DISTINCT data) FROM estrazioni "
                          "WHERE concorso IS NOT NULL GROUP BY concorso "
                          "HAVING COUNT(DISTINCT data) > 1").fetchall()
    esistenti = {d for d, _ in righe}
    validi = []
    for d, cn in righe:
        iso, inv = parse_data(d)
        if iso is None:
            problemi.append(dict(tipo="Data non valida", data=d, nuova=None, certa=False,
                                 dettaglio="Il valore non è una data riconoscibile"))
        elif iso != d:
            if iso in esistenti:
                problemi.append(dict(tipo="Data invertita" if inv else "Formato data", data=d, nuova=None,
                                     certa=False, dettaglio=f"Diventerebbe {iso}, che esiste già"))
            else:
                problemi.append(dict(tipo="Data invertita" if inv else "Formato data", data=d, nuova=iso,
                                     certa=True, dettaglio=f"Giorno e mese scambiati → {iso}" if inv
                                     else f"Formato non standard → {iso}"))
        else:
            validi.append((d, cn))

    # Sequenza: il numero di concorso cresce con la data
    ordinati = sorted([v for v in validi if v[1] is not None], key=lambda v: v[1])
    date_seq = [v[0] for v in ordinati]
    certe = set()
    fuori = []
    for i, d in enumerate(date_seq):
        prev = date_seq[i - 1] if i > 0 else None
        nxt = date_seq[i + 1] if i + 1 < len(date_seq) else None
        if (prev is None or d > prev) and (nxt is None or d < nxt):
            continue
        s = scambia_giorno_mese(d)
        if s and s not in esistenti and (prev is None or s > prev) and (nxt is None or s < nxt):
            certe.add(i)
            problemi.append(dict(tipo="Data invertita", data=d, nuova=s, certa=True,
                                 dettaglio=f"Fuori sequenza (concorso {ordinati[i][1]}); "
                                           f"scambiando giorno e mese torna in ordine → {s}"))
        else:
            fuori.append(i)
    for i in fuori:
        if (i - 1) in certe or (i + 1) in certe:
            continue
        problemi.append(dict(tipo="Fuori sequenza", data=date_seq[i], nuova=None, certa=False,
                             dettaglio=f"Concorso {ordinati[i][1]} non coerente con le date vicine"))

    for cn, ds in doppi:
        problemi.append(dict(tipo="Concorso duplicato", data=ds.split(",")[0], nuova=None, certa=False,
                             dettaglio=f"Il concorso {cn} compare con date diverse: {ds}"))

    # Giorni sospetti e buchi: il calendario attuale (martedì, giovedì, sabato; dal 7/7/2023 anche venerdì)
    # vale dal 2006. Prima i giorni erano diversi, quindi non si controlla.
    prima = None
    for d, _cn in validi:
        dt = date.fromisoformat(d)
        if dt >= date(2006, 1, 1):
            consentiti = {1, 3, 5} | ({4} if dt >= date(2023, 7, 7) else set())
            if dt.weekday() not in consentiti:
                problemi.append(dict(tipo="Giorno sospetto", data=d, nuova=None, certa=False,
                                     dettaglio=f"Estrazione di {GIORNI[dt.weekday()]}: controlla "
                                               f"(può essere uno spostamento per festività)"))
            if prima is not None and prima >= date(2006, 1, 1) and (dt - prima).days > 4:
                problemi.append(dict(tipo="Possibile buco", data=d, nuova=None, certa=False,
                                     dettaglio=f"{(dt - prima).days} giorni dopo {prima:%d/%m/%Y}: "
                                               f"manca forse un'estrazione"))
        prima = dt
    ordine = {"Data non valida": 0, "Data invertita": 1, "Formato data": 2, "Fuori sequenza": 3,
              "Concorso duplicato": 4, "Possibile buco": 5, "Giorno sospetto": 6}
    problemi.sort(key=lambda p: (ordine.get(p["tipo"], 9), p["data"]))
    return problemi


def correggi_data(vecchia, nuova, motivo="Correzione data"):
    with closing(get_conn()) as c:
        if c.execute("SELECT 1 FROM estrazioni WHERE data=? LIMIT 1", (nuova,)).fetchone():
            raise ValueError(f"Esiste già un'estrazione al {nuova}")
        c.execute("UPDATE estrazioni SET data=? WHERE data=?", (nuova, vecchia))
        c.execute("INSERT INTO log_modifiche (data_originale, data_corretta, motivo) VALUES (?,?,?)",
                  (vecchia, nuova, motivo))
        c.commit()


def annulla_ultima_correzione():
    with closing(get_conn()) as c:
        r = c.execute("SELECT id, data_originale, data_corretta FROM log_modifiche "
                      "WHERE annullata=0 ORDER BY id DESC LIMIT 1").fetchone()
        if not r:
            return None
        lid, orig, corr = r
        if c.execute("SELECT 1 FROM estrazioni WHERE data=? LIMIT 1", (orig,)).fetchone():
            raise ValueError(f"Non posso annullare: esiste già un'estrazione al {orig}")
        c.execute("UPDATE estrazioni SET data=? WHERE data=?", (orig, corr))
        c.execute("UPDATE log_modifiche SET annullata=1 WHERE id=?", (lid,))
        c.commit()
        return orig, corr


# ======================================================================
#  IMPORT CSV
# ======================================================================
def leggi_csv(path, progress=None):
    """Legge un CSV (formato largo o lungo). Ritorna (records, rapporto)."""
    rep = {"righe": 0, "date": 0, "date_corrette": 0, "scartate": 0, "ruote_scartate": 0,
           "duplicati": 0, "formato": "", "esempi": []}
    testo = None
    for enc in ("utf-8-sig", "latin-1"):
        try:
            with open(path, encoding=enc, newline="") as f:
                testo = f.read()
            break
        except UnicodeDecodeError:
            continue
    if testo is None:
        raise ValueError("Impossibile leggere il file (codifica non riconosciuta)")
    prima_riga = testo.splitlines()[0] if testo.strip() else ""
    delim = max(";,\t", key=prima_riga.count) if any(d in prima_riga for d in ";,\t") else ";"
    righe = list(csv.reader(io.StringIO(testo), delimiter=delim))
    if not righe:
        raise ValueError("Il file è vuoto")
    rep["righe"] = len(righe)
    intest = [h.strip().upper() for h in righe[0]]
    records, viste = [], set()

    def nota(msg):
        if len(rep["esempi"]) < 8:
            rep["esempi"].append(msg)

    if "DATA" in intest and "BA_1" in intest:
        rep["formato"] = "largo (una riga per data, 11 ruote)"
        idx = {h: i for i, h in enumerate(intest)}
        i_data, i_conc = idx["DATA"], idx.get("CONCORSO")
        colonne = {r: [idx.get(f"{r}_{k}") for k in range(1, 6)] for r in RUOTE}
        totale = len(righe) - 1
        for n, riga in enumerate(righe[1:], start=2):
            if not any(x.strip() for x in riga):
                continue
            iso, inv = parse_data(riga[i_data] if i_data < len(riga) else "")
            if not iso:
                rep["scartate"] += 1
                nota(f"riga {n}: data non valida «{riga[i_data] if i_data < len(riga) else ''}»")
                continue
            if inv:
                rep["date_corrette"] += 1
                nota(f"riga {n}: data invertita corretta → {iso}")
            cn = None
            if i_conc is not None and i_conc < len(riga):
                try:
                    cn = int(riga[i_conc].strip())
                except ValueError:
                    cn = None
            trovata = False
            for r in RUOTE:
                celle = [(riga[i].strip() if i is not None and i < len(riga) else "") for i in colonne[r]]
                if not any(celle):
                    continue
                try:
                    nums = [int(x) for x in celle]
                except ValueError:
                    rep["ruote_scartate"] += 1
                    nota(f"riga {n} ruota {r}: valori non numerici")
                    continue
                if len(nums) != 5 or any(x < 1 or x > 90 for x in nums) or len(set(nums)) != 5:
                    rep["ruote_scartate"] += 1
                    nota(f"riga {n} ruota {r}: numeri non validi {nums}")
                    continue
                if (iso, r) in viste:
                    rep["duplicati"] += 1
                    continue
                viste.add((iso, r))
                trovata = True
                for pos, num in enumerate(nums, start=1):
                    records.append((iso, cn, r, pos, num, "CSV", 0))
            if trovata:
                rep["date"] += 1
            if progress and n % 500 == 0:
                progress(int(n * 100 / max(totale, 1) * 0.6), f"Lettura righe… {n}/{totale + 1}")
    else:
        rep["formato"] = "lungo (Data;Sigla;Nome ruota;5 numeri)"
        date_viste = set()
        for n, riga in enumerate(righe, start=1):
            if len(riga) < 8:
                rep["scartate"] += 1
                continue
            iso, inv = parse_data(riga[0])
            if not iso:
                rep["scartate"] += 1  # intestazione o riga sporca
                continue
            ruota = None
            for cella in riga[1:3]:
                k = cella.strip().upper()
                ruota = k if k in RUOTE else NOME_A_SIGLA.get(k, ruota)
            try:
                nums = [int(x) for x in riga[-5:]]
            except ValueError:
                rep["scartate"] += 1
                continue
            if not ruota or len(set(nums)) != 5 or any(x < 1 or x > 90 for x in nums):
                rep["scartate"] += 1
                continue
            if inv:
                rep["date_corrette"] += 1
            if (iso, ruota) in viste:
                rep["duplicati"] += 1
                continue
            viste.add((iso, ruota))
            date_viste.add(iso)
            for pos, num in enumerate(nums, start=1):
                records.append((iso, None, ruota, pos, num, "CSV", 0))
        rep["date"] = len(date_viste)
    rep["numeri"] = len(records)
    return records, rep


# ======================================================================
#  FONTI ONLINE
# ======================================================================
FONTI_DEFAULT = [
    {"id": "lottoced", "nome": "LottoCED", "attiva": True,
     "urls": ["https://www.lottoced.it/estrazioni-lotto/"], "selettore": ""},
    {"id": "xamig", "nome": "Xamig", "attiva": True,
     "urls": ["https://www.xamig.com/lotto/estrazioni"], "selettore": ""},
    {"id": "lottomatica", "nome": "Lottomatica Italia", "attiva": True,
     "urls": ["https://www.lottomaticaitalia.it/gioco/lotto/estrazioni-e-vincite/estrazioni-lotto.html"],
     "selettore": ""},
    {"id": "estrazionilotto", "nome": "EstrazioniLotto", "attiva": True,
     "urls": ["https://www.estrazionilotto.it/"], "selettore": ""},
    {"id": "superenalotto", "nome": "SuperEnalotto.com", "attiva": True,
     "urls": ["https://www.superenalotto.com/lotto/estrazioni"], "selettore": ""},
    {"id": "adm", "nome": "ADM (Dogane e Monopoli)", "attiva": False,
     "urls": ["https://www.adm.gov.it/portale/monopoli/giochi/gioco-del-lotto/estrazioni"], "selettore": ""},
]
HEADERS = {"User-Agent": "Mozilla/5.0 (X11; Linux x86_64; rv:120.0) Gecko/20100101 Firefox/120.0",
           "Accept-Language": "it-IT,it;q=0.9"}


def carica_fonti():
    """Legge fonti.json (lo crea con i valori di partenza se manca)."""
    if not os.path.exists(FONTI_FILE):
        with open(FONTI_FILE, "w", encoding="utf-8") as f:
            json.dump(FONTI_DEFAULT, f, ensure_ascii=False, indent=2)
        return [dict(x) for x in FONTI_DEFAULT]
    try:
        with open(FONTI_FILE, encoding="utf-8") as f:
            return json.load(f)
    except (OSError, ValueError):
        logger.exception("fonti.json illeggibile, uso i valori di partenza")
        return [dict(x) for x in FONTI_DEFAULT]


_MESI_RE = "|".join(MESI)
RE_TOKEN = re.compile(
    r"(?P<iso>\b\d{4}-\d{2}-\d{2}\b)"
    r"|(?P<dmy>\b\d{1,2}[/.\-]\d{1,2}[/.\-]\d{4}\b)"
    rf"|(?P<txt>\b\d{{1,2}}\s+(?:{_MESI_RE})\s+\d{{4}}\b)"
    r"|(?P<ruota>\b(?:Bari|Cagliari|Firenze|Genova|Milano|Napoli|Palermo|Roma|Torino|Venezia|Nazionale)\b)"
    r"|(?P<num>\b\d{1,2}\b)", re.I)


def estrai_testo(html_text, selettore=""):
    from bs4 import BeautifulSoup
    try:
        soup = BeautifulSoup(html_text, "lxml")
    except Exception:
        soup = BeautifulSoup(html_text, "html.parser")
    for t in soup(["script", "style", "noscript"]):
        t.decompose()
    if selettore:
        nodi = soup.select(selettore)
        if nodi:
            return " \n ".join(n.get_text(" ", strip=True) for n in nodi)
    return soup.get_text(" ", strip=True)


def parse_estrazioni_testo(testo):
    """Cerca nel testo sequenze  DATA ... RUOTA n1 n2 n3 n4 n5.
    Ritorna {data_iso: {ruota: [5 numeri]}}. Parser generico: funziona con tabelle e liste semplici."""
    out = {}
    data_corr, ruota_corr, nums = None, None, []
    for m in RE_TOKEN.finditer(testo):
        tipo = m.lastgroup
        val = m.group(0)
        if tipo in ("iso", "dmy", "txt"):
            if tipo == "txt":
                g, mese, anno = val.lower().split()
                try:
                    data_corr = date(int(anno), MESI[mese], int(g)).isoformat()
                except ValueError:
                    data_corr = None
            else:
                iso, _inv = parse_data(val.replace(".", "/") if tipo == "dmy" else val)
                data_corr = iso
            ruota_corr, nums = None, []
        elif tipo == "ruota":
            ruota_corr, nums = NOME_A_SIGLA.get(val.upper()), []
        elif tipo == "num" and ruota_corr and data_corr:
            n = int(val)
            if not 1 <= n <= 90 or n in nums:
                ruota_corr, nums = None, []
                continue
            nums.append(n)
            if len(nums) == 5:
                out.setdefault(data_corr, {}).setdefault(ruota_corr, list(nums))
                ruota_corr, nums = None, []
    return out


class FonteLotto:
    def __init__(self, cfg):
        self.cfg = cfg
        self.nome = cfg.get("nome", cfg.get("id", "?"))

    def _get(self, url):
        ultimo = None
        for tentativo in range(3):
            try:
                import requests
                r = requests.get(url, headers=HEADERS, timeout=15)
                r.raise_for_status()
                if not r.encoding or r.encoding.lower() == "iso-8859-1":
                    r.encoding = r.apparent_encoding
                return r.text
            except Exception as e:  # noqa
                ultimo = e
                time.sleep(1.5 * (tentativo + 1))
        raise ultimo

    def scarica(self, data_da_iso, annullato=lambda: False):
        trovate = {}
        for url in self.cfg.get("urls", []):
            if annullato():
                break
            testo = estrai_testo(self._get(url), self.cfg.get("selettore", ""))
            for d, ruote in parse_estrazioni_testo(testo).items():
                if d >= data_da_iso:
                    trovate.setdefault(d, {}).update(ruote)
            time.sleep(1.2)
        return trovate


def unisci_fonti(risultati):
    """risultati: {nome_fonte: {data: {ruota: [numeri]}}}.
    Voto a maggioranza (l'ordine dei numeri non conta per il confronto).
    Ritorna (records, conflitti, n_date). Non inventa mai nulla."""
    records, conflitti, date_nuove = [], [], set()
    tutte_date = sorted({d for r in risultati.values() for d in r})
    for d in tutte_date:
        for ruota in RUOTE:
            voti = {}
            for nome, dati in risultati.items():
                nums = dati.get(d, {}).get(ruota)
                if nums and len(nums) == 5:
                    voti.setdefault(tuple(sorted(nums)), []).append((nome, nums))
            if not voti:
                continue
            ordine = sorted(voti.values(), key=lambda v: -len(v))
            vincente = ordine[0]
            if len(voti) > 1:
                conflitti.append((d, ruota, {n: x for v in voti.values() for n, x in v}))
            verificato = 1 if len(vincente) >= 2 else 0
            fonti_txt = "+".join(n for n, _ in vincente)
            date_nuove.add(d)
            for pos, num in enumerate(vincente[0][1], start=1):
                records.append((d, None, ruota, pos, num, fonti_txt, verificato))
    return records, conflitti, len(date_nuove)


# ======================================================================
#  STATISTICHE
# ======================================================================
def calcola_statistiche(per_data, ruota, ultime=None):
    ds = sorted(d for d, v in per_data.items() if ruota in v)
    if ultime:
        ds = ds[-ultime:]
    freq, ultimo = Counter(), {}
    for i, d in enumerate(ds):
        for n in per_data[d][ruota]:
            freq[n] += 1
            ultimo[n] = i
    tot = len(ds)
    ritardo = {n: (tot - 1 - ultimo[n]) if n in ultimo else tot for n in range(1, 91)}
    return tot, freq, ritardo


# ======================================================================
#  SPIA: ANALISI A DUE PERIODI (con numpy)
# ======================================================================
def giudizio(z):
    if z >= 2:
        return "sopra il caso"
    if z <= -2:
        return "sotto il caso"
    return "in linea col caso"


def descrivi_stato(st):
    if st["da"] is None:
        return "mai uscita"
    if st["attiva"]:
        return f"ATTIVA · restano {st['rimasti']} colpi"
    return f"non attiva · uscita {st['da'] + 1} estrazioni fa"


class Serie:
    """Serie di estrazioni per una coppia (ruota della spia, ruota dei risultati).
    T[i, n] = 1 se il numero n è la spia nell'estrazione i
    R[i, n] = quante volte n esce nell'estrazione i sulla ruota dei risultati
    Con le somme cumulate, i numeri usciti nei `colpi` successivi a ogni spia
    si calcolano per tutte le 90 spie in un'unica moltiplicazione di matrici."""

    def __init__(self, dates, T, R, size):
        self.dates = dates
        self.n = len(dates)
        self.T = T
        self.R = R
        self.size = size
        self.CR = np.vstack([np.zeros((1, 91)), np.cumsum(R, axis=0)])
        self.CS = np.concatenate([[0.0], np.cumsum(size)])
        self._cache = {}
        self.ultimo = {}
        for s in range(1, 91):
            nz = np.nonzero(T[:, s])[0]
            self.ultimo[s] = int(nz[-1]) if len(nz) else None

    def intervallo(self, da, a):
        return bisect.bisect_left(self.dates, da), bisect.bisect_right(self.dates, a) - 1

    def analizza(self, da, a, colpi):
        """Per ogni spia s e numero n: quante volte n esce nei `colpi` colpi dopo s,
        restando dentro il periodo [da, a]. Ritorna None se il periodo è troppo corto."""
        key = (da, a, colpi)
        if key in self._cache:
            return self._cache[key]
        lo, hi = self.intervallo(da, a)
        if hi - lo + 1 < 2:
            self._cache[key] = None
            return None
        idx = np.arange(lo, hi + 1)
        e = np.minimum(idx + colpi, hi)
        W = self.CR[e + 1] - self.CR[idx + 1]
        obs = (e - idx).astype(float)
        Tm = self.T[lo:hi + 1]
        # m[j, s] = quante finestre della spia s coprono l'estrazione j (le finestre si sovrappongono:
        # la stessa estrazione viene contata più volte, quindi le uscite NON sono indipendenti)
        pre = np.vstack([np.zeros((1, 91)), np.cumsum(Tm, axis=0)])
        j = np.arange(hi - lo + 1)
        m = pre[j] - pre[np.maximum(j - colpi, 0)]
        sz = self.size[lo:hi + 1]
        res = {"counts": Tm.T @ W,                          # [spia, numero]
               "eventi": Tm.T @ (obs > 0).astype(float),
               "osservati": Tm.T @ obs,
               "attesi": (m.T @ sz) / 90.0,                 # uscite attese di UN numero a caso
               "var": (85.0 / 90.0) * ((m ** 2).T @ sz) / 90.0,   # varianza tenendo conto delle sovrapposizioni
               "coperte": (m > 0).sum(axis=0),              # estrazioni distinte osservate
               "n": hi - lo + 1}
        self._cache[key] = res
        return res

    def stato_spia(self, s, colpi):
        u = self.ultimo.get(s)
        if u is None:
            return {"da": None, "attiva": False, "rimasti": 0}
        da = self.n - 1 - u
        return {"da": da, "attiva": da < colpi, "rimasti": max(colpi - da, 0)}

    def riga(self, s, anA, anB=None, k=5, numeri=None):
        """Risultato per la spia s. Se `numeri` è None prende i k più frequenti del periodo 1;
        altrimenti usa i numeri indicati (selezione dell'utente)."""
        cnt = anA["counts"][s]
        top = list(numeri) if numeri is not None else sorted(range(1, 91), key=lambda n: (-cnt[n], n))[:k]
        atteso_num = float(anA["attesi"][s])
        hitsA = float(sum(cnt[n] for n in top))
        expA = len(top) * atteso_num
        varA = len(top) * float(anA["var"][s])
        r = {"spia": s, "eventi": int(anA["eventi"][s]), "top": top,
             "conta": {n: int(cnt[n]) for n in top}, "atteso_num": atteso_num,
             "hitsA": int(hitsA), "expA": expA, "coperte": int(anA["coperte"][s]),
             "zA": (hitsA - expA) / math.sqrt(varA) if varA > 0 else 0.0}
        if anB is not None:
            cb = anB["counts"][s]
            hitsB = float(sum(cb[n] for n in top))
            expB = len(top) * float(anB["attesi"][s])
            varB = len(top) * float(anB["var"][s])
            r.update({"eventiB": int(anB["eventi"][s]), "hitsB": int(hitsB), "expB": expB,
                      "zB": (hitsB - expB) / math.sqrt(varB) if varB > 0 else 0.0})
        return r


def costruisci_serie(per_data, spia_w, res_w):
    """spia_w / res_w: sigla della ruota oppure None = tutte le ruote."""
    date_ok = [d for d in sorted(per_data) if res_w is None or res_w in per_data[d]]
    n = len(date_ok)
    T = np.zeros((n, 91))
    R = np.zeros((n, 91))
    size = np.zeros(n)
    for i, d in enumerate(date_ok):
        v = per_data[d]
        sp = v.get(spia_w, []) if spia_w else [x for r in RUOTE for x in v.get(r, [])]
        rs = v[res_w] if res_w else [x for r in RUOTE for x in v.get(r, [])]
        for x in sp:
            T[i, x] = 1.0
        for x in rs:
            R[i, x] += 1.0
        size[i] = len(rs)
    return Serie(date_ok, T, R, size)


def scanner(serie, A, colpi, B=None, quante=20, solo_attive=False, min_eventi=20, k=5):
    """Prova tutte le 90 spie nel periodo A (analisi) e, se B è dato, verifica nel periodo B.
    A, B = (data_da_iso, data_a_iso). Ordina per scarto dal caso nel periodo A."""
    anA = serie.analizza(A[0], A[1], colpi)
    if anA is None:
        return []
    anB = serie.analizza(B[0], B[1], colpi) if B else None
    out = []
    for s in range(1, 91):
        if anA["eventi"][s] < min_eventi:
            continue
        st = serie.stato_spia(s, colpi)
        if solo_attive and not st["attiva"]:
            continue
        r = serie.riga(s, anA, anB, k)
        r.update(st)
        out.append(r)
    out.sort(key=lambda r: (-r["zA"], r["spia"]))
    return out[:quante]


# ======================================================================
#  PREVISIONE AMBO / TERNO (dal tuo lotto_spia_moderno.py, invariata)
# ======================================================================
class PrevisioneLotto:
    """
    Previsione statistica per AMBO e TERNO su una ruota, con due tecniche:

    - FREQUENZA: uscite totali, uscite recenti e ritardo di ogni numero;
      per ambi e terni conta anche le co-uscite storiche.
    - CICLOMETRIA: i 90 numeri sono disposti su un cerchio. Si misurano le
      distanze (da 1 a 45) tra i numeri usciti insieme nella stessa
      estrazione; le distanze piu' ricorrenti ("dominanti") vengono proiettate
      sui numeri delle ultime estrazioni e premiano ambi/terni con quelle
      stesse distanze.

    Non e' una previsione vera: le estrazioni sono casuali. La verifica
    storica serve proprio a confrontare il metodo con il puro caso.
    """
    FINESTRA = 100       # estrazioni "recenti"
    STORICO = 1000       # massimo di estrazioni usate per le uscite totali
    DECADIMENTO = 0.97   # peso decrescente delle estrazioni piu' vecchie
    N_DISTANZE = 5       # distanze ciclometriche dominanti considerate
    METODI = ("Frequenza", "Ciclometria", "Combinato", "Spia", "Combinato + Spia")
    SPIA_METODI = ("Spia", "Combinato + Spia")

    @staticmethod
    def dist(a, b):
        """Distanza ciclometrica tra due numeri sul cerchio di 90 (1-45)."""
        d = abs(a - b) % 90
        return min(d, 90 - d)

    @staticmethod
    def _norm(punteggi):
        top = max(punteggi.values()) if punteggi else 0
        if top <= 0:
            return {n: 0.0 for n in range(1, 91)}
        return {n: punteggi.get(n, 0.0) / top for n in range(1, 91)}

    # ---------------------------------------------------------- frequenza
    @classmethod
    def punteggi_frequenza(cls, serie, base=None):
        # base: se indicata (filtro spia), uscite totali e recenti si contano
        # solo su queste estrazioni; il ritardo resta calcolato sulla serie intera.
        serie = serie[-cls.STORICO:]
        src = serie if base is None else base[-cls.STORICO:]
        tot = len(serie)
        cnt_tot = Counter(n for d in src for n in d)
        cnt_rec = Counter(n for d in src[-cls.FINESTRA:] for n in d)
        ultimo = {}
        for i, d in enumerate(serie):
            for n in d:
                ultimo[n] = i
        mt = max(cnt_tot.values(), default=1)
        mr = max(cnt_rec.values(), default=1)
        atteso = 90 / 5      # ritardo medio atteso di un numero su una ruota
        punteggi, info = {}, {}
        for n in range(1, 91):
            rit = tot - 1 - ultimo[n] if n in ultimo else tot
            punteggi[n] = (0.40 * cnt_tot.get(n, 0) / mt
                           + 0.35 * cnt_rec.get(n, 0) / mr
                           + 0.25 * min(rit / (2 * atteso), 1.0))
            info[n] = (cnt_rec.get(n, 0), rit)
        return cls._norm(punteggi), info

    # -------------------------------------------------------- ciclometria
    @classmethod
    def distanze_dominanti(cls, serie):
        peso = Counter()
        for eta, d in enumerate(reversed(serie[-cls.FINESTRA:])):
            w = cls.DECADIMENTO ** eta
            for a, b in combinations(sorted(set(d)), 2):
                peso[cls.dist(a, b)] += w
        tot = sum(peso.values())
        if tot <= 0:
            return {}
        lift = {}
        for c in range(1, 46):
            atteso = (90 if c < 45 else 45) / 4005   # frequenza attesa a caso
            lift[c] = (peso.get(c, 0.0) / tot) / atteso
        top = sorted(lift, key=lambda c: (-lift[c], c))[:cls.N_DISTANZE]
        m = max(lift[c] for c in top) or 1.0
        return {c: lift[c] / m for c in top}

    @classmethod
    def punteggi_ciclometria(cls, serie, base=None):
        # base: le distanze dominanti si cercano nelle estrazioni dopo la spia,
        # ma si proiettano sempre sulle ultime estrazioni reali.
        dw = cls.distanze_dominanti(serie if base is None else base)
        punteggi = {n: 0.0 for n in range(1, 91)}
        for eta, rw in enumerate((1.0, 0.7, 0.5)):      # ultime 3 estrazioni
            if eta >= len(serie):
                break
            for x in serie[-1 - eta]:
                for c, w in dw.items():
                    for y in ((x + c - 1) % 90 + 1, (x - c - 1) % 90 + 1):
                        punteggi[y] += rw * w
        return cls._norm(punteggi), dw

    # ------------------------------------------------------------ numeri
    # -------------------------------------------------------------- spia
    @staticmethod
    def post_spia(serie, trig, colpi, dedup=False):
        """Estrazioni che seguono una spia entro `colpi` colpi.
        trig[i] e' True se la spia e' uscita nell'estrazione i.
        dedup=False: ogni evento conta separatamente (come nella classifica
        dell'analisi); dedup=True: ogni estrazione compare una sola volta."""
        n = len(serie)
        if dedup:
            idx = sorted({j for i, t in enumerate(trig) if t
                          for j in range(i + 1, min(i + colpi, n - 1) + 1)})
            return [serie[j] for j in idx]
        return [serie[j] for i, t in enumerate(trig) if t
                for j in range(i + 1, min(i + colpi, n - 1) + 1)]

    @classmethod
    def punteggi_spia(cls, post):
        return cls._norm(Counter(n for d in post for n in d))

    @classmethod
    def _prepara(cls, serie, trig, colpi, metodo, filtro):
        """Restituisce (base, post): base = serie filtrata sulla spia (solo se
        filtro attivo), post = estrazioni dopo la spia per il metodo Spia."""
        base = post = None
        if trig is not None:
            if filtro:
                base = cls.post_spia(serie, trig, colpi, dedup=True)
            if metodo in cls.SPIA_METODI:
                post = cls.post_spia(serie, trig, colpi)
        return base, post

    # ------------------------------------------------------------ numeri
    @classmethod
    def punteggi_numeri(cls, serie, metodo, base=None, post=None):
        f, info = cls.punteggi_frequenza(serie, base)
        c, dw = cls.punteggi_ciclometria(serie, base)
        sp = (cls.punteggi_spia(post) if post is not None
              else {n: 0.0 for n in range(1, 91)})
        if metodo == "Frequenza":
            s = f
        elif metodo == "Ciclometria":
            s = c
        elif metodo == "Spia":
            s = sp
        elif metodo == "Combinato + Spia":
            s = {n: (f[n] + c[n] + sp[n]) / 3 for n in f}
        else:
            s = {n: 0.5 * f[n] + 0.5 * c[n] for n in f}
        return s, f, c, sp, info, dw

    @staticmethod
    def scegli(punteggi, k):
        return sorted(punteggi, key=lambda n: (-punteggi[n], n))[:k]

    # ------------------------------------------------------ ambi e terni
    @classmethod
    def classifica(cls, numeri, dimensione, serie, metodo, f, c, dw, sp=None, post=None):
        if len(numeri) < dimensione:
            return []
        sp = sp or {n: 0.0 for n in range(1, 91)}

        def conta(insiemi):
            coppie = {p: 0 for p in combinations(sorted(numeri), 2)}
            for ins in insiemi:
                for a, b in coppie:
                    if a in ins and b in ins:
                        coppie[(a, b)] += 1
            return coppie, (max(coppie.values(), default=0) or 1)

        coppie, mx = conta(set(d) for d in serie[-cls.STORICO:])
        coppie_s, mx_s = conta(set(d) for d in (post or []))
        out = []
        for comb in combinations(sorted(numeri), dimensione):
            pairs = list(combinations(comb, 2))
            base_f = sum(f[n] for n in comb) / len(comb)
            base_c = sum(c[n] for n in comb) / len(comb)
            base_s = sum(sp[n] for n in comb) / len(comb)
            cooc = sum(coppie[q] for q in pairs) / len(pairs) / mx
            cooc_s = sum(coppie_s[q] for q in pairs) / len(pairs) / mx_s
            dist_c = sum(dw.get(cls.dist(*q), 0.0) for q in pairs) / len(pairs)
            sf = 0.7 * base_f + 0.3 * cooc
            sc = 0.5 * base_c + 0.5 * dist_c
            ss = 0.7 * base_s + 0.3 * cooc_s
            if metodo == "Frequenza":
                punteggio = sf
            elif metodo == "Ciclometria":
                punteggio = sc
            elif metodo == "Spia":
                punteggio = ss
            elif metodo == "Combinato + Spia":
                punteggio = (sf + sc + ss) / 3
            else:
                punteggio = 0.5 * (sf + sc)
            out.append({"numeri": comb, "punteggio": punteggio,
                        "distanze": [cls.dist(*q) for q in pairs]})
        out.sort(key=lambda r: (-r["punteggio"], r["numeri"]))
        return out

    # ---------------------------------------------------- verifica storica
    @staticmethod
    def prob_casuale(k, colpi, minimo):
        """Probabilita' a caso che, entro `colpi` estrazioni, escano almeno
        `minimo` dei k numeri scelti nella stessa estrazione (5 su 90)."""
        tot = math.comb(90, 5)
        p = sum(math.comb(k, i) * math.comb(90 - k, 5 - i)
                for i in range(minimo, min(k, 5) + 1)) / tot
        return 1 - (1 - p) ** colpi

    @classmethod
    def verifica(cls, serie, metodo, k, colpi, prove=150, trig=None, filtro=False):
        """Rifa' la previsione in passato: per ogni data prende i k numeri
        scelti col solo storico precedente e controlla se entro `colpi`
        estrazioni escono un ambo / un terno tra quei numeri.
        Se la previsione usa la spia, si provano solo le date in cui la spia
        era 'attiva' (uscita negli ultimi `colpi` colpi), come nell'uso reale."""
        usa = trig is not None and (filtro or metodo in cls.SPIA_METODI)
        fine = len(serie) - colpi
        inizio = max(60, fine - (1000 if usa else prove))
        tempi = range(inizio, fine)
        if usa:
            tempi = [t for t in tempi if any(trig[max(0, t - colpi):t])]
        tempi = list(tempi)[-prove:]
        if len(tempi) < 20:
            return None
        ambo = terno = 0
        for t in tempi:
            tr = trig[:t] if trig is not None else None
            base, post = cls._prepara(serie[:t], tr, colpi, metodo, filtro)
            s = cls.punteggi_numeri(serie[:t], metodo, base, post)[0]
            scelti = set(cls.scegli(s, k))
            h2 = h3 = False
            for d in serie[t:t + colpi]:
                m = len(scelti & set(d))
                h2 = h2 or m >= 2
                h3 = h3 or m >= 3
            ambo += h2
            terno += h3
        n = len(tempi)
        return {"prove": n, "ambo": ambo, "terno": terno,
                "p_ambo": cls.prob_casuale(k, colpi, 2),
                "p_terno": cls.prob_casuale(k, colpi, 3),
                "solo_spia": usa}

    # ------------------------------------------------------------ insieme
    @classmethod
    def calcola(cls, serie, metodo, k, colpi, trig=None, filtro=False):
        base, post = cls._prepara(serie, trig, colpi, metodo, filtro)
        s, f, c, sp, info, dw = cls.punteggi_numeri(serie, metodo, base, post)
        numeri = cls.scegli(s, k)
        fonte = base if base is not None else serie
        info_spia = None
        if trig is not None:
            ult = [i for i, t in enumerate(trig) if t]
            da = len(serie) - 1 - ult[-1] if ult else None
            info_spia = {"volte": len(ult), "da": da,
                         "attiva": da is not None and da < colpi}
        return {
            "numeri": [(n, s[n], info[n][0], info[n][1], sp[n]) for n in numeri],
            "dominanti": dw,
            "ambi": cls.classifica(numeri, 2, fonte, metodo, f, c, dw, sp, post),
            "terni": cls.classifica(numeri, 3, fonte, metodo, f, c, dw, sp, post),
            "verifica": cls.verifica(serie, metodo, k, colpi, trig=trig, filtro=filtro),
            "spia": info_spia,
        }


def numeri_estrazione(v, ruota):
    """Numeri di un'estrazione su una ruota, oppure di tutte le ruote se ruota è None."""
    if ruota:
        return v.get(ruota, [])
    return [x for r in RUOTE for x in v.get(r, [])]


def calcola_previsione(per_data, ruota, metodo, k, colpi, da_iso, a_iso, spia=None, spia_w=None, filtro=False):
    """Prepara la serie della ruota e chiama PrevisioneLotto.calcola. Alza ValueError con un messaggio chiaro."""
    usa_spia = filtro or metodo in PrevisioneLotto.SPIA_METODI
    if usa_spia and not spia:
        raise ValueError("Per questa tecnica serve un numero spia.")
    date_ok = [d for d in sorted(per_data)
               if da_iso <= d <= a_iso and len(per_data[d].get(ruota, [])) == 5]
    if len(date_ok) < 60:
        raise ValueError(f"Servono almeno 60 estrazioni sulla ruota scelta nell'intervallo (trovate {len(date_ok)}).")
    serie = [per_data[d][ruota] for d in date_ok]
    trig = None
    if usa_spia:
        trig = [spia in numeri_estrazione(per_data[d], spia_w) for d in date_ok]
        if not any(trig):
            raise ValueError(f"La spia {spia:02d} non compare nell'intervallo scelto: non posso usarla.")
    res = PrevisioneLotto.calcola(serie, metodo, k, colpi, trig, filtro)
    if res["spia"] is not None:
        res["spia"].update(numero=spia, filtro=filtro,
                           ruota="tutte le ruote" if spia_w is None else NOMI_RUOTE.get(spia_w, spia_w))
    return {"res": res, "ruota": ruota, "metodo": metodo, "k": k, "colpi": colpi,
            "n_estr": len(serie), "ultima": date_ok[-1]}


def testo_previsione(p):
    """Trasforma il risultato in righe (testo, stile) con stile in {'', 'h', 'ok', 'warn', 'muted'}."""
    res, wheel, metodo, k, colpi = p["res"], p["ruota"], p["metodo"], p["k"], p["colpi"]
    ultima = date.fromisoformat(p["ultima"])
    out = [(f"PREVISIONE - {NOMI_RUOTE.get(wheel, wheel)} ({wheel})\n", "h")]
    sp = res.get("spia")
    filtrata = bool(sp and sp.get("filtro"))
    out.append((f"Tecnica: {metodo}{' (storico filtrato sulla spia)' if filtrata else ''}"
                f"   |   Numeri: {k}   |   Colpi: {colpi}\n", ""))
    out.append((f"Basata su {p['n_estr']} estrazioni fino al {ultima:%d/%m/%Y}.\n", "muted"))
    if sp is not None:
        da = sp["da"]
        stato = ("mai uscita nell'intervallo" if da is None else
                 "uscita nell'ultima estrazione" if da == 0 else f"uscita {da + 1} estrazioni fa")
        out.append((f"Spia {sp['numero']:02d} su {sp['ruota']}: {sp['volte']} presenze, {stato}.\n", "muted"))
        out.append((f"Nella finestra di {colpi} colpi la spia e' {'ATTIVA' if sp['attiva'] else 'non attiva'}.\n",
                    "ok" if sp["attiva"] else "warn"))
        if sp["volte"] < 10:
            out.append(("Poche presenze della spia: i risultati sono poco significativi.\n", "warn"))
    out.append(("\nNUMERI SELEZIONATI\n", "h"))
    for n, sc, rec, rit, spv in res["numeri"]:
        riga = (f"  {n:02d}   indice {sc * 100:5.1f}   uscite recenti {rec:2d}/{PrevisioneLotto.FINESTRA}"
                f"   ritardo {rit:3d}")
        if metodo in PrevisioneLotto.SPIA_METODI:
            riga += f"   dopo spia {spv * 100:5.1f}"
        out.append((riga + "\n", ""))
    dom = res["dominanti"]
    if dom:
        out.append((f"\nDistanze ciclometriche dominanti (cerchio di 90): "
                    f"{', '.join(str(c) for c in sorted(dom, key=lambda c: -dom[c]))}\n", "muted"))
    for titolo, chiave, minimo in (("AMBI", "ambi", 2), ("TERNI", "terni", 3)):
        out.append((f"\n{titolo}\n", "h"))
        lista = res[chiave]
        if not lista:
            out.append((f"  Servono almeno {minimo} numeri selezionati.\n", "warn"))
            continue
        top = lista[0]["punteggio"] or 1.0
        for i, r in enumerate(lista[:15], 1):
            comb = "-".join(f"{n:02d}" for n in r["numeri"])
            dist = "/".join(str(d) for d in r["distanze"])
            out.append((f"  {i:2d}. {comb:<12} indice {r['punteggio'] / top * 100:5.1f}   dist. {dist}\n", ""))
        if len(lista) > 15:
            out.append((f"  ... altre {len(lista) - 15} combinazioni\n", "muted"))
    out.append(("\nVERIFICA STORICA\n", "h"))
    v = res["verifica"]
    if not v:
        out.append(("  Storico troppo corto per la verifica.\n", "warn"))
    else:
        quali = "date passate con la spia attiva" if v.get("solo_spia") else "date passate"
        out.append((f"  Rifatta su {v['prove']} {quali}: stessa tecnica, {k} numeri, entro {colpi} colpi.\n", "muted"))
        for nome, hit, pc, minimo in (("Ambo", v["ambo"], v["p_ambo"], 2), ("Terno", v["terno"], v["p_terno"], 3)):
            if k < minimo:
                continue
            reale, atteso = hit / v["prove"] * 100, pc * 100
            out.append((f"  {nome}: uscito {hit}/{v['prove']} volte ({reale:.1f}%)   atteso a caso {atteso:.1f}%\n",
                        "ok" if reale > atteso * 1.25 else ""))
        out.append(("  Se i due valori sono vicini, la tecnica non fa meglio del caso.\n", "muted"))
    out.append(("\nNota: il Lotto e' un gioco casuale, ogni estrazione e' indipendente. Frequenza e ciclometria "
                "descrivono il passato, non lo prolungano nel futuro: e' un'analisi statistica, non una previsione "
                "affidabile.\n", "warn"))
    return out



# ======================================================================
#  INTERFACCIA GRAFICA
# ======================================================================
def main_gui():
    from PySide6.QtCore import Qt, QThread, Signal, QAbstractTableModel, QModelIndex, QDate
    from PySide6.QtGui import QColor, QFont, QShortcut, QKeySequence
    from PySide6.QtWidgets import (
        QApplication, QMainWindow, QWidget, QVBoxLayout, QHBoxLayout, QPushButton, QLabel,
        QTableView, QTableWidget, QTableWidgetItem, QHeaderView, QFileDialog, QMessageBox,
        QProgressBar, QComboBox, QCheckBox, QPlainTextEdit, QStackedWidget, QFrame, QDateEdit,
        QSpinBox, QButtonGroup, QAbstractItemView, QSlider, QDialog, QTextEdit, QGridLayout, QLineEdit)
    import matplotlib
    matplotlib.use("QtAgg")
    from matplotlib.backends.backend_qtagg import FigureCanvasQTAgg
    from matplotlib.figure import Figure

    ACCENTO = "#22d3ee"
    QSS = f"""
    * {{ font-family: "Inter", "Segoe UI", "Noto Sans", sans-serif; font-size: 13px; color: #e6e9ef; }}
    QMainWindow, #contenuto {{ background: #0f1117; }}
    #barra {{ background: #0a0c11; border-right: 1px solid #1d212c; }}
    #marchio {{ font-size: 18px; font-weight: 700; color: {ACCENTO}; padding: 18px 16px 2px 16px; }}
    #sottomarchio {{ color: #6b7385; padding: 0 16px 14px 16px; font-size: 11px; }}
    QPushButton#nav {{ text-align: left; padding: 11px 18px; border: none; border-left: 3px solid transparent;
                      background: transparent; color: #aab1c2; font-size: 14px; }}
    QPushButton#nav:hover {{ background: #141824; color: #fff; }}
    QPushButton#nav:checked {{ background: #141824; color: {ACCENTO}; border-left: 3px solid {ACCENTO}; font-weight: 600; }}
    #titolo {{ font-size: 22px; font-weight: 700; padding-bottom: 2px; }}
    #sotto {{ color: #8b93a7; padding-bottom: 10px; }}
    #scheda {{ background: #161a24; border: 1px solid #222838; border-radius: 12px; }}
    QPushButton {{ background: #1e2433; border: 1px solid #2a3145; border-radius: 8px; padding: 8px 16px; }}
    QPushButton:hover {{ background: #263049; border-color: #3a4566; }}
    QPushButton:disabled {{ color: #5b6376; background: #171b27; }}
    QPushButton#primario {{ background: {ACCENTO}; color: #06232a; border: none; font-weight: 700; }}
    QPushButton#primario:hover {{ background: #67e8f9; }}
    QPushButton#primario:disabled {{ background: #1c5560; color: #0b2a30; }}
    QPushButton#pericolo {{ background: #3a1a22; border-color: #5c2733; color: #ff9aa8; }}
    QComboBox, QDateEdit, QSpinBox {{ background: #1a2030; border: 1px solid #2a3145; border-radius: 8px;
                                      padding: 6px 10px; min-height: 20px; }}
    QComboBox QAbstractItemView {{ background: #1a2030; selection-background-color: #25405a; border: 1px solid #2a3145; }}
    QTableView, QTableWidget {{ background: #121620; alternate-background-color: #151a26; border: 1px solid #222838;
                               border-radius: 10px; gridline-color: #1c2230; selection-background-color: #1d4b5a; }}
    QHeaderView::section {{ background: #1a2030; color: #aab1c2; border: none; border-bottom: 1px solid #2a3145;
                           padding: 8px 6px; font-weight: 600; }}
    QPlainTextEdit {{ background: #0c0f16; border: 1px solid #222838; border-radius: 10px; padding: 8px;
                     font-family: "JetBrains Mono", "DejaVu Sans Mono", monospace; font-size: 12px; }}
    QProgressBar {{ background: #1a2030; border: none; border-radius: 6px; height: 12px; text-align: center; color: transparent; }}
    QProgressBar::chunk {{ background: {ACCENTO}; border-radius: 6px; }}
    QCheckBox {{ spacing: 8px; padding: 4px 0; }}
    QStatusBar {{ background: #0a0c11; color: #8b93a7; border-top: 1px solid #1d212c; }}
    QScrollBar:vertical {{ background: #0f1117; width: 12px; }}
    QScrollBar::handle:vertical {{ background: #2a3145; border-radius: 6px; min-height: 30px; }}
    QScrollBar:horizontal {{ background: #0f1117; height: 12px; }}
    QScrollBar::handle:horizontal {{ background: #2a3145; border-radius: 6px; min-width: 30px; }}
    QScrollBar::add-line, QScrollBar::sub-line {{ width: 0; height: 0; }}
    """

    def scheda():
        f = QFrame()
        f.setObjectName("scheda")
        lay = QVBoxLayout(f)
        lay.setContentsMargins(16, 14, 16, 14)
        return f, lay

    def intestazione(layout, titolo, sotto):
        t = QLabel(titolo)
        t.setObjectName("titolo")
        s = QLabel(sotto)
        s.setObjectName("sotto")
        layout.addWidget(t)
        layout.addWidget(s)

    # ---------------- modello tabella ----------------
    class Modello(QAbstractTableModel):
        def __init__(self):
            super().__init__()
            self.intest, self.righe, self.evidenzia = [], [], None

        def imposta(self, intest, righe, evidenzia=None):
            self.beginResetModel()
            self.intest, self.righe, self.evidenzia = intest, righe, evidenzia
            self.endResetModel()

        def rowCount(self, parent=QModelIndex()):
            return 0 if parent.isValid() else len(self.righe)

        def columnCount(self, parent=QModelIndex()):
            return 0 if parent.isValid() else len(self.intest)

        def headerData(self, sez, orient, role=Qt.ItemDataRole.DisplayRole):
            if role == Qt.ItemDataRole.DisplayRole and orient == Qt.Orientation.Horizontal:
                return self.intest[sez]
            return None

        def data(self, idx, role=Qt.ItemDataRole.DisplayRole):
            if not idx.isValid():
                return None
            v = self.righe[idx.row()][idx.column()]
            if role == Qt.ItemDataRole.DisplayRole:
                return formatta_data(v) if idx.column() == 0 else v
            if role == Qt.ItemDataRole.TextAlignmentRole:
                return int(Qt.AlignmentFlag.AlignCenter)
            if role == Qt.ItemDataRole.BackgroundRole:
                if self.evidenzia and idx.column() >= 2 and self.evidenzia in str(v).split():
                    return QColor(34, 211, 238, 80)
            return None

        def sort(self, colonna, ordine=Qt.SortOrder.AscendingOrder):
            def chiave(r):
                v = r[colonna]
                if colonna == 1:
                    return int(v) if str(v).isdigit() else -1
                return v
            self.layoutAboutToBeChanged.emit()
            self.righe.sort(key=chiave, reverse=(ordine == Qt.SortOrder.DescendingOrder))
            self.layoutChanged.emit()

    # ---------------- pagina Archivio ----------------
    class PaginaArchivio(QWidget):
        def __init__(self, main):
            super().__init__()
            self.main = main
            self.tutte = []
            lay = QVBoxLayout(self)
            lay.setContentsMargins(24, 22, 24, 16)
            intestazione(lay, "Elenco estrazioni", "Tabella con tutte le estrazioni salvate, dalla più recente.")

            f, fl = scheda()
            riga = QHBoxLayout()
            self.da = QDateEdit(); self.a = QDateEdit()
            for w in (self.da, self.a):
                w.setCalendarPopup(True)
                w.setDisplayFormat("dd/MM/yyyy")
                w.setMinimumDate(QDate(1900, 1, 1))
            self.cb_ruota = QComboBox()
            self.cb_ruota.addItem("Tutte le ruote", "")
            for r in RUOTE:
                self.cb_ruota.addItem(NOMI_RUOTE[r], r)
            self.sp_num = QSpinBox()
            self.sp_num.setRange(0, 90)
            self.sp_num.setSpecialValueText("Qualsiasi")
            b_app = QPushButton("Applica filtri")
            b_app.setObjectName("primario")
            b_res = QPushButton("Azzera")
            for t, w in (("Dal", self.da), ("Al", self.a), ("Ruota", self.cb_ruota), ("Numero", self.sp_num)):
                riga.addWidget(QLabel(t)); riga.addWidget(w)
            riga.addStretch(1)
            riga.addWidget(b_res); riga.addWidget(b_app)
            fl.addLayout(riga)
            lay.addWidget(f)
            b_app.clicked.connect(self.applica)
            b_res.clicked.connect(self.azzera)

            self.modello = Modello()
            self.tabella = QTableView()
            self.tabella.setModel(self.modello)
            self.tabella.setAlternatingRowColors(True)
            self.tabella.setSortingEnabled(True)
            self.tabella.verticalHeader().setVisible(False)
            self.tabella.verticalHeader().setDefaultSectionSize(30)
            self.tabella.setEditTriggers(QAbstractItemView.EditTrigger.NoEditTriggers)
            self.tabella.setShowGrid(False)
            lay.addWidget(self.tabella, 1)
            self.info = QLabel("")
            self.info.setObjectName("sotto")
            lay.addWidget(self.info)

        def ricarica(self):
            self.setCursor(Qt.CursorShape.WaitCursor)
            try:
                per_data, concorsi = self.main.per_data, self.main.concorsi
            finally:
                self.unsetCursor()
            self.tutte = []
            for d in sorted(per_data, reverse=True):
                celle = [" ".join(f"{n:02d}" for n in per_data[d].get(r, [])) for r in RUOTE]
                self.tutte.append([d, str(concorsi.get(d, "")), *celle])
            if self.tutte:
                self.da.setDate(QDate.fromString(self.tutte[-1][0], "yyyy-MM-dd"))
                self.a.setDate(QDate.fromString(self.tutte[0][0], "yyyy-MM-dd"))
            self.applica()

        def azzera(self):
            self.cb_ruota.setCurrentIndex(0)
            self.sp_num.setValue(0)
            if self.tutte:
                self.da.setDate(QDate.fromString(self.tutte[-1][0], "yyyy-MM-dd"))
                self.a.setDate(QDate.fromString(self.tutte[0][0], "yyyy-MM-dd"))
            self.applica()

        def applica(self):
            if not self.tutte:
                self.modello.imposta(["Data", "Concorso"] + RUOTE, [])
                self.info.setText("Archivio vuoto: vai in «Importa CSV» per caricare le estrazioni.")
                return
            d1 = self.da.date().toString("yyyy-MM-dd")
            d2 = self.a.date().toString("yyyy-MM-dd")
            ruota = self.cb_ruota.currentData()
            num = self.sp_num.value()
            token = f"{num:02d}" if num else None
            if ruota:
                col = 2 + RUOTE.index(ruota)
                intest = ["Data", "Concorso", NOMI_RUOTE[ruota]]
                idx = [0, 1, col]
            else:
                intest = ["Data", "Concorso"] + [NOMI_RUOTE[r] for r in RUOTE]
                idx = list(range(len(intest)))
            righe = []
            for r in self.tutte:
                if not (d1 <= r[0] <= d2):
                    continue
                vis = [r[i] for i in idx]
                if ruota and not vis[2]:
                    continue
                if token and not any(token in str(c).split() for c in vis[2:]):
                    continue
                righe.append(vis)
            self.modello.imposta(intest, righe, token)
            self.tabella.horizontalHeader().setSectionResizeMode(QHeaderView.ResizeMode.Stretch)
            self.tabella.horizontalHeader().setSectionResizeMode(0, QHeaderView.ResizeMode.ResizeToContents)
            self.info.setText(f"{len(righe):,} estrazioni mostrate su {len(self.tutte):,}".replace(",", "."))

    # ---------------- worker ----------------
    class ImportWorker(QThread):
        avanza = Signal(int, str)
        fatto = Signal(dict)
        errore = Signal(str)

        def __init__(self, path, modo):
            super().__init__()
            self.path, self.modo = path, modo

        def run(self):
            try:
                self.avanza.emit(2, "Lettura del file…")
                records, rep = leggi_csv(self.path, lambda p, m: self.avanza.emit(p, m))
                if not records:
                    self.errore.emit("Nessuna riga valida trovata nel file.\n"
                                     + "\n".join(rep["esempi"]))
                    return
                scritti = salva_records(records, self.modo,
                                        lambda p, m: self.avanza.emit(60 + int(p * 0.4), m))
                rep["scritti"] = scritti
                self.avanza.emit(100, "Fatto")
                self.fatto.emit(rep)
            except Exception as e:  # noqa
                logger.exception("Errore import")
                self.errore.emit(str(e))

    class AggiornaWorker(QThread):
        avanza = Signal(int, str)
        riga = Signal(str)
        fatto = Signal(dict)
        errore = Signal(str)

        def __init__(self, fonti):
            super().__init__()
            self.fonti, self._stop = fonti, False

        def annulla(self):
            self._stop = True

        def run(self):
            try:
                ultima = ultima_data()
                da = (date.fromisoformat(ultima) + timedelta(days=1)) if ultima \
                    else date.today() - timedelta(days=60)
                da_iso = da.isoformat()
                self.riga.emit(f"Cerco estrazioni dal {da:%d/%m/%Y} in poi")
                risultati = {}
                for i, f in enumerate(self.fonti):
                    if self._stop:
                        break
                    self.avanza.emit(int(i * 80 / max(len(self.fonti), 1)), f"Scarico da {f.nome}…")
                    try:
                        r = f.scarica(da_iso, lambda: self._stop)
                        self.riga.emit(f"✔ {f.nome}: {len(r)} date trovate")
                        if r:
                            risultati[f.nome] = r
                    except Exception as e:  # noqa
                        logger.warning("Fonte %s fallita: %s", f.nome, e)
                        self.riga.emit(f"✖ {f.nome}: non raggiungibile o struttura cambiata ({type(e).__name__})")
                if self._stop:
                    self.riga.emit("Aggiornamento annullato.")
                    self.fatto.emit({"annullato": True})
                    return
                self.avanza.emit(85, "Verifica incrociata…")
                records, conflitti, n_date = unisci_fonti(risultati)
                for d, ruota, versioni in conflitti:
                    dettaglio = " | ".join(f"{n}: {' '.join(map(str, x))}" for n, x in versioni.items())
                    self.riga.emit(f"⚠ CONFLITTO {d} {NOMI_RUOTE[ruota]} → {dettaglio}")
                scritti = salva_records(records, "Aggiungi solo nuove") if records else 0
                self.avanza.emit(100, "Fatto")
                self.fatto.emit({"date": n_date, "scritti": scritti, "conflitti": len(conflitti),
                                 "fonti_ok": len(risultati)})
            except Exception as e:  # noqa
                logger.exception("Errore aggiornamento")
                self.errore.emit(str(e))

    # ---------------- pagina Importa ----------------
    class PaginaImporta(QWidget):
        dati_cambiati = Signal()

        def __init__(self):
            super().__init__()
            self.worker = None
            lay = QVBoxLayout(self)
            lay.setContentsMargins(24, 22, 24, 16)
            intestazione(lay, "Importa CSV",
                         "Formato: Concorso;Data;BA_1…NZ_5 (una riga per data). Le date invertite vengono corrette da sole.")
            f, fl = scheda()
            riga = QHBoxLayout()
            self.cb_modo = QComboBox()
            self.cb_modo.addItems(["Aggiungi solo nuove", "Aggiorna esistenti", "Sostituisci tutto"])
            self.btn = QPushButton("Scegli file CSV e importa…")
            self.btn.setObjectName("primario")
            riga.addWidget(QLabel("Modalità"))
            riga.addWidget(self.cb_modo)
            riga.addStretch(1)
            riga.addWidget(self.btn)
            fl.addLayout(riga)
            self.barra = QProgressBar()
            self.barra.setValue(0)
            fl.addWidget(self.barra)
            lay.addWidget(f)
            self.log = QPlainTextEdit()
            self.log.setReadOnly(True)
            lay.addWidget(self.log, 1)
            self.btn.clicked.connect(self.scegli)

        def scegli(self):
            path, _ = QFileDialog.getOpenFileName(self, "Seleziona il CSV", "", "CSV (*.csv *.txt);;Tutti i file (*)")
            if not path:
                return
            modo = self.cb_modo.currentText()
            if modo == "Sostituisci tutto":
                if QMessageBox.question(self, "Sostituisci tutto",
                                        "L'archivio attuale verrà cancellato e rimpiazzato dal file "
                                        "(prima viene fatto un backup). Continuare?") != QMessageBox.StandardButton.Yes:
                    return
            self.log.clear()
            self.log.appendPlainText(f"File: {path}\nModalità: {modo}\n")
            self.btn.setEnabled(False)
            self.worker = ImportWorker(path, modo)
            self.worker.avanza.connect(lambda p, m: self.barra.setValue(p))
            self.worker.fatto.connect(self.finito)
            self.worker.errore.connect(self.fallito)
            self.worker.start()

        def finito(self, rep):
            self.btn.setEnabled(True)
            self.log.appendPlainText(
                f"IMPORTAZIONE COMPLETATA\n"
                f"  Formato riconosciuto: {rep['formato']}\n"
                f"  Date con estrazioni: {rep['date']}\n"
                f"  Numeri letti: {rep['numeri']}\n"
                f"  Numeri scritti nel database: {rep['scritti']}\n"
                f"  Date invertite corrette: {rep['date_corrette']}\n"
                f"  Righe scartate: {rep['scartate']}   Ruote scartate: {rep['ruote_scartate']}   "
                f"Duplicati ignorati: {rep['duplicati']}")
            if rep["esempi"]:
                self.log.appendPlainText("\nPrimi problemi trovati:\n  " + "\n  ".join(rep["esempi"]))
            self.dati_cambiati.emit()

        def fallito(self, msg):
            self.btn.setEnabled(True)
            self.barra.setValue(0)
            self.log.appendPlainText(f"ERRORE: {msg}")
            QMessageBox.critical(self, "Importazione non riuscita", msg)

    # ---------------- pagina Aggiorna ----------------
    class PaginaAggiorna(QWidget):
        dati_cambiati = Signal()

        def __init__(self):
            super().__init__()
            self.worker = None
            self.fonti = carica_fonti()
            lay = QVBoxLayout(self)
            lay.setContentsMargins(24, 22, 24, 16)
            intestazione(lay, "Aggiorna online",
                         "Scarica le ultime estrazioni da più siti e le confronta: vale la maggioranza, i conflitti vengono segnalati.")
            f, fl = scheda()
            self.checks = []
            for c in self.fonti:
                cb = QCheckBox(f"{c.get('nome')}   —   {c.get('urls', [''])[0] if c.get('urls') else ''}")
                cb.setChecked(bool(c.get("attiva", True)))
                self.checks.append(cb)
                fl.addWidget(cb)
            riga = QHBoxLayout()
            self.b_start = QPushButton("Aggiorna ora")
            self.b_start.setObjectName("primario")
            self.b_stop = QPushButton("Annulla")
            self.b_stop.setEnabled(False)
            self.b_html = QPushButton("Prova il parser su un file HTML…")
            riga.addWidget(self.b_start); riga.addWidget(self.b_stop)
            riga.addStretch(1); riga.addWidget(self.b_html)
            fl.addLayout(riga)
            self.barra = QProgressBar()
            fl.addWidget(self.barra)
            lay.addWidget(f)
            self.log = QPlainTextEdit()
            self.log.setReadOnly(True)
            lay.addWidget(self.log, 1)
            nota = QLabel("Gli indirizzi dei siti sono nel file fonti.json (accanto allo script): se un sito cambia "
                          "pagina o struttura, modificalo lì. Se un sito non viene letto, usa «Prova il parser» "
                          "con la pagina salvata dal browser (Ctrl+S).")
            nota.setObjectName("sotto")
            nota.setWordWrap(True)
            lay.addWidget(nota)
            self.b_start.clicked.connect(self.avvia)
            self.b_stop.clicked.connect(self.annulla)
            self.b_html.clicked.connect(self.prova_html)

        def avvia(self):
            attive = [FonteLotto(c) for c, cb in zip(self.fonti, self.checks) if cb.isChecked()]
            if not attive:
                QMessageBox.warning(self, "Nessuna fonte", "Seleziona almeno un sito.")
                return
            self.log.clear()
            self.barra.setValue(0)
            self.b_start.setEnabled(False)
            self.b_stop.setEnabled(True)
            self.worker = AggiornaWorker(attive)
            self.worker.avanza.connect(lambda p, m: self.barra.setValue(p))
            self.worker.riga.connect(self.log.appendPlainText)
            self.worker.fatto.connect(self.finito)
            self.worker.errore.connect(self.fallito)
            self.worker.start()

        def annulla(self):
            if self.worker:
                self.worker.annulla()

        def finito(self, ris):
            self.b_start.setEnabled(True)
            self.b_stop.setEnabled(False)
            if ris.get("annullato"):
                return
            if ris["scritti"] == 0:
                self.log.appendPlainText("\nNessuna estrazione nuova trovata (o nessun sito leggibile). "
                                         "Non è stato modificato nulla.")
            else:
                self.log.appendPlainText(f"\nAGGIORNATO: {ris['date']} nuove date, {ris['scritti']} numeri; "
                                         f"conflitti tra fonti: {ris['conflitti']}")
                self.dati_cambiati.emit()

        def fallito(self, msg):
            self.b_start.setEnabled(True)
            self.b_stop.setEnabled(False)
            self.log.appendPlainText(f"ERRORE: {msg}")

        def prova_html(self):
            path, _ = QFileDialog.getOpenFileName(self, "Pagina HTML salvata", "", "HTML (*.html *.htm);;Tutti (*)")
            if not path:
                return
            try:
                with open(path, encoding="utf-8", errors="replace") as fh:
                    ris = parse_estrazioni_testo(estrai_testo(fh.read()))
            except Exception as e:  # noqa
                self.log.appendPlainText(f"ERRORE: {e}")
                return
            self.log.appendPlainText(f"\nParser su {os.path.basename(path)}: {len(ris)} date trovate")
            for d in sorted(ris)[-5:]:
                self.log.appendPlainText(f"  {d}: " + ", ".join(f"{r} {' '.join(map(str, n))}" for r, n in ris[d].items()))
            if not ris:
                self.log.appendPlainText("  Nessuna estrazione riconosciuta in questa pagina.")

    # ---------------- pagina Controllo date ----------------
    class PaginaControllo(QWidget):
        dati_cambiati = Signal()

        def __init__(self):
            super().__init__()
            self.problemi = []
            lay = QVBoxLayout(self)
            lay.setContentsMargins(24, 22, 24, 16)
            intestazione(lay, "Controllo date",
                         "Trova date invertite, fuori sequenza, buchi nel calendario e giorni sospetti.")
            f, fl = scheda()
            riga = QHBoxLayout()
            self.b_ctrl = QPushButton("Controlla date")
            self.b_ctrl.setObjectName("primario")
            self.b_auto = QPushButton("Correggi tutte le certe")
            self.b_una = QPushButton("Correggi la riga selezionata")
            self.b_undo = QPushButton("Annulla ultima correzione")
            for b in (self.b_ctrl, self.b_auto, self.b_una):
                riga.addWidget(b)
            riga.addStretch(1)
            riga.addWidget(self.b_undo)
            fl.addLayout(riga)
            lay.addWidget(f)
            self.tab = QTableWidget(0, 5)
            self.tab.setHorizontalHeaderLabels(["Problema", "Data", "Dettaglio", "Proposta", "Certezza"])
            self.tab.horizontalHeader().setSectionResizeMode(2, QHeaderView.ResizeMode.Stretch)
            self.tab.setSelectionBehavior(QAbstractItemView.SelectionBehavior.SelectRows)
            self.tab.setEditTriggers(QAbstractItemView.EditTrigger.NoEditTriggers)
            self.tab.verticalHeader().setVisible(False)
            lay.addWidget(self.tab, 1)
            self.info = QLabel("")
            self.info.setObjectName("sotto")
            lay.addWidget(self.info)
            self.b_ctrl.clicked.connect(self.controlla)
            self.b_auto.clicked.connect(self.corr_certe)
            self.b_una.clicked.connect(self.corr_una)
            self.b_undo.clicked.connect(self.annulla)

        def controlla(self):
            self.setCursor(Qt.CursorShape.WaitCursor)
            try:
                self.problemi = controlla_date()
            finally:
                self.unsetCursor()
            self.tab.setRowCount(len(self.problemi))
            for i, p in enumerate(self.problemi):
                vals = [p["tipo"], p["data"], p["dettaglio"], p["nuova"] or "—", "Certa" if p["certa"] else "Da rivedere"]
                for j, v in enumerate(vals):
                    it = QTableWidgetItem(v)
                    if p["certa"]:
                        it.setForeground(QColor("#4ade80"))
                    self.tab.setItem(i, j, it)
            self.tab.resizeColumnsToContents()
            self.tab.horizontalHeader().setSectionResizeMode(2, QHeaderView.ResizeMode.Stretch)
            certe = sum(1 for p in self.problemi if p["certa"])
            self.info.setText(f"{len(self.problemi)} segnalazioni, di cui {certe} correggibili con certezza."
                              if self.problemi else "Nessun problema trovato: le date sono coerenti.")

        def corr_certe(self):
            certe = [p for p in self.problemi if p["certa"] and p["nuova"]]
            if not certe:
                QMessageBox.information(self, "Nessuna correzione", "Non ci sono correzioni certe da applicare.")
                return
            if QMessageBox.question(self, "Correzione automatica",
                                    f"Correggo {len(certe)} date? (viene fatto un backup e ogni modifica è annullabile)"
                                    ) != QMessageBox.StandardButton.Yes:
                return
            backup_db()
            fatte, saltate = 0, 0
            for p in certe:
                try:
                    correggi_data(p["data"], p["nuova"], f"Automatica: {p['tipo']}")
                    fatte += 1
                except ValueError:
                    saltate += 1
            QMessageBox.information(self, "Fatto", f"Corrette: {fatte}. Saltate: {saltate}.")
            self.dati_cambiati.emit()
            self.controlla()

        def corr_una(self):
            r = self.tab.currentRow()
            if r < 0 or r >= len(self.problemi):
                QMessageBox.information(self, "Seleziona una riga", "Clicca prima una riga della tabella.")
                return
            p = self.problemi[r]
            if not p["nuova"]:
                QMessageBox.information(self, "Nessuna proposta",
                                        "Per questa segnalazione non c'è una correzione automatica: va rivista a mano.")
                return
            if QMessageBox.question(self, "Correggi data", f"Cambio {p['data']} → {p['nuova']}?"
                                    ) != QMessageBox.StandardButton.Yes:
                return
            try:
                backup_db()
                correggi_data(p["data"], p["nuova"], f"Manuale: {p['tipo']}")
            except ValueError as e:
                QMessageBox.warning(self, "Non posso correggere", str(e))
                return
            self.dati_cambiati.emit()
            self.controlla()

        def annulla(self):
            try:
                r = annulla_ultima_correzione()
            except ValueError as e:
                QMessageBox.warning(self, "Non posso annullare", str(e))
                return
            if r is None:
                QMessageBox.information(self, "Niente da annullare", "Nessuna correzione registrata.")
                return
            QMessageBox.information(self, "Annullata", f"Ripristinata la data {r[0]} (era {r[1]}).")
            self.dati_cambiati.emit()
            self.controlla()

    # ---------------- pagina Statistiche ----------------
    class PaginaStatistiche(QWidget):
        def __init__(self):
            super().__init__()
            lay = QVBoxLayout(self)
            lay.setContentsMargins(24, 22, 24, 16)
            intestazione(lay, "Statistiche", "Frequenze e ritardi per ruota. Sono dati storici, non previsioni.")
            f, fl = scheda()
            riga = QHBoxLayout()
            self.cb_ruota = QComboBox()
            for r in RUOTE:
                self.cb_ruota.addItem(NOMI_RUOTE[r], r)
            self.cb_fin = QComboBox()
            for t, v in (("Tutto l'archivio", 0), ("Ultime 100", 100), ("Ultime 500", 500), ("Ultime 1000", 1000)):
                self.cb_fin.addItem(t, v)
            b = QPushButton("Calcola")
            b.setObjectName("primario")
            riga.addWidget(QLabel("Ruota")); riga.addWidget(self.cb_ruota)
            riga.addWidget(QLabel("Periodo")); riga.addWidget(self.cb_fin)
            riga.addStretch(1); riga.addWidget(b)
            fl.addLayout(riga)
            lay.addWidget(f)
            corpo = QHBoxLayout()
            self.fig = Figure(figsize=(7, 4), facecolor="#121620")
            self.canvas = FigureCanvasQTAgg(self.fig)
            corpo.addWidget(self.canvas, 3)
            self.tab = QTableWidget(0, 3)
            self.tab.setHorizontalHeaderLabels(["Numero", "Ritardo", "Uscite"])
            self.tab.verticalHeader().setVisible(False)
            self.tab.setEditTriggers(QAbstractItemView.EditTrigger.NoEditTriggers)
            self.tab.horizontalHeader().setSectionResizeMode(QHeaderView.ResizeMode.Stretch)
            corpo.addWidget(self.tab, 1)
            lay.addLayout(corpo, 1)
            self.info = QLabel("")
            self.info.setObjectName("sotto")
            lay.addWidget(self.info)
            b.clicked.connect(self.calcola)

        def calcola(self):
            per_data, _ = carica_archivio()
            ruota = self.cb_ruota.currentData()
            tot, freq, rit = calcola_statistiche(per_data, ruota, self.cb_fin.currentData() or None)
            self.fig.clear()
            ax = self.fig.add_subplot(111)
            ax.set_facecolor("#121620")
            ax.bar(range(1, 91), [freq.get(n, 0) for n in range(1, 91)], color=ACCENTO, width=0.8)
            ax.set_title(f"Uscite per numero — {NOMI_RUOTE[ruota]}", color="#e6e9ef")
            ax.tick_params(colors="#8b93a7")
            for s in ax.spines.values():
                s.set_color("#2a3145")
            ax.set_xlim(0, 91)
            self.fig.tight_layout()
            self.canvas.draw()
            top = sorted(range(1, 91), key=lambda n: -rit[n])[:15]
            self.tab.setRowCount(len(top))
            for i, n in enumerate(top):
                for j, v in enumerate((n, rit[n], freq.get(n, 0))):
                    it = QTableWidgetItem(str(v))
                    it.setTextAlignment(Qt.AlignmentFlag.AlignCenter)
                    self.tab.setItem(i, j, it)
            self.info.setText(f"{tot} estrazioni analizzate. A destra i 15 numeri con il ritardo maggiore." if tot
                              else "Nessuna estrazione per questa ruota.")

    # ---------------- pagina Impostazioni ----------------
    class PaginaImpostazioni(QWidget):
        dati_cambiati = Signal()

        def __init__(self):
            super().__init__()
            lay = QVBoxLayout(self)
            lay.setContentsMargins(24, 22, 24, 16)
            intestazione(lay, "Impostazioni e dati", "Esportazione, backup e informazioni sul database.")
            f, fl = scheda()
            self.lbl = QLabel("")
            self.lbl.setWordWrap(True)
            fl.addWidget(self.lbl)
            riga = QHBoxLayout()
            b1 = QPushButton("Esporta CSV…")
            b1.setObjectName("primario")
            b2 = QPushButton("Backup ora")
            b3 = QPushButton("Svuota archivio…")
            b3.setObjectName("pericolo")
            for b in (b1, b2, b3):
                riga.addWidget(b)
            riga.addStretch(1)
            fl.addLayout(riga)
            lay.addWidget(f)
            lay.addStretch(1)
            b1.clicked.connect(self.esporta)
            b2.clicked.connect(self.backup)
            b3.clicked.connect(self.svuota)
            self.aggiorna()

        def aggiorna(self):
            r = riepilogo_db()
            self.lbl.setText(f"Database: {DB_FILE}\nBackup: {BACKUP_DIR}\nFonti online: {FONTI_FILE}\n"
                             f"Estrazioni salvate: {r['date']}  ({r['prima'] or '—'} → {r['ultima'] or '—'})")

        def esporta(self):
            path, _ = QFileDialog.getSaveFileName(self, "Esporta CSV", "storico_estrazioni.csv", "CSV (*.csv)")
            if path:
                try:
                    n = esporta_csv(path)
                    QMessageBox.information(self, "Esportato", f"{n} estrazioni salvate in\n{path}")
                except OSError as e:
                    QMessageBox.critical(self, "Errore", str(e))

        def backup(self):
            p = backup_db()
            QMessageBox.information(self, "Backup", f"Creato:\n{p}" if p else "Niente da salvare.")

        def svuota(self):
            if QMessageBox.question(self, "Svuota archivio",
                                    "Cancello TUTTE le estrazioni dal database? (viene fatto prima un backup)"
                                    ) != QMessageBox.StandardButton.Yes:
                return
            backup_db()
            with closing(get_conn()) as c:
                c.execute("DELETE FROM estrazioni")
                c.commit()
            self.dati_cambiati.emit()

    # ================= funzioni di supporto per le nuove pagine =================
    def combo_ruote(tutte=True):
        cb = QComboBox()
        if tutte:
            cb.addItem("Tutte le ruote", "")
        for r in RUOTE:
            cb.addItem(NOMI_RUOTE[r], r)
        return cb

    def codice(cb):
        return cb.currentData() or None

    def data_edit(iso):
        w = QDateEdit()
        w.setCalendarPopup(True)
        w.setDisplayFormat("dd/MM/yyyy")
        w.setMinimumDate(QDate(1900, 1, 1))
        w.setDate(QDate.fromString(iso, "yyyy-MM-dd"))
        return w

    def iso_di(w):
        return w.date().toString("yyyy-MM-dd")

    def spin(minimo, massimo, valore):
        s = QSpinBox()
        s.setRange(minimo, massimo)
        s.setValue(valore)
        return s

    def voce(testo, colore=None, centro=True):
        it = QTableWidgetItem(str(testo))
        if centro:
            it.setTextAlignment(Qt.AlignmentFlag.AlignCenter)
        if colore:
            it.setForeground(QColor(colore))
        return it

    def colore_giudizio(z):
        return "#4ade80" if z >= 2 else ("#f87171" if z <= -2 else None)

    def stile_palla(verde=False, blu=False, vuota=False):
        if vuota:
            return "background: transparent; border: 1px dashed #222838; border-radius: 19px; color: transparent;"
        if verde and blu:
            bg, bordo = "#16a34a", "3px solid #3b82f6"
        elif verde:
            bg, bordo = "#16a34a", "2px solid #4ade80"
        elif blu:
            bg, bordo = "#2563eb", "2px solid #60a5fa"
        else:
            bg, bordo = "#1e2433", "2px solid #2a3145"
        col = "#ffffff" if (verde or blu) else "#cbd2e0"
        return f"background: {bg}; border: {bordo}; border-radius: 19px; color: {col}; font-weight: 700;"

    # ---------------- pagina Archivio grafico ----------------
    class PaginaGrafica(QWidget):
        def __init__(self, main):
            super().__init__()
            self.main = main
            self.date = []
            self.idx = -1
            self.spia, self.spia_w, self.res_w, self.blu, self.colpi = 0, None, None, set(), 10
            self.trig = []
            lay = QVBoxLayout(self)
            lay.setContentsMargins(24, 22, 24, 16)
            intestazione(lay, "Archivio",
                         "Una estrazione alla volta: scorri con i pulsanti, lo slider o le frecce della tastiera. "
                         "Spia in verde, numeri frequenti in blu.")

            f, fl = scheda()
            nav = QHBoxLayout()
            self.b_primo, self.b_prec = QPushButton("⏮"), QPushButton("◀")
            self.b_succ, self.b_ultimo = QPushButton("▶"), QPushButton("⏭")
            self.b_sp_prec, self.b_sp_succ = QPushButton("◀ spia"), QPushButton("spia ▶")
            for b in (self.b_primo, self.b_prec, self.b_succ, self.b_ultimo):
                b.setFixedWidth(46)
                nav.addWidget(b)
            self.slider = QSlider(Qt.Orientation.Horizontal)
            nav.addWidget(self.slider, 1)
            nav.addWidget(self.b_sp_prec)
            nav.addWidget(self.b_sp_succ)
            self.d_vai = data_edit("2026-01-01")
            self.b_vai = QPushButton("Vai alla data")
            nav.addWidget(self.d_vai)
            nav.addWidget(self.b_vai)
            fl.addLayout(nav)

            ev = QHBoxLayout()
            self.sp_spia = spin(0, 90, 0)
            self.sp_spia.setSpecialValueText("nessuna")
            self.cb_sw, self.cb_rw = combo_ruote(), combo_ruote()
            self.ed_blu = QLineEdit()
            self.ed_blu.setPlaceholderText("numeri blu, es. 7 23 41 55 88")
            self.sp_colpi = spin(1, 50, 10)
            b_app = QPushButton("Applica colori")
            b_app.setObjectName("primario")
            for t, w in (("Spia", self.sp_spia), ("su", self.cb_sw), ("Risultati su", self.cb_rw),
                         ("Colpi", self.sp_colpi)):
                ev.addWidget(QLabel(t))
                ev.addWidget(w)
            ev.addWidget(self.ed_blu, 1)
            ev.addWidget(b_app)
            fl.addLayout(ev)
            lay.addWidget(f)

            corpo = QHBoxLayout()
            fb, fbl = scheda()
            self.titolo = QLabel("")
            self.titolo.setObjectName("titolo")
            fbl.addWidget(self.titolo)
            griglia = QGridLayout()
            griglia.setHorizontalSpacing(6)
            griglia.setVerticalSpacing(5)
            self.palle = []
            for i, r in enumerate(RUOTE):
                et = QLabel(NOMI_RUOTE[r])
                et.setMinimumWidth(80)
                griglia.addWidget(et, i, 0)
                riga = []
                for k in range(5):
                    p = QLabel("")
                    p.setFixedSize(38, 38)
                    p.setAlignment(Qt.AlignmentFlag.AlignCenter)
                    p.setStyleSheet(stile_palla(vuota=True))
                    griglia.addWidget(p, i, k + 1)
                    riga.append(p)
                self.palle.append(riga)
            fbl.addLayout(griglia)
            fbl.addStretch(1)
            fb.setFixedWidth(400)
            corpo.addWidget(fb)

            fd, fdl = scheda()
            self.lbl_dopo = QLabel("Colpi successivi")
            self.lbl_dopo.setObjectName("sotto")
            fdl.addWidget(self.lbl_dopo)
            self.tab_dopo = QTableWidget(0, 3)
            self.tab_dopo.verticalHeader().setVisible(False)
            self.tab_dopo.setEditTriggers(QAbstractItemView.EditTrigger.NoEditTriggers)
            fdl.addWidget(self.tab_dopo, 1)
            self.info = QLabel("")
            self.info.setObjectName("sotto")
            fdl.addWidget(self.info)
            corpo.addWidget(fd, 1)
            lay.addLayout(corpo, 1)

            self.b_primo.clicked.connect(lambda: self.mostra(0))
            self.b_prec.clicked.connect(lambda: self.mostra(self.idx - 1))
            self.b_succ.clicked.connect(lambda: self.mostra(self.idx + 1))
            self.b_ultimo.clicked.connect(lambda: self.mostra(len(self.date) - 1))
            self.b_sp_prec.clicked.connect(lambda: self.salta_spia(-1))
            self.b_sp_succ.clicked.connect(lambda: self.salta_spia(1))
            self.b_vai.clicked.connect(self.vai_data)
            self.slider.valueChanged.connect(self.mostra)
            b_app.clicked.connect(self.applica)
            for tasto, fn in (("Left", lambda: self.mostra(self.idx - 1)), ("Right", lambda: self.mostra(self.idx + 1))):
                sc = QShortcut(QKeySequence(tasto), self)
                sc.setContext(Qt.ShortcutContext.WidgetWithChildrenShortcut)
                sc.activated.connect(fn)

        def ricarica(self):
            self.date = sorted(self.main.per_data)
            n = len(self.date)
            self.slider.blockSignals(True)
            self.slider.setRange(0, max(n - 1, 0))
            self.slider.blockSignals(False)
            if n:
                self.d_vai.setMinimumDate(QDate.fromString(self.date[0], "yyyy-MM-dd"))
                self.d_vai.setMaximumDate(QDate.fromString(self.date[-1], "yyyy-MM-dd"))
                self.d_vai.setDate(QDate.fromString(self.date[-1], "yyyy-MM-dd"))
            self.calcola_trig()
            self.mostra(n - 1 if self.idx < 0 else min(self.idx, n - 1))

        def calcola_trig(self):
            self.trig = []
            if not self.spia:
                return
            for i, d in enumerate(self.date):
                if self.spia in numeri_estrazione(self.main.per_data[d], self.spia_w):
                    self.trig.append(i)

        def applica(self):
            self.spia = self.sp_spia.value()
            self.spia_w = codice(self.cb_sw)
            self.res_w = codice(self.cb_rw)
            self.colpi = self.sp_colpi.value()
            self.blu = {int(x) for x in re.findall(r"\d+", self.ed_blu.text()) if 1 <= int(x) <= 90}
            self.calcola_trig()
            self.mostra(self.idx)

        def imposta_evidenza(self, spia, spia_w, res_w, numeri, colpi):
            self.sp_spia.setValue(spia)
            self.cb_sw.setCurrentIndex(max(self.cb_sw.findData(spia_w or ""), 0))
            self.cb_rw.setCurrentIndex(max(self.cb_rw.findData(res_w or ""), 0))
            self.sp_colpi.setValue(colpi)
            self.ed_blu.setText(" ".join(f"{n:02d}" for n in numeri))
            self.applica()

        def vai_ultima_spia(self):
            if not self.trig:
                return
            n = len(self.date)
            buone = [i for i in self.trig if i + self.colpi <= n - 1]
            self.mostra(buone[-1] if buone else self.trig[-1])

        def salta_spia(self, verso):
            if not self.trig:
                QMessageBox.information(self, "Nessuna spia", "Imposta un numero spia e premi «Applica colori».")
                return
            if verso > 0:
                cand = [i for i in self.trig if i > self.idx]
                bersaglio = cand[0] if cand else None
            else:
                cand = [i for i in self.trig if i < self.idx]
                bersaglio = cand[-1] if cand else None
            if bersaglio is None:
                self.main.statusBar().showMessage("Nessun'altra comparsa della spia in questa direzione", 4000)
                return
            self.mostra(bersaglio)

        def vai_data(self):
            if self.date:
                self.mostra(min(bisect.bisect_left(self.date, iso_di(self.d_vai)), len(self.date) - 1))

        def mostra(self, idx):
            n = len(self.date)
            if not n:
                self.titolo.setText("Archivio vuoto: importa un CSV")
                for riga in self.palle:
                    for p in riga:
                        p.setText("")
                        p.setStyleSheet(stile_palla(vuota=True))
                self.tab_dopo.setRowCount(0)
                return
            idx = max(0, min(int(idx), n - 1))
            self.idx = idx
            d = self.date[idx]
            dati = self.main.per_data.get(d, {})
            conc = self.main.concorsi.get(d, "")
            self.titolo.setText(f"{formatta_data(d)}" + (f"  ·  concorso {conc}" if conc else "")
                                + f"  ·  {idx + 1} / {n}")
            self.slider.blockSignals(True)
            self.slider.setValue(idx)
            self.slider.blockSignals(False)
            for ri, r in enumerate(RUOTE):
                nums = dati.get(r, [])
                for k in range(5):
                    p = self.palle[ri][k]
                    if k < len(nums):
                        x = nums[k]
                        verde = bool(self.spia) and x == self.spia and self.spia_w in (None, r)
                        blu = x in self.blu and self.res_w in (None, r)
                        p.setText(f"{x:02d}")
                        p.setStyleSheet(stile_palla(verde, blu))
                    else:
                        p.setText("")
                        p.setStyleSheet(stile_palla(vuota=True))
            self.riempi_dopo()

        def riempi_dopo(self):
            colonne = RUOTE if self.res_w is None else [self.res_w]
            self.tab_dopo.setColumnCount(2 + len(colonne))
            self.tab_dopo.setHorizontalHeaderLabels(["Colpo", "Data"] + [NOMI_RUOTE[w] for w in colonne])
            n = len(self.date)
            righe = list(range(self.idx + 1, min(self.idx + self.colpi, n - 1) + 1))
            self.tab_dopo.setRowCount(len(righe))
            blu_hit = 0
            for r, j in enumerate(righe):
                d = self.date[j]
                v = self.main.per_data[d]
                self.tab_dopo.setItem(r, 0, voce(j - self.idx))
                self.tab_dopo.setItem(r, 1, voce(formatta_data(d)))
                for c, w in enumerate(colonne):
                    parti = []
                    for x in v.get(w, []):
                        if x in self.blu:
                            blu_hit += 1
                            stile = "color:#60a5fa;font-weight:700"
                        elif self.spia and x == self.spia and self.spia_w in (None, w):
                            stile = "color:#4ade80;font-weight:700"
                        else:
                            stile = "color:#cbd2e0"
                        parti.append(f"<span style='{stile}'>{x:02d}</span>")
                    lab = QLabel("&nbsp;&nbsp;".join(parti))
                    lab.setAlignment(Qt.AlignmentFlag.AlignCenter)
                    self.tab_dopo.setCellWidget(r, 2 + c, lab)
                self.tab_dopo.setRowHeight(r, 30)
            self.tab_dopo.resizeColumnsToContents()
            self.lbl_dopo.setText(f"I {len(righe)} colpi successivi" if righe else "Nessun colpo successivo")
            if self.blu and righe:
                atteso = len(righe) * len(colonne) * len(self.blu) * 5 / 90
                self.info.setText(f"Numeri blu usciti nei colpi mostrati: {blu_hit}   (attesi a caso: {atteso:.1f})")
            else:
                self.info.setText("")

    # ---------------- pagina Spia ----------------
    class PaginaSpia(QWidget):
        def __init__(self, main):
            super().__init__()
            self.main = main
            self.risultati, self.serie, self.par, self._date_init = [], None, None, False
            lay = QVBoxLayout(self)
            lay.setContentsMargins(24, 22, 24, 16)
            intestazione(lay, "Spia: ricerca a due tempi",
                         "Periodo 1: si cercano le spie e i loro numeri più frequenti. "
                         "Periodo 2: si controlla se quegli stessi numeri hanno funzionato anche dopo.")
            f, fl = scheda()
            r1 = QHBoxLayout()
            self.cb_sw, self.cb_rw = combo_ruote(), combo_ruote()
            self.sp_colpi, self.sp_quante, self.sp_min = spin(1, 50, 10), spin(5, 90, 20), spin(5, 500, 20)
            self.chk_att = QCheckBox("Solo spie attive")
            for t, w in (("Spia su", self.cb_sw), ("Risultati su", self.cb_rw), ("Colpi", self.sp_colpi),
                         ("Quante spie", self.sp_quante), ("Eventi minimi", self.sp_min)):
                r1.addWidget(QLabel(t))
                r1.addWidget(w)
            r1.addWidget(self.chk_att)
            r1.addStretch(1)
            fl.addLayout(r1)
            r2 = QHBoxLayout()
            self.a_da, self.a_a = data_edit("2010-01-01"), data_edit("2024-12-31")
            self.b_da, self.b_a = data_edit("2025-01-01"), data_edit("2026-12-31")
            self.chk_b = QCheckBox("Verifica nel periodo 2")
            self.chk_b.setChecked(True)
            for t, w in (("Periodo 1 dal", self.a_da), ("al", self.a_a)):
                r2.addWidget(QLabel(t))
                r2.addWidget(w)
            r2.addSpacing(18)
            r2.addWidget(self.chk_b)
            for t, w in (("dal", self.b_da), ("al", self.b_a)):
                r2.addWidget(QLabel(t))
                r2.addWidget(w)
            r2.addStretch(1)
            self.b_scan = QPushButton("Scansiona le spie")
            self.b_scan.setObjectName("primario")
            self.b_ver = QPushButton("Verifica una spia su tutte le ruote…")
            r2.addWidget(self.b_ver)
            r2.addWidget(self.b_scan)
            fl.addLayout(r2)
            self.avviso = QLabel("")
            self.avviso.setObjectName("sotto")
            fl.addWidget(self.avviso)
            lay.addWidget(f)

            corpo = QHBoxLayout()
            self.tab = QTableWidget(0, 7)
            self.tab.setHorizontalHeaderLabels(["Spia", "Stato", "Eventi", "Numeri più frequenti (periodo 1)",
                                                "Periodo 1: uscite / attese", "Periodo 2: uscite / attese",
                                                "Giudizio periodo 2"])
            self.tab.horizontalHeader().setSectionResizeMode(3, QHeaderView.ResizeMode.Stretch)
            self.tab.setSelectionBehavior(QAbstractItemView.SelectionBehavior.SelectRows)
            self.tab.setSelectionMode(QAbstractItemView.SelectionMode.SingleSelection)
            self.tab.setEditTriggers(QAbstractItemView.EditTrigger.NoEditTriggers)
            self.tab.verticalHeader().setVisible(False)
            corpo.addWidget(self.tab, 1)

            fd, fdl = scheda()
            fd.setFixedWidth(340)
            self.lbl_det = QLabel("Seleziona una spia")
            self.lbl_det.setObjectName("titolo")
            fdl.addWidget(self.lbl_det)
            fdl.addWidget(QLabel("Numeri da usare (togli la spunta per escluderli):"))
            self.chk = []
            for _ in range(5):
                c = QCheckBox("")
                c.setVisible(False)
                c.toggled.connect(self.aggiorna_sel)
                fdl.addWidget(c)
                self.chk.append(c)
            self.lbl_p1, self.lbl_p2 = QLabel(""), QLabel("")
            for w in (self.lbl_p1, self.lbl_p2):
                w.setWordWrap(True)
                fdl.addWidget(w)
            nota = QLabel("I numeri sono scelti guardando il periodo 1, quindi lì sembrano sempre sopra il caso. "
                          "Conta il periodo 2: con 20 spie provate, qualcuna esce bene anche solo per fortuna.")
            nota.setObjectName("sotto")
            nota.setWordWrap(True)
            fdl.addWidget(nota)
            fdl.addStretch(1)
            self.b_arch = QPushButton("Mostra nell'archivio (verde / blu)")
            self.b_arch.setObjectName("primario")
            self.b_prev = QPushButton("Usa questa spia nella previsione")
            self.b_ver2 = QPushButton("Verifica su tutte le ruote…")
            for b in (self.b_arch, self.b_prev, self.b_ver2):
                fdl.addWidget(b)
            corpo.addWidget(fd)
            lay.addLayout(corpo, 1)

            self.b_scan.clicked.connect(self.scansiona)
            self.b_ver.clicked.connect(self.verifica_ruote)
            self.b_ver2.clicked.connect(self.verifica_ruote)
            self.b_arch.clicked.connect(self.mostra_archivio)
            self.b_prev.clicked.connect(self.usa_previsione)
            self.tab.itemSelectionChanged.connect(self.selezione_cambiata)

        def aggiorna_date(self):
            pd = self.main.per_data
            if not pd or self._date_init:
                return
            ds = sorted(pd)
            self.a_da.setDate(QDate.fromString(max(ds[0], "2010-01-01"), "yyyy-MM-dd"))
            self.b_a.setDate(QDate.fromString(ds[-1], "yyyy-MM-dd"))
            self._date_init = True

        def parametri(self):
            A = (iso_di(self.a_da), iso_di(self.a_a))
            B = (iso_di(self.b_da), iso_di(self.b_a)) if self.chk_b.isChecked() else None
            if A[0] > A[1] or (B and B[0] > B[1]):
                QMessageBox.warning(self, "Date non valide", "In ogni periodo la data iniziale deve precedere quella finale.")
                return None
            if B and not (A[1] < B[0] or B[1] < A[0]):
                self.avviso.setText("Attenzione: i due periodi si sovrappongono, quindi la verifica non è indipendente.")
            else:
                self.avviso.setText("")
            return {"spia_w": codice(self.cb_sw), "res_w": codice(self.cb_rw), "colpi": self.sp_colpi.value(),
                    "quante": self.sp_quante.value(), "min_ev": self.sp_min.value(),
                    "solo_att": self.chk_att.isChecked(), "A": A, "B": B}

        def scansiona(self):
            par = self.parametri()
            if not par:
                return
            if not self.main.per_data:
                QMessageBox.information(self, "Archivio vuoto", "Importa prima un CSV.")
                return
            self.setCursor(Qt.CursorShape.WaitCursor)
            try:
                serie = self.main.serie(par["spia_w"], par["res_w"])
                ris = scanner(serie, par["A"], par["colpi"], par["B"], par["quante"], par["solo_att"], par["min_ev"])
            except Exception as e:  # noqa
                logger.exception("Errore scanner")
                QMessageBox.critical(self, "Errore", str(e))
                return
            finally:
                self.unsetCursor()
            self.serie, self.par, self.risultati = serie, par, ris
            self.tab.setRowCount(len(ris))
            for i, r in enumerate(ris):
                con_b = "hitsB" in r
                self.tab.setItem(i, 0, voce(f"{r['spia']:02d}"))
                self.tab.setItem(i, 1, voce(descrivi_stato(r), "#4ade80" if r["attiva"] else None))
                self.tab.setItem(i, 2, voce(r["eventi"]))
                self.tab.setItem(i, 3, voce("   ".join(f"{n:02d}" for n in r["top"])))
                self.tab.setItem(i, 4, voce(f"{r['hitsA']} / {r['expA']:.1f}"))
                self.tab.setItem(i, 5, voce(f"{r['hitsB']} / {r['expB']:.1f}" if con_b else "—"))
                self.tab.setItem(i, 6, voce(giudizio(r["zB"]) if con_b else "—",
                                            colore_giudizio(r["zB"]) if con_b else None))
            self.tab.resizeColumnsToContents()
            self.tab.horizontalHeader().setSectionResizeMode(3, QHeaderView.ResizeMode.Stretch)
            if ris:
                self.tab.selectRow(0)
            else:
                self.lbl_det.setText("Nessuna spia")
                QMessageBox.information(self, "Nessun risultato",
                                        "Nessuna spia con abbastanza eventi nel periodo 1: abbassa «Eventi minimi» "
                                        "o allarga il periodo.")

        def selezione_cambiata(self):
            r = self.tab.currentRow()
            if r < 0 or r >= len(self.risultati):
                return
            ris = self.risultati[r]
            self.lbl_det.setText(f"Spia {ris['spia']:02d}")
            for i, c in enumerate(self.chk):
                c.blockSignals(True)
                if i < len(ris["top"]):
                    n = ris["top"][i]
                    c.setText(f"{n:02d}    uscite {ris['conta'][n]}   (attese {ris['atteso_num']:.1f})")
                    c.setChecked(True)
                    c.setVisible(True)
                else:
                    c.setVisible(False)
                c.blockSignals(False)
            self.aggiorna_sel()

        def numeri_scelti(self):
            r = self.tab.currentRow()
            if r < 0 or r >= len(self.risultati):
                return None, []
            ris = self.risultati[r]
            return ris, [n for n, c in zip(ris["top"], self.chk) if c.isChecked()]

        def aggiorna_sel(self, *_):
            ris, sel = self.numeri_scelti()
            if ris is None:
                return
            if not sel:
                self.lbl_p1.setText("Seleziona almeno un numero.")
                self.lbl_p2.setText("")
                return
            par = self.par
            anA = self.serie.analizza(par["A"][0], par["A"][1], par["colpi"])
            anB = self.serie.analizza(par["B"][0], par["B"][1], par["colpi"]) if par["B"] else None
            r2 = self.serie.riga(ris["spia"], anA, anB, numeri=sel)
            self.lbl_p1.setText(f"Periodo 1 ({r2['eventi']} eventi, {r2['coperte']} estrazioni osservate): "
                                f"{r2['hitsA']} uscite, attese a caso {r2['expA']:.1f}")
            if anB is not None:
                self.lbl_p2.setText(f"Periodo 2 ({r2['eventiB']} eventi): {r2['hitsB']} uscite, "
                                    f"attese a caso {r2['expB']:.1f}  →  {giudizio(r2['zB'])}")
            else:
                self.lbl_p2.setText("Periodo 2 non attivo.")

        def mostra_archivio(self):
            ris, sel = self.numeri_scelti()
            if ris is None:
                QMessageBox.information(self, "Seleziona una spia", "Clicca prima una riga della tabella.")
                return
            self.main.mostra_in_archivio(ris["spia"], self.par["spia_w"], self.par["res_w"], sel, self.par["colpi"])

        def usa_previsione(self):
            ris, sel = self.numeri_scelti()
            if ris is None:
                QMessageBox.information(self, "Seleziona una spia", "Clicca prima una riga della tabella.")
                return
            self.main.p_prev.imposta_spia(ris["spia"], self.par["spia_w"], self.par["colpi"])
            self.main.vai("previsione")

        def verifica_ruote(self):
            par = self.parametri()
            if not par:
                return
            ris, _ = self.numeri_scelti()
            DialogoVerifica(self.main, self, par, ris["spia"] if ris else 1).exec()

    # ---------------- finestra: verifica di una spia su tutte le ruote ----------------
    class DialogoVerifica(QDialog):
        def __init__(self, main, parent, par, spia):
            super().__init__(parent)
            self.main, self.par = main, par
            self.setWindowTitle("Verifica di una spia su tutte le ruote")
            self.resize(1150, 540)
            lay = QVBoxLayout(self)
            riga = QHBoxLayout()
            self.sp = spin(1, 90, spia)
            self.cb = QComboBox()
            self.cb.addItem("Risultati sulla stessa ruota della spia", "stessa")
            self.cb.addItem("Risultati su tutte le ruote", "tutte")
            b = QPushButton("Calcola")
            b.setObjectName("primario")
            riga.addWidget(QLabel("Spia"))
            riga.addWidget(self.sp)
            riga.addWidget(self.cb)
            riga.addStretch(1)
            riga.addWidget(b)
            lay.addLayout(riga)
            info = QLabel(f"Colpi: {par['colpi']}   ·   Periodo 1: {formatta_data(par['A'][0])} → {formatta_data(par['A'][1])}"
                          + (f"   ·   Periodo 2: {formatta_data(par['B'][0])} → {formatta_data(par['B'][1])}"
                             if par["B"] else ""))
            info.setObjectName("sotto")
            lay.addWidget(info)
            self.tab = QTableWidget(0, 7)
            self.tab.setHorizontalHeaderLabels(["Ruota", "Stato della spia", "Eventi", "Numeri più frequenti (periodo 1)",
                                                "Periodo 1: uscite / attese", "Periodo 2: uscite / attese",
                                                "Giudizio periodo 2"])
            self.tab.horizontalHeader().setSectionResizeMode(3, QHeaderView.ResizeMode.Stretch)
            self.tab.verticalHeader().setVisible(False)
            self.tab.setEditTriggers(QAbstractItemView.EditTrigger.NoEditTriggers)
            lay.addWidget(self.tab, 1)
            b.clicked.connect(self.calcola)
            self.calcola()

        def calcola(self):
            par, spia = self.par, self.sp.value()
            stessa = self.cb.currentData() != "tutte"
            self.tab.setRowCount(len(RUOTE))
            for i, w in enumerate(RUOTE):
                serie = self.main.serie(w, w if stessa else None)
                anA = serie.analizza(par["A"][0], par["A"][1], par["colpi"]) if serie.n >= 30 else None
                self.tab.setItem(i, 0, voce(NOMI_RUOTE[w]))
                if anA is None:
                    self.tab.setItem(i, 1, voce("dati insufficienti"))
                    for c in range(2, 7):
                        self.tab.setItem(i, c, voce("—"))
                    continue
                anB = serie.analizza(par["B"][0], par["B"][1], par["colpi"]) if par["B"] else None
                r = serie.riga(spia, anA, anB)
                st = serie.stato_spia(spia, par["colpi"])
                self.tab.setItem(i, 1, voce(descrivi_stato(st), "#4ade80" if st["attiva"] else None))
                self.tab.setItem(i, 2, voce(r["eventi"]))
                self.tab.setItem(i, 3, voce("   ".join(f"{n:02d}" for n in r["top"])))
                self.tab.setItem(i, 4, voce(f"{r['hitsA']} / {r['expA']:.1f}"))
                self.tab.setItem(i, 5, voce(f"{r['hitsB']} / {r['expB']:.1f}" if anB is not None else "—"))
                self.tab.setItem(i, 6, voce(giudizio(r["zB"]) if anB is not None else "—",
                                            colore_giudizio(r["zB"]) if anB is not None else None))
            self.tab.resizeColumnsToContents()
            self.tab.horizontalHeader().setSectionResizeMode(3, QHeaderView.ResizeMode.Stretch)

    # ---------------- pagina Previsione ambo / terno ----------------
    class PrevWorker(QThread):
        fatto = Signal(dict)
        errore = Signal(str)

        def __init__(self, args):
            super().__init__()
            self.args = args

        def run(self):
            try:
                self.fatto.emit(calcola_previsione(*self.args))
            except ValueError as e:
                self.errore.emit(str(e))
            except Exception as e:  # noqa
                logger.exception("Errore previsione")
                self.errore.emit(str(e))

    def html_da_righe(righe):
        colori = {"h": "#22d3ee", "ok": "#4ade80", "warn": "#fbbf24", "muted": "#8b93a7", "": "#e6e9ef"}
        parti = []
        for t, tag in righe:
            st = f"color:{colori.get(tag, '#e6e9ef')};" + ("font-weight:700;" if tag == "h" else "")
            parti.append(f"<span style='{st}'>{htmllib.escape(t)}</span>")
        return "<pre style='font-family:monospace; font-size:12px'>" + "".join(parti) + "</pre>"

    class PaginaPrevisione(QWidget):
        def __init__(self, main):
            super().__init__()
            self.main, self.worker, self._date_init = main, None, False
            lay = QVBoxLayout(self)
            lay.setContentsMargins(24, 22, 24, 16)
            intestazione(lay, "Previsione ambo / terno",
                         "Le tecniche del tuo Lotto Spia (frequenza, ciclometria, spia), con verifica storica contro il caso.")
            f, fl = scheda()
            r1 = QHBoxLayout()
            self.cb_ruota = combo_ruote(False)
            self.cb_metodo = QComboBox()
            self.cb_metodo.addItems(list(PrevisioneLotto.METODI))
            self.sp_k, self.sp_colpi = spin(1, 10, 5), spin(1, 50, 10)
            for t, w in (("Ruota", self.cb_ruota), ("Tecnica", self.cb_metodo), ("Numeri", self.sp_k),
                         ("Colpi", self.sp_colpi)):
                r1.addWidget(QLabel(t))
                r1.addWidget(w)
            r1.addStretch(1)
            fl.addLayout(r1)
            r2 = QHBoxLayout()
            self.chk_filtro = QCheckBox("Filtra lo storico sulle estrazioni dopo la spia")
            self.sp_spia = spin(1, 90, 1)
            self.cb_sw = combo_ruote()
            self.da, self.a = data_edit("1939-01-07"), data_edit("2026-12-31")
            r2.addWidget(self.chk_filtro)
            for t, w in (("Spia", self.sp_spia), ("su", self.cb_sw), ("Dal", self.da), ("Al", self.a)):
                r2.addWidget(QLabel(t))
                r2.addWidget(w)
            r2.addStretch(1)
            self.b_calc = QPushButton("Calcola")
            self.b_calc.setObjectName("primario")
            r2.addWidget(self.b_calc)
            fl.addLayout(r2)
            lay.addWidget(f)
            self.out = QTextEdit()
            self.out.setReadOnly(True)
            lay.addWidget(self.out, 1)
            self.b_calc.clicked.connect(self.calcola)

        def aggiorna_date(self):
            if self.main.per_data and not self._date_init:
                ds = sorted(self.main.per_data)
                self.da.setDate(QDate.fromString(ds[0], "yyyy-MM-dd"))
                self.a.setDate(QDate.fromString(ds[-1], "yyyy-MM-dd"))
                self._date_init = True

        def imposta_spia(self, spia, spia_w, colpi):
            self.sp_spia.setValue(spia)
            self.cb_sw.setCurrentIndex(max(self.cb_sw.findData(spia_w or ""), 0))
            self.sp_colpi.setValue(colpi)

        def calcola(self):
            if not self.main.per_data:
                QMessageBox.information(self, "Archivio vuoto", "Importa prima un CSV.")
                return
            metodo = self.cb_metodo.currentText()
            filtro = self.chk_filtro.isChecked()
            usa_spia = filtro or metodo in PrevisioneLotto.SPIA_METODI
            args = (self.main.per_data, codice(self.cb_ruota), metodo, self.sp_k.value(), self.sp_colpi.value(),
                    iso_di(self.da), iso_di(self.a), self.sp_spia.value() if usa_spia else None,
                    codice(self.cb_sw), filtro)
            self.b_calc.setEnabled(False)
            self.out.setPlainText("Calcolo della previsione e della verifica storica…")
            self.worker = PrevWorker(args)
            self.worker.fatto.connect(self.mostra)
            self.worker.errore.connect(self.errore)
            self.worker.start()

        def mostra(self, p):
            self.b_calc.setEnabled(True)
            self.out.setHtml(html_da_righe(testo_previsione(p)))

        def errore(self, msg):
            self.b_calc.setEnabled(True)
            self.out.setPlainText(msg)


    # ---------------- finestra principale ----------------
    class Finestra(QMainWindow):
        def __init__(self):
            super().__init__()
            self.setWindowTitle("Archivio Lotto & Spia")
            self.resize(1360, 840)
            self.per_data, self.concorsi, self._serie = {}, {}, {}
            centrale = QWidget()
            centrale.setObjectName("contenuto")
            self.setCentralWidget(centrale)
            lay = QHBoxLayout(centrale)
            lay.setContentsMargins(0, 0, 0, 0)
            lay.setSpacing(0)

            barra = QFrame()
            barra.setObjectName("barra")
            barra.setFixedWidth(220)
            bl = QVBoxLayout(barra)
            bl.setContentsMargins(0, 0, 0, 12)
            bl.setSpacing(2)
            m = QLabel("Archivio Lotto")
            m.setObjectName("marchio")
            sm = QLabel("archivio · spia · verifica")
            sm.setObjectName("sottomarchio")
            bl.addWidget(m)
            bl.addWidget(sm)

            self.p_graf = PaginaGrafica(self)
            self.p_arch = PaginaArchivio(self)
            self.p_spia = PaginaSpia(self)
            self.p_prev = PaginaPrevisione(self)
            self.p_imp = PaginaImporta()
            self.p_agg = PaginaAggiorna()
            self.p_ctl = PaginaControllo()
            self.p_sta = PaginaStatistiche()
            self.p_imx = PaginaImpostazioni()
            pagine = [("grafico", "▤  Archivio", self.p_graf), ("elenco", "≡  Elenco tabella", self.p_arch),
                      ("spia", "◎  Spia", self.p_spia), ("previsione", "✦  Previsione", self.p_prev),
                      ("importa", "⇪  Importa CSV", self.p_imp), ("aggiorna", "⟳  Aggiorna online", self.p_agg),
                      ("controllo", "✓  Controllo date", self.p_ctl), ("statistiche", "▥  Statistiche", self.p_sta),
                      ("impostazioni", "⚙  Impostazioni", self.p_imx)]
            self.stack = QStackedWidget()
            self.gruppo = QButtonGroup(self)
            self.gruppo.setExclusive(True)
            self.indici = {}
            for i, (nome, testo, pag) in enumerate(pagine):
                b = QPushButton(testo)
                b.setObjectName("nav")
                b.setCheckable(True)
                b.setCursor(Qt.CursorShape.PointingHandCursor)
                self.gruppo.addButton(b, i)
                bl.addWidget(b)
                self.stack.addWidget(pag)
                self.indici[nome] = i
                if i == 0:
                    b.setChecked(True)
            bl.addStretch(1)
            self.gruppo.idClicked.connect(self.stack.setCurrentIndex)
            lay.addWidget(barra)
            lay.addWidget(self.stack, 1)

            for p in (self.p_imp, self.p_agg, self.p_ctl, self.p_imx):
                p.dati_cambiati.connect(self.ricarica_tutto)
            self.ricarica_tutto()

        def vai(self, nome):
            i = self.indici[nome]
            self.gruppo.button(i).setChecked(True)
            self.stack.setCurrentIndex(i)

        def serie(self, spia_w, res_w):
            chiave = (spia_w, res_w)
            if chiave not in self._serie:
                self._serie[chiave] = costruisci_serie(self.per_data, spia_w, res_w)
            return self._serie[chiave]

        def mostra_in_archivio(self, spia, spia_w, res_w, numeri, colpi):
            self.p_graf.imposta_evidenza(spia, spia_w, res_w, numeri, colpi)
            self.p_graf.vai_ultima_spia()
            self.vai("grafico")

        def ricarica_tutto(self):
            self.setCursor(Qt.CursorShape.WaitCursor)
            try:
                self.per_data, self.concorsi = carica_archivio()
                self._serie.clear()
            finally:
                self.unsetCursor()
            self.p_arch.ricarica()
            self.p_graf.ricarica()
            self.p_spia.aggiorna_date()
            self.p_prev.aggiorna_date()
            self.p_imx.aggiorna()
            r = riepilogo_db()
            if r["date"]:
                self.statusBar().showMessage(
                    f"{r['date']:,} estrazioni  ·  dal {formatta_data(r['prima'])}  al {formatta_data(r['ultima'])}"
                    .replace(",", "."))
            else:
                self.statusBar().showMessage("Archivio vuoto")

    app = QApplication(sys.argv)
    app.setStyleSheet(QSS)
    w = Finestra()
    w.show()
    return app.exec()


if __name__ == "__main__":
    setup_log()
    init_db()
    sys.exit(main_gui())
