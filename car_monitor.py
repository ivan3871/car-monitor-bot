#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
car_monitor.py — мониторинг автомобилей на Bazoš.cz (auto.bazos.cz) и Sbazar.cz
+ оценка через Gemini + уведомления в Telegram.

Зависимости: requests, beautifulsoup4. Всё остальное — стандартная библиотека.
Запуск:  pip install requests beautifulsoup4   затем   python car_monitor.py --dry-run
"""

import argparse
import hashlib
import json
import os
import random
import re
import sqlite3
import statistics
import sys
import time
import unicodedata
from datetime import datetime
from urllib.parse import quote_plus, urljoin

import requests
from bs4 import BeautifulSoup

# ============================ НАСТРОЙКИ ============================
# --- Изоляция от бота электроники ---
BASE_DIR = os.path.dirname(os.path.abspath(__file__))
DB_PATH = os.path.join(BASE_DIR, "cars_seen.db")
PRICES_PATH = os.path.join(BASE_DIR, "cars_prices.json")
LOG_PATH = os.path.join(BASE_DIR, "last_run_cars.log")

MAX_RUNTIME_SECONDS = 540
BAZOS_TIME_SHARE = 0.65  # доля лимита на Bazoš, остаток гарантирован Sbazar
_PHASE_DEADLINE = [None]
DRY_RUN = False
REQUEST_TIMEOUT = 12
GEMINI_TIMEOUT = 35

# --- Bazoš auto ---
CAR_SEARCH_QUERIES = [
    # 1. Приоритет: Toyota
    "Toyota", "Toyota Corolla", "Toyota Auris", "Toyota Avensis", "Toyota Yaris",
    "Toyota Camry", "Toyota RAV4", "Toyota Prius",
    # 2. Приоритет: Honda
    "Honda", "Honda Civic", "Honda Accord", "Honda CR-V", "Honda Jazz",
    # 3. Приоритет: Škoda
    "Škoda Octavia", "Octavia 1.9", "Octavia 2.0 TDI", "Octavia 1.6 MPI",
    "Škoda Fabia", "Fabia 1.9 TDI", "Fabia 1.4",
    "Škoda Superb", "Superb 2.0 TDI", "Superb 1.9 TDI",
    "Škoda Yeti", "Škoda Roomster", "Škoda Rapid",
    # 4. Остальные марки (после приоритетных)
    "Mazda", "Mazda 3", "Mazda 6",
    "Nissan", "Nissan Qashqai",
    "Suzuki", "Suzuki Swift", "Suzuki SX4",
    "Subaru", "Subaru Forester", "Subaru Impreza",
    "Mitsubishi", "Mitsubishi Lancer", "Mitsubishi Outlander",
    "Hyundai i30", "Hyundai i20", "Hyundai Tucson", "Hyundai i40",
    "Kia Ceed", "Kia Rio", "Kia Sportage", "Kia Picanto",
    "Volkswagen", "VW Golf", "VW Passat", "BMW", "Audi", "Mercedes",
    "Ford", "Ford Focus", "Renault", "Peugeot",
]
BAZOS_CATEGORY_URLS = ["https://auto.bazos.cz/"] + [
    "https://auto.bazos.cz/?hledat=%s" % quote_plus(q) for q in CAR_SEARCH_QUERIES
]
BAZOS_PAGES_PER_CATEGORY = 2
# Поиск по марке/модели: если на 1-й странице нет новых лотов, 2-ю не грузим
BAZOS_SKIP_PAGE2_IF_NO_NEW = True

# --- Sbazar auto (JSON REST API) ---
SBAZAR_ENABLED = True
SBAZAR_API_URL = "https://www.sbazar.cz/api/v1/items/search"
SBAZAR_BASE = "https://www.sbazar.cz/"
SBAZAR_CATEGORY_IDS = []
SBAZAR_SEARCH_KEYWORDS = list(CAR_SEARCH_QUERIES)
SBAZAR_CATEGORY_LIMIT = 30
SBAZAR_SEARCH_LIMIT = 30
SBAZAR_DELAY = (0.5, 1.0)
SBAZAR_MAX_CONSECUTIVE_ERRORS = 2
SBAZAR_ERR = [0]

MIN_EMPTY_DESC_LEN = 25
SKIP_EMPTY_SBAZAR_CARDS = True

# --- Цены и пороги сделки ---
MIN_PRICE_CZK = 10000
MAX_PRICE_CZK = 200000  # потолок покупки
STATS_MAX_PRICE_CZK = 3000000  # статистика рынка не обрезается бюджетом, иначе медиана занижается
MAX_DISTANCE_KM = None
ORIGIN_CITY = "Mladá Boleslav"
ORIGIN_LAT = 50.4113
ORIGIN_LON = 14.9032
NOMINATIM_URL = "https://nominatim.openstreetmap.org/search"
OSRM_ROUTE_URL = "https://router.project-osrm.org/route/v1/driving/{lon1},{lat1};{lon2},{lat2}"
GEO_TIMEOUT = 4

MAX_PRICE_RATIO = 0.75
MIN_SAVING_CZK = 15000
MIN_DEAL_SCORE = 7
FIRST_RUN_TEST_COUNT = 2
FINGERPRINT_WINDOW_DAYS = 14

MIN_SAMPLES_FOR_MEDIAN_FILTER = 12
MEDIAN_DISCOUNT_THRESHOLD = 0.15

# --- Стоп-слова ---
HARD_STOP_WORDS = [
    "náhradní díly", "nahradni dily", "na díly", "na dily",
    "rozprodám", "rozprodam", "veškeré díly", "veskere dily",
    "pronájem", "pronajem", "půjčovna", "pujcovna", "autopůjčovna", "autopujcovna",
    "odstoupení od leasingu", "odstoupeni od leasingu",
    "výkup vozidel", "vykup vozidel", "výkup aut", "vykup aut",
    "poptávám", "poptavka", "koupím", "koupim", "sháním", "shanim",
    "autokřeslo", "autosedačka", "autosedacka",
    "střešní box", "stresni box", "nosič kol", "nosic kol",
    "motocykl", "motorka", "skútr", "skutr", "chopper", "enduro", "čtyřkolka", "ctyrkolka",
    "cb 600f", "cb600f", "hornet", "cbr", "gsx-r", "gsxr", "yzf", "mt-07", "mt-09",
]

TITLE_ONLY_STOP_WORDS = [
    "motor", "převodovka", "prevodovka", "autorádio", "autoradio", "subwoofer",
    "blatník", "blatnik", "nárazník", "naraznik", "kapota", "dveře", "dvere",
    "světlomety", "svetlomety", "světla", "svetla", "výfuk", "vyfuk",
    "tlumiče", "tlumice", "brzdy", "spojka", "turbo", "turbodmychadlo",
    "alternátor", "alternator", "startér", "starter", "baterie", "akumulátor",
]

CAR_TITLE_MARKERS_RE = re.compile(
    r"\b(?:škoda|skoda|octavia|fabia|superb|kodiaq|karoq|scala|kamiq|yeti|roomster|rapid|"
    r"toyota|corolla|auris|avensis|yaris|rav4|camry|prius|hilux|proace|"
    r"honda|civic|accord|cr-v|crv|hr-v|hrv|jazz|"
    r"mazda|nissan|qashqai|suzuki|swift|sx4|subaru|forester|impreza|mitsubishi|lancer|outlander|"
    r"hyundai|tucson|i20|i30|i40|kia|ceed|rio|sportage|picanto|"
    r"volkswagen|vw|golf|passat|tiguan|touran|polo|sharan|arteon|transporter|multivan|caddy|"
    r"bmw|audi|mercedes|ford|focus|mondeo|fiesta|kuga|s-max|galaxy|transit|ranger|"
    r"renault|megane|mégane|clio|scenic|scénic|laguna|kadjar|trafic|master|kangoo|"
    r"peugeot|206|207|208|307|308|407|508|2008|3008|5008|partner|boxer|"
    r"citroen|citroën|opel|hyundai|kia|mazda|nissan|seat|dacia|volvo|subaru|suzuki|fiat|lexus|"
    r"tdi|tsi|mpi|fsi|cdi|hdi|dci|crdi|vtec|4x4|quattro|xdrive|4matic|dsg|combi|kombi|sedan|suv)\b",
    re.I,
)

STOP_BROKEN = [
    "nepojízdné", "nepojizdne", "není pojízdné", "neni pojizdne",
    "vadný motor", "vadny motor", "vadná převodovka", "vadna prevodovka",
    "zadřený motor", "zadreny motor", "potkaný motor", "potkany motor",
    "motor ko", "ko motor", "převodovka ko", "prevodovka ko",
    "bourané", "bourane", "havarované", "havarovane", "havárie", "havarie",
    "totálka", "totalka", "vrak", "bez tp", "ztracený tp", "ztraceny tp",
    "v depozitu", "nejezdí", "nejezdi", "nejede",
]

LIQUID_BRANDS = [
    "škoda", "skoda", "toyota", "honda", "volkswagen", "vw", "bmw", "audi",
    "mercedes", "ford", "renault", "peugeot", "citroen", "citroën", "opel",
    "hyundai", "kia", "mazda", "nissan", "seat", "dacia", "volvo", "subaru",
    "suzuki", "fiat", "alfa", "lexus", "porsche", "tesla",
]

# Канонические названия марок (для единообразия в БД и статистике)
BRAND_CANON = {
    "vw": "Volkswagen", "volkswagen": "Volkswagen",
    "bmw": "BMW",
    "audi": "Audi",
    "mercedes": "Mercedes-Benz", "mercedes-benz": "Mercedes-Benz",
    "škoda": "Škoda", "skoda": "Škoda",
    "toyota": "Toyota",
    "honda": "Honda",
    "ford": "Ford",
    "renault": "Renault",
    "peugeot": "Peugeot",
    "citroen": "Citroën", "citroën": "Citroën",
    "opel": "Opel",
    "hyundai": "Hyundai",
    "kia": "Kia",
    "mazda": "Mazda",
    "nissan": "Nissan",
    "seat": "Seat",
    "dacia": "Dacia",
    "volvo": "Volvo",
    "subaru": "Subaru",
    "suzuki": "Suzuki",
    "fiat": "Fiat",
    "alfa": "Alfa Romeo",
    "lexus": "Lexus",
    "porsche": "Porsche",
    "tesla": "Tesla",
}

USE_BRAND_PREFILTER = False

# --- Gemini ---
GEMINI_API_KEY = os.environ.get("GEMINI_API_KEY", "").strip()
# Оставлены самые быстрые и стабильные модели; при необходимости можно расширить
ALLOWED_GEMINI_MODELS = [
    "gemini-3.5-flash-lite",
    "gemini-3.1-flash-lite",
    "gemini-3-flash-preview",
]
GEMINI_MODELS = list(ALLOWED_GEMINI_MODELS)
GEMINI_MODEL_BLACKLIST = set()
_MODEL_COOLDOWN = {}
GEMINI_MIN_INTERVAL_SEC = 3.5
LAST_GEMINI_CALL_TS = 0.0
GEMINI_COOLDOWN_SEC = 20
GEMINI_DAILY_QUOTA_COOLDOWN_SEC = 6 * 3600
GEMINI_MAX_CONSECUTIVE_429 = 2
GEMINI_MAX_MODELS_PER_AD = 2  # не тратим больше 2 моделей на один проблемный лот
GEMINI_503_RETRY_DELAY = 2.5
GEMINI_GLOBAL_COOLDOWN_SEC = 30
_GEMINI_GLOBAL_COOLDOWN_UNTIL = [0.0]

GEMINI_LIST_URL = "https://generativelanguage.googleapis.com/v1beta/models"
GEMINI_URL = "https://generativelanguage.googleapis.com/v1beta/models/{model}:generateContent"

# --- Telegram ---
TELEGRAM_BOT_TOKEN = os.environ.get("TELEGRAM_BOT_TOKEN", "").strip()
TELEGRAM_CHAT_ID = os.environ.get("TELEGRAM_CHAT_ID", "").strip()

HEADERS = {
    "User-Agent": "Mozilla/5.0 (Macintosh; Intel Mac OS X 10_15_7) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/131.0.0.0 Safari/537.36",
    "Accept": "text/html,application/xhtml+xml,application/xml;q=0.9,*/*;q=0.8",
    "Accept-Language": "cs-CZ,cs;q=0.9",
    "Referer": "https://www.bazos.cz/",
}

session = requests.Session()
session.headers.update(HEADERS)

AD_HREF_RE = re.compile(r"/inzerat/(\d+)")
PRICE_RE = re.compile(r"(\d{1,3}(?:[\s\u00a0.]\d{3})+|\d+)(?:[.,]\d{1,2})?\s*(?:Kč|CZK)", re.I)

YEAR_RE = re.compile(r"\b(19[89]\d|20[0-2]\d)\b")
MIN_YEAR, MAX_YEAR = 1980, 2027

_MONTHS = (r"(?:led(?:en|na|nu)|[úu]nora?|b[řr]ez(?:en|na|nu)|dub(?:en|na|nu)|kv[ěe]t(?:en|na|nu)|"
           r"[čc]erv(?:en|na|nu|enec|ence|enci)|srp(?:en|na|nu)|z[áa][řr][íi]|[řr][íi]j(?:en|na|nu)|"
           r"listopadu?|prosin(?:ec|ce|ci))")
# Даты, которые НЕ являются годом выпуска: STK/TK/эмиссии, сервис, покупка и т.п.
NOT_PRODUCTION_DATE_RE = re.compile(
    r"\b(?:stk|tk|emise|emisn\w*|technick\w*(?:\s+kontrol\w*)?|rozvod\w*|servis\w*|olej\w*|"
    r"koupen\w*|dovezen\w*|vym[ěe]n\w*|m[ěe]n[ěe]n\w*|poji[šs]t\w*|zn[áa]mka)"
    r"(?:\s|[:\-–=]|\b(?:je|byl[aoy]?|do\s+(?:roku|r\.)|do|v\s+roce|platn\w*|a[žz]|v|nov[áéaý]|konce|"
    + _MONTHS + r")(?!\w))*"
    r"(?:(?:\d{1,2}\s*[./\-]\s*){1,2}(?:20\d{2}|\d{2})|20\d{2})(?!\d)",
    re.I,
)
# Числа, похожие на год, но это цена, объём, пробег или модель Peugeot
NOT_YEAR_NUMBER_RE = re.compile(
    r"(?<!\d)(?:\d{1,3}(?:[ \u00a0.]\d{3})+|\d+)\s*(?:kč|czk|,-|ccm|cm3|cm³|km)(?!\w)|\bpeugeot\s+[2-5]008\b",
    re.I,
)
EXPLICIT_YEAR_RE = re.compile(
    r"(?:\brok\s+v[ýy]roby|\br\.\s?v\.?|\brv\b|\bvyrobeno(?:\s+v\s+roce)?|(?:1\.|prvn[íi])\s*registrace|"
    r"\bdo\s+provozu(?:\s+od)?|\bmodelov[ýy]\s+rok|\brok\b)"
    r"[\s:.\-]*(?:\d{1,2}\s*[./]\s*){0,2}(19[89]\d|20[0-2]\d)(?!\d)",
    re.I,
)

_NUM = r"(?<![\d.,])(\d{1,3}(?:[ \u00a0.]\d{3})+|\d+)"
_TIS = r"(tis[íi]c\w*|tis\.?|t\.)"
LABELED_MILEAGE_RE = re.compile(
    r"(?:najet\w*|n[áa]jezd\w*|tachometr\w*|stav\s+km|mileage)"
    r"(?:\s|[:\-–=]|\b(?:je|cca|pouze|jen|km)\b\.?)*" + _NUM + r"\s*" + _TIS + r"?\s*(tkm|km)?(?!\w)",
    re.I,
)
MILEAGE_RE = re.compile(_NUM + r"\s*(?:" + _TIS + r"\s*km|(tkm)|(km))(?!\w|\s*/)", re.I)
NOT_ODOMETER_RE = re.compile(
    r"(?:\b(?:rozvod\w*|olej\w*|servis\w*|dojezd\w*|spot[řr]eb\w*|ka[žz]d\w+|interval\w*)\b[^,;|]{0,30}"
    r"|\b(?:po|p[řr]i|za)\s+(?:cca\s+)?)$",
    re.I,
)
ENGINE_RE = re.compile(
    r"\b(\d[.,]\d)\s*(TDI|TSI|MPI|FSI|CDI|HDI|DCI|CRDI|VVT|VTEC|GDI|T-GDI|D-4D)\b",
    re.I,
)
FUEL_RE = re.compile(r"\b(benzin|benzín|nafta|diesel|hybrid|elektro|LPG|CNG)\b", re.I)
GEARBOX_RE = re.compile(r"\b(automat|automatick[áý]|manu[áa]l|DSG|CVT|Tiptronic)\b", re.I)

RUN_START_TS = time.time()
CHECKED_THIS_RUN = set()
_RUN_LOG_LINES = []

STATS = {
    "cards_total": 0,
    "price_filtered": 0,
    "new_ads": 0,
    "dup_fp": 0,
    "prefilter_skip": 0,
    "empty_skip": 0,
    "median_skip": 0,
    "gemini_calls": 0,
    "gemini_ok": 0,
    "tg_sent": 0,
}


class RateLimited(Exception):
    """Сервер ответил 429."""


class TimeBudgetExceeded(Exception):
    """Общий таймер прогона исчерпан."""


def log(msg):
    elapsed = int(time.time() - RUN_START_TS)
    line = "[%s +%ds] %s" % (datetime.now().strftime("%H:%M:%S"), elapsed, msg)
    print(line, flush=True)
    _RUN_LOG_LINES.append(line)


def flush_run_log():
    if DRY_RUN:
        return
    try:
        tmp = LOG_PATH + ".tmp"
        with open(tmp, "w", encoding="utf-8") as f:
            f.write("\n".join(_RUN_LOG_LINES[-600:]) + "\n")
        os.replace(tmp, LOG_PATH)
    except Exception as e:
        print("⚠ не удалось записать %s: %s" % (LOG_PATH, e), flush=True)


def check_time_budget(stage=""):
    deadline = RUN_START_TS + MAX_RUNTIME_SECONDS
    if _PHASE_DEADLINE[0] is not None:
        deadline = min(deadline, _PHASE_DEADLINE[0])
    if time.time() > deadline:
        raise TimeBudgetExceeded("время прогона исчерпано%s" % ((" (" + stage + ")") if stage else ""))


def pause_short():
    time.sleep(random.uniform(0.4, 1.0))


def pause_medium():
    time.sleep(random.uniform(1.5, 2.8))


# ------------------------------ БАЗА ------------------------------
def db_connect():
    if DRY_RUN:
        conn = sqlite3.connect(":memory:")
    else:
        conn = sqlite3.connect(DB_PATH)
    conn.execute("""
        CREATE TABLE IF NOT EXISTS seen (
            id TEXT PRIMARY KEY,
            ts INTEGER,
            fingerprint TEXT,
            fp_ts INTEGER,
            make TEXT,
            model TEXT,
            year INTEGER,
            mileage_km INTEGER,
            engine TEXT,
            price INTEGER,
            city TEXT,
            dist_km INTEGER
        )
    """)
    cols = {r[1] for r in conn.execute("PRAGMA table_info(seen)")}
    if "fp_ts" not in cols:
        conn.execute("ALTER TABLE seen ADD COLUMN fp_ts INTEGER")
    conn.execute("CREATE INDEX IF NOT EXISTS idx_seen_fp ON seen(fingerprint)")
    conn.execute("""
        CREATE TABLE IF NOT EXISTS city_distances (
            city_norm TEXT PRIMARY KEY,
            km INTEGER,
            ts INTEGER
        )
    """)
    conn.execute("CREATE TABLE IF NOT EXISTS meta (key TEXT PRIMARY KEY, value INTEGER)")
    conn.commit()
    return conn


def rotated(conn, key, items):
    """Начинает обход с места, где остановился прошлый прогон."""
    row = conn.execute("SELECT value FROM meta WHERE key=?", (key,)).fetchone()
    start = (row[0] if row else 0) % len(items) if items else 0
    return start, items[start:] + items[:start]


def save_cursor(conn, key, value):
    if DRY_RUN:
        return
    conn.execute("INSERT OR REPLACE INTO meta (key, value) VALUES (?, ?)", (key, value))
    conn.commit()


def next_cursor(start, done, started, total):
    """Курсор после прогона. Если запросы запускались, он всегда сдвигается хотя бы на 1."""
    if not started:
        return start
    nxt = (start + done) % total
    return nxt if nxt != start else (start + 1) % total


def log_rotation_start(name, start, labels):
    log("Ротация %s: старт с %d/%d «%s»" % (name, start + 1, len(labels), labels[start]))


def save_rotation(conn, name, key, start, done, started, labels):
    nxt = next_cursor(start, done, started, len(labels))
    save_cursor(conn, key, nxt)
    log("Ротация %s: пройдено %d, курсор %d → %d, следующий старт «%s»%s" % (
        name, done, start + 1, nxt + 1, labels[nxt], " (dry-run, не сохранён)" if DRY_RUN else ""))


def db_count(conn):
    return conn.execute("SELECT COUNT(*) FROM seen").fetchone()[0]


def db_has_prefix(conn, prefix):
    return conn.execute("SELECT 1 FROM seen WHERE id LIKE ? LIMIT 1", (prefix + "%",)).fetchone() is not None


def db_is_seen(conn, ad_id):
    return conn.execute("SELECT 1 FROM seen WHERE id=?", (ad_id,)).fetchone() is not None


def db_seen_fp(conn, fp):
    if not fp:
        return False
    cutoff = int(time.time()) - FINGERPRINT_WINDOW_DAYS * 86400
    row = conn.execute(
        "SELECT 1 FROM seen WHERE fingerprint=? AND (fp_ts IS NULL OR fp_ts>=?) LIMIT 1",
        (fp, cutoff),
    ).fetchone()
    return row is not None


def db_mark(conn, ad, fp=None):
    if DRY_RUN:
        return
    now = int(time.time())
    conn.execute(
        "INSERT OR IGNORE INTO seen (id, ts, fingerprint, fp_ts, make, model, year, mileage_km, engine, price, city, dist_km) "
        "VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?)",
        (
            ad["id"], now, fp, now if fp else None,
            ad.get("make"), ad.get("model"), ad.get("year"), ad.get("mileage_km"),
            ad.get("engine"), ad.get("price"), ad.get("city"), ad.get("dist_km"),
        ),
    )
    conn.commit()


# ------------------ РАССТОЯНИЕ ПО ТРАССЕ (OSRM + КЭШ) -------------
def _clean_city_query(city_raw):
    if not city_raw:
        return ""
    c = city_raw.split("·")[0].strip()
    c = re.sub(r"\b\d{3}\s?\d{2}\b", "", c)
    c = re.sub(r"\b(?:okres|kraj|město|mesto)\b.*", "", c, flags=re.I)
    c = re.split(r"[,\(\)/]", c)[0]
    c = re.sub(r"\s+-\s+.*$", "", c)
    c = re.sub(r"\s+", " ", c).strip(" -.,")
    return c


def _city_norm_key(city_clean):
    s = unicodedata.normalize("NFKD", (city_clean or "").lower())
    s = "".join(ch for ch in s if not unicodedata.combining(ch))
    return re.sub(r"\s+", " ", s).strip()


def get_road_distance_km(city_raw, conn=None):
    clean = _clean_city_query(city_raw)
    if not clean:
        return None
    norm = _city_norm_key(clean)
    if not norm:
        return None
    if norm in ("mlada boleslav", "kosmonosy"):
        return 0

    if conn is not None:
        try:
            row = conn.execute("SELECT km FROM city_distances WHERE city_norm=?", (norm,)).fetchone()
            if row is not None:
                return row[0]
        except Exception:
            pass

    if DRY_RUN:
        return None

    try:
        check_time_budget("geo_distance")
        r = requests.get(
            NOMINATIM_URL,
            params={"q": "%s, Czechia" % clean, "format": "json", "limit": 1, "countrycodes": "cz"},
            headers={"User-Agent": "car-monitor-bot-cz/1.0 (personal-use)"},
            timeout=GEO_TIMEOUT,
        )
        if r.status_code != 200:
            return None
        places = r.json()
        if not places:
            if conn is not None:
                conn.execute("INSERT OR REPLACE INTO city_distances (city_norm, km, ts) VALUES (?, ?, ?)",
                             (norm, None, int(time.time())))
                conn.commit()
            return None
        lat = float(places[0]["lat"])
        lon = float(places[0]["lon"])

        route_url = OSRM_ROUTE_URL.format(lon1=ORIGIN_LON, lat1=ORIGIN_LAT, lon2=lon, lat2=lat)
        rr = requests.get(
            route_url,
            params={"overview": "false"},
            headers={"User-Agent": "car-monitor-bot-cz/1.0 (personal-use)"},
            timeout=GEO_TIMEOUT,
        )
        if rr.status_code != 200:
            return None
        routes = rr.json().get("routes") or []
        if not routes or "distance" not in routes[0]:
            return None
        km = int(round(float(routes[0]["distance"]) / 1000.0))
        if conn is not None:
            conn.execute("INSERT OR REPLACE INTO city_distances (city_norm, km, ts) VALUES (?, ?, ?)",
                         (norm, km, int(time.time())))
            conn.commit()
        return km
    except TimeBudgetExceeded:
        raise
    except Exception:
        return None


def enrich_distance(ad, conn=None):
    if ad.get("dist_km") is not None:
        return ad
    ad["dist_km"] = get_road_distance_km(ad.get("city", ""), conn=conn)
    return ad


# ----------------------------- СЕТЬ -------------------------------
def fetch(url, delay=None, referer=None, accept=None):
    check_time_budget("fetch")
    if delay:
        time.sleep(random.uniform(*delay))
    else:
        pause_medium()
    headers = {}
    if referer:
        headers["Referer"] = referer
    if accept:
        headers["Accept"] = accept
    r = session.get(url, timeout=REQUEST_TIMEOUT, headers=headers or None)
    if r.status_code == 429:
        raise RateLimited(url)
    if r.encoding is None or r.encoding.lower() == "iso-8859-1":
        r.encoding = "utf-8"
    return r


def parse_price(text):
    if not text:
        return None
    m = PRICE_RE.search(text)
    if m:
        return int(re.sub(r"[^\d]", "", m.group(1)))
    return None


# ---------------------- ПАРСЕР АВТО-ХАРАКТЕРИСТИК ------------------
def _canon_brand(raw):
    if not raw:
        return None
    key = raw.lower().strip()
    return BRAND_CANON.get(key, raw.capitalize())


def _mask_non_years(text):
    return NOT_YEAR_NUMBER_RE.sub(" ", NOT_PRODUCTION_DATE_RE.sub(" ", text or ""))


def extract_year(title, snippet=""):
    """Возвращает (год, явно_указан). STK/TK и прочие даты игнорируются."""
    parts = [_mask_non_years(title), _mask_non_years(snippet)]
    for part in parts:
        for m in EXPLICIT_YEAR_RE.finditer(part):
            year = int(m.group(1))
            if MIN_YEAR <= year <= MAX_YEAR:
                return year, True
    for part in parts:
        for m in YEAR_RE.finditer(part):
            year = int(m.group(1))
            if MIN_YEAR <= year <= MAX_YEAR:
                return year, False
    return None, False


def _km_value(num, is_thousands, labeled=False):
    digits = re.sub(r"[^\d]", "", num)
    val = int(digits)
    if is_thousands and val < 2000:
        val *= 1000
    elif labeled and 30 <= val < 1000:
        val *= 1000
    if val > 1500000:  # склеилось с соседним числом: «Octavia 2 150 000 km»
        tail = re.split(r"[ \u00a0.]", num, maxsplit=1)
        return _km_value(tail[1], is_thousands, labeled) if len(tail) == 2 else None
    return val if val >= 1000 else None


def extract_mileage(text):
    """Возвращает (пробег_км, подписан_ли_как_najeto/tachometr)."""
    text = text or ""
    for m in LABELED_MILEAGE_RE.finditer(text):
        unit = (m.group(3) or "").lower()
        val = _km_value(m.group(1), bool(m.group(2)) or unit == "tkm", labeled=True)
        if val:
            return val, True
    found = []
    for m in MILEAGE_RE.finditer(text):
        if NOT_ODOMETER_RE.search(text[max(0, m.start() - 45):m.start()]):
            continue
        val = _km_value(m.group(1), bool(m.group(2) or m.group(3)))
        if val:
            found.append(val)
    return (max(found) if found else None), False


def extract_car_attrs(title, snippet=""):
    text = (title + " " + snippet).lower()
    attrs = {
        "make": None, "model": None, "year": None,
        "mileage_km": None, "engine": None, "fuel": None, "gearbox": None,
    }

    for b in LIQUID_BRANDS:
        if re.search(r"\b" + re.escape(b) + r"\b", text):
            attrs["make"] = _canon_brand(b)
            break
    if not attrs["make"]:
        first = title.strip().split()[0] if title.strip() else ""
        if first and first[0].isupper():
            attrs["make"] = _canon_brand(first)

    if attrs["make"]:
        mk_low = attrs["make"].lower()
        if mk_low == "volkswagen":
            mk_pat = r"(?:vw|volkswagen)"
        elif mk_low == "mercedes-benz":
            mk_pat = r"(?:mercedes(?:-benz)?)"
        else:
            mk_pat = re.escape(mk_low)
        m = re.search(mk_pat + r"\s+([a-z0-9\-]+(?:\s+[a-z0-9\-]+)?)", text)
        if m:
            words = m.group(1).split()
            two = len(words) > 1 and words[0] in ("model", "grand", "land", "cr", "hr", "c", "b", "s")
            attrs["model"] = " ".join(words[:2 if two else 1]).title()

    attrs["year"], attrs["year_explicit"] = extract_year(title, snippet)
    attrs["mileage_km"], attrs["mileage_labeled"] = extract_mileage(title + " | " + snippet)

    em = ENGINE_RE.search(text)
    if em:
        attrs["engine"] = "%s %s" % (em.group(1).replace(",", "."), em.group(2).upper())
    else:
        em2 = re.search(r"\b(TDI|TSI|MPI|FSI|CDI|HDI|DCI|CRDI|VVT|VTEC|GDI)\b", text, re.I)
        if em2:
            attrs["engine"] = em2.group(1).upper()

    fm = FUEL_RE.search(text)
    if fm:
        attrs["fuel"] = fm.group(1).lower()

    gm = GEARBOX_RE.search(text)
    if gm:
        attrs["gearbox"] = gm.group(1).lower()

    return attrs


def make_fingerprint(ad):
    parts = [
        (ad.get("make") or "").lower(),
        (ad.get("model") or "").lower(),
        str(ad.get("year") or ""),
        str(ad.get("mileage_km") or ""),
        str(ad.get("price") or ""),
    ]
    if any(parts[:4]):
        return "|".join(parts)
    title_norm = re.sub(r"[^\w\s]+", " ", (ad.get("title") or "").lower())
    title_norm = re.sub(r"\s+", " ", title_norm).strip()
    return hashlib.sha256(("%s|%s" % (title_norm, ad.get("price") or "")).encode("utf-8")).hexdigest()


# ------------------------------ BAZOŠ -----------------------------
def parse_bazos_category(html, base_url):
    soup = BeautifulSoup(html, "html.parser")
    ads = []
    total = 0
    tops = 0
    for card in soup.select("div.inzeraty"):
        link = card.select_one("h2.nadpis a")
        if link is None or not link.get("href"):
            continue
        m = AD_HREF_RE.search(link["href"])
        if not m:
            continue
        total += 1
        is_top = card.select_one("span.ztop") is not None
        if is_top:
            tops += 1

        price_el = card.select_one("div.inzeratycena")
        price = parse_price(price_el.get_text(" ", strip=True)) if price_el else None
        if price is None or price < MIN_PRICE_CZK or price > STATS_MAX_PRICE_CZK:
            continue

        desc_el = card.select_one("div.popis")
        loc_el = card.select_one("div.inzeratylok")
        title = link.get_text(" ", strip=True)
        snippet = desc_el.get_text(" ", strip=True)[:400] if desc_el else ""
        city = loc_el.get_text(" ", strip=True) if loc_el else ""

        attrs = extract_car_attrs(title, snippet)
        ad = {
            "id": m.group(1),
            "url": urljoin(base_url, link["href"]),
            "title": title,
            "price": price,
            "city": city,
            "snippet": snippet,
            "top": is_top,
            "source": "bazos",
            "sale_type": "bazos",
            "photo": None,
        }
        ad.update(attrs)
        ads.append(ad)
    return ads, total, tops


def parse_bazos_detail(html):
    soup = BeautifulSoup(html, "html.parser")
    desc_el = soup.select_one("div.popisdetail") or soup.select_one("div.popis")
    description = desc_el.get_text(" ", strip=True) if desc_el else ""
    photo = None
    og = soup.find("meta", attrs={"property": "og:image"})
    if og and og.get("content"):
        photo = og["content"]
    if not photo:
        img = soup.select_one("img.carousel-cell-image") or soup.select_one("img.obrazek")
        if img:
            photo = img.get("data-flickity-lazyload") or img.get("src")
    return description[:3000], photo


# ------------------------------ SBAZAR (JSON API) -----------------
def _sbazar_img(src):
    if not isinstance(src, str) or not src.strip():
        return None
    src = src.strip()
    if src.startswith("//"):
        return "https:" + src
    if src.startswith("http"):
        return src
    if src.startswith("/"):
        return urljoin(SBAZAR_BASE, src)
    return None


def _sbazar_extract_items(data):
    if isinstance(data, dict):
        for key in ("results", "items", "data", "offers", "ads"):
            v = data.get(key)
            if isinstance(v, list):
                return v
            if isinstance(v, dict):
                for inner in ("results", "items", "data"):
                    vv = v.get(inner)
                    if isinstance(vv, list):
                        return vv
    if isinstance(data, list):
        return data
    return None


def _collect_sbazar_extra_text(item):
    chunks = []
    for k in ("description", "premise", "text", "body", "note", "condition"):
        v = item.get(k)
        if isinstance(v, str) and v.strip():
            chunks.append(v.strip())

    for attr_key in ("attributes", "parameters", "params", "properties", "features", "specs"):
        raw_attrs = item.get(attr_key)
        if isinstance(raw_attrs, dict):
            for ak, av in raw_attrs.items():
                if isinstance(av, (str, int, float)) and str(av).strip():
                    chunks.append("%s: %s" % (ak, av))
        elif isinstance(raw_attrs, list):
            for el in raw_attrs:
                if isinstance(el, dict):
                    label = el.get("name") or el.get("label") or el.get("key") or el.get("title") or ""
                    val = el.get("value") or el.get("val") or el.get("text") or ""
                    if isinstance(val, dict):
                        val = val.get("name") or val.get("label") or val.get("value") or ""
                    if str(val).strip():
                        chunks.append(("%s: %s" % (label, val)).strip(": "))
                elif isinstance(el, str) and el.strip():
                    chunks.append(el.strip())

    seen_c = []
    for ch in chunks:
        norm_ch = re.sub(r"\s+", " ", ch).strip()
        if norm_ch and norm_ch not in seen_c:
            seen_c.append(norm_ch)
    return " | ".join(seen_c)


def _sbazar_item_to_ad(item):
    if not isinstance(item, dict):
        return None
    raw_id = item.get("id") or item.get("item_id") or item.get("itemId")
    if raw_id is None:
        return None
    raw_id = str(raw_id)
    title = (item.get("name") or item.get("title") or "").strip()
    if not title:
        return None

    price = None
    for k in ("price", "price_czk", "priceCzk", "priceAmount", "price_value"):
        v = item.get(k)
        if isinstance(v, (int, float)) and v > 0:
            price = int(v)
            break
        if isinstance(v, str):
            price = parse_price(v)
            if price:
                break
    if price is None or price < MIN_PRICE_CZK or price > STATS_MAX_PRICE_CZK:
        return None

    seo = item.get("seo_name") or item.get("seoName") or item.get("slug") or ""
    url = ("https://www.sbazar.cz/inzerat/%s-%s" % (raw_id, seo)) if seo else ("https://www.sbazar.cz/inzerat/%s" % raw_id)

    def _pick_loc(val, depth=0):
        if depth > 3 or val is None:
            return ""
        if isinstance(val, str):
            return val.strip() if len(val.strip()) >= 2 else ""
        if isinstance(val, dict):
            for kk in ("municipality", "city", "town", "name", "district", "region", "title"):
                res = _pick_loc(val.get(kk), depth + 1)
                if res:
                    return res
        return ""

    city = ""
    for k in ("locality", "city", "location", "region", "district", "municipality", "premise"):
        city = _pick_loc(item.get(k))
        if city:
            break

    full_extra = _collect_sbazar_extra_text(item)
    snippet = re.sub(r"\s+", " ", full_extra).strip()[:600]

    photo = None
    images = item.get("images")
    if isinstance(images, list) and images:
        first = images[0]
        if isinstance(first, str):
            photo = _sbazar_img(first)
        elif isinstance(first, dict):
            photo = _sbazar_img(first.get("url") or first.get("src") or first.get("href"))
    if not photo:
        photo = _sbazar_img(item.get("image_url") or item.get("imageUrl") or item.get("image"))

    attrs = extract_car_attrs(title, full_extra)
    # структурированные поля API надёжнее текста
    for yk in ("year", "production_year", "productionYear", "rok"):
        yv = str(item.get(yk) or "")
        if yv.isdigit() and MIN_YEAR <= int(yv) <= MAX_YEAR:
            attrs["year"], attrs["year_explicit"] = int(yv), True
            break
    for mk in ("mileage", "mileage_km", "mileageKm", "tachometr", "najeto"):
        mv = item.get(mk)
        if isinstance(mv, (int, float)) and mv > 0:
            val = _km_value(str(int(mv)), False, labeled=True)
            if val:
                attrs["mileage_km"], attrs["mileage_labeled"] = val, True
                break

    ad = {
        "id": "sbazar_" + raw_id,
        "url": url,
        "title": title,
        "price": int(price),
        "city": city,
        "snippet": snippet,
        "api_text": full_extra[:3000],
        "top": False,
        "source": "sbazar",
        "sale_type": "sbazar",
        "photo": photo,
    }
    ad.update(attrs)
    return ad


_LD_CAR_TYPES = {"product", "car", "vehicle", "offer", "individualproduct"}


def _ld_scalar(v):
    if isinstance(v, dict):
        v = v.get("value") or v.get("name")
    return str(v).strip() if isinstance(v, (str, int, float)) else ""


def _sbazar_json_ld(soup):
    """Возвращает (характеристики, описания) из JSON-LD объявления."""
    facts, descs = [], []

    def walk(node, depth=0):
        if depth > 6:
            return
        if isinstance(node, list):
            for el in node:
                walk(el, depth + 1)
            return
        if not isinstance(node, dict):
            return
        types = node.get("@type")
        types = types if isinstance(types, list) else [types]
        if any(str(t).lower() in _LD_CAR_TYPES for t in types):
            for key in ("productionDate", "vehicleModelDate", "modelDate", "dateVehicleFirstRegistered"):
                m = re.match(r"(19[89]\d|20[0-2]\d)", _ld_scalar(node.get(key)))
                if m:
                    facts.append("rok výroby: %s" % m.group(1))
                    break
            km = re.sub(r"[^\d]", "", _ld_scalar(node.get("mileageFromOdometer")).split(",")[0])
            if km:
                facts.append("najeto: %s km" % km)
            props = node.get("additionalProperty") or []
            for p in props if isinstance(props, list) else [props]:
                if isinstance(p, dict) and _ld_scalar(p.get("value")):
                    facts.append("%s: %s" % (p.get("name", ""), _ld_scalar(p.get("value"))))
            if isinstance(node.get("description"), str):
                descs.append(node["description"])
        for v in node.values():
            if isinstance(v, (dict, list)):
                walk(v, depth + 1)

    for tag in soup.find_all("script", attrs={"type": "application/ld+json"}):
        try:
            walk(json.loads(tag.string or tag.get_text() or "", strict=False))
        except (ValueError, TypeError):
            continue
    return facts, descs


SBAZAR_ERROR_RE = re.compile(
    r"(?:seznam\s*cmp|cmp|chyba\s+na[čc][íi]t[áa]n[íi]|blokov[áa]n[íi]\s+(?:skript|reklam)|"
    r"povolte\s+javascript|enable\s+javascript|roz[šs][íi][řr]en[íi]\s+prohl[íi][žz]e[čc]e|"
    r"anonymn[íi]\s+re[žz]im|vpn\s+nebo\s+proxy|proxy|antivirus|"
    r"nepoda[řr]ilo\s+se\s+na[čc][íi]st|zkuste\s+to\s+pros[íi]m\s+znovu|"
    r"zabezpe[čc]en[íi]\s+prohl[íi][žz]e[čc]e|cloudflare|antibot|"
    r"nastaven[íi]\s+soukrom[íi]|souhlas\s+s\s+cookies)",
    re.I,
)


def is_sbazar_error_text(text):
    if not text:
        return False
    return bool(SBAZAR_ERROR_RE.search(text))


def parse_sbazar_detail(html):
    soup = BeautifulSoup(html, "html.parser")
    facts, descs = _sbazar_json_ld(soup)

    # убираем меню и блоки «похожие объявления», чтобы не взять чужой год/пробег
    for el in soup.select("script, style, nav, footer, aside, [class*='similar'], [class*='related'], "
                          "[class*='recommend'], [class*='podobn'], [class*='doporuc']"):
        if not el.decomposed and el.find("h1") is None:
            el.decompose()

    def clean(t):
        return re.sub(r"\s+", " ", t or "").strip()

    for dt in soup.select("dt"):
        dd = dt.find_next_sibling("dd")
        if dd:
            facts.append("%s: %s" % (clean(dt.get_text(" ")).rstrip(":"), clean(dd.get_text(" "))))
    keywords = ("km", "rok", "r.v", "motor", "palivo", "převodovka", "prevodovka", "stk", "výkon",
                "vykon", "najet", "tachometr")
    for el in soup.select("tr, li, div[class*='param'], div[class*='detail']"):
        txt = clean(el.get_text(" "))
        if 4 <= len(txt) <= 220 and any(k in txt.lower() for k in keywords):
            facts.append(txt)

    for el in soup.select("[itemprop='description'], [class*='description'], [class*='popis'], p"):
        txt = clean(el.get_text(" "))
        if len(txt) >= 15:
            descs.append(txt)

    og = soup.find("meta", attrs={"property": "og:description"}) or soup.find("meta", attrs={"name": "description"})
    if og and og.get("content"):
        od = og["content"].strip()
        m_popis = re.search(r"Popis:\s*(.+)$", od, re.I | re.S)
        descs.append(m_popis.group(1) if m_popis else od)

    # длинные тексты первыми среди описаний, дубли и вложенные куски выбрасываем
    kept_desc = []
    for d in sorted((clean(d) for d in descs), key=len, reverse=True):
        if d and not is_sbazar_error_text(d) and not any(d.rstrip(".… ") in k for k in kept_desc):
            kept_desc.append(d)
    unique_facts = list(dict.fromkeys(clean(f) for f in facts if clean(f) and not is_sbazar_error_text(f)))
    # характеристики идут первыми: обрезка не должна их потерять
    facts_text = " | ".join(unique_facts)[:1500]
    return " | ".join(x for x in [facts_text] + kept_desc if x)[:5000]


# ------------------------------ ФИЛЬТР ----------------------------
def _compile_word_re(words):
    return re.compile(
        r"(?<!\w)(?:" + "|".join(re.escape(w) for w in sorted(words, key=len, reverse=True)) + r")(?!\w)",
        re.I,
    )


_HARD_STOP_RE = _compile_word_re(HARD_STOP_WORDS)
_TITLE_STOP_RE = _compile_word_re(TITLE_ONLY_STOP_WORDS)
_BROKEN_STOP_RE = _compile_word_re(STOP_BROKEN)


def is_too_empty_card(ad, desc=""):
    if ad.get("source") != "sbazar" or not SKIP_EMPTY_SBAZAR_CARDS:
        return False
    has_year = bool(ad.get("year"))
    has_mileage = bool(ad.get("mileage_km"))
    has_car_marker = bool(CAR_TITLE_MARKERS_RE.search(ad.get("title") or ""))
    clean_desc = (desc or ad.get("snippet") or "").strip()
    if not has_year and not has_mileage and not has_car_marker and len(clean_desc) < MIN_EMPTY_DESC_LEN:
        return True
    return False


# ------------------------- КОЛЁСА / ДИСКИ -------------------------
WHEELS_MAX_PRICE_CZK = 45000  # дороже отдельный комплект колёс почти не бывает: считаем, что это авто

_WHEEL_WORDS = (r"(?:kol[ay]?|disk[yůu]?|r[áa]fk[yůu]?|pneu(?:matik[ya]?)?|alu|elektron[yů]?|"
                r"(?:zimn[íi]|letn[íi])\s+sad[au]|sad[au]\s+kol)")
WHEEL_WORD_RE = re.compile(r"(?<!\w)" + _WHEEL_WORDS + r"(?!\w)", re.I)
# заголовок НАЧИНАЕТСЯ с колёс: «4x alu…», «Zimní sada…», «Prodám disky…», «R18 …»
WHEEL_LEAD_RE = re.compile(
    r"^\W*(?:(?:prod[áa]m|nab[íi]z[íi]m|nov[éáaý]|origin[áa]ln[íi]|orig\.?|sada|komplet|zimn[íi]|letn[íi]|"
    r"celoro[čc]n[íi]|plechov[éáa]|lit[áé]|hlin[íi]kov[éáa]|4\s*[x×]|4\s*ks)\W+)*"
    r"(?:(?:al|r\s?1[3-9]|r\s?2[01])(?!\w)|" + _WHEEL_WORDS + r"(?!\w))",
    re.I,
)
# размер, разболтовка, вылет
WHEEL_SPEC_RE = re.compile(
    r"(?<!\w)(?:r\s?(?:1[3-9]|2[01])|[45]\s?[x×]\s?(?:98|100|105|108|110|112|114(?:[.,]3)?|115|120)|"
    r"et\s?\d{2}|\d{3}/\d{2}\s?z?r\s?\d{2})(?!\w)",
    re.I,
)
# признаки целого автомобиля (кузов не считаем: «диски с Octavia combi»)
CAR_EVIDENCE_RE = re.compile(
    r"(?<!\w)(?:stk|r\.\s?v\.?|rok\s+v[ýy]roby|\d{2,3}\s*kw|tdi|tsi|tfsi|mpi|fsi|cdi|hdi|dci|crdi|vtec|"
    r"manu[áa]l\w*|automat\w*|dsg|p[řr]evodovk\w*|motor\w*|tachometr\w*|klimatizace)(?!\w)",
    re.I,
)
CAR_MIN_MILEAGE_KM = 30000  # «najeto 5 000 km» бывает и у шин


def has_car_evidence(text):
    km, _ = extract_mileage(text)
    return bool(CAR_EVIDENCE_RE.search(text)) or bool(km and km >= CAR_MIN_MILEAGE_KM)


# явные признаки колёс в заголовке: для Sbazar режем ещё до открытия карточки
STRONG_WHEEL_TITLE_RE = re.compile(
    r"(?<!\w)(?:(?:alu|al)\s+(?:disk\w*|kol[ay])|disk[yůu]|(?:zimn[íi]|letn[íi])\s+(?:sad[au]|kol[ay])|"
    r"pneu(?:matik\w*)?|r\s?(?:1[6-9]|2[01])|et\s?\d{2}|rozte[čc]\w*)(?!\w)"
    r"|(?<![\w.,])(?:1[4-9]|2[0-2])\s?(?:['’\"″”]|palc\w*)",
    re.I,
)
# «zimní kola v ceně», «druhá sada kol zdarma» — похоже на бонус к машине, проверяем по описанию
WHEEL_BONUS_RE = re.compile(
    r"(?<!\w)(?:(?:kol[ay]?|pneu\w*|disk[yůu]|sad[au](?:\s+kol)?)\s+(?:v\s+cen[ěe]|zdarma|nav[íi]c)|druh[áéou]\s+sad[au])(?!\w)",
    re.I,
)


def is_sbazar_wheel_card(ad):
    """Колёса/диски по заголовку и сниппету: карточку Sbazar можно не открывать."""
    title, price = ad.get("title") or "", ad.get("price")
    if ad.get("source") != "sbazar" or not price or price > WHEELS_MAX_PRICE_CZK:
        return False
    if not STRONG_WHEEL_TITLE_RE.search(title):
        return False
    text = title + " | " + (ad.get("snippet") or "")
    return not (has_car_evidence(text) or WHEEL_BONUS_RE.search(text))


def is_wheels_only(title, desc, price, full_desc=False):
    """True, только если это отдельные колёса/диски/шины, а не авто с комплектом в подарок."""
    if price and price > WHEELS_MAX_PRICE_CZK:
        return False
    if WHEEL_LEAD_RE.search(title):
        return True
    # «Octavia …, zimní kola»: по обрезанному сниппету не судим, ждём полное описание
    if CAR_TITLE_MARKERS_RE.search(title) and not full_desc:
        return False
    text = title + " | " + (desc or "")
    if has_car_evidence(text):
        return False
    return bool(WHEEL_WORD_RE.search(title) or (WHEEL_SPEC_RE.search(text) and WHEEL_WORD_RE.search(text)))


def passes_prefilter(ad, max_price=None):
    max_price = MAX_PRICE_CZK if max_price is None else max_price
    if ad.get("price") is None:
        return False, "нет цены"
    if ad["price"] < MIN_PRICE_CZK:
        return False, "цена ниже минимума (%s)" % ad["price"]
    if ad["price"] > max_price:
        return False, "цена выше максимума (%s)" % ad["price"]

    title = ad.get("title") or ""
    snippet = ad.get("snippet") or ""
    full_t = (title + " " + snippet).lower()

    m = _HARD_STOP_RE.search(full_t)
    if m:
        return False, "запчасти/аренда: «%s»" % m.group(0)

    if is_sbazar_wheel_card(ad) or is_wheels_only(title, snippet, ad["price"]):
        return False, "отдельные колёса/диски/шины"

    m_title = _TITLE_STOP_RE.search(title)
    if m_title:
        has_real_car_spec = bool(
            re.search(
                r"\b(?:tdi|tsi|tfsi|mpi|fsi|cdi|hdi|dci|crdi|vvt|vtec|gdi|d-?4d|"
                r"\d{2,3}\s*kw|\d{1,3}(?:[\s\u00a0.]\d{3})\s*km|19[89]\d|20[0-2]\d|"
                r"combi|kombi|sedan|suv|hatchback|coupe|coupé|cabrio|avant|touring|variant|"
                r"automat|dsg|manu[áa]l|4x4|quattro|xdrive|4matic|stk|1\.\s*maj)\b",
                title,
                re.I,
            )
        )
        starts_with_part = bool(re.match(r"\s*(?:prod[áa]m\s+)?" + re.escape(m_title.group(0)) + r"(?!\w)", title, re.I))
        if starts_with_part or not has_real_car_spec:
            return False, "отдельная деталь в заголовке: «%s»" % m_title.group(0)

    m_broken = _BROKEN_STOP_RE.search(full_t)
    if m_broken:
        return False, "не на ходу/битое: «%s»" % m_broken.group(0)

    if USE_BRAND_PREFILTER:
        if not any(b in full_t for b in LIQUID_BRANDS):
            return False, "нет ликвидной марки"

    if MAX_DISTANCE_KM is not None and ad.get("dist_km") is not None:
        if ad["dist_km"] > MAX_DISTANCE_KM:
            return False, "далеко (%s км)" % ad["dist_km"]

    return True, ""


# ----------------------------- СТАТИСТИКА -------------------------
def load_prices():
    if os.path.exists(PRICES_PATH):
        try:
            with open(PRICES_PATH, "r", encoding="utf-8") as f:
                data = json.load(f)
            if isinstance(data, dict):
                return data
        except Exception:
            pass
    return {}


def save_prices(data):
    if DRY_RUN:
        return
    try:
        tmp = PRICES_PATH + ".tmp"
        with open(tmp, "w", encoding="utf-8") as f:
            json.dump(data, f, ensure_ascii=False, separators=(",", ":"))
        os.replace(tmp, PRICES_PATH)
    except Exception as e:
        log("⚠ не удалось сохранить статистику: %s" % e)


def price_key(ad):
    make = (ad.get("make") or "").lower().strip()
    model = (ad.get("model") or "").lower().split()[0] if ad.get("model") else ""
    if not make or not model:
        return None
    year = ad.get("year")
    bucket = (year // 5) * 5 if year else 0
    return "%s|%s|%d" % (make, model, bucket)


def _get_median_and_count(prices, ad):
    key = price_key(ad)
    if not key or key not in prices:
        return None, 0
    arr = sorted(int(p) for p in prices[key].get("prices", []) if MIN_PRICE_CZK <= p <= STATS_MAX_PRICE_CZK)
    if not arr:
        return None, 0
    return int(statistics.median(arr)), len(arr)


def passes_median_prefilter(prices, ad):
    med, n = _get_median_and_count(prices, ad)
    if med is None or n < MIN_SAMPLES_FOR_MEDIAN_FILTER or med <= 0:
        return True, ""
    max_allowed = med * (1.0 - MEDIAN_DISCOUNT_THRESHOLD)
    if ad["price"] > max_allowed:
        return False, "выше порога медианы (%d Kč при медиане %d Kč, n=%d)" % (ad["price"], med, n)
    return True, ""


def update_prices(prices, ad):
    ok, _ = passes_prefilter(ad, max_price=STATS_MAX_PRICE_CZK)
    if not ok:
        return prices
    key = price_key(ad)
    if not key:
        return prices
    entry = prices.setdefault(key, {"prices": [], "ids": [], "mileages": []})
    ad_id = str(ad.get("id") or "")
    if ad_id and ad_id in entry.get("ids", []):
        return prices
    entry["prices"].append(int(ad["price"]))
    if ad.get("mileage_km") and 1000 <= int(ad["mileage_km"]) <= 900000:
        entry.setdefault("mileages", []).append(int(ad["mileage_km"]))
        if len(entry["mileages"]) > 50:
            entry["mileages"] = entry["mileages"][-50:]
    if ad_id:
        entry.setdefault("ids", []).append(ad_id)
    if len(entry["prices"]) > 50:
        entry["prices"] = entry["prices"][-50:]
    if len(entry.get("ids", [])) > 100:
        entry["ids"] = entry["ids"][-100:]
    return prices


def forget_price(prices, key, ad):
    """Убирает лот из старой корзины, если после чтения описания уточнились модель/год."""
    entry = prices.get(key) if key else None
    ad_id = str(ad.get("id") or "")
    if not entry or ad_id not in entry.get("ids", []):
        return
    entry["ids"].remove(ad_id)
    if ad["price"] in entry.get("prices", []):
        entry["prices"].remove(ad["price"])
    km = ad.get("mileage_km")
    if km in entry.get("mileages", []):
        entry["mileages"].remove(km)


def market_stats_text(prices, ad):
    key = price_key(ad)
    if not key or key not in prices:
        return "нет накопленной локальной статистики по этой модели/году"
    arr = sorted(int(p) for p in prices[key].get("prices", []) if MIN_PRICE_CZK <= p <= STATS_MAX_PRICE_CZK)
    if len(arr) < 3:
        return "мало данных в локальной базе (n=%d): %s Kč" % (len(arr), ", ".join(str(x) for x in arr))
    med = int(statistics.median(arr))
    base_txt = "накоплено %d объявлений по %s: медиана %d Kč (диапазон %d–%d Kč)" % (
        len(arr), key, med, arr[0], arr[-1]
    )
    mils = [int(m) for m in prices[key].get("mileages", []) if 1000 <= int(m) <= 900000]
    if mils:
        avg_km = int(statistics.mean(mils))
        cur_km = ad.get("mileage_km")
        if cur_km:
            base_txt += "; средний пробег по базе ~%d км (у этого лота %d км)" % (avg_km, int(cur_km))
        else:
            base_txt += "; средний пробег по базе ~%d км" % avg_km
    return base_txt


# --------- СВЕРКА МОДЕЛЕЙ GEMINI С ДОСТУПНЫМИ КЛЮЧУ ----------
def discover_gemini_models():
    global GEMINI_MODELS
    GEMINI_MODELS = list(ALLOWED_GEMINI_MODELS)
    if not GEMINI_API_KEY:
        log("⚠ GEMINI_API_KEY пуст — использую белый список моделей без сверки")
        return GEMINI_MODELS
    available = set()
    page_token = None
    try:
        for _ in range(5):
            params = {"pageSize": 1000}
            if page_token:
                params["pageToken"] = page_token
            r = requests.get(GEMINI_LIST_URL, params=params, timeout=REQUEST_TIMEOUT,
                             headers={"x-goog-api-key": GEMINI_API_KEY})
            if r.status_code != 200:
                log("⚠ models.list HTTP %s: %s — белый список без сверки" % (r.status_code, r.text[:150]))
                return GEMINI_MODELS
            data = r.json()
            for m in data.get("models", []):
                name = m.get("name") or ""
                if name.startswith("models/"):
                    name = name[len("models/"):]
                if name and "generateContent" in (m.get("supportedGenerationMethods") or []):
                    available.add(name)
            page_token = data.get("nextPageToken")
            if not page_token:
                break
    except Exception as e:
        log("⚠ models.list: %s — белый список без сверки" % type(e).__name__)
        return GEMINI_MODELS

    chosen = [mn for mn in ALLOWED_GEMINI_MODELS if mn in available]
    if not chosen:
        log("⚠ ни одной модели из белого списка нет в models.list — использую белый список как есть")
        return GEMINI_MODELS
    GEMINI_MODELS = chosen
    log("Модели Gemini (доступные ключу): %s" % ", ".join(GEMINI_MODELS))
    return GEMINI_MODELS


def _is_model_in_cooldown(model):
    return _MODEL_COOLDOWN.get(model, 0) > time.time()


def _set_model_cooldown(model, seconds):
    _MODEL_COOLDOWN[model] = time.time() + seconds


def _blacklist_model(model):
    if model not in GEMINI_MODEL_BLACKLIST:
        GEMINI_MODEL_BLACKLIST.add(model)
        log("  ✗ модель %s добавлена в блэклист (404)" % model)


def _throttle_gemini():
    global LAST_GEMINI_CALL_TS
    wait = GEMINI_MIN_INTERVAL_SEC - (time.time() - LAST_GEMINI_CALL_TS)
    if wait > 0:
        time.sleep(wait)
    LAST_GEMINI_CALL_TS = time.time()


def _safe_json_load(text):
    if not text:
        raise ValueError("пустой ответ")
    t = re.sub(r"^```(?:json|JSON)?\s*|\s*```$", "", text.strip()).strip()
    if not (t.startswith("{") or t.startswith("[")):
        m = re.search(r"[\{\[]", t)
        if m:
            t = t[m.start():]
    try:
        return json.loads(t)
    except Exception:
        m = re.search(r"\{.*\}", t, re.S)
        if m:
            return json.loads(m.group(0))
    raise ValueError("не удалось разобрать JSON")


# ----------------------------- GEMINI -----------------------------
PROMPT = """Ты — опытный чешский автодилер и перекупщик с многолетним опытом на Bazoš.cz и Sbazar.cz.
Проанализируй текстовое объявление о продаже автомобиля. Определи ТОЧНУЮ марку, модель, год, пробег, мотор и состояние.
Оцени адекватную рыночную цену живого б/у автомобиля в Чехии по состоянию на 2027 год с учётом года, пробега и состояния.
Бюджет покупки — до {max_price} Kč, нужна реальная маржа при перепродаже.

Объявление:
Площадка: {sale_info}
Название: {title}
Цена продавца: {price} Kč
Город: {city} (расстояние от Mladá Boleslav: {dist} км)
Описание: {desc}

Распознанные характеристики (если есть):
Марка: {make}, Модель: {model}, Год: {year}, Пробег: {mileage} км, Мотор: {engine}
Локальная статистика цен и пробегов по базе: {local_stats}

ВАЖНЫЕ ПРАВИЛА:
1. Если продаётся НЕ целый автомобиль (запчасти, колёса/диски, аренда, лизинг, выкуп, переуступка) — ставь is_target_item = false. Если в описании только ошибка загрузки страницы/заглушка, но название явно указывает на автомобиль — не ставь is_target_item = false только из-за битого описания.
2. Если авто не на ходу, сильно битое, с мёртвым мотором/КПП или без документов (bez TP, v depozitu) — ставь is_broken = true и deal_score не выше 3.
3. estimated_market_used_czk — реальная цена быстрой продажи живого б/у авто в Чехии в 2027 году (за сколько реально уйдёт за 1–4 недели) с учётом года и пробега.
4. Оценка сделки (deal_score от 1 до 10):
   - скидка меньше 15% от рынка — 1..4;
   - скидка 15–25% — 5..6;
   - скидка 25–35% — 7..8;
   - 9 или 10 ставь ТОЛЬКО если цена ниже рынка на 40%+ и чистая выгода от 25 000 Kč.
5. ГОД ВЫПУСКА: срок техосмотра (STK, TK, emise — например «STK 4/2028») — это НЕ год выпуска. Даты сервиса, замены ГРМ или покупки — тоже не год выпуска. Бери rok výroby / r.v. / первую регистрацию или год модели из текста. Год выпуска не может быть позже 2027. Если он не указан и надёжно не определяется — detected_year = 0.
6. ПРОБЕГ: бери реальные показания одометра («427000km», «427 000 km», «427 tis. km» = 427000). Интервалы замены и запас хода — не пробег. Если пробег не указан — detected_mileage_km = 0. Большой пробег снижает рыночную цену и ликвидность. При неизвестном годе или пробеге оценивай рынок осторожно и не ставь deal_score выше 7. Если года или пробега нет в тексте, просто укажи, что они не указаны в объявлении (не выдумывай ошибки сайта).
7. МАРЖА: оценивай состояние по описанию (коррозия, ГРМ, DSG, DPF, турбина, срок STK). В check_and_bargain учти вероятные вложения и переоформление, чтобы выгода не съедалась ремонтом.
Распознанные скриптом характеристики могут быть ошибочны: при расхождении верь описанию.
8. СКАМ: если цена нереально низкая (в 3+ раза ниже рынка) и продавец уводит в WhatsApp/Telegram/email, запрещает звонить или просит предоплату — ставь deal_score не выше 3 и начни summary_ru с «⚠️ Возможен скам: ».
9. КОЛЁСА В КОМПЛЕКТЕ: если продаётся целый автомобиль и к нему идут «zimní kola v ceně», «druhá sada kol zdarma», запасной комплект дисков или шин — это нормальный бонус. Не снижай за это deal_score, не считай объявление продажей колёс и не ставь is_target_item = false.

Верни СТРОГО JSON без пояснений и без markdown:
{{"is_target_item": bool, "is_broken": bool, "is_liquid": bool,
"detected_make": str, "detected_model": str, "detected_year": int,
"detected_mileage_km": int, "detected_engine": str,
"condition_note": str, "estimated_market_used_czk": int,
"deal_score": int, "summary_ru": str, "check_and_bargain": str}}

summary_ru — 1-2 предложения по-русски: модель, год/пробег/состояние, почему выгодно или нет.
check_and_bargain — 1 короткая строка по-русски: на что смотреть при осмотре и какой торг закладывать."""


def _post_gemini(model, prompt, retry_503=True):
    if _is_model_in_cooldown(model):
        return None, -1
    url = GEMINI_URL.format(model=model)
    payload = {
        "contents": [{"parts": [{"text": prompt}]}],
        "generationConfig": {"responseMimeType": "application/json"},
    }
    check_time_budget("gemini")
    _throttle_gemini()
    try:
        r = requests.post(
            url,
            json=payload,
            timeout=GEMINI_TIMEOUT,
            headers={"Content-Type": "application/json", "x-goog-api-key": GEMINI_API_KEY},
        )
    except requests.exceptions.Timeout:
        log("  модель %s: таймаут %d с" % (model, GEMINI_TIMEOUT))
        _set_model_cooldown(model, GEMINI_COOLDOWN_SEC)
        return None, None
    except Exception as e:
        log("  модель %s: ошибка %s" % (model, type(e).__name__))
        _set_model_cooldown(model, GEMINI_COOLDOWN_SEC)
        return None, None

    if r.status_code == 200:
        try:
            cand = r.json()["candidates"][0]
            parts = (cand.get("content") or {}).get("parts") or []
            text = "".join(p.get("text", "") for p in parts if isinstance(p, dict))
            data = _safe_json_load(text)
            if isinstance(data, list) and data:
                data = data[0]
            if not isinstance(data, dict):
                raise ValueError("ответ не JSON-объект")
            return data, 200
        except Exception as e:
            log("  модель %s вернула кривой ответ: %s" % (model, e))
            return None, 200

    if r.status_code == 404:
        log("  модель %s: HTTP 404" % model)
        _blacklist_model(model)
        return None, 404

    if r.status_code == 429:
        daily = "perday" in r.text.lower() and "perminute" not in r.text.lower()
        log("  модель %s: HTTP 429 (%s)" % (model, "суточный лимит" if daily else "минутный лимит"))
        _set_model_cooldown(model, GEMINI_DAILY_QUOTA_COOLDOWN_SEC if daily else GEMINI_COOLDOWN_SEC)
        return None, 429

    if r.status_code == 503 and retry_503:
        log("  модель %s: HTTP 503 — короткий повтор через %.1f с" % (model, GEMINI_503_RETRY_DELAY))
        time.sleep(GEMINI_503_RETRY_DELAY)
        return _post_gemini(model, prompt, retry_503=False)

    log("  модель %s: HTTP %s" % (model, r.status_code))
    _set_model_cooldown(model, GEMINI_COOLDOWN_SEC)
    return None, r.status_code


def ask_gemini(ad, desc, prices):
    if not GEMINI_API_KEY:
        log("  ⚠ GEMINI_API_KEY пуст — пропускаю Gemini")
        return None

    left = _GEMINI_GLOBAL_COOLDOWN_UNTIL[0] - time.time()
    if left > 0:
        log("  ⏸ Gemini на общем cooldown (ещё %d с)" % int(left))
        return None

    prompt = PROMPT.format(
        sale_info=ad.get("source", "bazos"),
        max_price=MAX_PRICE_CZK,
        title=ad["title"],
        price=ad["price"],
        city=ad.get("city") or "?",
        dist=ad.get("dist_km") if ad.get("dist_km") is not None else "?",
        desc=desc or "(пусто)",
        make=ad.get("make") or "?",
        model=ad.get("model") or "?",
        year=ad.get("year") or "?",
        mileage=ad.get("mileage_km") or "?",
        engine=ad.get("engine") or "?",
        local_stats=market_stats_text(prices, ad),
    )

    STATS["gemini_calls"] += 1
    consecutive_429 = 0
    attempts = 0
    for model in GEMINI_MODELS:
        if attempts >= GEMINI_MAX_MODELS_PER_AD:
            break
        if model in GEMINI_MODEL_BLACKLIST or _is_model_in_cooldown(model):
            continue
        attempts += 1
        data, status = _post_gemini(model, prompt)
        if isinstance(data, dict):
            STATS["gemini_ok"] += 1
            log("  ответила модель: %s (deal_score=%s)" % (model, data.get("deal_score")))
            return data
        if status == 429:
            consecutive_429 += 1
            if consecutive_429 >= GEMINI_MAX_CONSECUTIVE_429:
                _GEMINI_GLOBAL_COOLDOWN_UNTIL[0] = time.time() + GEMINI_GLOBAL_COOLDOWN_SEC
                log("  ⛔ %d × HTTP 429 подряд — общий cooldown %d с" % (
                    consecutive_429, GEMINI_GLOBAL_COOLDOWN_SEC))
                return None
            continue
        consecutive_429 = 0

    log("  ✗ ни одна модель не ответила")
    return None


def deal_reject_reasons(ad, g):
    """Возвращает список причин, по которым лот не проходит критерии сделки."""
    reasons = []
    if g.get("is_target_item") is not True:
        reasons.append("not_target_item")
    if g.get("is_broken") is not False:
        reasons.append("is_broken=true")
    if g.get("is_liquid") is not True:
        reasons.append("not_liquid")
    try:
        score = int(g.get("deal_score") or 0)
    except (TypeError, ValueError):
        score = 0
    if score < MIN_DEAL_SCORE:
        reasons.append("score=%s<%s" % (score, MIN_DEAL_SCORE))
    try:
        market = int(g.get("estimated_market_used_czk") or 0)
    except (TypeError, ValueError):
        market = 0
    if market <= 0:
        reasons.append("no_market")
    else:
        if ad["price"] > market * MAX_PRICE_RATIO:
            reasons.append("price_ratio=%.2f>%.2f" % (ad["price"] / market, MAX_PRICE_RATIO))
        if (market - ad["price"]) < MIN_SAVING_CZK:
            reasons.append("saving=%s<%s" % (market - ad["price"], MIN_SAVING_CZK))
    return reasons


def is_good_deal(ad, g):
    return len(deal_reject_reasons(ad, g)) == 0


# ---------------------------- TELEGRAM ----------------------------
def tg_api(method, data, files=None):
    if DRY_RUN:
        log("  [DRY-RUN] пропуск Telegram %s" % method)
        return True
    if not TELEGRAM_BOT_TOKEN or not TELEGRAM_CHAT_ID:
        log("  ⚠ Telegram не настроен (нет токена/чата)")
        return False
    url = "https://api.telegram.org/bot%s/%s" % (TELEGRAM_BOT_TOKEN, method)
    try:
        r = requests.post(url, data=data, files=files, timeout=25)
        if r.status_code != 200:
            log("Telegram %s: HTTP %s %s" % (method, r.status_code, r.text[:200]))
            return False
        return True
    except Exception as e:
        log("Telegram %s: ошибка сети (%s)" % (method, type(e).__name__))
        return False


def tg_text(text):
    return tg_api("sendMessage", {"chat_id": TELEGRAM_CHAT_ID, "text": text[:4000],
                                  "disable_web_page_preview": "false"})


def tg_deal(ad, g, photo):
    market = int(g["estimated_market_used_czk"])
    saving = market - ad["price"]
    dist_str = ("%s км от %s" % (ad["dist_km"], ORIGIN_CITY)) if ad.get("dist_km") is not None else "—"
    bargain_line = ("\n🎯 Осмотр и торг: %s\n" % g["check_and_bargain"]) if g.get("check_and_bargain") else "\n"

    text = (
        "🚗 [%s] %s\n\n"
        "💰 Цена: %s Kč\n"
        "📊 Рынок (б/у): ~%s Kč\n"
        "💸 Экономия: ~%s Kč (%d%%)\n"
        "⭐ Оценка: %s/10\n"
        "📍 %s (%s)\n"
        "🔧 %s %s, %s г., %s км, %s\n"
        "🧾 Состояние: %s\n\n"
        "%s"
        "%s\n"
        "🔗 %s"
    ) % (
        ad.get("source", "bazos"),
        ad["title"],
        ad["price"],
        market,
        saving,
        round(saving * 100 / market) if market else 0,
        g.get("deal_score"),
        ad.get("city") or "—",
        dist_str,
        g.get("detected_make") or ad.get("make") or "?",
        g.get("detected_model") or ad.get("model") or "?",
        g.get("detected_year") or ad.get("year") or "?",
        g.get("detected_mileage_km") or ad.get("mileage_km") or "?",
        g.get("detected_engine") or ad.get("engine") or "?",
        g.get("condition_note") or "—",
        g.get("summary_ru", ""),
        bargain_line,
        ad["url"],
    )
    if photo:
        try:
            resp = requests.get(photo, headers={"User-Agent": HEADERS["User-Agent"],
                                                "Referer": "https://www.bazos.cz/"}, timeout=10)
            if resp.status_code == 200 and resp.content and len(resp.content) < 9 * 1024 * 1024:
                if tg_api("sendPhoto", {"chat_id": TELEGRAM_CHAT_ID, "caption": text[:1000]},
                          files={"photo": ("car.jpg", resp.content)}):
                    STATS["tg_sent"] += 1
                    return True
        except Exception:
            pass
    sent = tg_text(text)
    if sent:
        STATS["tg_sent"] += 1
    return sent


# ------------------------------ ЛОГИКА ----------------------------
def merge_attrs(ad, refined):
    """Дополняет лот данными из полного описания; явные значения заменяют догадки."""
    for k in ("make", "model", "engine", "fuel", "gearbox"):
        if not ad.get(k) and refined.get(k):
            ad[k] = refined[k]
    for k, flag in (("year", "year_explicit"), ("mileage_km", "mileage_labeled")):
        if refined.get(k) and (not ad.get(k) or (refined.get(flag) and not ad.get(flag))):
            ad[k] = refined[k]
            ad[flag] = refined.get(flag, False)
    return ad


def sanitize_gemini(g):
    """Отбрасывает невозможный год (например, дату STK) из ответа модели."""
    try:
        year = int(g.get("detected_year") or 0)
    except (TypeError, ValueError):
        year = 0
    g["detected_year"] = year if MIN_YEAR <= year <= MAX_YEAR else 0
    return g


def evaluate(conn, ad, prices):
    log("  → открываю лот: %s (%s Kč)" % (ad["title"][:60], ad["price"]))
    html = ""
    try:
        r = fetch(ad["url"])
        if r.status_code == 200:
            html = r.text
        else:
            log("  ✗ лот вернул HTTP %s" % r.status_code)
    except (RateLimited, TimeBudgetExceeded):
        raise
    except Exception as e:
        log("  ✗ не удалось открыть лот: %s" % type(e).__name__)

    photo = ad.get("photo")
    desc = ""
    if html:
        if ad.get("source") == "bazos":
            desc, p = parse_bazos_detail(html)
            photo = photo or p
        else:
            desc = parse_sbazar_detail(html)
    if ad.get("source") == "sbazar":
        api_text = ad.get("api_text") or ""
        if is_sbazar_error_text(desc):
            desc = ""
        if api_text and not is_sbazar_error_text(api_text) and api_text not in desc:
            desc = (desc + " | " + api_text).strip(" |")[:6000]
    if not desc:
        snip = ad.get("snippet", "")
        desc = "" if (ad.get("source") == "sbazar" and is_sbazar_error_text(snip)) else snip
    if ad.get("source") == "sbazar":
        desc_clean = desc.strip()
        if is_sbazar_error_text(desc_clean) or (not desc_clean and not (ad.get("year") and ad.get("mileage_km"))):
            STATS["empty_skip"] += 1
            log("  × %s: Sbazar не отдал описание (заглушка/CMP), пропускаю без траты Gemini" % ad["title"][:50])
            return True

    if is_too_empty_card(ad, desc):
        STATS["empty_skip"] += 1
        log("  × %s: пустая карточка без года/пробега/описания" % ad["title"][:50])
        return True

    refined = extract_car_attrs(ad["title"], desc)
    old_key = price_key(ad)
    before = dict(ad)
    merge_attrs(ad, refined)
    if price_key(ad) != old_key or ad.get("mileage_km") != before.get("mileage_km"):
        forget_price(prices, old_key, before)
        update_prices(prices, ad)
        save_prices(prices)

    if is_wheels_only(ad["title"], desc, ad["price"], full_desc=bool(html)):
        STATS["prefilter_skip"] += 1
        log("  × %s: по описанию это отдельные колёса" % ad["title"][:50])
        forget_price(prices, price_key(ad), ad)
        save_prices(prices)
        return True

    ok_med, med_reason = passes_median_prefilter(prices, ad)
    if not ok_med:
        STATS["median_skip"] += 1
        log("  × %s: %s" % (ad["title"][:50], med_reason))
        return True

    g = ask_gemini(ad, desc, prices)
    if not isinstance(g, dict):
        log("  ✗ Gemini не дал ответ, лот будет проверен позже")
        return False

    log("  Gemini: %s" % json.dumps(g, ensure_ascii=False))
    sanitize_gemini(g)

    if g.get("is_target_item") is True and g.get("is_broken") is False:
        update_prices(prices, ad)
        save_prices(prices)

    reasons = deal_reject_reasons(ad, g)
    if not reasons:
        log("  ✅ ВЫГОДНАЯ НАХОДКА — отправляю в Telegram")
        tg_deal(ad, g, photo)
    else:
        log("  — не проходит критерии: %s" % ", ".join(reasons))
    return True


def handle_new_ads(conn, new_ads, first_run, counter, prices):
    STATS["new_ads"] += len(new_ads)
    for ad in new_ads:
        try:
            check_time_budget("handle_new_ads")
        except TimeBudgetExceeded as e:
            log("⏱ %s — останавливаю обработку пачки" % e)
            return

        if ad["id"] in CHECKED_THIS_RUN:
            continue
        CHECKED_THIS_RUN.add(ad["id"])

        enrich_distance(ad, conn=conn)
        fp = make_fingerprint(ad)
        if db_seen_fp(conn, fp):
            STATS["dup_fp"] += 1
            log("  × %s: дубль по отпечатку" % ad["title"][:50])
            db_mark(conn, ad, fp)
            continue

        ok, reason = passes_prefilter(ad)
        if not ok:
            STATS["prefilter_skip"] += 1
            log("  × %s: %s" % (ad["title"][:50], reason))
            db_mark(conn, ad, fp)
            continue

        if is_too_empty_card(ad, ad.get("snippet", "")):
            STATS["empty_skip"] += 1
            log("  × %s: пустая карточка" % ad["title"][:50])
            db_mark(conn, ad, fp)
            continue

        if first_run:
            if counter[0] > 0:
                counter[0] -= 1
                log("  [первый запуск] тестовая проверка через Gemini")
                if evaluate(conn, ad, prices):
                    db_mark(conn, ad, fp)
            else:
                db_mark(conn, ad, fp)
            continue

        if evaluate(conn, ad, prices):
            db_mark(conn, ad, fp)


def run_cycle_bazos(conn, first_run, prices):
    counter = [FIRST_RUN_TEST_COUNT if first_run else 0]
    # главная лента (свежие объявления) — всегда первой, ротируются только поисковые запросы
    queries = BAZOS_CATEGORY_URLS[1:]
    start, ordered = rotated(conn, "bazos_cursor", queries)
    cats = BAZOS_CATEGORY_URLS[:1] + ordered
    done = 0  # сколько поисковых запросов пройдено полностью
    started = 0
    labels = list(CAR_SEARCH_QUERIES)
    log_rotation_start("Bazoš", start, labels)
    try:
        for cat in cats:
            check_time_budget("bazos")
            if cat != BAZOS_CATEGORY_URLS[0]:
                started += 1
            for page in range(1, BAZOS_PAGES_PER_CATEGORY + 1):
                check_time_budget("bazos")

                if page == 1:
                    page_url = cat
                else:
                    sep = "&" if "?" in cat else "?"
                    offset = (page - 1) * 40
                    if "/?hledat=" in cat:
                        page_url = "%s&start=%d" % (cat, offset)
                    else:
                        page_url = "%s%d/" % (cat.rstrip("/") + "/", offset)

                log("Категория Bazoš [стр.%d]: %s" % (page, page_url))
                try:
                    r = fetch(page_url)
                    if r.status_code != 200:
                        log("  ⚠ HTTP %s" % r.status_code)
                        continue
                    ads, total, _ = parse_bazos_category(r.text, cat)
                    STATS["cards_total"] += total
                    if total == 0:
                        log("  ⚠ лотов: 0")
                        if BAZOS_SKIP_PAGE2_IF_NO_NEW:
                            break
                        continue
                except (RateLimited, TimeBudgetExceeded):
                    raise
                except Exception as e:
                    log("  ✗ ошибка загрузки категории: %s" % type(e).__name__)
                    continue

                for a in ads:
                    update_prices(prices, a)
                if ads:
                    save_prices(prices)
                ads = [a for a in ads if a["price"] <= MAX_PRICE_CZK]
                STATS["price_filtered"] += (total - len(ads))

                new_ads = [a for a in ads if not db_is_seen(conn, a["id"])]
                log("  карточек: %d, подходит по цене: %d, новых: %d" % (total, len(ads), len(new_ads)))
                handle_new_ads(conn, new_ads, first_run, counter, prices)

                if (BAZOS_SKIP_PAGE2_IF_NO_NEW and page == 1 and not new_ads
                        and "/?hledat=" in cat):
                    log("  новых на стр.1 нет — стр.2 пропускаю")
                    break

            # handle_new_ads мог прерваться по времени: такой запрос не считаем пройденным
            check_time_budget("bazos")
            if cat != BAZOS_CATEGORY_URLS[0]:
                done += 1
                save_cursor(conn, "bazos_cursor", (start + done) % len(queries))
    finally:
        save_rotation(conn, "Bazoš", "bazos_cursor", start, done, started, labels)


def run_cycle_sbazar(conn, prices):
    if not SBAZAR_ENABLED:
        return
    SBAZAR_ERR[0] = 0
    sbazar_first = not db_has_prefix(conn, "sbazar_")
    counter = [FIRST_RUN_TEST_COUNT if sbazar_first else 0]
    if sbazar_first:
        log("Sbazar: первый запуск (%d тестовых проверок)" % FIRST_RUN_TEST_COUNT)

    targets = [("category_id=%s" % cid, {"category_id": cid, "limit": SBAZAR_CATEGORY_LIMIT}) for cid in SBAZAR_CATEGORY_IDS]
    targets += [("phrase=%s" % kw, {"phrase": kw, "limit": SBAZAR_SEARCH_LIMIT, "sort": "latest"}) for kw in SBAZAR_SEARCH_KEYWORDS]

    start, ordered = rotated(conn, "sbazar_cursor", targets)
    labels = [label for label, _ in targets]
    log_rotation_start("Sbazar", start, labels)
    done = started = 0
    try:
        for index, (label, params) in enumerate(ordered):
            try:
                check_time_budget("sbazar")
            except TimeBudgetExceeded as e:
                log("⏱ %s — Sbazar остановлен" % e)
                return
            if SBAZAR_ERR[0] >= SBAZAR_MAX_CONSECUTIVE_ERRORS:
                log("⛔ Sbazar: %d ошибок подряд — прекращаю обход Sbazar" % SBAZAR_ERR[0])
                return

            # всё до текущего запроса пройдено: сохраняем на случай, если процесс убьют
            done = index
            save_cursor(conn, "sbazar_cursor", (start + done) % len(targets))
            started += 1
            time.sleep(random.uniform(*SBAZAR_DELAY))
            try:
                r = session.get(
                    SBAZAR_API_URL,
                    params=params,
                    timeout=REQUEST_TIMEOUT,
                    headers={"Accept": "application/json", "Referer": SBAZAR_BASE, "User-Agent": HEADERS["User-Agent"]},
                )
            except Exception as e:
                log("  ✗ Sbazar API (%s): %s" % (label, type(e).__name__))
                SBAZAR_ERR[0] += 1
                continue

            if r.status_code != 200:
                log("  ✗ Sbazar API (%s): HTTP %s" % (label, r.status_code))
                SBAZAR_ERR[0] += 1
                continue

            try:
                items = _sbazar_extract_items(r.json())
            except Exception:
                SBAZAR_ERR[0] += 1
                continue

            if items is None:
                SBAZAR_ERR[0] += 1
                continue

            SBAZAR_ERR[0] = 0
            STATS["cards_total"] += len(items)
            ads = [ad for ad in (_sbazar_item_to_ad(it) for it in items) if ad]
            for a in ads:
                update_prices(prices, a)
            if ads:
                save_prices(prices)
            ads = [a for a in ads if a["price"] <= MAX_PRICE_CZK]
            STATS["price_filtered"] += (len(items) - len(ads))

            new_ads = [a for a in ads if not db_is_seen(conn, a["id"])]
            log("  Sbazar [%s]: %d лотов, новых: %d" % (label, len(ads), len(new_ads)))
            handle_new_ads(conn, new_ads, sbazar_first, counter, prices)
            check_time_budget("sbazar")
            done = index + 1
    finally:
        save_rotation(conn, "Sbazar", "sbazar_cursor", start, done, started, labels)


def log_summary():
    log(
        "Сводка: карточек=%d, не по цене=%d, новых=%d, дублей=%d, "
        "стоп-фильтр=%d, пустых=%d, выше медианы=%d, Gemini=%d (ok=%d), TG=%d"
        % (
            STATS["cards_total"], STATS["price_filtered"], STATS["new_ads"], STATS["dup_fp"],
            STATS["prefilter_skip"], STATS["empty_skip"], STATS["median_skip"],
            STATS["gemini_calls"], STATS["gemini_ok"], STATS["tg_sent"],
        )
    )


# ----------------------------- DRY-RUN ----------------------------
def dry_run():
    log("=== DRY RUN: самопроверка ===")
    ok = True

    cases = [
        ("Škoda Octavia 1.9 TDI 2002, 250 000 km", {"make": "Škoda", "model": "Octavia", "year": 2002,
                                                     "engine": "1.9 TDI", "mileage_km": 250000}),
        ("Toyota Corolla 1.6 benzín 2010 automat", {"make": "Toyota", "model": "Corolla", "year": 2010,
                                                     "fuel": "benzín", "gearbox": "automat"}),
        ("Honda Civic 1.8 VTEC 2008, 180tis km", {"make": "Honda", "model": "Civic", "year": 2008,
                                                   "engine": "1.8 VTEC"}),
        ("VW Golf 2.0 TDI 4Motion 2015", {"make": "Volkswagen", "model": "Golf", "year": 2015,
                                           "engine": "2.0 TDI"}),
        ("BMW X5 xDrive30d 2018", {"make": "BMW", "model": "X5", "year": 2018}),
    ]
    for title, expected in cases:
        attrs = extract_car_attrs(title)
        for k, v in expected.items():
            if attrs.get(k) != v:
                log("  ❌ attrs[%s] = %r, ожидалось %r (title=%r)" % (k, attrs.get(k), v, title))
                ok = False
    if ok:
        log("  ✅ парсер характеристик работает")

    good_cars = [
        "Škoda Octavia 2.0 TDI, nová převodovka DSG, alu kola",
        "Mercedes-Benz C 220 d 147 kW, motor po servisu, tažné",
        "Toyota RAV4 2.0 D4D, nové brzdy a tlumiče",
    ]
    for title in good_cars:
        passed, reason = passes_prefilter({"title": title, "snippet": "motor a převodovka v top stavu", "price": 180000})
        if not passed:
            log("  ❌ фильтр ошибочно заблокировал авто: %s (%s)" % (title, reason))
            ok = False

    stop_cases = [
        ("Škoda Octavia na díly", "запчасти"),
        ("Motor 1.9 TDI na prodej", "запчасти"),
        ("4x alu kola 5x112 R17", "запчасти"),
        ("Alu VW ID4 5x112 19", "диски"),
        ("Alu MERCEDES 5x112 19", "диски"),
        ("Auto nepojízdné, vrak", "не на ходу"),
        ("Pronájem vozu Praha", "аренда"),
        ("Zimní sada Octavia R16", "колёса"),
        ("Pneu 225/45 R17", "шины"),
    ]
    for title, _ in stop_cases:
        passed, _ = passes_prefilter({"title": title, "snippet": "", "price": 20000})
        if passed:
            log("  ❌ стоп-фильтр не сработал для: %s" % title)
            ok = False

    for title, desc, price in (
        ("Škoda Octavia, zimní kola v ceně", "najeto 210 000 km, STK 2028", 30000),
        ("Toyota Yaris + letní sada", "1.3 benzín, manuál, druhá sada kol zdarma", 40000),
        ("Honda Civic alu kola", "", 90000),
    ):
        if is_wheels_only(title, desc, price, full_desc=True):
            log("  ❌ авто с колёсами принято за колёса: %s" % title)
            ok = False
    wheel_ad = {"source": "sbazar", "title": "BMW X2:U10,17'alu disky,zimní Pirelli, 832, černé",
                "price": 24000, "snippet": ""}
    if passes_prefilter(wheel_ad)[0]:
        log("  ❌ колёса Sbazar не отсеяны до открытия карточки")
        ok = False
    for title, snippet in (("Škoda Octavia, zimní kola v ceně", ""), ("BMW X1 18' alu disky", "najeto 250 000 km, STK")):
        if not passes_prefilter({"source": "sbazar", "title": title, "snippet": snippet, "price": 40000})[0]:
            log("  ❌ авто с колёсами отсеяно на Sbazar: %s" % title)
            ok = False
    for args, want in (((0, 0, 0, 5), 0), ((0, 0, 1, 5), 1), ((2, 5, 5, 5), 3), ((2, 2, 3, 5), 4)):
        if next_cursor(*args) != want:
            log("  ❌ next_cursor%s != %d" % (args, want))
            ok = False

    if not is_wheels_only("Octavia R17 5x112 ET49", "Prodám alu disky, pneu najeto 5 000 km", 12000, full_desc=True):
        log("  ❌ колёса с моделью в заголовке не отсеяны")
        ok = False

    if not is_too_empty_card({"source": "sbazar", "title": "Prodám levně", "snippet": ""}):
        log("  ❌ пустая карточка Sbazar не отсеялась")
        ok = False

    fake_prices = {"škoda|octavia|2010": {"prices": [130000, 140000, 150000, 160000, 170000, 180000,
                                                      135000, 145000, 155000, 165000, 175000, 185000],
                                            "mileages": [200000]}}
    ok_m, _ = passes_median_prefilter(fake_prices, {"make": "Škoda", "model": "Octavia", "year": 2012, "price": 180000})
    if ok_m:
        log("  ❌ предфильтр по медиане не отсёк дорогой лот")
        ok = False

    # Проверка deal_reject_reasons
    test_g = {
        "is_target_item": True, "is_broken": False, "is_liquid": True,
        "deal_score": 8, "estimated_market_used_czk": 200000,
    }
    test_ad = {"price": 120000}
    rs = deal_reject_reasons(test_ad, test_g)
    if rs:
        log("  ❌ deal_reject_reasons неожиданно вернул: %s" % rs)
        ok = False
    test_g2 = dict(test_g, deal_score=5)
    rs2 = deal_reject_reasons(test_ad, test_g2)
    if not any("score" in r for r in rs2):
        log("  ❌ deal_reject_reasons не поймал низкий score: %s" % rs2)
        ok = False

    if ok:
        log("  ✅ фильтры, пустые карточки, медиана и deal_reject_reasons работают корректно")

    def check(name, got, expected):
        nonlocal ok
        if got != expected:
            log("  ❌ %s: %r, ожидалось %r" % (name, got, expected))
            ok = False

    # год: даты STK/сервиса/цены не считаются годом выпуска
    for text, year in [
        ("STK 4/2028", None), ("STK do 04/28", None), ("nová STK platná do dubna 2028", None),
        ("TK: 12. 4. 2026", None), ("STK 4/2028, rok výroby 2009", 2009), ("r.v. 5/2011, STK 2027", 2011),
        ("rozvody měněny 2024, Octavia 2008", 2008), ("Peugeot 2008, rok 2015", 2015),
        ("cena 2000 Kč, motor 1998 ccm", None), ("STK nová, rok 2012", 2012),
    ]:
        check("year(%s)" % text, extract_year(text)[0], year)

    for text, km in [
        ("427000km", 427000), ("427 000 km", 427000), ("427.000 km", 427000), ("427 tis. km", 427000),
        ("180tis km", 180000), ("220 tkm", 220000), ("najeto 195 tis", 195000),
        ("Octavia 2 150 000 km", 150000), ("rozvody při 120 000 km, najeto 250 000 km", 250000),
        ("spotřeba 5 l/100 km", None), ("500 km od Prahy", None),
    ]:
        check("mileage(%s)" % text, extract_mileage(text)[0], km)

    html = (
        '<html><head><meta property="og:description" content="Popis: Octavia, STK 4/2028">'
        '<script type="application/ld+json">{"@graph":[{"@type":"Car","productionDate":"2009",'
        '"mileageFromOdometer":{"value":427000},"description":"Octavia 1.9 TDI, STK 4/2028"}]}</script></head>'
        '<body><h1>Octavia</h1><div class="description">Octavia 1.9 TDI po servisu, STK 4/2028, klimatizace.</div>'
        '<div class="similar"><p>Jiné auto rok 2020, 10 000 km</p></div></body></html>'
    )
    detail = parse_sbazar_detail(html)
    attrs = extract_car_attrs("Škoda Octavia", detail)
    check("JSON-LD год", attrs["year"], 2009)
    check("JSON-LD пробег", attrs["mileage_km"], 427000)
    check("текстовый блок", "klimatizace" in detail, True)
    check("похожие объявления убраны", "Jiné auto" in detail, False)

    merged = merge_attrs({"year": 2015, "year_explicit": False}, {"year": 2009, "year_explicit": True})
    check("явный год заменяет догадку", merged["year"], 2009)
    check("год STK из Gemini", sanitize_gemini({"detected_year": 2028})["detected_year"], 0)

    check("потолок цены", MAX_PRICE_CZK, 200000)
    check("лот дороже потолка", passes_prefilter({"title": "Škoda Octavia", "price": 200001})[0], False)
    st = update_prices({}, {"id": "x", "title": "Škoda Octavia", "make": "Škoda", "model": "Octavia",
                            "year": 2020, "price": 350000})
    check("дорогой лот идёт в статистику", st.get("škoda|octavia|2020", {}).get("prices"), [350000])
    forget_price(st, "škoda|octavia|2020", {"id": "x", "price": 350000})
    check("перенос между корзинами", st["škoda|octavia|2020"]["prices"], [])

    for q in (
        "Octavia 1.9", "Octavia 2.0 TDI", "Octavia 1.6 MPI",
        "Škoda Fabia", "Fabia 1.9 TDI", "Fabia 1.4",
        "Škoda Superb", "Superb 2.0 TDI", "Superb 1.9 TDI",
        "Škoda Yeti", "Škoda Roomster", "Škoda Rapid",
        "Toyota Corolla", "Toyota Auris", "Toyota Avensis",
        "Toyota Yaris", "Toyota Camry", "Toyota RAV4", "Toyota Prius",
        "Honda Civic", "Honda Accord", "Honda CR-V", "Honda Jazz",
        "Mazda 3", "Mazda 6", "Nissan Qashqai",
        "Suzuki Swift", "Suzuki SX4", "Subaru Forester", "Subaru Impreza",
        "Mitsubishi Lancer", "Mitsubishi Outlander",
        "Hyundai i30", "Hyundai i20", "Hyundai Tucson", "Hyundai i40",
        "Kia Ceed", "Kia Rio", "Kia Sportage", "Kia Picanto",
    ):
        check("запрос %s" % q, q in SBAZAR_SEARCH_KEYWORDS
              and "https://auto.bazos.cz/?hledat=%s" % quote_plus(q) in BAZOS_CATEGORY_URLS, True)

    try:
        text = PROMPT.format(**{k: "1" for k in (
            "max_price", "sale_info", "title", "price", "city", "dist", "desc", "make", "model",
            "year", "mileage", "engine", "local_stats")})
        check("правило STK в PROMPT", "STK 4/2028" in text, True)
    except (KeyError, IndexError, ValueError) as e:
        check("PROMPT.format", repr(e), "без ошибок")

    log("=== DRY RUN %s ===" % ("УСПЕШНО" if ok else "ЕСТЬ ОШИБКИ"))
    return ok


# ------------------------------ MAIN ------------------------------
def _parse_args():
    parser = argparse.ArgumentParser(add_help=False)
    parser.add_argument("--dry-run", action="store_true", default=False)
    args, _ = parser.parse_known_args()
    return args


def main():
    global DRY_RUN
    args = _parse_args()
    if args.dry_run:
        DRY_RUN = True
        dry_run()
        return

    log("Старт авто-монитора. База: %s" % DB_PATH)
    if not GEMINI_API_KEY:
        log("⚠ GEMINI_API_KEY пуст — запросы к Gemini вернут 401/403")
    if not TELEGRAM_BOT_TOKEN:
        log("⚠ TELEGRAM_BOT_TOKEN пуст — уведомления не будут отправлены")

    discover_gemini_models()
    conn = db_connect()
    prices = load_prices()
    first_run = db_count(conn) == 0
    if first_run:
        log("База пуста: первый запуск (%d тестовых проверок)" % FIRST_RUN_TEST_COUNT)

    if SBAZAR_ENABLED:
        _PHASE_DEADLINE[0] = RUN_START_TS + MAX_RUNTIME_SECONDS * BAZOS_TIME_SHARE
    try:
        run_cycle_bazos(conn, first_run, prices)
    except TimeBudgetExceeded as e:
        log("⏱ %s — Bazoš завершён" % e)
    except RateLimited as e:
        log("⚠ 429 Too Many Requests на Bazoš (%s)" % e)
    except Exception as e:
        log("⚠ Ошибка прохода Bazoš: %s" % e)

    _PHASE_DEADLINE[0] = None
    try:
        run_cycle_sbazar(conn, prices)
    except TimeBudgetExceeded as e:
        log("⏱ %s — Sbazar завершён" % e)
    except RateLimited as e:
        log("⚠ 429 на Sbazar (%s)" % e)
    except Exception as e:
        log("⚠ Ошибка прохода Sbazar: %s" % e)

    save_prices(prices)
    conn.close()
    log_summary()
    log("Проход завершён за %d с" % int(time.time() - RUN_START_TS))
    flush_run_log()


if __name__ == "__main__":
    try:
        main()
    except KeyboardInterrupt:
        log("Остановлено пользователем")
        flush_run_log()
