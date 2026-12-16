#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
monitor_cars.py — мониторинг автомобилей на Bazoš.cz (auto.bazos.cz) и Sbazar.cz
+ оценка через Gemini + уведомления в Telegram.

Зависимости: requests, beautifulsoup4. Всё остальное — стандартная библиотека.
Запуск:  pip install requests beautifulsoup4   затем   python monitor_cars.py --dry-run
"""

import json
import os
import random
import re
import sqlite3
import sys
import time
from datetime import datetime, timezone
from urllib.parse import urljoin, urlparse

import requests
from bs4 import BeautifulSoup

# ============================ НАСТРОЙКИ ============================
# --- Изоляция от бота электроники ---
DB_PATH = os.path.join(os.path.dirname(os.path.abspath(__file__)), "cars_seen.db")
PRICES_PATH = os.path.join(os.path.dirname(os.path.abspath(__file__)), "cars_prices.json")
LOG_PATH = os.path.join(os.path.dirname(os.path.abspath(__file__)), "last_run_cars.log")

# --- Bazoš auto ---
BAZOS_CATEGORY_URLS = [
    "https://auto.bazos.cz/",
    # Поисковые запросы по приоритетным маркам (Bazoš: /?hledat=...)
    "https://auto.bazos.cz/?hledat=%C5%A0koda+Octavia",
    "https://auto.bazos.cz/?hledat=Toyota",
    "https://auto.bazos.cz/?hledat=Honda",
    "https://auto.bazos.cz/?hledat=Volkswagen",
    "https://auto.bazos.cz/?hledat=BMW",
    "https://auto.bazos.cz/?hledat=Audi",
    "https://auto.bazos.cz/?hledat=Mercedes",
    "https://auto.bazos.cz/?hledat=Ford",
    "https://auto.bazos.cz/?hledat=Renault",
    "https://auto.bazos.cz/?hledat=Peugeot",
]

# --- Sbazar auto (при необходимости) ---
SBAZAR_ENABLED = True
SBAZAR_CATEGORY_URLS = [
    "https://www.sbazar.cz/auto-moto",
    "https://www.sbazar.cz/auto-moto/osobni-automobily",
]

# --- Цены ---
MIN_PRICE_CZK = 8000          # ниже — запчасти/приманки/аренда
MAX_PRICE_CZK = 3000000       # выше — ошибка/нереалистично (не в статистику)
MAX_DISTANCE_KM = None        # None = без жёсткого отсечения; можно поставить 150 и т.п.
ORIGIN_CITY = "Mladá Boleslav"
ORIGIN_LAT = 50.4114
ORIGIN_LON = 14.9032

# --- Стоп-слова: НЕ целый автомобиль (запчасти, аренда, лизинг и т.п.) ---
STOP_PARTS = [
    "náhradní díly", "nahradni dily", "na díly", "na dily", "rozprodám", "rozprodam",
    "motor", "převodovka", "prevodovka", "kola", "pneumatiky", "disky", "ráfky",
    "autokřeslo", "autosedačka", "autorádio", "autohifi", "subwoofer",
    "pronájem", "pronajem", "půjčovna", "pujcovna", "leasing", "odstoupení od leasingu",
    "odstoupeni od leasingu", "výkup", "vykup", "přepis", "prepis",
    "karoserie", "karosárna", "karosarna", "plechařina", "plecharina",
    "blatník", "blatnik", "nárazník", "naraznik", "kapota", "dveře", "dvere",
    "sklo", "světlomety", "svetlomety", "výfuk", "vyfuk", "tlumiče", "tlumice",
    "brzdy", "spojka", "turbo", "alternátor", "alternator", "startér", "starter",
    "baterie", "akumulátor", "akumulator", "zámek", "zamek",
]

# --- Стоп-слова: не на ходу / битые / проблемные ---
STOP_BROKEN = [
    "nepojízdné", "nepojizdne", "není pojízdné", "neni pojizdne",
    "vadný motor", "vadny motor", "vadná převodovka", "vadna prevodovka",
    "ko motor", "bourané", "bourane", "havárie", "havarie",
    "poškozené", "poskozene", "vrak", "bez tp", "ztracený tp", "ztraceny tp",
    "v depozitu", "na díly", "na dily", "rozbité", "rozbite",
    "nefunguje", "nejezdí", "nejezdi", "nejede",
]

# --- Ликвидные/приоритетные марки для предфильтра ---
LIQUID_BRANDS = [
    "škoda", "skoda", "toyota", "honda", "volkswagen", "vw", "bmw", "audi",
    "mercedes", "ford", "renault", "peugeot", "citroen", "citroën", "opel",
    "hyundai", "kia", "mazda", "nissan", "seat", "dacia", "volvo", "subaru",
    "suzuki", "fiat", "alfa", "lexus", "porsche", "tesla",
]
USE_BRAND_PREFILTER = False   # False — отправлять в Gemini всё (широкий поток)

# --- Gemini ---
GEMINI_API_KEY = os.environ.get("GEMINI_API_KEY", "").strip()
# Белый список flash-моделей (порядок = приоритет)
GEMINI_MODELS = [
    "gemini-2.5-flash-lite",
    "gemini-2.5-flash",
    "gemini-2.0-flash-lite",
    "gemini-2.0-flash",
]
GEMINI_COOLDOWN_SEC = 300     # пауза после 429/503
GEMINI_URL = "https://generativelanguage.googleapis.com/v1beta/models/{model}:generateContent"

# --- Telegram ---
TELEGRAM_BOT_TOKEN = os.environ.get("TELEGRAM_BOT_TOKEN", "")
TELEGRAM_CHAT_ID = os.environ.get("TELEGRAM_CHAT_ID", "")

# --- Прочее ---
CHECK_INTERVAL_SEC = 120
RUN_ONCE = False
FIRST_RUN_TEST_COUNT = 2
MAX_PRICE_RATIO = 0.55        # цена не выше 55% рынка
MIN_SAVING_CZK = 25000        # чистая потенциальная маржа от 25 000 Kč
MIN_DEAL_SCORE = 8            # для авто порог ниже, чем для электроники
TIME_BUDGET_SEC = 600         # тайм-бюджет одного прохода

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

# --- Регулярки для характеристик авто ---
YEAR_RE = re.compile(r"\b(19[89]\d|20[0-2]\d)\b")
MILEAGE_RE = re.compile(r"(\d{1,3}(?:[\s\u00a0.]\d{3})+|\d+)\s*(?:tis(?:íc|ic)?\.?\s*)?km", re.I)
ENGINE_RE = re.compile(
    r"\b(\d[.,]\d)\s*(TDI|TSI|MPI|FSI|CDI|HDI|DCI|CRDI|VVT|VTEC|GDI|T-GDI|D-4D|dCi|dci|CRDi|crDi)\b",
    re.I)
FUEL_RE = re.compile(r"\b(benzin|benzín|nafta|diesel|diesel|hybrid|elektro|LPG|CNG)\b", re.I)
GEARBOX_RE = re.compile(r"\b(automat|automatick[áý]|manu[áa]l|DSG|CVT|Tiptronic)\b", re.I)


class RateLimited(Exception):
    """Сервер ответил 429."""


def log(msg):
    line = "[%s] %s" % (datetime.now().strftime("%H:%M:%S"), msg)
    print(line, flush=True)
    try:
        with open(LOG_PATH, "a", encoding="utf-8") as f:
            f.write(line + "\n")
    except Exception:
        pass


def pause():
    time.sleep(random.uniform(2.5, 5.0))


# ------------------------------ БАЗА ------------------------------
def db_connect():
    conn = sqlite3.connect(DB_PATH)
    conn.execute("""
        CREATE TABLE IF NOT EXISTS seen (
            id TEXT PRIMARY KEY,
            ts INTEGER,
            fingerprint TEXT,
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
    conn.execute("CREATE INDEX IF NOT EXISTS idx_seen_fp ON seen(fingerprint)")
    conn.commit()
    return conn


def db_count(conn):
    return conn.execute("SELECT COUNT(*) FROM seen").fetchone()[0]


def db_has_prefix(conn, prefix):
    return conn.execute("SELECT 1 FROM seen WHERE id LIKE ? LIMIT 1", (prefix + "%",)).fetchone() is not None


def db_is_seen(conn, ad_id):
    return conn.execute("SELECT 1 FROM seen WHERE id=?", (ad_id,)).fetchone() is not None


def db_seen_fp(conn, fp):
    return conn.execute("SELECT 1 FROM seen WHERE fingerprint=? LIMIT 1", (fp,)).fetchone() is not None


def db_mark(conn, ad, fp=None):
    conn.execute(
        "INSERT OR IGNORE INTO seen (id, ts, fingerprint, make, model, year, mileage_km, engine, price, city, dist_km) "
        "VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?)",
        (ad["id"], int(time.time()), fp,
         ad.get("make"), ad.get("model"), ad.get("year"), ad.get("mileage_km"),
         ad.get("engine"), ad.get("price"), ad.get("city"), ad.get("dist_km")))
    conn.commit()


# --------------------------- ДИСТАНЦИИ ----------------------------
def load_dist_cache():
    path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "city_distances.json")
    if os.path.exists(path):
        try:
            with open(path, "r", encoding="utf-8") as f:
                return json.load(f)
        except Exception:
            pass
    return {}


DIST_CACHE = load_dist_cache()


def save_dist_cache():
    path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "city_distances.json")
    try:
        with open(path, "w", encoding="utf-8") as f:
            json.dump(DIST_CACHE, f, ensure_ascii=False, indent=1)
    except Exception:
        pass


def geocode_city(city):
    """Офлайн-фолбэк: возвращает None. В реальном проекте здесь можно подключить Nominatim."""
    return None


def distance_from_origin(city):
    """Кэш расстояний по трассе (OSRM) от Mladá Boleslav. Возвращает км или None."""
    if not city:
        return None
    key = city.strip().lower()
    if key in DIST_CACHE:
        return DIST_CACHE[key]
    # Простая эвристика по известным городам (фолбэк без сети)
    KNOWN = {
        "praha": 70, "brno": 200, "ostrava": 340, "plzeň": 160, "plzen": 160,
        "liberec": 50, "hradec králové": 90, "hradec kralove": 90,
        "pardubice": 100, "české budějovice": 190, "ceske budejovice": 190,
        "olomouc": 220, "zlín": 280, "zlin": 280, "jihlava": 160,
        "karlovy vary": 180, "ú�tí nad labem": 90, "usti nad labem": 90,
        "tábor": 130, "tabor": 130, "kolín": 70, "kolin": 70,
        "mladá boleslav": 0, "mlada boleslav": 0,
    }
    for k, v in KNOWN.items():
        if k in key:
            DIST_CACHE[key] = v
            save_dist_cache()
            return v
    return None


def enrich_distance(ad):
    if ad.get("dist_km") is not None:
        return ad
    d = distance_from_origin(ad.get("city", ""))
    ad["dist_km"] = d
    return ad


# ----------------------------- СЕТЬ -------------------------------
def fetch(url, delay=None, referer=None):
    if delay:
        time.sleep(random.uniform(*delay))
    else:
        pause()
    r = session.get(url, timeout=25, headers={"Referer": referer} if referer else None)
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


def page_text_preview(html, n=300):
    try:
        text = BeautifulSoup(html, "html.parser").get_text(" ", strip=True)
    except Exception:
        text = html
    return re.sub(r"\s+", " ", text)[:n]


# ---------------------- ПАРСЕР АВТО-ХАРАКТЕРИСТИК ------------------
def extract_car_attrs(title, snippet=""):
    """Извлекает марку, модель, год, пробег, мотор, топливо, КПП из заголовка и сниппета."""
    text = (title + " " + snippet).lower()
    attrs = {
        "make": None, "model": None, "year": None,
        "mileage_km": None, "engine": None, "fuel": None, "gearbox": None,
    }

    # Марка
    for b in LIQUID_BRANDS:
        if b in text:
            attrs["make"] = b.capitalize()
            break
    if not attrs["make"]:
        # первое слово заголовка как марка
        first = title.strip().split()[0] if title.strip() else ""
        if first and first[0].isupper():
            attrs["make"] = first

    # Модель: слова после марки до года/цены
    if attrs["make"]:
        m = re.search(re.escape(attrs["make"].lower()) + r"\s+([a-z0-9\-]+(?:\s+[a-z0-9\-]+)?)", text)
        if m:
            attrs["model"] = m.group(1).strip().title()

    # Год
    ym = YEAR_RE.search(title)
    if ym:
        attrs["year"] = int(ym.group(1))

    # Пробег
    mm = MILEAGE_RE.search(text)
    if mm:
        val = int(re.sub(r"[^\d]", "", mm.group(1)))
        # если указано "150" без "tisíc" — скорее всего тыс. км
        if val < 1000:
            val *= 1000
        attrs["mileage_km"] = val

    # Мотор
    em = ENGINE_RE.search(text)
    if em:
        attrs["engine"] = "%s %s" % (em.group(1).replace(",", "."), em.group(2).upper())
    else:
        # просто TDI/TSI и т.п.
        em2 = re.search(r"\b(TDI|TSI|MPI|FSI|CDI|HDI|DCI|CRDI|VVT|VTEC|GDI)\b", text, re.I)
        if em2:
            attrs["engine"] = em2.group(1).upper()

    # Топливо
    fm = FUEL_RE.search(text)
    if fm:
        attrs["fuel"] = fm.group(1).lower()

    # КПП
    gm = GEARBOX_RE.search(text)
    if gm:
        attrs["gearbox"] = gm.group(1).lower()

    return attrs


def make_fingerprint(ad):
    """Отпечаток для анти-дублей: марка+модель+год+пробег+цена."""
    parts = [
        (ad.get("make") or "").lower(),
        (ad.get("model") or "").lower(),
        str(ad.get("year") or ""),
        str(ad.get("mileage_km") or ""),
        str(ad.get("price") or ""),
    ]
    return "|".join(parts)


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
        if price is None:
            continue
        if price < MIN_PRICE_CZK or price > MAX_PRICE_CZK:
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


# ------------------------------ SBAZAR ----------------------------
def parse_sbazar_category(html, base_url):
    """Универсальный парсер карточек Sbazar (ссылки вида /detail/...)."""
    soup = BeautifulSoup(html, "html.parser")
    ads = []
    total = 0
    seen_ids = set()
    for a in soup.find_all("a", href=True):
        href = a["href"]
        if "/detail/" not in href and "/auto-moto/" not in href:
            continue
        m = re.search(r"/detail/([a-z0-9\-]+)", href)
        if not m:
            continue
        aid = m.group(1)
        if aid in seen_ids:
            continue
        seen_ids.add(aid)
        total += 1

        card = a
        for _ in range(3):
            if card.parent is None:
                break
            card = card.parent

        text = card.get_text(" ", strip=True)
        price = parse_price(text)
        if price is None or price < MIN_PRICE_CZK or price > MAX_PRICE_CZK:
            continue

        title = a.get_text(" ", strip=True)
        if len(title) < 5:
            h = card.find(["h2", "h3"])
            if h:
                title = h.get_text(" ", strip=True)

        attrs = extract_car_attrs(title, text[:400])
        ad = {
            "id": "sbazar_" + aid,
            "url": urljoin(base_url, href),
            "title": title,
            "price": price,
            "city": "",
            "snippet": text[:400],
            "top": False,
            "source": "sbazar",
            "sale_type": "sbazar",
            "photo": None,
        }
        ad.update(attrs)
        ads.append(ad)
    return ads, total, 0


# ------------------------------ ФИЛЬТР ----------------------------
def passes_prefilter(ad):
    if ad.get("price") is None:
        return False, "нет цены"
    if ad["price"] < MIN_PRICE_CZK:
        return False, "цена ниже минимума (%s)" % ad["price"]
    if ad["price"] > MAX_PRICE_CZK:
        return False, "цена выше максимума (%s)" % ad["price"]

    t = (ad.get("title", "") + " " + ad.get("snippet", "")).lower()

    for w in STOP_PARTS:
        if w in t:
            return False, "запчасти/аренда: «%s»" % w

    for w in STOP_BROKEN:
        if w in t:
            return False, "не на ходу/битое: «%s»" % w

    if USE_BRAND_PREFILTER:
        if not any(b in t for b in LIQUID_BRANDS):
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
                return json.load(f)
        except Exception:
            pass
    return {}


def save_prices(data):
    try:
        with open(PRICES_PATH, "w", encoding="utf-8") as f:
            json.dump(data, f, ensure_ascii=False, indent=1)
    except Exception as e:
        log("Не удалось сохранить статистику: %s" % e)


def price_key(ad):
    """Ключ группировки: марка+модель+корзина годов (5 лет)."""
    make = (ad.get("make") or "?").lower()
    model = (ad.get("model") or "?").lower().split()[0]
    year = ad.get("year")
    if year:
        bucket = (year // 5) * 5
    else:
        bucket = 0
    return "%s|%s|%d" % (make, model, bucket)


def update_prices(prices, ad):
    key = price_key(ad)
    entry = prices.get(key, {"prices": [], "count": 0})
    entry["prices"].append(ad["price"])
    entry["count"] = len(entry["prices"])
    # храним последние 50 цен
    if len(entry["prices"]) > 50:
        entry["prices"] = entry["prices"][-50:]
    prices[key] = entry
    return prices


def market_median(prices, ad):
    key = price_key(ad)
    entry = prices.get(key)
    if not entry or len(entry["prices"]) < 3:
        return None
    arr = sorted(entry["prices"])
    n = len(arr)
    mid = n // 2
    if n % 2 == 0:
        return (arr[mid - 1] + arr[mid]) // 2
    return arr[mid]


# ----------------------------- GEMINI -----------------------------
PROMPT = """Ты — опытный чешский автодилер и перекупщик с многолетним опытом на Bazoš.cz, Sbazar.cz и Aukro.
Проанализируй объявление о продаже автомобиля. Определи ТОЧНУЮ марку, модель, год, пробег, мотор и состояние.
Оцени адекватную рыночную цену живого б/у автомобиля в Чехии в декабре 2026 года.

Объявление:
Площадка: {sale_info}
Название: {title}
Цена продавца: {price} Kč
Город: {city} (расстояние от Mladá Boleslav: {dist} км)
Описание: {desc}

Распознанные характеристики (если есть):
Марка: {make}, Модель: {model}, Год: {year}, Пробег: {mileage} км, Мотор: {engine}

ОЦЕНКА РЫНКА (estimated_market_used_czk):
- Это реальная цена быстрой продажи б/у авто в Чехии на конец 2026 года — за сколько он реально уйдёт за 1–4 недели.
- Учитывай марку, модель, год, пробег, мотор (TDI/TSI/MPI/бензин/дизель/гибрид), КПП, состояние.
- Škoda Octavia 1.9 TDI в живом состоянии — ликвидный товар, оценивай адекватно.
- Не сравнивай с ценой нового авто в салоне.
- Если пробег скручен/не указан/подозрителен — снижай оценку.
- Если авто битое/не на ходу/на запчасти — ставь is_broken = true и deal_score не выше 3.

ОЦЕНКА СДЕЛКИ (deal_score от 1 до 10), считай скидку от рынка:
- скидка меньше 15% — deal_score от 1 до 4;
- скидка 15–30% (просто хорошая цена) — deal_score от 5 до 7;
- скидка 31–44% — deal_score 8;
- 9 или 10 ставь ТОЛЬКО если цена ниже рынка на 45% и более и чистая прибыль при перепродаже составит от 25 000 Kč.

ЛИКВИДНОСТЬ (is_liquid):
- true для популярных марок/моделей: Škoda (Octavia, Fabia, Superb), Toyota (Corolla, Auris, Avensis, Yaris),
  Honda (Civic, Accord, CR-V), Volkswagen (Golf, Passat, Polo), BMW, Audi, Mercedes, Ford, Renault,
  Hyundai, Kia, Mazda, Nissan, Dacia и т.п.
- false для нишевых/устаревших/труднопродаваемых.

СКАМ: если цена подозрительно низкая, продавец зовёт в WhatsApp/Telegram, просит предоплату,
текст похож на шаблон мошенника — ставь deal_score не выше 3 и начни summary_ru с «⚠️ Возможен скам».

Верни СТРОГО JSON без пояснений и без markdown:
{{"is_target_item": bool, "is_broken": bool, "is_liquid": bool,
"detected_make": str, "detected_model": str, "detected_year": int,
"detected_mileage_km": int, "detected_engine": str,
"condition_note": str, "estimated_market_used_czk": int,
"deal_score": int, "summary_ru": str}}

is_target_item — это сам автомобиль (не запчасти, не аксессуар, не аренда/лизинг).
is_broken — есть дефект, неисправность, не на ходу, битое, без документов.
summary_ru — 1-3 предложения по-русски: модель, состояние, почему выгодно или нет."""


def sale_info(ad):
    return ad.get("source", "bazos")


def ask_gemini(ad, desc):
    """Перебирает модели из белого списка. Cooldown при 429/503."""
    if not GEMINI_API_KEY:
        log("  ⚠ GEMINI_API_KEY пуст — пропускаю Gemini")
        return None

    prompt = PROMPT.format(
        sale_info=sale_info(ad),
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
    )
    payload = {
        "contents": [{"parts": [{"text": prompt}]}],
        "generationConfig": {"responseMimeType": "application/json"},
    }

    for model in GEMINI_MODELS:
        url = GEMINI_URL.format(model=model)
        try:
            r = requests.post(url, json=payload, timeout=20,
                              headers={"Content-Type": "application/json", "x-goog-api-key": GEMINI_API_KEY})
        except requests.exceptions.Timeout:
            log("  модель %s: таймаут, пробую следующую..." % model)
            continue
        except Exception as e:
            log("  модель %s: ошибка %s, пробую следующую..." % (model, type(e).__name__))
            continue

        if r.status_code in (429, 503):
            log("  модель %s: HTTP %s — cooldown %d сек" % (model, r.status_code, GEMINI_COOLDOWN_SEC))
            time.sleep(GEMINI_COOLDOWN_SEC)
            continue

        if r.status_code != 200:
            log("  модель %s: HTTP %s, пробую следующую..." % (model, r.status_code))
            continue

        try:
            text = r.json()["candidates"][0]["content"]["parts"][0]["text"]
            text = re.sub(r"^```(?:json)?|```$", "", text.strip(), flags=re.M).strip()
            data = json.loads(text)
            if isinstance(data, list) and data:
                data = data[0]
            if not isinstance(data, dict):
                raise ValueError("ответ не JSON-объект")
        except Exception as e:
            log("  модель %s: неверный ответ (%s), пробую следующую..." % (model, e))
            continue

        log("  ответила модель: %s" % model)
        return data

    log("  ✗ ни одна модель не ответила")
    return None


def is_good_deal(ad, g):
    try:
        market = int(g.get("estimated_market_used_czk") or 0)
        score = int(g.get("deal_score") or 0)
    except (TypeError, ValueError):
        return False
    price = ad["price"]
    return (
        g.get("is_target_item") is True
        and g.get("is_broken") is False
        and g.get("is_liquid") is True
        and score >= MIN_DEAL_SCORE
        and market > 0
        and price <= market * MAX_PRICE_RATIO
        and (market - price) >= MIN_SAVING_CZK
    )


# ---------------------------- TELEGRAM ----------------------------
def tg_api(method, data):
    if not TELEGRAM_BOT_TOKEN or not TELEGRAM_CHAT_ID:
        log("  ⚠ Telegram не настроен (нет токена/чата)")
        return False
    url = "https://api.telegram.org/bot%s/%s" % (TELEGRAM_BOT_TOKEN, method)
    try:
        r = requests.post(url, data=data, timeout=30)
        if r.status_code != 200:
            log("Telegram %s: HTTP %s %s" % (method, r.status_code, r.text[:200]))
            return False
        return True
    except Exception as e:
        log("Telegram %s: ошибка сети (%s)" % (method, e))
        return False


def tg_text(text):
    return tg_api("sendMessage", {"chat_id": TELEGRAM_CHAT_ID, "text": text[:4000],
                                  "disable_web_page_preview": "false"})


def tg_deal(ad, g, photo):
    market = int(g["estimated_market_used_czk"])
    saving = market - ad["price"]
    dist_str = ("%s км от %s" % (ad["dist_km"], ORIGIN_CITY)) if ad.get("dist_km") is not None else "—"

    text = (
        "🚗 [%s] %s\n\n"
        "💰 Цена: %s Kč\n"
        "📊 Рынок (б/у): ~%s Kč\n"
        "💸 Экономия: ~%s Kč (%d%%)\n"
        "⭐ Оценка: %s/10\n"
        "📍 %s (%s)\n"
        "🔧 %s %s, %s г., %s км, %s\n"
        "🧾 Состояние: %s\n\n"
        "%s\n\n"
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
        ad["url"],
    )
    if photo:
        ok = tg_api("sendPhoto", {"chat_id": TELEGRAM_CHAT_ID, "photo": photo,
                                  "caption": text[:1000]})
        if ok:
            return True
        log("sendPhoto не удался, отправляю текстом")
    return tg_text(text)


# ------------------------------ ЛОГИКА ----------------------------
def evaluate(conn, ad, prices):
    log("  → открываю лот: %s (%s Kč)" % (ad["title"][:60], ad["price"]))
    html = ""
    try:
        r = fetch(ad["url"])
        if r.status_code == 200:
            html = r.text
        else:
            log("  ✗ лот вернул HTTP %s" % r.status_code)
    except RateLimited:
        raise
    except Exception as e:
        log("  ✗ не удалось открыть лот: %s" % e)
    if not html:
        return False

    photo = ad.get("photo")
    desc = ""
    if ad.get("source") == "bazos":
        desc, p = parse_bazos_detail(html)
    else:
        desc = BeautifulSoup(html, "html.parser").get_text(" ", strip=True)[:3000]
        p = None
    photo = photo or p
    if not desc:
        desc = ad.get("snippet", "")

    g = ask_gemini(ad, desc)
    if not isinstance(g, dict):
        log("  ✗ Gemini не дал ответ, лот будет проверен позже")
        return False

    log("  Gemini: %s" % json.dumps(g, ensure_ascii=False))

    # Обновляем статистику цен
    update_prices(prices, ad)
    save_prices(prices)

    if is_good_deal(ad, g):
        log("  ✅ ВЫГОДНАЯ НАХОДКА — отправляю в Telegram")
        tg_deal(ad, g, photo)
    else:
        log("  — не проходит критерии, пропускаю")
    return True


def handle_new_ads(conn, new_ads, first_run, counter, prices):
    for ad in new_ads:
        enrich_distance(ad)
        fp = make_fingerprint(ad)
        if db_seen_fp(conn, fp):
            log("  × %s: дубль по отпечатку" % ad["title"][:50])
            db_mark(conn, ad, fp)
            continue

        ok, reason = passes_prefilter(ad)
        if not ok:
            log("  × %s: %s" % (ad["title"][:50], reason))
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


def run_cycle(conn, first_run, prices):
    counter = [FIRST_RUN_TEST_COUNT if first_run else 0]
    for cat in BAZOS_CATEGORY_URLS:
        log("Категория: %s" % cat)
        try:
            r = fetch(cat)
            if r.status_code != 200:
                log("  ⚠ HTTP %s, размер HTML: %d байт" % (r.status_code, len(r.text)))
                log("  Начало страницы: %s" % page_text_preview(r.text))
                continue
            ads, total, tops = parse_bazos_category(r.text, cat)
            if total == 0:
                log("  ⚠ лотов: 0. HTTP %s, размер HTML: %d байт" % (r.status_code, len(r.text)))
                continue
        except RateLimited:
            raise
        except Exception as e:
            log("  ✗ ошибка загрузки категории: %s" % e)
            continue

        log("  карточек собрано: %d, подходит по цене: %d" % (total, len(ads)))
        new_ads = [a for a in ads if not db_is_seen(conn, a["id"])]
        log("  новых: %d" % len(new_ads))
        handle_new_ads(conn, new_ads, first_run, counter, prices)


def run_cycle_sbazar(conn, first_run, prices):
    if not SBAZAR_ENABLED:
        return
    counter = [FIRST_RUN_TEST_COUNT if first_run else 0]
    for cat in SBAZAR_CATEGORY_URLS:
        log("Sbazar: %s" % cat)
        try:
            r = fetch(cat)
            if r.status_code != 200:
                log("  ⚠ HTTP %s" % r.status_code)
                continue
            ads, total, _ = parse_sbazar_category(r.text, cat)
            if total == 0:
                log("  ⚠ лотов: 0")
                continue
        except RateLimited:
            raise
        except Exception as e:
            log("  ✗ ошибка Sbazar: %s" % e)
            continue

        log("  карточек собрано: %d, подходит по цене: %d" % (total, len(ads)))
        new_ads = [a for a in ads if not db_is_seen(conn, a["id"])]
        log("  новых: %d" % len(new_ads))
        handle_new_ads(conn, new_ads, first_run, counter, prices)


# ----------------------------- DRY-RUN ----------------------------
def dry_run():
    """Самопроверка парсера, стоп-фильтров и статистики без сетевых вызовов."""
    log("=== DRY RUN: самопроверка ===")
    ok = True

    # 1. Парсер характеристик
    cases = [
        ("Škoda Octavia 1.9 TDI 2002, 250 000 km", {"make": "Škoda", "model": "Octavia", "year": 2002,
                                                     "engine": "1.9 TDI", "mileage_km": 250000}),
        ("Toyota Corolla 1.6 benzín 2010 automat", {"make": "Toyota", "model": "Corolla", "year": 2010,
                                                     "fuel": "benzín", "gearbox": "automat"}),
        ("Honda Civic 1.8 VTEC 2008, 180tis km", {"make": "Honda", "model": "Civic", "year": 2008,
                                                   "engine": "1.8 VTEC"}),
    ]
    for title, expected in cases:
        attrs = extract_car_attrs(title)
        for k, v in expected.items():
            if attrs.get(k) != v:
                log("  ❌ attrs[%s] = %r, ожидалось %r (title=%r)" % (k, attrs.get(k), v, title))
                ok = False
    if ok:
        log("  ✅ парсер характеристик работает")

    # 2. Стоп-фильтры
    stop_cases = [
        ("Škoda Octavia na díly", "запчасти"),
        ("Motor 1.9 TDI na prodej", "запчасти"),
        ("Auto nepojízdné, vrak", "не на ходу"),
        ("Pronájem vozu Praha", "запчасти"),
    ]
    for title, _ in stop_cases:
        ad = {"title": title, "snippet": "", "price": 20000, "city": "Praha"}
        passed, reason = passes_prefilter(ad)
        if passed:
            log("  ❌ стоп-фильтр не сработал для: %s" % title)
            ok = False
    if ok:
        log("  ✅ стоп-фильтры работают")

    # 3. Статистика цен
    prices = {}
    sample = {"make": "Škoda", "model": "Octavia", "year": 2002, "price": 45000,
              "mileage_km": 250000, "engine": "1.9 TDI"}
    update_prices(prices, sample)
    update_prices(prices, sample)
    update_prices(prices, sample)
    median = market_median(prices, sample)
    if median != 45000:
        log("  ❌ медиана = %r, ожидалось 45000" % median)
        ok = False
    else:
        log("  ✅ статистика цен работает (медиана=%s)" % median)

    log("=== DRY RUN %s ===" % ("УСПЕШНО" if ok else "ЕСТЬ ОШИБКИ"))
    return ok


# ------------------------------ MAIN ------------------------------
def main():
    if "--dry-run" in sys.argv:
        dry_run()
        return

    log("Старт авто-монитора. База: %s" % DB_PATH)
    if not GEMINI_API_KEY:
        log("⚠ GEMINI_API_KEY пуст — запросы к Gemini вернут 401/403")
    if not TELEGRAM_BOT_TOKEN:
        log("⚠ TELEGRAM_BOT_TOKEN пуст — уведомления не будут отправлены")

    conn = db_connect()
    prices = load_prices()
    first_run = db_count(conn) == 0
    if first_run:
        log("База пуста: первый запуск (%d тестовых проверок)" % FIRST_RUN_TEST_COUNT)

    start_ts = time.time()
    try:
        run_cycle(conn, first_run, prices)
    except RateLimited as e:
        log("⚠ 429 Too Many Requests на Bazoš (%s)" % e)
    except Exception as e:
        log("⚠ Ошибка прохода Bazoš: %s" % e)

    if time.time() - start_ts < TIME_BUDGET_SEC:
        try:
            run_cycle_sbazar(conn, first_run, prices)
        except RateLimited as e:
            log("⚠ 429 на Sbazar (%s)" % e)
        except Exception as e:
            log("⚠ Ошибка прохода Sbazar: %s" % e)
    else:
        log("⏱ Тайм-бюджет исчерпан, Sbazar пропущен")

    conn.close()
    log("Проход завершён")


if __name__ == "__main__":
    try:
        main()
    except KeyboardInterrupt:
        log("Остановлено пользователем")
