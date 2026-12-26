"""
Sync tool: copies files from Google Drive into a private Telegram channel and
records  key -> channel message id  in mapping.json.

Run by GitHub Actions (see .github/workflows/sync.yml). Logs are PUBLIC on a
public repo, so this script never prints links, file names or titles - only
keys, sizes and counters.

Env (all from GitHub Secrets):
  TG_API_ID, TG_API_HASH, TG_BOT_TOKEN, TG_CHANNEL_ID
  TEST_ITEMS      optional JSON list of items (used instead of the site API)
  SITE_API_URL    site endpoint that returns items (see load_items)
  SITE_API_KEY    secret key sent to the site endpoint
  MAX_MINUTES     time budget for one run (default 170)
  PAUSE_SECONDS   pause between uploads (default 4)
  MAX_GB          optional cap on data downloaded from Drive per run (default 0 = no cap)

Item format:
  {
    "key": "26268",                 # unique, used in t.me/bot?start=<key>
    "kind": "episode" | "movie",
    "series": "Solo Leveling",      # or movie title
    "season": 1, "episode": 6,      # episodes only
    "pad": 2,                       # optional: 3 for seasons with 100+ episodes
    "quality": "720p",
    "drive_url": "https://drive.google.com/file/d/<ID>/view"
  }
"""
import asyncio
import html
import json
import os
import re
import shutil
import sys
import time
import base64
import hashlib
import hmac
import struct
import urllib.error
import zlib
import urllib.parse
import urllib.request

MAPPING_FILE = "mapping.json"
WORK_DIR = "work"
TAG = "@SLAnimeClub"
SUB = "Sin Sub"
THUMB = "thumb.jpg"  # optional preview picture (JPEG, max 320x320, under 200 KB)
BAD_CHARS = re.compile(r'[\\/:*?"<>|\x00-\x1f]')


def build_caption(name: str, link: str = "") -> str:
    """Caption = file name. If a link is given, the @SLAnimeClub part becomes a
    clickable link to it (HTML parse mode)."""
    safe = html.escape(name, quote=False)
    link = (link or "").strip()
    if link and TAG in safe:
        url = html.escape(link, quote=True)
        safe = safe.replace(TAG, f'<a href="{url}">{TAG}</a>', 1)
    return safe


# ----------------------------------------------------------------- naming
def clean(text: str) -> str:
    text = BAD_CHARS.sub("", str(text))
    return re.sub(r"\s+", " ", text).strip()


def norm_quality(q) -> str:
    m = re.search(r"(\d{3,4})\s*p?", str(q), re.I)
    return f"{m.group(1)}p" if m else clean(q) or "720p"


def build_name(item: dict, ext: str) -> str:
    series = clean(item["series"])
    q = norm_quality(item.get("quality", "720p"))
    ext = ext if ext.startswith(".") else "." + ext
    if item.get("kind", "episode") == "movie":
        return f"{series} [{q}] [{SUB}] {TAG}{ext}"
    season = int(item.get("season", 1))
    episode = int(item["episode"])
    pad = int(item.get("pad") or (3 if episode >= 100 else 2))
    return f"{series} [S{season:02d}E{str(episode).zfill(pad)}] [{q}] [{SUB}] {TAG}{ext}"


def drive_id(url: str):
    url = urllib.parse.unquote(html.unescape((url or "").strip()))
    for pat in (r"/file/(?:u/\d+/)?d/([A-Za-z0-9_-]{10,})", r"[?&]id=([A-Za-z0-9_-]{10,})",
                r"/folders/([A-Za-z0-9_-]{10,})", r"/d/([A-Za-z0-9_-]{10,})"):
        m = re.search(pat, url)
        if m:
            return m.group(1)
    return None


def url_shape(url: str) -> str:
    """Safe to print in public logs: host + path/query with every long token replaced by *."""
    try:
        p = urllib.parse.urlparse((url or "").strip())
        rest = re.sub(r"[A-Za-z0-9_-]{10,}", "*", p.path + ("?" + p.query if p.query else ""))
        return f"{p.netloc}{rest}"[:120]
    except Exception:  # noqa: BLE001
        return "unparsable"


# --------------------------------------------------------------- mapping
def load_mapping() -> dict:
    try:
        with open(MAPPING_FILE, encoding="utf-8") as f:
            return json.load(f)
    except FileNotFoundError:
        return {}


def save_mapping(mapping: dict) -> None:
    tmp = MAPPING_FILE + ".tmp"
    with open(tmp, "w", encoding="utf-8") as f:
        json.dump(mapping, f, separators=(",", ":"), sort_keys=True)
    os.replace(tmp, MAPPING_FILE)


# ----------------------------------------------------------------- items
_SMART_QUOTES = {"“": '"', "”": '"', "„": '"', "‟": '"',
                 "‘": "'", "’": "'", "‚": "'", "‛": "'"}
_INVISIBLE = re.compile(r"[​-‏  ⁠﻿ 　]")


def parse_test_items(text: str):
    """Phone keyboards turn quotes into curly ones and add invisible characters;
    clean those up before parsing."""
    for bad, good in _SMART_QUOTES.items():
        text = text.replace(bad, good)
    text = _INVISIBLE.sub(" ", text)
    text = "\n".join(l for l in text.splitlines() if not l.strip().startswith("```")).strip()
    try:
        data = json.loads(text)
    except json.JSONDecodeError as e:
        print(f"TEST_ITEMS is not valid JSON ({e.msg}, position {e.pos}).")
        print("It must look like the example: [{\"key\":\"1\", ...}]")
        print("First characters (unicode codes): " + " ".join(f"{ord(c):04x}" for c in text[:10]))
        raise SystemExit(2)
    return [data] if isinstance(data, dict) else data


def explain_http_error(what, e):
    """Safe diagnostics for the public log: status, who answered, and a short piece of the reply (never keys or links)."""
    body = ""
    try:
        body = re.sub(r"\s+", " ", re.sub(r"<[^>]+>", " ", e.read(400).decode("utf-8", "replace")))[:120]
    except Exception:  # noqa: BLE001
        pass
    h = e.headers or {}
    who = "Cloudflare" if (h.get("cf-ray") or "cloudflare" in (h.get("server") or "").lower()) else (h.get("server") or "unknown")
    print(f"{what}: HTTP {e.code} from {who}; cf-mitigated={h.get('cf-mitigated', '-')}; reply: {body}")


def newest_first(items):
    """Newest uploads (highest post id) first, so new/ongoing episodes are saved before the old backlog."""
    def k(it):
        m = re.match(r"(\d+)_(\d+)p", str(it.get("key", "")))
        return (-int(m.group(1)), int(m.group(2))) if m else (0, 0)
    return sorted(list(items), key=k)


ITEMS_FILE = "items.enc"


def open_items(text: str, api_key: str):
    """items.enc is written by the website (encrypted with the Files API key). Returns the item list."""
    k = hashlib.sha256(b"slac-items|" + api_key.encode()).digest()
    mk = hashlib.sha256(b"mac|" + k).digest()
    raw = base64.b64decode(text.strip())
    nonce, tag, c = raw[:16], raw[16:48], raw[48:]
    if not hmac.compare_digest(tag, hmac.new(mk, nonce + c, hashlib.sha256).digest()):
        raise ValueError("items.enc cannot be opened: SITE_API_KEY does not match the site's Files API key")
    ks = b"".join(hmac.new(k, nonce + struct.pack(">Q", i), hashlib.sha256).digest() for i in range((len(c) + 31) // 32))
    plain = (int.from_bytes(c, "big") ^ int.from_bytes(ks[:len(c)], "big")).to_bytes(len(c), "big") if c else b""
    return json.loads(zlib.decompress(plain))


def load_items():
    test = os.environ.get("TEST_ITEMS", "").strip()
    if test:
        yield from parse_test_items(test)
        return
    if os.path.isfile(ITEMS_FILE):
        try:
            with open(ITEMS_FILE, encoding="utf-8") as f:
                items = open_items(f.read(), os.environ.get("SITE_API_KEY", ""))
        except Exception as e:  # noqa: BLE001
            print(f"items.enc: {e}")
            raise SystemExit(2)
        print(f"Item list from the repository: {len(items)} files")
        yield from items
        return
    base = os.environ.get("SITE_API_URL", "").strip()
    if not base:
        print("No TEST_ITEMS and no SITE_API_URL: nothing to do.")
        return
    headers = {"X-Api-Key": os.environ.get("SITE_API_KEY", ""), "User-Agent": "sync/1.0"}
    after = ""
    while True:
        sep = "&" if "?" in base else "?"
        req = urllib.request.Request(f"{base}{sep}after={after}&limit=200", headers=headers)
        try:
            with urllib.request.urlopen(req, timeout=60) as r:
                data = json.load(r)
        except urllib.error.HTTPError as e:
            explain_http_error("items", e)
            raise
        for it in data.get("items", []):
            yield it
        after = data.get("next")
        if not after:
            break


# -------------------------------------------------------------- download
def download(file_id: str, dest_dir: str):
    import gdown  # imported lazily so tests run without it

    os.makedirs(dest_dir, exist_ok=True)
    if os.environ.get("GDRIVE_SA_JSON", "").strip():
        # Owner-shared service account: official Drive API, no public-link quota page.
        path = api_download(file_id, dest_dir)
        if path:
            return path
        print("  Drive API download failed, falling back to the public link")
    try:
        path = gdown.download(id=file_id, output=dest_dir + os.sep, quiet=True, resume=False)
        if path and os.path.isfile(path) and os.path.getsize(path) > 1_000_000:
            return path
    except Exception as e:  # noqa: BLE001
        print(f"  gdown failed ({type(e).__name__}), trying direct download")
    return direct_download(file_id, dest_dir)


_SA_SESSION = None


def api_download(file_id: str, dest_dir: str):
    """Download with a Google service account (secret GDRIVE_SA_JSON). The file/folder must be shared with its e-mail."""
    global _SA_SESSION
    try:
        from google.oauth2 import service_account
        from google.auth.transport.requests import AuthorizedSession
        if _SA_SESSION is None:
            info = json.loads(os.environ["GDRIVE_SA_JSON"])
            creds = service_account.Credentials.from_service_account_info(
                info, scopes=["https://www.googleapis.com/auth/drive.readonly"])
            _SA_SESSION = AuthorizedSession(creds)
        base = "https://www.googleapis.com/drive/v3/files/" + urllib.parse.quote(file_id)
        meta = _SA_SESSION.get(base, params={"fields": "name,size", "supportsAllDrives": "true"}, timeout=60)
        if meta.status_code != 200:
            print(f"  Drive API says {meta.status_code} for this file "
                  f"({'not shared with the service account' if meta.status_code == 404 else 'access problem'})")
            return None
        name = os.path.basename(meta.json().get("name") or "file.mp4")
        path = os.path.join(dest_dir, name)
        with _SA_SESSION.get(base, params={"alt": "media", "supportsAllDrives": "true", "acknowledgeAbuse": "true"},
                             stream=True, timeout=120) as r:
            if r.status_code != 200:
                reason = ""
                try:
                    reason = r.json()["error"]["errors"][0]["reason"]
                except Exception:  # noqa: BLE001
                    pass
                print(f"  Drive API download refused: {r.status_code} {reason}")
                return None
            with open(path, "wb") as f:
                for chunk in r.iter_content(1024 * 1024):
                    f.write(chunk)
        return path if os.path.getsize(path) > 1_000_000 else None
    except Exception as e:  # noqa: BLE001
        print(f"  Drive API error: {type(e).__name__}")
        return None


def direct_download(file_id: str, dest_dir: str):
    """Fallback for the 'too large to scan for viruses' page: ask Google's download host with confirm=t."""
    url = ("https://drive.usercontent.google.com/download?id=" + urllib.parse.quote(file_id)
           + "&export=download&confirm=t")
    req = urllib.request.Request(url, headers={"User-Agent": "Mozilla/5.0"})
    with urllib.request.urlopen(req, timeout=120) as r:
        ctype = r.headers.get("Content-Type", "")
        if "text/html" in ctype:
            page = r.read(200000).decode("utf-8", "ignore")
            t = re.search(r"<title>(.*?)</title>", page, re.S | re.I)
            low = page.lower()
            why = ("sign-in required (file is not shared as 'Anyone with the link')" if "accounts.google.com" in low or "sign in" in low
                   else "download quota reached for this file" if "quota" in low or "too many users" in low
                   else "unknown page")
            print("  direct download got a web page: " + why + " | title: " + (t.group(1).strip()[:80] if t else "-"))
            return None
        name = "file.mp4"
        cd = r.headers.get("Content-Disposition", "")
        m = re.search(r"filename\*?=(?:UTF-8'')?\"?([^\";]+)", cd)
        if m:
            name = os.path.basename(urllib.parse.unquote(m.group(1)))
        path = os.path.join(dest_dir, name)
        with open(path, "wb") as f:
            shutil.copyfileobj(r, f, 1024 * 1024)
    if os.path.getsize(path) > 1_000_000:
        return path
    return None


def download_with_retry(file_id: str, dest_dir: str, tries: int = 3):
    for n in range(1, tries + 1):
        try:
            path = download(file_id, dest_dir)
            if path:
                return path
            print(f"  download attempt {n} returned nothing")
        except Exception as e:  # noqa: BLE001
            print(f"  download attempt {n} failed: {type(e).__name__}")
        shutil.rmtree(dest_dir, ignore_errors=True)
        time.sleep(20 * n)
    return None


# ------------------------------------------------------------ channel peer
def bot_api(token: str, method: str, **params):
    data = urllib.parse.urlencode(params).encode()
    req = urllib.request.Request(f"https://api.telegram.org/bot{token}/{method}", data=data)
    with urllib.request.urlopen(req, timeout=30) as r:
        return json.load(r)


async def ensure_peer(app, token: str, channel: int) -> bool:
    """A fresh bot session does not know a private channel yet. Posting a tiny
    message there (plain Bot API) makes Telegram send the channel to this
    session as an update, after which get_chat works. The message is deleted."""
    try:
        await app.get_chat(channel)
        return True
    except Exception as e:  # noqa: BLE001
        print(f"channel not known yet ({type(e).__name__}), introducing it")

    mid = None
    ok = False
    for attempt in range(1, 5):
        if mid is None:
            try:
                res = await asyncio.to_thread(
                    bot_api, token, "sendMessage",
                    chat_id=channel, text="sync started", disable_notification="true")
                mid = res.get("result", {}).get("message_id")
            except Exception as e:  # noqa: BLE001
                print(f"  helper post failed: {type(e).__name__}")
        await asyncio.sleep(4 * attempt)
        try:
            await app.get_chat(channel)
            ok = True
            break
        except Exception as e:  # noqa: BLE001
            print(f"  still not known (attempt {attempt}): {type(e).__name__}")
    if mid:
        try:
            await asyncio.to_thread(bot_api, token, "deleteMessage", chat_id=channel, message_id=mid)
        except Exception:  # noqa: BLE001
            pass
    return ok


# ------------------------------------------------------------ ready ping
def ping_site() -> int:
    """After mapping.json is committed: tell the website which keys are ready (POST <site>/tg-ready).
    Only keys, never links or names, are sent and printed."""
    base = os.environ.get("SITE_API_URL", "").strip()
    if not base:
        print("No SITE_API_URL: nothing to ping.")
        return 0
    url = re.sub(r"/tg-items/?(\?.*)?$", "/tg-ready", base)
    if url == base:
        print("SITE_API_URL must end with /tg-items; skipping ping.")
        return 0
    keys = [k for k in load_mapping() if re.fullmatch(r"\d+_\d{3,4}p", k)]
    sent = 0
    for i in range(0, len(keys), 200):
        chunk = keys[i:i + 200]
        req = urllib.request.Request(
            url, data=json.dumps({"keys": chunk}).encode(),
            headers={"X-Api-Key": os.environ.get("SITE_API_KEY", ""), "Content-Type": "application/json",
                     "User-Agent": "sync/1.0"})
        try:
            with urllib.request.urlopen(req, timeout=60) as r:
                resp = json.load(r)
            sent += len(chunk)
            if resp.get("all_ready_new"):
                announce_ready(resp.get("ready", 0), resp.get("total", 0))
        except urllib.error.HTTPError as e:
            explain_http_error("ping", e)
            return 1
        except Exception as e:  # noqa: BLE001
            print(f"ping failed: {type(e).__name__}")
            return 1
    print(f"Pinged site: {sent} keys ready")
    return 0


def announce_ready(ready, total):
    """Post FILES READY into the storage channel (once, when every file on the site is on Telegram)."""
    token = os.environ.get("TG_BOT_TOKEN", "")
    channel = os.environ.get("TG_CHANNEL_ID", "")
    if not token or not channel:
        return
    text = (f"\u2705 FILES READY!\n\n{ready} / {total} files are ready on Telegram.\n"
            "You can now switch on the Telegram tab (Settings > Telegram).")
    data = urllib.parse.urlencode({"chat_id": channel, "text": text}).encode()
    try:
        urllib.request.urlopen(urllib.request.Request(
            f"https://api.telegram.org/bot{token}/sendMessage", data=data), timeout=30).read()
        print("Announced FILES READY in the channel")
    except Exception as e:  # noqa: BLE001
        print(f"announce failed: {type(e).__name__}")


def announce_if_complete(mapping: dict, token: str, channel) -> None:
    """When every file of the item list is saved in the channel, post FILES READY once (again if new files appear later)."""
    if not os.path.isfile(ITEMS_FILE):
        return
    try:
        with open(ITEMS_FILE, encoding="utf-8") as f:
            items = open_items(f.read(), os.environ.get("SITE_API_KEY", ""))
    except Exception:  # noqa: BLE001
        return
    keys = [str(i.get("key", "")) for i in items]
    total = len(keys)
    if not total or any(k not in mapping for k in keys):
        return
    if (mapping.get("_announced") or {}).get("n") == total:
        return
    os.environ["TG_BOT_TOKEN"], os.environ["TG_CHANNEL_ID"] = token, str(channel)
    announce_ready(total, total)
    mapping["_announced"] = {"n": total}
    save_mapping(mapping)


# ------------------------------------------------------------------ main
async def main() -> int:
    from pyrogram import Client
    from pyrogram.enums import ParseMode
    from pyrogram.errors import FloodWait

    api_id = int(os.environ["TG_API_ID"])
    api_hash = os.environ["TG_API_HASH"]
    token = os.environ["TG_BOT_TOKEN"]
    channel = int(os.environ["TG_CHANNEL_ID"])
    budget = float(os.environ.get("MAX_MINUTES", "170")) * 60
    pause = float(os.environ.get("PAUSE_SECONDS", "4"))
    new_after = int(os.environ.get("NEW_AFTER_ID", "0") or 0)
    night = time.gmtime().tm_hour in (18, 19, 20, 21, 22)  # 00:00-04:59 Sri Lanka
    if new_after and not night:
        print(f"Daytime run: only new uploads (post id > {new_after}); the old backlog waits for the night.")
    max_bytes = float(os.environ.get("MAX_GB", "0") or 0) * 1_000_000_000
    moved = 0
    last_id = ""
    caption_link = os.environ.get("CAPTION_LINK", "")
    thumb = THUMB if os.path.isfile(THUMB) else None
    started = time.time()

    mapping = load_mapping()
    done = failed = skipped = 0

    app = Client("sync", api_id=api_id, api_hash=api_hash, bot_token=token, in_memory=True)
    async with app:
        if not await ensure_peer(app, token, channel):
            print("ERROR: the bot cannot see the channel. Check that TG_CHANNEL_ID is the full id "
                  "(starts with -100) and that the bot is an admin of that channel "
                  "(Post Messages + Delete Messages).")
            return 3

        for item in newest_first(load_items()):
            if time.time() - started > budget:
                print("Time budget reached, stopping this run.")
                break
            cur_id = str(item.get("key", "")).split("_")[0]
            if max_bytes and moved >= max_bytes and cur_id != last_id:  # never stop in the middle of an episode's qualities
                print("Data cap (MAX_GB) reached, stopping this run. The next run continues.")
                break
            key = str(item.get("key", "")).strip()
            if not night and new_after:
                m_id = re.match(r"(\d+)_", key)
                if m_id and int(m_id.group(1)) <= new_after:
                    continue  # old backlog waits for the night window; only new uploads run in the daytime
            fid = drive_id(item.get("drive_url", ""))
            if not key or not fid:
                print(f"[{key or '?'}] skipped: bad item ({url_shape(item.get('drive_url', ''))})")
                failed += 1
                continue
            if key in mapping and mapping[key].get("d") == fid:
                skipped += 1
                continue

            work = os.path.join(WORK_DIR, key)
            print(f"[{key}] downloading")
            src = await asyncio.to_thread(download_with_retry, fid, work)
            if not src:
                print(f"[{key}] FAILED download")
                failed += 1
                continue

            ext = os.path.splitext(src)[1] or ".mkv"
            name = build_name(item, ext)
            final = os.path.join(work, name)
            os.replace(src, final)
            size = os.path.getsize(final)
            print(f"[{key}] uploading {size / 1_048_576:.1f} MB")

            msg = None
            for attempt in range(1, 4):
                try:
                    msg = await app.send_document(
                        chat_id=channel,
                        document=final,
                        thumb=thumb,
                        caption=build_caption(name, caption_link),
                        parse_mode=ParseMode.HTML,
                        force_document=True,
                    )
                    break
                except FloodWait as fw:
                    wait = int(getattr(fw, "value", 30)) + 2
                    print(f"[{key}] flood wait {wait}s")
                    await asyncio.sleep(wait)
                except Exception as e:  # noqa: BLE001
                    print(f"[{key}] upload attempt {attempt} failed: {type(e).__name__}")
                    await asyncio.sleep(15 * attempt)

            shutil.rmtree(work, ignore_errors=True)
            if not msg:
                print(f"[{key}] FAILED upload")
                failed += 1
                continue

            moved += size
            last_id = cur_id
            mapping[key] = {"m": msg.id, "d": fid, "s": size}
            save_mapping(mapping)
            done += 1
            print(f"[{key}] done (message {msg.id})")
            await asyncio.sleep(pause)

    announce_if_complete(mapping, token, channel)
    print(f"Run finished: uploaded={done} already_done={skipped} failed={failed} total_mapped={len(mapping)}")
    return 0


if __name__ == "__main__":
    if len(sys.argv) > 1 and sys.argv[1] == "ping":
        sys.exit(ping_site())
    sys.exit(asyncio.run(main()))
