"""Download the specifications listed in a lock file, and keep only files whose SHA-256 matches.
    python tools/fetch.py specs/sources.json .cache/zip [folder that may already hold some]
Safe to run again: it resumes with what is missing."""
import hashlib, json, shutil, sys, time, urllib.request
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

out = Path(sys.argv[2]); out.mkdir(parents=True, exist_ok=True)
sha = lambda b: hashlib.sha256(b).hexdigest()

def get(x):
    name = Path(x["file"]).name; to = out / name
    if to.exists() and sha(to.read_bytes()) == x["sha256"]: return "ok", x
    if len(sys.argv) > 3 and (Path(sys.argv[3]) / name).exists():
        b = (Path(sys.argv[3]) / name).read_bytes()
        if sha(b) == x["sha256"]: to.write_bytes(b); return "ok", x
    why = ""
    for wait in (0, 5, 30):
        time.sleep(wait)
        try:
            q = urllib.request.Request(x["url"], headers={"User-Agent": "Mozilla/5.0"})
            b = urllib.request.urlopen(q, timeout=120).read()
            if sha(b) == x["sha256"]: to.write_bytes(b); return "ok", x
            why = f"different content, {len(b)} bytes instead of {x['size']}"
        except Exception as e: why = repr(e)
    return why, x

lock = json.loads(Path(sys.argv[1]).read_text(encoding="utf-8")); bad = 0; t = time.time()
with ThreadPoolExecutor(4) as ex:
    for i, (r, x) in enumerate(ex.map(get, lock), 1):
        if r != "ok": bad += 1; print("FAILED", x["ts"], x["url"], r, flush=True)
        if i % 50 == 0: print(i, "of", len(lock), f"{time.time() - t:.0f} s", flush=True)
print("done", len(lock) - bad, "ok", bad, "failed")
