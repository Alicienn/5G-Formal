"""Every check that a commit must pass, three at a time. The exit code is 1 if one fails.

    python tools/check.py
"""
import subprocess, sys
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
CHECKS = ["tools/verify.py --check", "tools/status.py check", "tools/dashboard.py --check", "tools/plan.py check", "tools/checkpoint.py check", "tools/problems.py check", "tools/copied.py", *(f"tests/{p.name}" for p in sorted((ROOT / "tests").glob("test_*.py")))]


def one(c):
    r = subprocess.run([sys.executable, *c.split()], cwd=ROOT, capture_output=True, text=True, encoding="utf-8", errors="replace")
    return c, r.returncode, (r.stdout + r.stderr).strip()


def main():
    sys.stdout.reconfigure(encoding="utf-8"); bad = 0
    with ThreadPoolExecutor(3) as ex:      # more of them fill the memory: several start Lean
        for c, code, out in ex.map(one, CHECKS): bad += bool(code); print(f"{'FAILED' if code else 'ok':7}{c}" + (f"\n{out[-3000:]}" if code else ""), flush=True)
    sys.exit(bool(bad))


if __name__ == "__main__": main()
