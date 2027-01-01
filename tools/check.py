"""Every check that a commit must pass, three at a time. The exit code is 1 if one fails.

    python tools/check.py [--all]

tests/test_evidence.py starts Lean many times and takes minutes. It tests the tools, not the rules: it is left out when nothing that it tests differs from origin/main, where it has passed. GitHub runs it for every pull request. --all runs it here too.
"""
import subprocess, sys
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
CHECKS = ["tools/verify.py --check", "tools/status.py check", "tools/dashboard.py --check", "tools/plan.py check", "tools/checkpoint.py check", "tools/problems.py check", "tools/copied.py", *(f"tests/{p.name}" for p in sorted((ROOT / "tests").glob("test_*.py")))]

SLOW, TESTED = "tests/test_evidence.py", ["tools", "tests", "FiveG/Rule.lean", "lakefile.toml", "lake-manifest.json", "lean-toolchain", "requirements.txt"]


def untouched():
    """Whether all that the slow test tests is as on origin/main. In doubt, no."""
    git = lambda *a: subprocess.run(["git", *a, "--", *TESTED], cwd=ROOT, capture_output=True, text=True)
    d, new = git("diff", "--name-only", "origin/main"), git("ls-files", "--others", "--exclude-standard")
    return not (d.returncode or new.returncode or d.stdout.strip() or new.stdout.strip())


def one(c):
    r = subprocess.run([sys.executable, *c.split()], cwd=ROOT, capture_output=True, text=True, encoding="utf-8", errors="replace")
    return c, r.returncode, (r.stdout + r.stderr).strip()


def main():
    sys.stdout.reconfigure(encoding="utf-8"); bad = 0; skip = "--all" not in sys.argv and untouched()
    if skip: print(f"ok     {SLOW} left out: no tool has changed since origin/main")
    with ThreadPoolExecutor(3) as ex:      # more of them fill the memory: several start Lean
        for c, code, out in ex.map(one, [c for c in CHECKS if not (skip and c == SLOW)]): bad += bool(code); print(f"{'FAILED' if code else 'ok':7}{c}" + (f"\n{out[-3000:]}" if code else ""), flush=True)
    sys.exit(bool(bad))


if __name__ == "__main__": main()
