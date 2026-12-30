"""Build the library, or some of its modules, without filling the memory of the computer.

    python tools/build.py [module]...        what `lake build` does; prints the errors and the last line only (--all: everything)

Several copies of the repository may be at work on one computer, and one Lean process takes 1.4 to over 5 GB. So every heavy command, here and in tools/verify.py, first takes a slot that all the copies share:
2 builds at once, each with 6 processes, and 3 programs that load the library. The system frees the slot of a process that dies. LEAN_BUILDS and LEAN_RUNS change the two numbers."""
import contextlib, os, subprocess, sys, tempfile, time
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
PLACE = Path(tempfile.gettempdir()) / "5g-formal-slots"
SLOTS = {"build": int(os.environ.get("LEAN_BUILDS") or 2), "run": int(os.environ.get("LEAN_RUNS") or 3)}


def lock(f):
    """Whether this process now holds the file."""
    try:
        if os.name == "nt": import msvcrt; msvcrt.locking(f.fileno(), msvcrt.LK_NBLCK, 1)
        else: import fcntl; fcntl.flock(f, fcntl.LOCK_EX | fcntl.LOCK_NB)
        return True
    except OSError: return False


@contextlib.contextmanager
def slot(kind):
    PLACE.mkdir(exist_ok=True); files = [open(PLACE / f"{kind}{i}", "a+") for i in range(SLOTS[kind])]
    try:
        for f in files: f.seek(0)
        while not any(lock(f) for f in files): time.sleep(0.5)
        yield
    finally:
        for f in files: f.close()          # which frees the one that is held


def build(root, *modules):
    """The finished `lake build`."""
    with slot("build"): return subprocess.run(["lake", "build", *modules], cwd=root, capture_output=True, text=True, encoding="utf-8", errors="replace", env=os.environ | {"LEAN_NUM_THREADS": os.environ.get("LEAN_NUM_THREADS", "6")})


def main():
    sys.stdout.reconfigure(encoding="utf-8"); whole = "--all" in sys.argv; r = build(ROOT, *(a for a in sys.argv[1:] if a != "--all")); out = (r.stdout + r.stderr).splitlines()
    if not whole:
        keep = []; on = False
        for l in out:
            if l.startswith(("error", "✖")): on = True
            elif l.startswith(("warning", "info", "✔", "ℹ", "⚠", "trace")): on = False
            if on: keep.append(l)
        n = sum(l.startswith("warning") for l in out); out = keep[:200] + ([f"{n} warnings (--all shows them)"] if n else []) + out[-1:]
    print("\n".join(out)); sys.exit(r.returncode)


if __name__ == "__main__": main()
