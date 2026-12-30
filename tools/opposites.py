"""Rules that may demand the opposite of what their comment says, for an author to look at before the end. Nothing here is an error by itself: the program reads sentences roughly.

    python tools/opposites.py [part of a path]...

On 2026-12-30, fourteen rules said "the UE does not start X" and demanded that X be started, with scenarios that agreed. No proof and no comparison can see that: only a reading can."""
import re, sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
WHO = r"\b(?:UE|AMF|SMF|MS|ME|SNPN|network|node|gNB|en-gNB|function|consumer|producer|UPF|it|phone)\b"
BAN = re.compile(WHO + r"(?: also| then| still)? (?:does not|do not|shall not|must not|never|neither|starts neither|\w+s no )\b|\bnever\b")
ANY = re.compile(r"\b(?:not|no|never|neither|nor|without|only|none|unless|cannot|stops?|at most|un\w+)\b", re.I)
RULE = re.compile(r"/--((?:(?!-/).)*)-/\s*(?:abbrev|def) (\w+)\s*:\s*Rule[^\n]*where\n(.*?)(?=\n(?:/--|def |abbrev |theorem |end ))", re.S)


def main():
    sys.stdout.reconfigure(encoding="utf-8"); n = 0
    for f in sorted((ROOT / "FiveG").rglob("*.lean")):
        name = f.relative_to(ROOT).as_posix()
        if sys.argv[1:] and not any(a in name for a in sys.argv[1:]): continue
        for c, rule, body in RULE.findall(f.read_text(encoding="utf-8")):
            d = re.search(r"demands .*\bdone = (true|false)", body); c = " ".join(c.split())
            if not d or ".may" in body: continue
            if (hit := BAN.search(c)) if d[1] == "true" else not ANY.search(c):
                deed = re.search(r"respected := .*?deed := (.*?), done", body); n += 1
                print(f"{name} {rule}: demands that this {'be' if d[1] == 'true' else 'not be'} done: {deed[1] if deed else '?'}\n    {c[max(0, hit.start() - 80):hit.end() + 140] if d[1] == 'true' else c[:220]}")
    print(f"{n} to look at")


if __name__ == "__main__": main()
