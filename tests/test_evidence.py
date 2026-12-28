"""python tests/test_evidence.py      A small library is built and attacked in a temporary copy; needs Lean. Copies are checked side by side."""
import hashlib, json, re, shutil, sys, tempfile, unittest
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "tools"))
import review, status, verify

GOOD = (ROOT / "tests/fixtures/Trial.lean").read_text(encoding="utf-8")
R = "FiveG.Trial.lengthMultiple"
WATCH = "def lengthMultiple.watch : Watch lengthMultiple where read := pfcp"
def sub(*pairs):
    s = GOOD
    for a, b in pairs: assert a in s, a; s = s.replace(a, b, 1)
    return s
FAIR = "  broken := ⟨[0x20, 1, 0, 9, 0, 0, 1, 0]⟩\n  respected_ok := by decide\n  broken_ok := by decide"

TWIN = "/-- Raw.\nFrom: none, a test\nALSO -/\nstructure NAME where\n  bytes : List UInt8\n\n"

# each attack, and the words of the refusal
REFUSED = {
    "undocumented type": (sub(("/-- A PFCP message as bytes.\nFrom: 29.244 7.2.1\nAlso: PFCP message -/", "")), "a type needs a documentation"),
    "type from nowhere": (sub(("From: 29.244 7.2.1", "From: 29.244 7.99")), "is not a clause"),
    "same type, other name": (sub(("def Msg.at", TWIN.replace("NAME", "Octets").replace("ALSO", "") + "def Msg.at")), "have the same content"),
    "other type, same alias": (sub(("def Msg.at", TWIN.replace("NAME", "Other").replace("bytes : List UInt8", "n : Nat").replace("ALSO", "Also: pfcp-message") + "def Msg.at")), "have the same name"),
    "same function twice": (sub(("def pfcp", "def Msg.octet (m : Msg) (i : Nat) : Nat := (m.bytes.getD i 0).toNat\ndef pfcp")), "have the same content"),
    "capture without time": (GOOD, "malformed or out of order"),
    "false witness": (sub(("[0x20, 1, 0, 9, 0", "[0x20, 1, 0, 4, 0")), "lake build"),
    "axiom": (sub(("abbrev lengthMultiple", "axiom cheat : False\nabbrev lengthMultiple")), "axiom is not allowed"),
    "native_decide": (sub(("respected_ok := by decide", "respected_ok := by native_decide")), "native_decide is not allowed"),
    "runtime swap": (sub(("def pfcp", "@[implemented_by id] def pfcp")), "implemented_by is not allowed"),
    "code hidden by a quote": (sub(("def pfcp", "def q : Char := '\"'\naxiom cheat : False\ndef q2 : Char := '\"'\ndef pfcp")), "quote characters"),
    "kernel switched off": (sub(("abbrev lengthMultiple", "set_option debug.skipKernelTC true in\nabbrev lengthMultiple")), "debug is not allowed"),
    "notation": (sub(("def pfcp", 'infixl:65 " + " => Nat.sub\ndef pfcp')), "infixl is not allowed"),
    "outside import": (sub(("import FiveG.Rule", "import FiveG.Rule\nimport Lean")), "may not import Lean"),
    "clause that does not exist": (sub(('"7.2.2.1"', '"7.2.2.99"')), "does not exist"),
    "no clause": (sub(('[⟨"29.244", "7.2.2.1"⟩]', "[]")), "cites no clause"),
    "computed clause": (sub(('[⟨"29.244", "7.2.2.1"⟩]', '[⟨"29.244", toString 7⟩]')), "does not exist"),
    "watch that invents a situation": (sub((WATCH, WATCH.replace("read := pfcp", "read _ := [(1, ⟨[0x20, 1, 0, 4, 0, 0, 1, 0]⟩)]"))), "lake build"),
    "watch that invents a packet": (sub((WATCH, WATCH.replace("read := pfcp", "read ps := (pfcp ps).map fun p => (p.1 + 9000, p.2)"))), "not in"),
}
ALLOWED = {
    "twin with a reason": sub(("def Msg.at", TWIN.replace("NAME", "Octets").replace("ALSO", "Differs: FiveG.Trial.Msg, not a message") + "def Msg.at")),
    "good": GOOD,
    "comment changed": sub(("-- COMMENT THAT MUST NOT REACH THE READER", "-- other\n\n")),
    "definition changed": sub(("m.at 2 * 256 + m.at 3", "m.at 3 + m.at 2 * 256")),
    "watch of another rule": sub(("Watch neverSession where", "Watch lengthMultiple where")),
    "instance changes the meaning": sub(("abbrev lengthMultiple", "instance : LE Nat := ⟨fun _ _ => True⟩\ninstance (a b : Nat) : Decidable (a ≤ b) := isTrue trivial\nabbrev lengthMultiple"), ("8 ≤ m.bytes.length\n  demands m := m.bytes.length = ", "(8 : Nat) ≤ m.bytes.length\n  demands m := m.bytes.length = ")),
}


def attempt(name, src):
    with tempfile.TemporaryDirectory(ignore_cleanup_errors=True) as t:
        root = Path(t); (root / "FiveG").mkdir()
        for f in ("lakefile.toml", "lean-toolchain", "FiveG.lean", "FiveG/Rule.lean"): shutil.copy(ROOT / f, root / f)
        shutil.copytree(ROOT / "captures", root / "captures"); (root / "FiveG/Trial.lean").write_text(src, encoding="utf-8")
        if name == "capture without time":
            f, m = root / "captures/open5gs_probe.tsv", root / "captures/manifest.json"; d = json.loads(m.read_text()); f.write_text(re.sub(r"(?m)^(\d+)\t\d+", r"\1", f.read_text()), newline="\n"); d[f.name]["sha256"] = hashlib.sha256(f.read_bytes()).hexdigest(); m.write_text(json.dumps(d))
        try: return verify.evidence(root, status.tree)
        except verify.Fail as e: return str(e)


class Evidence(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        jobs = {**{k: v[0] for k, v in REFUSED.items()}, **ALLOWED}; status.tree("29.244")
        with ThreadPoolExecutor(4) as ex: cls.got = dict(zip(jobs, ex.map(attempt, jobs, jobs.values())))
    def ok(self, k): self.assertIsInstance(self.got[k], dict, self.got[k]); return self.got[k]
    def test_refused(self):
        for k, (_, words) in REFUSED.items():
            with self.subTest(k): self.assertIsInstance(self.got[k], str, "accepted"); self.assertIn(words, self.got[k])
    def test_good(self):
        g = self.ok("good"); self.assertEqual({r.split(".")[-1]: e["proved"] for r, e in g.items()}, {"lengthMultiple": True, "neverSession": True, "unproved": False})
        self.assertEqual(g[R]["captures"], {"open5gs_probe.tsv": [21, []], "open5gs_session.tsv": [32, []]})             # the 50 packets of our probe are not judged
        self.assertIn(7, g["FiveG.Trial.neverSession"]["captures"]["open5gs_session.tsv"][1])
        self.assertNotIn("COMMENT", g[R]["own"] + verify.strip(GOOD))
    def test_digest_follows_meaning(self):
        g = self.ok("good")[R]["digest"]; self.assertEqual(self.ok("comment changed")[R]["digest"], g); self.assertNotEqual(self.ok("definition changed")[R]["digest"], g)
        self.assertNotEqual(self.ok("instance changes the meaning")[R]["digest"], g)
    def test_twin_with_a_reason(self): self.ok("twin with a reason")
    def test_watch_of_another_rule_does_not_count(self): self.assertFalse(self.ok("watch of another rule")["FiveG.Trial.neverSession"]["watched"])


class Reading(unittest.TestCase):
    own = 'abbrev r : Rule Msg where\n  sources := [⟨"29.244", "7.2.2.1"⟩]\n  applies m := 8 ≤ m.bytes.length\n  demands m := m.bytes.length = m.length + 4\n  respected := ⟨[4]⟩\n  broken := ⟨[9]⟩\n  respected_ok := by decide\n  broken_ok := by decide\n\ndef r.watch : Watch r where read := pfcp'
    ev = {"T.r": {"sources": [["29.244", "7.2.2.1"]], "digest": "d", "proved": True, "unobservable": "", "watched": True, "captures": {}, "own": own, "base": []}}
    def setUp(self):
        self.t = tempfile.TemporaryDirectory(); d = Path(self.t.name); self.keep = review.DIR, status.STATUS; review.DIR, status.STATUS = d / "p", d / "s"
    def tearDown(self): review.DIR, status.STATUS = self.keep; self.t.cleanup()
    def answer(self, accept_trap=False, missing=(), **more):
        pid = review.packet("29.244", "7.2.2.1", ev=self.ev); k = status.load(review.DIR / f"{pid}.key.json")
        status.save(review.DIR / f"{pid}.answers.json", {"items": {n: {"match": r is not None or accept_trap, "observable": True, "why": "w"} for n, (r, _) in k["items"].items()}, "missing": list(missing), **more}); return pid
    def saved(self): return status.load(status.STATUS / "reviews/29.244.json")["7.2.2.1"]
    def test_planted_error(self):
        for _ in range(30): bad = review.visible(review.plant(self.own)); self.assertNotEqual(bad, review.visible(self.own)); self.assertNotIn("≠", bad)
        self.assertNotIn("respected", bad); self.assertIn("watch", bad)
        self.assertIn("¬ (m.ok)", review.plant("abbrev r : Rule Msg where\n  applies _ := P\n  demands m := m.ok\n"))
    def test_packet_does_not_name_the_trap(self):
        text = (review.DIR / f"{review.packet('29.244', '7.2.2.1', ev=self.ev)}.md").read_text(encoding="utf-8"); self.assertEqual(text.count("abbrev r "), 2); self.assertNotIn("planted", text); self.assertNotIn("by decide", text.split("# Item A")[1])
    def test_accepted_once(self):
        pid = self.answer(); self.assertIn("1 of 1", review.submit(pid, "x")); self.assertTrue(self.saved()["rules"]["T.r"]["match"])
        with self.assertRaisesRegex(verify.Fail, "already"): review.submit(pid, "x")
    def test_careless_reader(self):
        with self.assertRaisesRegex(verify.Fail, "planted error"): review.submit(self.answer(accept_trap=True), "x")
        self.assertEqual((self.saved()["rules"], self.saved()["failed"], status.clause(self.saved(), self.saved()["text"], self.ev)[0]), ({}, 1, 1))
        review.submit(self.answer(missing=["m"]), "y"); self.assertEqual((self.saved()["failed"], self.saved()["missing"]), (1, ["m"]))
    def test_incomplete_answer(self):
        with self.assertRaisesRegex(verify.Fail, "incomplete"): review.submit(self.answer(items={}), "x")
    def test_out(self):
        with self.assertRaises(verify.Fail): review.packet("29.244", "7.2.2.1", "nothing here", self.ev)
        pid = review.packet("29.244", "1", "scope", {}); status.save(review.DIR / f"{pid}.answers.json", {"out": True, "why": "w"}); self.assertEqual(review.submit(pid, "x"), "agreed")


if __name__ == "__main__": unittest.main()
