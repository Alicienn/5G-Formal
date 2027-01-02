"""python tests/test_evidence.py      A small library is built and attacked in a temporary copy; needs Lean. Copies are checked side by side."""
import hashlib, json, re, shutil, sys, tempfile, unittest
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "tools"))
import problems, review, status, verify

GOOD = (ROOT / "tests/fixtures/Trial.lean").read_text(encoding="utf-8")
R = "FiveG.Trial.lengthMultiple"
WATCH = "def lengthMultiple.watch : Watch lengthMultiple where read := pfcp"
def sub(*pairs):
    s = GOOD
    for a, b in pairs: assert a in s, a; s = s.replace(a, b, 1)
    return s
FAIR = "  broken := ⟨[0x20, 1, 0, 9, 0, 0, 1, 0]⟩\n  respected_ok := by decide\n  broken_ok := by decide"

TWIN = "/-- Raw.\nFrom: none, a test\nALSO -/\nstructure NAME where\n  bytes : List UInt8\n\n"

# Two rules that both pass alone. `answer`: every request gets an answer. `drop`: a malformed request gets none.
CO = """import FiveG.Rule
namespace FiveG.Co
/-- What a node did with a request.
From: none, a test -/
structure Exchange where
  wellFormed : Bool
  answered : Bool
def none_ (_ : List Event) : List (Nat × Exchange) := []
def rd (es : List Event) : List (Nat × Exchange) := es.filterMap fun | .inside n _ _ what d => some (n, ⟨what == "good", !d.isEmpty⟩) | _ => none
def ev (n : Nat) (w : String) (d : List UInt8) : Event := .inside n n "UPF" w d
abbrev answer : Rule Exchange where
  sources := [⟨"29.244", "6.2.2.2"⟩]
  strength := .must
  actors := ["UPF"]
  applies e := APPLIES
  demands e := e.answered = true
  respected := ⟨true, true⟩
  broken := ⟨true, false⟩
  respected_ok := by decide
  broken_ok := by decide
def answer.watch : Watch answer where read := rd
abbrev drop : Rule Exchange where
  sources := [⟨"29.244", "7.6.1"⟩]
  strength := STRENGTH
  actors := [ACTOR]
  applies e := e.wellFormed = false
  demands e := e.answered = false
  respected := ⟨false, false⟩
  broken := ⟨false, true⟩
  respected_ok := by decide
  broken_ok := by decide
def drop.watch : Watch drop where read := rd
MORE
end FiveG.Co
"""
def co(applies="True", strength=".must", actor='"UPF"', more=""):
    for k, v in dict(APPLIES=applies, STRENGTH=strength, ACTOR=actor, MORE=more).items(): CO_ = (CO if k == "APPLIES" else CO_).replace(k, v)
    return CO_
SUBJECT = 'def s : Subject where\n  title := "Requests"\n  members := [⟨answer.watch⟩, ⟨drop.watch⟩]\n  scenario := [ev 1 "good" [1], ev 2 "bad" []]\n'
APART = "theorem never : Apart answer drop := ⟨by intro x a b; simp_all⟩\n"
COHERENT = {
    "conflict": co(),
    "conflict proved": co(more="def c : Clash answer drop := ⟨⟨false, false⟩, by decide, by intro x _ _ h; simp_all⟩\n" + SUBJECT.split("  scenario")[0]),
    "exception written": co("e.wellFormed = true", more=SUBJECT + APART),
    "never seen together": co("e.wellFormed = true", more=SUBJECT),
    "other actor": co(actor='"SMF"'),
    "recommendation": co(strength=".should"),
}

# each attack, and the words of the refusal
REFUSED = {
    "scenario that breaks a rule": (co(more=SUBJECT), "lake build"),
    "false Apart": (co(more=APART), "lake build"),
    "false Clash": (co("e.wellFormed = true", more="def c : Clash answer drop := ⟨⟨false, false⟩, by decide, by intro x _ _ h; simp_all⟩\n"), "lake build"),
    "same actor, two spellings": (co(actor='"U-PF"'), "is written"),
    "no actor": (sub(('actors := ["any"]', "actors := []")), "must be written out"),
    "strength left out": (sub(("  strength := .must\n", "")), "lake build"),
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
    "watch that invents a packet": (sub((WATCH, WATCH.replace("read := pfcp", "read es := (pfcp es).map fun p => (p.1 + 9000, p.2)"))), "not in"),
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
        c = {}
        try: return verify.evidence(root, status.tree, {}, c) | ({"coherence": c} if name in COHERENT else {})
        except verify.Fail as e: return str(e)


class Evidence(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        jobs = {**{k: v[0] for k, v in REFUSED.items()}, **ALLOWED, **COHERENT}; status.tree("29.244")
        with ThreadPoolExecutor(4) as ex: cls.got = dict(zip(jobs, ex.map(attempt, jobs, jobs.values())))
    def ok(self, k): self.assertIsInstance(self.got[k], dict, self.got[k]); return self.got[k]
    def test_refused(self):
        for k, (_, words) in REFUSED.items():
            with self.subTest(k): self.assertIsInstance(self.got[k], str, "accepted"); self.assertIn(words, self.got[k])
    def test_good(self):
        g = self.ok("good"); self.assertEqual({r.split(".")[-1]: e["proved"] for r, e in g.items()}, {"lengthMultiple": True, "neverSession": True, "unproved": False})
        seen = g[R]["captures"]; self.assertEqual({f: x for f, x in seen.items() if f.startswith("open5gs_")}, {"open5gs_probe.tsv": [21, []], "open5gs_session.tsv": [32, []]})  # the 50 packets of our probe are not judged
        self.assertEqual({f: x[1] for f, x in seen.items() if x[1]}, {})
        self.assertIn(7, g["FiveG.Trial.neverSession"]["captures"]["open5gs_session.tsv"][1])
        self.assertNotIn("COMMENT", g[R]["own"] + verify.strip(GOOD))
    def test_unused_names_do_not_count(self):
        text = """inductive Act where\n  | sends (n : Nat)\n  | waits | %s\nderiving DecidableEq\n\ndef Act.all : List Act := [.sends 1, .waits, .%s]\ninstance : Packs Act := packsIn Act.all .waits\n\ndef r := x = .waits%s"""
        m = verify.meaning; self.assertEqual(m(text % ("a", "a", "")), m(text % ("b", "b", ""))); self.assertIn("waits", m(text % ("a", "a", "")))
        self.assertEqual(*(m(re.sub(r"def Act.all.*\n", "", text % (a, a, "")).replace("Act.all", f"[.waits, .{a}]")) for a in "ab"))
        self.assertNotEqual(m(text % ("a", "a", " || x = .a")), m(text % ("b", "b", " || x = .b"))); self.assertNotEqual(m(text % ("a", "a", " || x ∈ Act.all")), m(text % ("b", "b", " || x ∈ Act.all")))

    def test_digest_follows_meaning(self):
        g = self.ok("good")[R]["digest"]; self.assertEqual(self.ok("comment changed")[R]["digest"], g); self.assertNotEqual(self.ok("definition changed")[R]["digest"], g)
        self.assertNotEqual(self.ok("instance changes the meaning")[R]["digest"], g)
    def test_cited_clauses_do_not_count(self):
        rule = 'abbrev r : Rule Nat where\n  sources := [%s]\n  strength := .%s\n  demands n := [n] = [1]'; u = lambda *a: verify.uncited(rule % a)
        self.assertEqual(u('⟨"29.244", "7.1"⟩', "must"), u('⟨"29.244", "7.1"⟩,\n    ⟨"29.244", "7.2"⟩', "must")); self.assertNotEqual(u("", "must"), u("", "may")); self.assertIn("demands n := [n] = [1]", u("", "must"))
    def test_conflicts(self):
        g = lambda k: self.ok(k)["coherence"]; f = lambda k: (g(k)["pairs"], g(k)["open"], g(k)["conflicts"]); level = lambda k: g(k)["subjects"]["FiveG.Co.s"]["level"]
        self.assertEqual(f("conflict"), (1, 1, 0)); self.assertEqual(g("conflict")["loose"], ["FiveG.Co.answer", "FiveG.Co.drop"])
        self.assertEqual((f("conflict proved"), level("conflict proved")), ((1, 0, 1), "conflict"))
        self.assertEqual((f("exception written"), level("exception written")), ((1, 0, 0), "no conflict"))
        self.assertEqual((f("never seen together"), level("never seen together")), ((1, 1, 0), "scenario")); self.assertIn("never seen together", g("never seen together")["subjects"]["FiveG.Co.s"]["open"][0][2])
        self.assertEqual((f("other actor"), g("other actor")["skipped"]), ((0, 0, 0), [["SMF", "UPF", 1, "FiveG.Co.answer", "FiveG.Co.drop"]])); self.assertEqual(f("recommendation"), (1, 1, 0))
    def test_twin_with_a_reason(self): self.ok("twin with a reason")
    def test_watch_of_another_rule_does_not_count(self): self.assertFalse(self.ok("watch of another rule")["FiveG.Trial.neverSession"]["watched"])


@unittest.skipUnless(status.has_text(), "needs the text of the specifications")
class Reading(unittest.TestCase):
    own = 'abbrev r : Rule Msg where\n  sources := [⟨"29.244", "7.2.2.1"⟩]\n  applies m := 8 ≤ m.bytes.length\n  demands m := m.bytes.length = m.length + 4\n  respected := ⟨[4]⟩\n  broken := ⟨[9]⟩\n  respected_ok := by decide\n  broken_ok := by decide\n\ndef r.watch : Watch r where read := pfcp'
    ev = {"T.r": {"sources": [["29.244", "7.2.2.1"]], "digest": "d", "proved": True, "unobservable": "", "strength": "must", "watched": True, "captures": {}, "own": own, "base": []}}
    def setUp(self):
        self.t = tempfile.TemporaryDirectory(); d = Path(self.t.name); self.keep = review.DIR, review.KEYS, status.STATUS, problems.FILE; review.DIR, review.KEYS, status.STATUS, problems.FILE = d / "p", d / "k", d / "s", d / "problems.json"; self.bites, review.bites = review.bites, lambda own, bad: True
    def tearDown(self): review.DIR, review.KEYS, status.STATUS, problems.FILE = self.keep; review.bites = self.bites; self.t.cleanup()
    def answer(self, accept_trap=False, missing=(), **more):
        pid = review.packet("29.244", "7.2.2.1", ev=self.ev); k = status.load(review.KEYS / f"{pid}.json")
        status.save(review.DIR / f"{pid}.answers.json", {"items": {n: {"match": r is not None or accept_trap, "observable": True, "why": "w"} for n, (r, _, _) in k["items"].items()}, "missing": {c: list(missing) for c in k["clauses"]}, **more}); return pid
    def saved(self): return status.load(status.STATUS / "reviews/29.244.json")["7.2.2.1"]
    def test_planted_error(self):
        for _ in range(30): bad = review.visible(review.plant(self.own)); self.assertNotEqual(bad, review.visible(self.own)); self.assertNotIn("≠", bad)
        self.assertNotIn("respected", bad); self.assertIn("watch", bad)
        self.assertIn("¬ (m.ok)", review.plant("abbrev r : Rule Msg where\n  applies _ := P\n  demands m := m.ok\n"))
    def test_warnings_are_refused(self):
        verify.warned("Build completed successfully\nwarning: FiveG/New.lean:3:4: declaration uses `sorry`\n")
        with self.assertRaisesRegex(verify.Fail, "FiveG/New.lean: 2 Lean warnings. The first: line 1, This simp"): verify.warned("".join(f"warning: FiveG/New.lean:{i}:4: This simp argument is unused:\n  x\n" for i in (1, 2)))
    def test_error_goes_in_the_demand(self):
        rule = "abbrev r : Rule Msg where\n  applies m := m.side = false ∧ m.size = 3\n  demands m := m.sent = [m.pdu]\n"
        for _ in range(30): bad = review.plant(rule); self.assertIn("applies m := m.side = false ∧ m.size = 3", bad); self.assertIn("m.sent ≠ [m.pdu]", bad)
    def test_error_that_changes_nothing_is_not_planted(self):
        own = verify.strip(GOOD); own = own[own.index("abbrev lengthMultiple"):own.index("def lengthMultiple.watch")].strip(); keep, verify.library = verify.library, lambda root: [ROOT / "tests/fixtures/Trial.lean"]
        try:
            for a, b, works in (("m.length + 4", "m.length + 5", True), ("m.length + 4", "4 + m.length", False), ("8 ≤ m.bytes", "7 < m.bytes", False), ("m.length + 4", "nonsense", False)):
                with self.subTest(b): self.assertEqual(self.bites(own, own.replace(a, b)), works)
        finally: verify.library = keep
    def test_a_general_rule_is_shown_with_the_clause_it_is_read_under(self):
        own = 'abbrev r : Rule Nat where\n  sources := [⟨"1.1", "2"⟩,\n    ⟨"1.1", "3"⟩, ⟨"1.1", "4"⟩]\n  strength := .must'
        self.assertEqual(review.here(own, "1.1", "3"), 'abbrev r : Rule Nat where\n  sources := [⟨"1.1", "3"⟩ and 2 more]\n  strength := .must')
        one = '  sources := [⟨"1.1", "3"⟩]\n'; self.assertEqual(review.here(one, "1.1", "3"), one)
    def test_packet_does_not_name_the_trap(self):
        text = (review.DIR / f"{review.packet('29.244', '7.2.2.1', ev=self.ev)}.md").read_text(encoding="utf-8"); self.assertEqual(text.count("abbrev r "), 2); self.assertNotIn("planted", text); self.assertNotIn("by decide", text.split("# Item 1")[1])
    def test_accepted_once(self):
        pid = self.answer(); self.assertIn("1 of 1", review.submit(pid, "x")); self.assertTrue(self.saved()["rules"]["T.r"]["match"])
        with self.assertRaisesRegex(verify.Fail, "already"): review.submit(pid, "x")
        self.assertEqual(list(review.DIR.glob("*.answers.json")), [])      # out of reach of the next reader
    def test_careless_reader(self):
        with self.assertRaisesRegex(verify.Fail, "planted error"): review.submit(self.answer(accept_trap=True), "x")
        self.assertEqual((self.saved()["rules"], self.saved()["failed"], status.clause(self.saved(), self.saved()["text"], self.ev)[0]), ({}, 1, 1))
        review.submit(self.answer(missing=["m"]), "y"); self.assertEqual((self.saved()["failed"], self.saved()["missing"]), (1, ["m"]))
    def test_several_clauses(self):
        ev = {**self.ev, "T.q": {**self.ev["T.r"], "sources": [["29.244", "7.2.2.2"]], "own": self.own.replace("r : Rule", "q : Rule").replace("r.watch", "q.watch")}}
        pid = review.packet("29.244", ["7.2.2.1", "7.2.2.2"], ev=ev); k = status.load(review.KEYS / f"{pid}.json"); self.assertEqual([sum(x[2] == c for x in k["items"].values()) for c in k["clauses"]], [2, 2])
        careless = lambda r, c: r is not None or c == "7.2.2.2"          # one clause read badly does not spoil the other
        status.save(review.DIR / f"{pid}.answers.json", {"items": {n: {"match": careless(r, c), "observable": True, "why": "w"} for n, (r, _, c) in k["items"].items()}, "missing": {"7.2.2.1": [], "7.2.2.2": []}})
        with self.assertRaisesRegex(verify.Fail, "7.2.2.2: the reader accepted the planted error"): review.submit(pid, "x")
        d = status.load(status.STATUS / "reviews/29.244.json"); self.assertTrue(d["7.2.2.1"]["rules"]["T.r"]["match"]); self.assertEqual((d["7.2.2.2"]["rules"], d["7.2.2.2"]["failed"]), ({}, 1))
    def test_problems_of_the_text(self):
        words = " ".join(problems.plain(" ".join(problems.strings(status.tree("29.244")["7.2.2.1"]["blocks"]))).split()[:6]); self.assertGreater(len(words), 10)
        one = {"kind": "gap", "clauses": ["29.244 7.2.2.1"], "problem": "Nothing is said.", "quote": words}
        said = review.submit(self.answer(problems=[one, {**one, "problem": "again"}, {**one, "quote": "these words are not there"}, {**one, "kind": "test"}, "odd"]), "x")
        self.assertIn("1 of 1", said); self.assertIn("problem 29.244/1 added", said); self.assertEqual((said.count("already there"), said.count("badly formed")), (1, 3))
        e, = status.load(problems.FILE); self.assertEqual((e["check"], e["found_by"], e["quotes"]), ("reported", "reader of 29.244, x", [["29.244 7.2.2.1", words]])); self.assertEqual(list(problems.wrong([e], {})), [])
        with self.assertRaisesRegex(verify.Fail, "(?s)planted error.*29.244/2 added"): review.submit(self.answer(accept_trap=True, problems=[{**one, "quote": " ".join(words.split()[:2]) + " nowhere"}, {**one, "clauses": ["29.244 7.2.2.2"], "quote": " ".join(problems.plain(" ".join(problems.strings(status.tree("29.244")["7.2.2.2"]["blocks"]))).split()[:6])}]), "x")
        self.assertEqual(len(status.load(problems.FILE)), 2)
    def test_incomplete_answer(self):
        with self.assertRaisesRegex(verify.Fail, "incomplete"): review.submit(self.answer(items={}), "x")
    def test_out(self):
        with self.assertRaises(verify.Fail): review.packet("29.244", "7.2.2.1", "nothing here", self.ev)
        pid = review.packet("29.244", "1", "scope", {}); status.save(review.DIR / f"{pid}.answers.json", {"out": True, "why": "w"}); self.assertEqual(review.submit(pid, "x"), "agreed")


if __name__ == "__main__": unittest.main()
