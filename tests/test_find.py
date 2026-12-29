"""python tests/test_find.py      Uses the real index, built in .cache/ the first time."""
import contextlib, io, sys, unittest
from pathlib import Path
from unittest.mock import patch
sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "tools"))
import find, status

OBJ = {"FiveG.Slice": {"doc": "A slice.", "from": ["23.003 28.4.2"], "also": ["S-NSSAI"], "type": True, "file": "FiveG/Slice.lean", "line": 3, "rules": ["r"]}}


@unittest.skipUnless(status.has_text(), "needs the text of the specifications")
class Find(unittest.TestCase):
    def ask(self, *a):
        out = io.StringIO(); out.reconfigure = lambda **k: None
        with patch.object(sys, "argv", ["find.py", *a]), patch.object(find, "objects", lambda: OBJ), contextlib.redirect_stdout(out): find.main()
        return out.getvalue()
    def test_every_spelling_leads_to_the_same_place(self):
        for name in ("S-NSSAI", "Snssai", "s nssai", "Slice", "single network slice selection assistance information"):
            with self.subTest(name): t = self.ask(name); self.assertIn("FiveG.Slice", t); self.assertIn("29.571 TS29571_CommonData.yaml", t); self.assertIn("38.413 9.4.5", t)
    def test_uses_are_counted_not_listed(self):
        t = self.ask("S-NSSAI"); self.assertRegex(t, r"Mentioned in \d{4} clauses of \d+ specifications"); self.assertLess(len(t.splitlines()), 45)
        self.assertIn("9.3.1.24  S-NSSAI", self.ask("S-NSSAI", "--in", "38.413"))
    def test_formats(self):
        t = self.ask("Snssai", "--show"); self.assertIn("pattern: '^[A-Fa-f0-9]{6}$'", t); self.assertIn("sst-SD", t)
    def test_clause(self):
        t = self.ask("--clause", "38.413", "9.3.1.24"); self.assertIn("FiveG.Slice", t); self.assertIn("SST: Slice/Service Type", t)
    def test_citations_in_tables(self):
        t = self.ask("--clause", "38.413", "9.3.1.24"); self.assertRegex(t, r"Cited by \((1[89]|[2-9]\d)\)"); self.assertIn("23.003", t.split("Cited by")[0])
    def test_unknown(self): self.assertIn("Defined: nowhere", self.ask("Zorglub")); self.assertIn("Mentioned in 0 clauses", self.ask("Zorglub"))
    def test_place_of_a_yaml_schema(self):
        src = "openapi: 3.0.0\npaths:\n  /a/{b}:\n    get:\n      operationId: GetA\ncomponents:\n  schemas:\n#\n# SIMPLE\n#\n    One:\n      type: string\n    Two:\n      $ref: '#/components/schemas/One'\n  responses:\n    '403':\n      description: no\n"
        self.assertEqual([d[:3] for d in find.yaml_defs(src)], [("operation", "GetA", 4), ("yaml", "One", 11), ("yaml", "Two", 13)]); self.assertEqual(next(find.yaml_defs(src))[3], "GET /a/{b}")
    def test_asn(self): self.assertEqual([n for n, _ in find.asn_defs("A ::= SEQUENCE {\nb B OPTIONAL\n}\nC {T : p} ::= CHOICE {\n}\nid-X ProcedureCode ::= 4\nmaxN INTEGER ::= 3\n")], ["A", "C", "id-X", "maxN"])


if __name__ == "__main__": unittest.main()
