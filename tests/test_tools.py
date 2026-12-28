"""python tests/test_tools.py"""
import io, sys, tempfile, unittest, zipfile
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "tools"))
import spec, status

NS = 'xmlns:w="http://schemas.openxmlformats.org/wordprocessingml/2006/main"'
def p(style, text): return f'<w:p><w:pPr><w:pStyle w:val="{style}"/></w:pPr><w:r><w:t>{text}</w:t></w:r></w:p>'
def cell(text, pr=""): return f'<w:tc><w:tcPr>{pr}</w:tcPr><w:p><w:r><w:t>{text}</w:t></w:r></w:p></w:tc>'
STYLES = {"H1": "heading 1", "H2": "heading 2", "H3": "heading 3", "T1": "toc 1", "B1": "B1", "TH": "TH", "TF": "TF", "NO": "NO"}
BODY = (p("T1", "1 Scope 5") + p("H1", "4 General") + p("H2", "4.2.5a Letters") + p("B1", "1a.</w:t><w:tab/><w:t>The UE shall answer, see clause 4.3.")
        + p("TH", "Table 1") + '<w:tbl><w:tr>' + cell("Name", '<w:vMerge w:val="restart"/>') + cell("Bits", '<w:gridSpan w:val="2"/>') + "</w:tr><w:tr>" + cell("", "<w:vMerge/>") + cell("2") + cell("1") + "</w:tr></w:tbl>" + p("TF", "Figure 1")
        + p("H3", "\u2013</w:t><w:tab/><w:t>RRCSetup") + p("H1", "Annex B (normative): Codes") + '<w:p><w:del><w:r><w:t>gone</w:t></w:r></w:del><w:r><w:t>kept</w:t></w:r></w:p>')


class Trees(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.tmp = tempfile.TemporaryDirectory(); d = Path(cls.tmp.name); spec.OUT = d / "specs"; b = io.BytesIO()
        with zipfile.ZipFile(b, "w") as z:
            z.writestr("word/document.xml", f"<w:document {NS}><w:body>{BODY}</w:body></w:document>")
            z.writestr("word/styles.xml", f"<w:styles {NS}>" + "".join(f'<w:style w:styleId="{i}"><w:name w:val="{n}"/></w:style>' for i, n in STYLES.items()) + "</w:styles>")
        with zipfile.ZipFile(d / "99999-j00.zip", "w") as z: z.writestr("99999-j00.docx", b.getvalue()); z.writestr("api.yaml", "a: 1")
        spec.convert(str(d / "99999-j00.zip")); cls.c = {c["id"]: c for c in status.load(d / "specs/99/99.999.json")["clauses"]}; cls.d = d
    @classmethod
    def tearDownClass(cls): cls.tmp.cleanup()
    def test_clauses(self):
        self.assertEqual(list(self.c), ["front", "4", "4.2.5a", "RRCSetup", "B"])
        self.assertEqual((self.c["4.2.5a"]["parent"], self.c["RRCSetup"]["parent"], self.c["B"]["parent"]), ("4", "4.2.5a", None))
    def test_blocks(self):
        a, t = self.c["4.2.5a"]["blocks"]
        self.assertEqual((a["t"], a["mark"], self.c["4.2.5a"]["refs"]), ("list", "1a.", ["4.3"]))
        self.assertEqual((t["rows"], t["spans"], t["caption"]), ([["Name", "Bits"], ["Name", "2", "1"]], [[1, 2], [1, 1, 1]], "Table 1\nFigure 1"))
    def test_deleted_text_and_files(self):
        self.assertEqual(self.c["B"]["blocks"][0]["text"], "kept"); self.assertTrue((self.d / "specs/99/99.999-files/api.yaml").exists())


class Levels(unittest.TestCase):
    full = {"lean": "x", "proof": True, "sabotage": True, "capture": "yes", "review": "accepted"}
    def lv(self, **k): return status.LEVELS[status.level(self.full | k)]
    def test_rule(self):
        self.assertEqual([self.lv(), self.lv(capture="n/a"), self.lv(capture="no"), self.lv(review="refused"), self.lv(sabotage=False), self.lv(lean="")],
                         ["confirmed", "confirmed", "checked", "checked", "written", "todo"])
    def test_clause(self):
        k = {"text": "a", "done": True, "rules": {"1": self.full, "2": self.full | {"capture": "no"}}}
        self.assertEqual([status.clause_level(k, "a"), status.clause_level(k, "changed"), status.clause_level(k | {"done": False}, "a"), status.clause_level({"text": "a", "out": "why"}, "a")], [2, 1, 1, None])
    def test_areas(self):
        for ts, a in {"29.244": "5G core", "38.331": "RRC and idle mode", "24.501": "NAS", "38.533": "Conformance tests", "36.133": "Radio performance"}.items(): self.assertEqual(status.area(ts), a)


if __name__ == "__main__": unittest.main()
