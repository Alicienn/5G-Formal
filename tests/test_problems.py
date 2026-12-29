import sys, unittest
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "tools"))
import problems, status

GOOD = dict(id="38.322/1", kind="gap", clauses=["38.322 5.1.2"], problem="x", quotes=[], reading="", rules=[], found_by="a", check="reported", why="")


class Problems(unittest.TestCase):
    def says(self, words, **change): got = "\n".join(problems.wrong([{**GOOD, **change}], {"FiveG.R"})); self.assertIn(words, got)

    def test_good(self): self.assertEqual(list(problems.wrong([GOOD, {**GOOD, "id": "38.322/2", "rules": ["FiveG.R"]}], {"FiveG.R"})), [])
    def test_twice(self): self.assertEqual(list(problems.wrong([GOOD, GOOD], {})), ["38.322/1: there twice"])
    def test_id_of_another_specification(self): self.says("the id is", id="38.323/1")
    def test_kind(self): self.says("unknown kind", kind="bug")
    def test_a_check_says_why(self): self.says("why once it is checked", check="confirmed")
    def test_clause(self): self.says("is not a clause", clauses=["38.322 99.9"])
    def test_rule(self): self.says("is not a rule", rules=["FiveG.Nothing"])
    def test_long_quote(self): self.says("15 at most", quotes=[["38.322 5.1.2", "word " * 16]])

    @unittest.skipUnless(status.has_text(), "needs the text of the specifications")
    def test_quote_is_in_the_clause(self): self.says("not in 38.322 5.1.2", quotes=[["38.322 5.1.2", "these words are not there"]])


if __name__ == "__main__": unittest.main()
