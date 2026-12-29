import sys, unittest
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "tools"))
import plan, status


class Plan(unittest.TestCase):
    def test_every_clause_and_test_has_one_package(self): self.assertEqual(list(plan.problems()), [])

    def test_longest_clause_wins(self):
        name = lambda ts, c, k="specs": plan.load()["packages"][plan.owner(ts, c, k)[0]]["id"]
        self.assertEqual([name("24.501", "5.5.1"), name("24.501", "6.4.1"), name("24.501", "60"), name("23.502", "4.4.1"), name("23.502", "4.12a.2")], ["nas-mobility", "nas-session", "nas-mobility", "user-plane", "other-access"])
        self.assertEqual([name("38.331", "RRCReconfigurationSidelink"), name("38.331", "SIB2")], ["direct", "rrc"])
        self.assertEqual([name("38.523-1", "7.1.2.3.3", "tests"), name("38.523-1", "11.3.1a", "tests")], ["rlc", "rrc"])

    @unittest.skipUnless(status.has_text(), "needs the text of the specifications")
    def test_draw_is_fixed(self):
        a = plan.draw("rrc", 50); self.assertEqual(len(a), 50); self.assertEqual(a, plan.draw("rrc", 50)); self.assertEqual(len(plan.draw("rlc", 50)), 18)

    def test_reserved_is_never_to_write(self): self.assertFalse([ts for ts, _, _ in plan.clauses() if plan.reserved(ts) or ts.startswith("38.523")])


if __name__ == "__main__": unittest.main()
