"""python tests/test_checkpoint.py      One small translated test, run against the library; needs Lean."""
import shutil, sys, tempfile, unittest
from pathlib import Path
ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "tools"))
import checkpoint


class Checkpoint(unittest.TestCase):
    def test_good_and_bad_courses(self):
        with tempfile.TemporaryDirectory() as t:
            keep = checkpoint.DIR; checkpoint.DIR = Path(t); shutil.copy(ROOT / "checkpoints/Case.lean", t); shutil.copy(ROOT / "tests/fixtures/checkpoints/rlc.lean", t)
            try: c = checkpoint.result("rlc")["cases"]
            finally: checkpoint.DIR = keep
        self.assertEqual((c["good"]["breaks"], bool(c["good"]["at work"]), [bool(r) for _, r in c["good"]["forbidden"]]), ({}, True, [True, False]))
        self.assertTrue(c["wrong"]["breaks"])


if __name__ == "__main__": unittest.main()
