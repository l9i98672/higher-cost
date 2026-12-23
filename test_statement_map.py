import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT))

from verify_statement_map import verify


class TestStatementMap(unittest.TestCase):
    def test_statement_map_matches_declarations(self):
        result = verify()
        self.assertTrue(result["ok"], result["errors"])
        self.assertGreaterEqual(result["entries"], 8)
        self.assertGreater(result["formalized"], 0)
        self.assertGreater(result["partial"], 0)
        self.assertGreater(result["open"], 0)
        self.assertGreater(result["source_labels_checked"], 0)


if __name__ == "__main__":
    unittest.main()
