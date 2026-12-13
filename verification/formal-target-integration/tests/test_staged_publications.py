"""Allow active articles to evolve while keeping the first-pass source checks."""
from pathlib import Path
import runpy
import unittest

staging = runpy.run_path(str(Path(__file__).resolve().parents[1] / "verify_staging.py"))
project = staging["publication_projection"]
articles = staging["PUBLICATIONS"]


class Publications(unittest.TestCase):
    def setUp(self):
        self.original = dict.fromkeys((*articles, "proof.lean"), ("100644", "blob", "original"))
        self.live = dict.fromkeys(self.original, ("100644", "blob", "updated"))

    def test_only_named_articles(self):
        restored = project(self.original, self.original, self.live)
        for p in articles:
            self.assertEqual(restored[p], self.original[p])
            self.assertNotEqual(restored[p], self.live[p])
        self.assertEqual(restored["proof.lean"], self.live["proof.lean"])

    def test_changed_origin_is_rejected(self):
        for p in articles:
            changed = {**self.original, p: self.live[p]}
            with self.assertRaises(ValueError):
                project(self.original, changed, self.live)

    def test_missing_or_nonregular_article_is_rejected(self):
        for p in articles:
            missing = self.live.copy()
            del missing[p]
            with self.assertRaises(ValueError):
                project(self.original, self.original, missing)
            with self.assertRaises(ValueError):
                project(self.original, self.original, {**self.live, p: ("120000", "blob", "x")})


if __name__ == "__main__":
    unittest.main()
