from pathlib import Path
import importlib.util
import json
import sys
import tempfile
import unittest

HERE = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(HERE))
import registered


class CoverageTests(unittest.TestCase):
    def test_manifest_covers_each_registered_owner_once(self):
        manifest = json.loads((HERE/"registered-inventory.json").read_text())
        selected = [root for shard in manifest["shards"] for root in shard["roots"]]
        declared = [root for library in manifest["libraries"] for root in library["roots"]]
        self.assertEqual(len(manifest["libraries"]), 104)
        self.assertEqual(len(selected), 1927)
        self.assertEqual(len(set(selected)), 1927)
        self.assertEqual(selected, declared)
        self.assertEqual(set(selected), set(manifest["owners"]))
        self.assertTrue(all(0 < len(shard["roots"]) <= registered.SHARD_SIZE
                            for shard in manifest["shards"]))

    def test_missing_library_cannot_silently_narrow_inventory(self):
        with tempfile.TemporaryDirectory() as folder:
            Path(folder, "lakefile.toml").write_text('name="erh"\n[[lean_lib]]\nname="StableResults"\n')
            with self.assertRaisesRegex(ValueError, "inventory changed"):
                registered.inventory(Path(folder))

    def test_duplicate_owner_is_rejected(self):
        with tempfile.TemporaryDirectory() as folder:
            Path(folder, "lakefile.toml").write_text(
                '[[lean_lib]]\nname="First"\nroots=["Shared"]\n'
                '[[lean_lib]]\nname="Second"\nroots=["Shared"]\n')
            with self.assertRaisesRegex(ValueError, "Multiple registered"):
                registered.inventory(Path(folder))

    def test_unexpanded_glob_cannot_hide_unbuilt_sources(self):
        with tempfile.TemporaryDirectory() as folder:
            Path(folder, "lakefile.toml").write_text(
                '[[lean_lib]]\nname="Changed"\nroots=[]\nglobs=["Changed.*"]\n')
            with self.assertRaisesRegex(ValueError, "recursive glob"):
                registered.inventory(Path(folder))


if __name__ == "__main__":
    unittest.main()
