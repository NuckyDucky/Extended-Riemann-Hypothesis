"""Cheap, source-byte-exact tests; no Lean or imported binary objects."""
from hashlib import sha1, sha256
from pathlib import Path
import sys
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
import axiom_release_canary as c


class OriginalSourceProtection(unittest.TestCase):
    def fake(self):
        original = c.PUBLIC_HEADER + (
            b"namespace DedekindZetaZeroFree\n"
            b"theorem fake : True := by\n  trivial\n"
            b"end DedekindZetaZeroFree\n")
        sha = sha256(original).hexdigest()
        blob = sha1(b"blob " + str(len(original)).encode() + b"\0" + original).hexdigest()
        return original, sha, blob

    def test_header_only_transform_preserves_theorem_bytes(self):
        original, checksum, blob = self.fake()
        with patch.multiple(c, ORIGINAL_SHA256=checksum,
                            ORIGINAL_GIT_BLOB=blob, ORIGINAL_BYTES=len(original)):
            transformed = c.transform(original)
        self.assertEqual(transformed, c.REGULAR_HEADER +
                         original[len(c.PUBLIC_HEADER):])
        self.assertIn(b"theorem fake : True := by\n  trivial\n", transformed)
        self.assertNotIn(b"@[expose] public section", transformed)

    def test_tampered_theorem_body_is_not_patched_into_acceptance(self):
        original, checksum, blob = self.fake()
        with patch.multiple(c, ORIGINAL_SHA256=checksum,
                            ORIGINAL_GIT_BLOB=blob, ORIGINAL_BYTES=len(original)):
            with self.assertRaisesRegex(ValueError, "original module source bytes"):
                c.transform(original.replace(b"trivial", b"rfl    "))

    def test_changed_import_header_is_rejected(self):
        original, checksum, blob = self.fake()
        changed = original.replace(b"public import", b"import", 1)
        with patch.multiple(c, ORIGINAL_SHA256=sha256(changed).hexdigest(),
                            ORIGINAL_GIT_BLOB=sha1(b"blob " +
                                str(len(changed)).encode() + b"\0" + changed).hexdigest(),
                            ORIGINAL_BYTES=len(changed)):
            with self.assertRaisesRegex(ValueError, "module/header"):
                c.transform(changed)

    def test_three_named_axiom_reports_and_allowlist(self):
        self.assertEqual(len(c.DECLARATIONS), 3)
        self.assertEqual(c.STANDARD, {"propext", "Classical.choice", "Quot.sound"})
        for name in c.DECLARATIONS:
            self.assertTrue(name.startswith("DedekindZetaZeroFree."))
        self.assertEqual(c.MATHLIB_COMMIT,
                         "56a005855ea17e0b0958f73ec801ae140b0a1679")

    def test_no_hidden_admitted_result_scope(self):
        original, checksum, blob = self.fake()
        original = original.replace(b"trivial", b"sorry  ")
        checksum = sha256(original).hexdigest()
        blob = sha1(b"blob " + str(len(original)).encode() + b"\0" + original).hexdigest()
        with patch.multiple(c, ORIGINAL_SHA256=checksum,
                            ORIGINAL_GIT_BLOB=blob, ORIGINAL_BYTES=len(original)):
            transformed = c.transform(original)
        self.assertIn(b"sorry", transformed)  # A source-only test cannot certify theorem content.
        # The actual Lean compile + axiom audit must still reject sorryAx.


if __name__ == "__main__":
    unittest.main()
