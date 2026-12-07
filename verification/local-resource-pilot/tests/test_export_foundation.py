import importlib.util
import hashlib
from pathlib import Path
import tempfile
import unittest
import urllib.request

spec = importlib.util.spec_from_file_location("export_foundation", Path(__file__).parents[1] / "export_foundation.py")
export = importlib.util.module_from_spec(spec)
spec.loader.exec_module(export)


class ExportControls(unittest.TestCase):
    def test_byte_exact_reconstruction_and_part_digests_at_boundaries(self):
        for size in (1, 16, 17, 32, 33, 127):
            with self.subTest(size=size), tempfile.TemporaryDirectory() as temp:
                root = Path(temp)
                original = bytes(range(size))
                source = root / "provider.zip"
                source.write_bytes(original)
                records = export.split_archive(source, root / "parts", part_bytes=16)
                restored = b""
                for position, record in enumerate(records):
                    payload = (root / "parts" / record["name"]).read_bytes()
                    self.assertEqual(record["index"], position)
                    self.assertEqual(record["offset"], len(restored))
                    self.assertEqual(record["size"], len(payload))
                    self.assertLessEqual(len(payload), 16)
                    self.assertEqual(record["sha256"], hashlib.sha256(payload).hexdigest())
                    restored += payload
                self.assertEqual(restored, original)

    def test_different_provider_identity_is_rejected(self):
        good = {"id": export.ARTIFACT_ID, "name": "full-rebuild-foundation-47726225013-1",
                "size_in_bytes": export.ARCHIVE_BYTES, "digest": "sha256:" + export.ARCHIVE_SHA256,
                "expired": False, "workflow_run": {"id": export.PRODUCER_RUN_ID, "head_sha": export.PRODUCER_SHA}}
        export.checked_metadata(good)
        for key, value in (("id", 1), ("size_in_bytes", 0), ("digest", "sha256:" + "0" * 64),
                           ("expired", True), ("workflow_run", {"id": export.PRODUCER_RUN_ID, "head_sha": "0" * 40})):
            with self.subTest(key=key), self.assertRaises(ValueError):
                export.checked_metadata({**good, key: value})

    def test_authorization_is_not_sent_to_artifact_host(self):
        request = urllib.request.Request("https://api.github.com/repos/owner/repo/actions/artifacts/1/zip",
                                         headers={"Authorization": "Bearer example-not-a-token"})
        redirected = export.StripCrossOriginAuthorization().redirect_request(
            request, None, 302, "Found", {}, "https://artifact.example/archive.zip")
        self.assertIsNone(redirected.get_header("Authorization"))


if __name__ == "__main__":
    unittest.main()
