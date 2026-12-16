"""Run without a network, compiler, Wolfram license or project checkout dependencies."""
import argparse
import contextlib
import hashlib
import io
import json
import os
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
sys.path.insert(0, str(ROOT / "wolfram/Verification/closure"))
from erh_verify import cli, toolchain
import replay


class TestReplay(unittest.TestCase):
    def test_audit_never_uses_lean_or_wolfram(self):
        with patch.object(cli, "download", side_effect=AssertionError), patch.object(cli, "run") as run:
            cli.main(["audit"])
            self.assertEqual(run.call_count, 1)
            self.assertEqual(run.call_args.args[0][-1].name, "audit.py")

    def test_refuse_implicit_spending_and_missing_secret(self):
        with contextlib.redirect_stderr(io.StringIO()) as err:
            with patch.dict(os.environ, {"WOLFRAMSCRIPT_ENTITLEMENTID": "sentinel"}):
                with self.assertRaises(SystemExit):
                    cli.main(["wolfram"])
            with patch.dict(os.environ, {}, clear=True):
                with self.assertRaises(SystemExit):
                    cli.main(["wolfram", "--entitlement"])
        self.assertNotIn("sentinel", err.getvalue())
        self.assertIn("explicitly", err.getvalue())
        self.assertIn("Missing WOLFRAMSCRIPT", err.getvalue())

    def test_bad_download(self):
        with tempfile.TemporaryDirectory() as t:
            with patch("urllib.request.urlopen", return_value=io.BytesIO(b"incorrect")):
                with self.assertRaisesRegex(ValueError, "SHA-256"):
                    toolchain.fetch("https://example.invalid", Path(t) / "test", "0" * 64)

    def test_existing_output_is_protected(self):
        with tempfile.TemporaryDirectory() as t, contextlib.redirect_stderr(io.StringIO()):
            with self.assertRaises(SystemExit):
                cli.main(["rebuild", "--out", t])

    def test_only_explicit_single_module_mode_omits_grammar(self):
        with tempfile.TemporaryDirectory() as t:
            project = Path(t)
            (project / "lean-toolchain").write_text(cli.CHAIN)
            lib = project / ".lake/build/lib/lean"
            lib.mkdir(parents=True)
            module = lib / "FiniteGridERH.olean"
            module.write_bytes(b"fixture")
            (project / replay.DLL).write_bytes(b"fixture")
            manifest = replay.audit()
            (project / "TypeTheoryKernel-Wolfram-15.0.0.json").write_text(json.dumps(dict(
                SystemID="Windows-x86-64", WolframVersion="15.0.0",
                Library=replay.DLL, Hash=manifest["program"])))
            args = argparse.Namespace(library=project, project=project, mode="full", rebuilt=True)
            with self.assertRaises(FileNotFoundError):
                replay.inputs(args, manifest)
            args.single_module = True
            self.assertEqual(replay.inputs(args, manifest)[2][module.name],
                             hashlib.sha256(b"fixture").hexdigest())
            (lib / "extra.olean").touch()
            with self.assertRaisesRegex(ValueError, "single proof"):
                replay.inputs(args, manifest)


if __name__ == "__main__":
    unittest.main()
