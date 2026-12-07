"""Verify retained byte identity and decode the original full artifact; no Lean invocation."""
from pathlib import Path
import base64, hashlib, io, json, zipfile
p = Path(__file__).resolve().parent
r = json.loads((p / "provenance.json").read_text())
sha = lambda b: hashlib.sha256(b).hexdigest()
for name, expected in r["retainedFiles"].items():
    data = (p / name).read_bytes()
    assert len(data) == expected["bytes"] and sha(data) == expected["sha256"], name
encoded = (p / r["archiveEncoding"]["path"]).read_bytes()
raw = base64.b64decode(b"".join(encoded.split()), validate=True)
assert len(raw) == r["artifactBytes"] and sha(raw) == r["artifactZipSha256"]
with zipfile.ZipFile(io.BytesIO(raw)) as z:
    assert z.testzip() is None
    assert set(z.namelist()) == set(r["exactOriginalMembers"])
    for name, expected in r["exactOriginalMembers"].items():
        data = z.read(name)
        assert len(data) == expected["bytes"] and sha(data) == expected["sha256"], name
        if expected["loosePath"] is not None:
            assert (p / expected["loosePath"]).read_bytes() == data, name
print("AXIOM_COMPATIBILITY_EVIDENCE_BYTES_VERIFIED providerIssued=false")
