"""Replay the integer and matrix results using only Python and stock Lean 4.35.0."""
import argparse
import hashlib
import json
import lzma
from pathlib import Path
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.dont_write_bytecode = True
sys.path.insert(0, str(HERE))
import rebuild
from verify import checker, require

SIZE = 190_707_015
PACKED = "e7109fff32ac525376fcb80567d5f16d53045f5a1b9f75a058bce8140d066be3"


def unpack(name, sha, size):
    data = (HERE / name).read_bytes()
    require(hashlib.sha256(data).hexdigest() == sha, "Wrong compressed file " + name)
    decoder = lzma.LZMADecompressor(format=lzma.FORMAT_XZ, memlimit=128 << 20)
    plain = decoder.decompress(data, max_length=size + 1)
    require(decoder.eof and not decoder.unused_data and len(plain) == size, "Bad stream " + name)
    return plain


def audit_sources():
    digest = hashlib.sha256()
    sources = sorted(HERE.glob("Cylinder*.lean"))
    for path in sources:
        data = path.read_bytes().replace(b"\r\n", b"\n")
        digest.update(path.name.encode("utf-8") + b"\0" + data + b"\0")
    require(digest.hexdigest() == "b883f7a1b3d3934a930f762c3389ce587b9a9250e92c9b238228d104321c6afb",
            "The cylinder source set differs from the archived revision")


def audit_field(tail):
    # Name 212272 and expression 13427122 belong to the pinned ERH prefix.
    names = {212272: "FieldTarget"}
    types = {}
    constants = {}
    arrows = {}
    for line in tail.splitlines():
        entry = json.loads(line)
        require("axiom" not in entry, "Extra axiom")
        if "str" in entry:
            s = entry["str"]
            if s["pre"] in names:
                names[entry["in"]] = names[s["pre"]] + "." + s["str"]
        elif "thm" in entry:
            thm = entry["thm"]
            if thm["name"] in names:
                require("value" in thm, "Missing field proof")
                types[names[thm["name"]]] = thm["type"]
        elif "const" in entry:
            const = entry["const"]
            if const["name"] in names and not const["us"]:
                constants[entry["ie"]] = names[const["name"]]
        elif "forallE" in entry:
            arrows[entry["ie"]] = entry["forallE"]
    prefix = "FieldTarget.CylinderTest."
    for short, family in [("collisions", "Collisions"), ("balanced", "BalancedCounts")]:
        term = types[prefix + short + "_from_compression"]
        arrow = arrows[types[prefix + "erh_of_" + short]]
        require(constants[term] == prefix + family and arrow["type"] == term
                and arrow["body"] == 13427122, "Wrong field link for " + family)
        print("FIELD_LINK", prefix + family, "-> ExtendedRiemannHypothesis.Statement", flush=True)
    print("EXTRA_AXIOMS 0", flush=True)


def field(path, exe, env):
    import verify
    with path.open("xb") as out:
        verify.unpack(out)
    verify.audit(path, None)
    tail = unpack("field.xz", "8277cd51815248508a9b0466fbb2be214ea8940a2bada900161684853ea06742",
                  5_126_008)
    require(hashlib.sha256(tail).hexdigest() ==
            "5f01596c479afae95064c35b1e1775c57dbc232e0dc6d6ad17c466320e35d14c",
            "Wrong field extension")
    audit_field(tail)
    with path.open("ab") as out:
        out.write(tail)
    print("Replaying the extended proof with the stock kernel", flush=True)
    rebuild.replay(path, exe, env)
    print("CYLINDER_FIELD_PASS", flush=True)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--field", action="store_true", help="Replay both field links with the ERH proof")
    args = ap.parse_args()
    audit_sources()
    exe, env = checker()
    with tempfile.TemporaryDirectory(prefix="cylinder-") as tmp:
        path = Path(tmp) / "check.ndjson"
        if args.field:
            return field(path, exe, env)
        proof = unpack("finite.xz", PACKED, SIZE)
        require(hashlib.sha256(proof).hexdigest() == rebuild.FINITE_SHA, "Wrong finite export")
        path.write_bytes(proof)
        del proof
        rebuild.audit(path)
        rebuild.replay(path, exe, env)
        print("CYLINDER_FINITE_PASS", flush=True)


if __name__ == "__main__":
    main()
