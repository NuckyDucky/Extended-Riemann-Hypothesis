"""Check that the bridge's embedded copy of CleanTropical.lean has not drifted.

CleanRoomBridge.lean must contain CleanTropical.lean verbatim, plus one extra
import line and the bridge section appended after it. The local checker builds
no .olean files, so the bridge cannot import CleanTropical as a module and has
to carry a copy instead (COMPARISON.md item 17).

Usage: python check_bridge_copy.py [CleanTropical.lean] [CleanRoomBridge.lean]
The defaults are the paths in the research branch layout.
"""
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
clean_path = Path(sys.argv[1]) if len(sys.argv) > 1 else HERE / "CleanTropical.lean"
bridge_path = (Path(sys.argv[2]) if len(sys.argv) > 2
               else HERE.parent / "class-chebotarev" / "lean" / "CleanRoomBridge.lean")

EXTRA_IMPORT = "import OAI.NumberTheory.Transcendence.Tensor.Tropical.Separation"
MARKER = "\n\n/-! ## Comparison bridge:"

clean = clean_path.read_text(encoding="utf-8").replace("\r\n", "\n").rstrip("\n")
bridge = bridge_path.read_text(encoding="utf-8").replace("\r\n", "\n")

if bridge.count(MARKER) != 1:
    sys.exit(f"FAIL: bridge marker found {bridge.count(MARKER)} times (expected 1)")
head, _ = bridge.split(MARKER)
head_lines = head.split("\n")
if head_lines.count(EXTRA_IMPORT) != 1:
    sys.exit("FAIL: the OpenAI import line must appear exactly once before the bridge")
head_lines.remove(EXTRA_IMPORT)
copy = "\n".join(head_lines).rstrip("\n")

if copy != clean:
    a, b = clean.split("\n"), copy.split("\n")
    for i, (x, y) in enumerate(zip(a, b)):
        if x != y:
            sys.exit(f"FAIL: first difference at line {i + 1}:\n  clean:  {x}\n  bridge: {y}")
    sys.exit(f"FAIL: lengths differ ({len(a)} vs {len(b)} lines)")
print(f"OK: bridge copy matches {clean_path.name} ({len(clean.splitlines())} lines)")
