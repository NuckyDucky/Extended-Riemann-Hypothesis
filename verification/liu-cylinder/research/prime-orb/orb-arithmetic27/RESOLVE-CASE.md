# Prime Orb supplier check

One direct Lean Research Engine query exceeded its worker limit on 28 December 2026. The subsequent proof uses explicit arguments to specialize the extension. The engine and its limits were left unchanged.

```powershell
$r = "$HOME/ERH-Local/work/lean-research-engine/research.ps1"
$cfg = "$HOME/ERH-Local/work/lean-research-engine/.data/erh.json"
& $r --config $cfg resolve '@OrbArithmetic.Residual.count' --names OrbArithmetic.Residual.Extension.count --profile live437
```

Both declarations are from the same working project. The run before this one returned live revision `9f446c55914a4ec94493b5c3b68bc67be7fd5a26eded2edf4c0c22b70d8c5522`. The failing response did not include a revision. The shared guard recorded the research worker from 03:28:11 to 03:38:12 local time. The exception came from the worker timeout in `engine/lean.py`, line 202. Its mathematical status is inconclusive.

The useful operation here is to specialize `U` to `V.withLows a` and `B` to zero, provide `OrbArithmetic.Residual.free red low`, then reduce `L+0`. A prompt report that an extension witness and an additive identity remain would help even when full matching is slow. An optional short per-candidate limit with a record of the last elaboration step would also help. Any reduced application needs the usual kernel check.
