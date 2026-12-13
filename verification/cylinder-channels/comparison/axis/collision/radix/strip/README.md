# Move the sites onto the measured page

[AxisStripERH](AxisStripERH.lean) proves `FieldTarget.AxisStrip.supplied_erh` by supplying both arguments of [the two-input theorem](../interfaces/README.md). We retain OpenAI’s diagonal obstruction. For the mirror argument we need one price measurement on the original plane and an isometry on a vertical strip. The new step is to transport a finite shared label along complete lines.

## The transport calculation

Let $A$ be a finite set of labels. For each $i\in A$, the site $F_t(i)$ moves so that its distance at times $u,v$ is $|u-v|$. Choose a moving center $F_t(o)$ and numbers $r_i$ with $d(F_t(i),F_t(o))\le r_i$ for every real $t$. Let $W(t)$ be the price of copying one bit to the image of $A$. Repeated sites are allowed.

1. Join each site to the center. Diminishing increments give $W(t)\le C=\sum_{i\in A} r_i$, independently of $t$.
2. Fix two times $u,v$. For $0<\lambda\le 1$ put $w=u+(v-u)/\lambda$. On every line, the point at $v$ is a fraction $\lambda$ of the way from the point at $u$ to the point at $w$. Joint convexity of the price gives
   $$
   W(v)\le(1-\lambda)W(u)+\lambda W(w)
        \le(1-\lambda)W(u)+\lambda C.
   $$
3. Let $\lambda$ decrease to zero and exchange $u,v$. This gives **exact equality** $W(v)=W(u)$.

[AxisTranslation](AxisTranslation.lean) proves the bound in `star`, the equality in `transport`, and the strip consequence in `across`. Completeness of the time interval matters. The proof uses arbitrarily distant values of $w$.

## A worked mirror reading

Take the sites $(0,0),(-1,-1),(2,0)$ in a strip whose horizontal range includes $[-1,2]$. Translate all three by $(0,1)$. Their images are now on the upper page. The two charts agree there, and each translation preserves the price by the preceding calculation. This proves equality for the original three sites even though one was below the axis.

For the actual cylinder applications, [AxisMirror](AxisMirror.lean) uses the argument twice. First it takes $K_0\cup\{(-1,-1)\}$. Then it adds the site $(T-1,0)$. Subtracting recovers the mixed increment used in the mirror bound. The height $\sum_{x\in A}|x_1|$ works for any finite set in `across`, where $x_1$ is the vertical coordinate. In the two applications a height of one already suffices.

The same measured plane also supplies the cone calculation for the wire bound. `width_inc` writes the increase in width as the angular integral of the positive part of the new support minus the old support. The controlled-vector estimate only has to apply to this price. The proof keeps the upstream fitting, twist, and angular gain estimates.

## Scope and verification

| Lean build | OpenAI imports | OpenAI modules reached by the proof | All reachable declarations |
|---|---:|---:|---:|
| [Packed](../evidence/report.json) | 868 | 834 | 165,138 |
| [Two explicit inputs](../interfaces/evidence/report.json) | 703 | 668 | 158,684 |
| [Closed strip proof](evidence/report.json) | 819 | 781 | 164,587 |

Relative to the packed proof, 49 OpenAI imports and 53 OpenAI defining modules disappear, with no additions. These include all 35 previously used modules under `OAI.LinearAlgebra.SpectralBooks`. The distinct namespace `OAI.NumberTheory.Transcendence.Shared.SpectralBooks` still occurs. Four modules absent from the proof remain imported. The two input groups now contribute 39 of the previous 92 mirror modules and all 74 crossing modules. The [report](evidence/report.json) lists the exact differences, 72 paths through theorem bodies and 201 excluded names.

The [trust-zero replay](evidence/replay.log) returns `BODY_EQUAL` for the all-field theorem. The [driver](StripPaths.lean) checks the statement by definitional equality. The [receipt](evidence/replay.json) binds the proof to its closure and 938 recorded project and upstream objects. Its axiom list contains only `propext`, `Classical.choice` and `Quot.sound`.

Run the first command for archived checks, the next two for individual dependency paths, and the last for a separate build with the [pinned toolchain and suppliers](../../../README.md).

```sh
python -B -X utf8 verify_strip.py
python -B -X utf8 verify_strip.py --path AxisTranslation.transport
python -B -X utf8 verify_strip.py --path AxisStrip.noCrossing
python -B -X utf8 verify_strip.py --upstream /path/to/math/lean --prepare /path/to/work --build
```

This is a dependency measurement. Several arguments were adapted locally. In particular the shared-label calculation, cone geometry, exchange, controlled-vector contradiction, wire estimates, limiting comparison, and diagonal obstruction use [OpenAI math](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1) under [Apache 2.0](../../../../UPSTREAM-LICENSE). The new build still uses substantial upstream tensor geometry and analysis.
