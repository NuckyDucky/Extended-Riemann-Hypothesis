# The transitive argument mismatch

The first [full replay](ReplaySupported.log) rejected the compiled application of
`OrbArithmetic.Sectors.held` in `OrbArithmetic.Half.add_mirror`. The outdated
proof term passed a number field instance after that argument had been omitted
from [the supplier](../../orb-arithmetic27/SectorGain.lean#L53). The [consumer](../../orb-arithmetic27/WingDouble.lean#L66)
calls the lemma through an indirect import.

I preserved the [original receipt inventory](files.json) and [replay program](ReplaySupported.lean).
I then rebuilt WingDouble, WingRange and WingLaw from the unchanged sources through
the shared gate. WingDouble's object changed. WingRange and WingLaw reproduced
their previous object digests. The five affected names were Half.add_mirror,
Half.merge, Half.double_width, Half.lower and Half.sharp.

The declaration graph before the repair had SHA-256
`d64bffacf247a87a117711e7fee3daf1afc23f43504cf1b8805609c20c65d338`.
The regenerated graph has exactly the same digest. An edge from a theorem
to a lemma records which name is used. It does not record which arguments
were supplied to that lemma. Even a complete dependency walk can miss this error.

The [delta kernel check](../ReplayDelta.log) verified all 3,217 declarations added
to RateIndex, including the repaired chain. See the [second full run](../ReplaySupported.log)
for the independent check from upstream libraries. The [verification script](../regression.py)
rechecks the source and object comparison against both inventories and asserts the
kernel outcome. It never replaces a shared object.
