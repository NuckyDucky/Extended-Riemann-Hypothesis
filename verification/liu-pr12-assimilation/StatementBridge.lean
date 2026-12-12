import FieldTarget
import LiuPr12Statements

namespace ERH.LiuPR12

open ArtinPrimitiveRootsConjecture NumberField

/-- Statement compatibility only: no upstream theorem or new axiom is assumed. -/
theorem native_strip_of_liu (K : Type) [Field K] [NumberField K]
    (h : DedekindZetaZerosOnLine K) : DedekindZetaRH K := by
  obtain ⟨f, hf, hmatch, hzero⟩ := h
  apply (FieldTarget.dedekindZetaRH_iff_strip (K := K) (P := f) ⟨hf, hmatch⟩).2
  intro s hs0 hs1 hz
  have hn : s ≠ 1 := by
    rintro rfl
    norm_num at hs1
  exact hzero s hs0 hn hz

theorem native_cm_of_liu (h : CMDedekindZetaZerosOnLine)
    (K : Type) [Field K] [NumberField K] [IsCMField K] : DedekindZetaRH K :=
  native_strip_of_liu K (h K)

theorem native_totallyReal_of_liu (h : TotallyRealDedekindZetaZerosOnLine)
    (K : Type) [Field K] [NumberField K] [IsTotallyReal K] : DedekindZetaRH K :=
  native_strip_of_liu K (h K)

end ERH.LiuPR12

#print axioms ERH.LiuPR12.native_strip_of_liu
#print axioms ERH.LiuPR12.native_cm_of_liu
#print axioms ERH.LiuPR12.native_totallyReal_of_liu
