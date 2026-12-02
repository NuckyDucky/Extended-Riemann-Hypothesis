import PrimeHornRankArrivals

/-! Mirror probes of the discriminant -23 reading. The last two results
test the extension in which the three labels themselves carry quaternions. -/
namespace PrimeHorn

open Finset FieldTarget SuperZetaResearch.LiuComparison
open scoped Quaternion ComplexConjugate

noncomputable section

/-- Rotating the measuring axis by θ takes the real projection onto that axis. -/
def axisProbe (θ : ℝ) (z : ℂ) : ℝ := Real.cos θ * z.re + Real.sin θ * z.im

theorem mirror_probe_gap (θ : ℝ) (z : ℂ) :
    axisProbe θ z - axisProbe θ (conj z) = 2 * Real.sin θ * z.im := by
  simp [axisProbe]
  ring

theorem actual_mirror_probe_mean (P : PlaceChoices) {N : ℕ} {u : ℝ}
    (hN : Real.exp u < (N : ℝ)) (θ : ℝ) :
    let z := orientedSexticReading P N u
    (axisProbe θ z + axisProbe θ (conj z))/2 = Real.cos θ * exactTraceReading u := by
  dsimp only
  rw [← orientedSexticReading_re P hN]
  simp [axisProbe]
  ring

private theorem decoded_trace_place_independent (P Q : PlaceChoices) {p : ℕ}
    (hp : p.Prime) (h23 : p ≠ 23) : decodedPrimeTrace P p = decodedPrimeTrace Q p := by
  have hlog : Real.log (p : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast hp.one_lt)).ne'
  have hs := mul_right_cancel₀ hlog
    ((signedPrimeCoefficient_mul_log P p).trans (signedPrimeCoefficient_mul_log Q p).symm)
  simp [signedPrimeCoefficient,hp,h23] at hs
  exact_mod_cast hs

theorem traceCount_place_independent (P Q : PlaceChoices) (k : ℤ) (m : ℕ) :
    traceCount P k m = traceCount Q k m := by
  unfold traceCount
  congr 1
  apply filter_congr
  intro p _
  by_cases h : p.Prime ∧ p ≠ 23
  · simp [h, decoded_trace_place_independent P Q h.1 h.2]
  · simp [h]

theorem rank_wait_place_independent (P Q : PlaceChoices) (m h : ℕ) :
    ranksCaughtUp P m h ↔ ranksCaughtUp Q m h := by
  unfold ranksCaughtUp
  simp only [traceCount_place_independent P Q]

/-- Right-handed marks. The second observable reverses the sign of the
mark; for quaternion-valued inputs it must be measured independently. -/
def opposedPaint (a b c q : ℍ[ℝ]) : ℍ[ℝ] × ℍ[ℝ] :=
  (c + (a-b)*q, c - (a-b)*q)

theorem opposedPaint_injective_on_centered {a b c a' b' c' q : ℍ[ℝ]}
    (hq : q ≠ 0) (hs : a+b+c=0) (hs' : a'+b'+c'=0)
    (he : opposedPaint a b c q = opposedPaint a' b' c' q) :
    a=a' ∧ b=b' ∧ c=c' := by
  have two_ne : (2 : ℍ[ℝ]) ≠ 0 := by
    intro heq
    have hr := congrArg (fun q : ℍ[ℝ] => q.re) heq
    change (2 : ℝ) = 0 at hr
    norm_num at hr
  have hu := congrArg Prod.fst he
  have hv := congrArg Prod.snd he
  change c + (a-b)*q = c' + (a'-b')*q at hu
  change c - (a-b)*q = c' - (a'-b')*q at hv
  have hc2 : c+c = c'+c' := by
    calc
      c+c = (c+(a-b)*q)+(c-(a-b)*q) := by abel
      _ = (c'+(a'-b')*q)+(c'-(a'-b')*q) := by rw [hu,hv]
      _ = c'+c' := by abel
  have hc : c=c' := by
    rw [← two_mul, ← two_mul] at hc2
    exact mul_left_cancel₀ two_ne hc2
  subst c'
  have hd := mul_right_cancel₀ hq (add_left_cancel hu)
  have hsum : a+b = a'+b' := add_right_cancel (hs.trans hs'.symm)
  have ha2 : a+a = a'+a' := by
    calc
      a+a = (a+b)+(a-b) := by abel
      _ = (a'+b')+(a'-b') := by rw [hsum,hd]
      _ = a'+a' := by abel
  have ha : a=a' := by
    rw [← two_mul, ← two_mul] at ha2
    exact mul_left_cancel₀ two_ne ha2
  subst a'
  exact ⟨rfl,add_left_cancel hsum,rfl⟩

/-- The original threefold phase gives an invisible nonzero centered input
to the forward probe. Its reverse probe has real part two. -/
theorem invisible_cubic_mode :
    let s := Real.sqrt 3
    let a : ℍ[ℝ] := ⟨-1/2,s/2,0,0⟩
    let b : ℍ[ℝ] := ⟨-1/2,-s/2,0,0⟩
    let q : ℍ[ℝ] := ⟨0,1/s,0,0⟩
    a+b+1=0 ∧ opposedPaint a b 1 q = (0,⟨2,0,0,0⟩) := by
  have h : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
  dsimp [opposedPaint]
  constructor
  · apply Quaternion.ext <;> norm_num
    all_goals ring
  · apply Prod.ext <;> apply Quaternion.ext <;> norm_num
    all_goals try field_simp [h]
    all_goals ring

end
end PrimeHorn

#print axioms PrimeHorn.mirror_probe_gap
#print axioms PrimeHorn.actual_mirror_probe_mean
#print axioms PrimeHorn.traceCount_place_independent
#print axioms PrimeHorn.rank_wait_place_independent
#print axioms PrimeHorn.opposedPaint_injective_on_centered
#print axioms PrimeHorn.invisible_cubic_mode
