import OrbLocal

/-! ## Upper counts for hot midpoint windows, simultaneously for every span -/
noncomputable section
namespace OrbArithmetic.Windows
open Filter Real NumberField FieldTarget
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Primes Activation Activation.High Activation.Extraction
open private step from OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High.Bridge
open private tlog eventually_log from OrbitSchedule
open private lo seed_pool from OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High.Seed
set_option linter.concreteInstances false
set_option maxRecDepth 5000
set_option maxHeartbeats 950000

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  {Q : DigitPrime K} {sa : ScaleParams}

attribute [local instance] Mask.law LocalData.envelope Sensors.law Gain.law readKnowledge


def Sparse (Q : DigitPrime K) (sa : ScaleParams) (D : ℕ) (E : ℝ) : Prop :=
  ∀ᶠ s in Scale.large Q.q sa, ∀ g : Gal(K/ℚ), ∀ W : ℝ, 0 ≤ W →
    ¬ Cluster s (Module.finrank ℚ K) (primeWeight g⁻¹)
      ((E+2*(W+1))*tail D s.m) (W*tail D s.m)
      (firstCount sa (Module.finrank ℚ K) E * tail D s.m)

theorem sparse_of_source (hq : 1000000 ≤ Q.q) {D I : ℕ}
    {A : Type} [Field A] [IsAlgClosed A] {H : ColdPrice A} {i : K →+* A}
    {J : ColdPrice (ZMod Q.q)}
    (hPF : H.ProductFormulaAt i) (hred : IsReduction (H.global i) Q.res J)
    (h : Thin.Achieves Q sa (H.restrict i) J D I) :
    ∃ E : ℝ, 0 < E ∧ Sparse Q sa D E := by
  obtain ⟨R,hR,large⟩ := Thin.expensive h
  have he := Thin.extraHeight_pos Q hR
  refine ⟨_,he,?_⟩
  filter_upwards [large 2,local_receiver Q hq sa (I+3) D he.le one_pos]
    with s hs hu
  obtain ⟨L,_,_,ι,_,n,_,V,a,y,adm,narrow,_,expensive⟩ := hs
  intro g W hw cluster
  obtain ⟨B,hb,⟨w⟩⟩ := hu g W hw cluster H i hPF adm narrow
  let p := Thin.design D R s.m
  let e := Signed.pack 3 p.bits
  have hc := w.joint hred (Signed.report e ∘ Thin.words p Q s.m y)
    (fun _ _ h => congrArg (Signed.report e)
      (funext fun j => congrArg (Thin.word p Q s.m) (h j)))
  exact (by norm_num : ¬ (2:ℝ) ≤ 1) ((expensive e).trans (hc.trans hb))

theorem sparse (Q : DigitPrime K) (hq : 1000000 ≤ Q.q) (sa : ScaleParams) :
    ∃ (D : ℕ) (E : ℝ), 0 < E ∧ Sparse Q sa D E := by
  obtain ⟨H,i,J,hPF,hred⟩ := price_pair Q
  obtain ⟨D,hD⟩ := Thin.via_circuits (circuits Q hq sa (H.restrict i) J)
  exact ⟨D,sparse_of_source hq hPF hred hD⟩

variable {D : ℕ} {E : ℝ}
omit [IsGalois ℚ K] in
theorem count_curve (he : 0 < E) (sparse : Sparse Q sa D E) :
    ∀ᶠ s in Scale.large Q.q sa, ∀ g : Gal(K/ℚ), ∀ W : ℝ, 0 < W →
      ((hotMids s (Module.finrank ℚ K) (primeWeight g⁻¹)
        ((E+2*(W+1))*tail D s.m)).card:ℝ) <
        firstCount sa (Module.finrank ℚ K) E * (2*log s.b/W + tail D s.m) := by
  have ha := (counts sa (Module.finrank_pos (R := ℚ) (M := K)) he.le).1
  filter_upwards [sparse, fits_time D] with s hs ht g W hw
  have hp := zero_lt_one.trans_le ht.1
  apply lt_of_not_ge
  intro h
  refine hs g W hw.le (choose_cluster s (mul_pos hw hp) (mul_pos ha hp).le ?_)
  refine le_trans (le_of_eq ?_) h
  field_simp

lemma hot_mono {q d : ℕ} {P : ScaleParams} {s : Scale q P}
    {wa : Nat.Primes → ℝ} {x y : ℝ} (h : x ≤ y) :
    hotMids s d wa y ⊆ hotMids s d wa x := by
  intro z hz
  obtain ⟨mem,hot⟩ := Finset.mem_filter.mp hz
  refine Finset.mem_filter.mpr ⟨mem,?_⟩
  intro t ht
  obtain ⟨hc,hw⟩ := hot t ht
  exact ⟨hc,(add_le_add_right (div_le_div_of_nonneg_right h (by positivity)) _).trans hw⟩

omit [IsGalois ℚ K] in
/-- Simultaneous bound for the original b/m excess on individual windows. -/
theorem count_at_b (he : 0 < E) (sparse : Sparse Q sa D E) :
    ∀ᶠ s in Scale.large Q.q sa, ∀ g : Gal(K/ℚ),
      ((hotMids s (Module.finrank ℚ K) (primeWeight g⁻¹) s.b).card:ℝ) <
        firstCount sa (Module.finrank ℚ K) E * tail D s.m := by
  have ev : ∀ᶠ s in Scale.large Q.q sa, (E+6)*log s.m ≤ s.b := by
    exact eventually_log _
  filter_upwards [sparse,fits_time D,ev] with s hs ht hb g
  have hp := zero_lt_one.trans_le ht.1
  let W := 2*log s.b / tail D s.m
  have hl := log_nonneg (by exact_mod_cast s.b_pos : (1:ℝ) ≤ s.b)
  have hW : 0 ≤ W := div_nonneg (by positivity) hp.le
  have hw' : W * tail D s.m = 2*log s.b := div_mul_cancel₀ _ hp.ne'
  have hlm := log_le_log (show 0 < (s.b:ℝ) by exact_mod_cast s.b_pos)
    (by exact_mod_cast s.b_le_m : (s.b:ℝ) ≤ s.m)
  have he' : (E+2*(W+1))*tail D s.m ≤ s.b := by
    linarith only [hw',hb,mul_le_mul_of_nonneg_left ht.2 he.le,ht.2,hlm]
  apply lt_of_not_ge
  intro hn
  let Z := hotMids s (Module.finrank ℚ K) (primeWeight g⁻¹) s.b
  refine hs g W hW ⟨Z,log (lo s),hn,?_,?_,?_⟩
  · rw [hw']
    intro z hz
    exact mids_range s (Finset.mem_filter.mp hz).1
  · exact fun z hz => (Finset.mem_filter.mp (hot_mono he' hz)).2
  · intro z hz y hy
    exact (seed_pool s).apart (Finset.mem_filter.mp hz).1 (Finset.mem_filter.mp hy).1

#print axioms sparse_of_source
#print axioms sparse
#print axioms count_curve
#print axioms count_at_b
end OrbArithmetic.Windows
