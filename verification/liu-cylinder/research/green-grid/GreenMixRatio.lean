import GreenMixSubtract
import GreenMixScores

/-! One set of full cells defeats every attempt to pay even a fixed
positive fraction of the base excess from this family. -/
noncomputable section
namespace GreenMix
open FieldTarget GreenTower GreenFieldEnergy GreenWaveCell Filter DyadicPrimeWindow
open ArtinPrimitiveRootsConjecture Finset
open scoped Classical

def base (F : Type) [Field F] [NumberField F] [IsGalois ℚ F] : Over F :=
  { M := F, emb := AlgHom.id ℚ F }

variable {F : Type} [Field F] [NumberField F] [IsGalois ℚ F] {Z : ℂ → ℂ} {w : ℂ}
  (hZ : IsDedekindZeta F Z) (hw : 1/2 < w.re) (h1 : w.re < 1) (hz : Z w = 0)
  (S : Finset (Over F)) (hb : base F ∈ S) (hs : ∀ E ∈ S, Relative E)
  {c R k : ℝ} (hc : c < 1)

include hZ hw h1 hz hb hs hc in
theorem ratio_forced (hr : 1 < R) (hk : 0 < k) (hkr : k < R*(w.re-1/2)) :
    ∀ᶠ a : ℝ in atTop, ∀ l : Over F → ℝ, (∀ E ∈ S, 0 ≤ l E) → (∑ E ∈ S, l E) = 1 →
      Real.exp (k*a) < pos (fun i => ∑ E ∈ S, l E * diff (base F) c E i)
        a (R*a) := by
  let z := w - ((1/2:ℝ):ℂ)
  have he : z.re = w.re - 1/2 := by simp [z]
  let g := fun E : Over F => logWindow (centeredDedekindPrimeScore E.M) (1/2)
  obtain ⟨Y,Q,Φ,h⟩ := exact_order F
  choose W P Ψ h' using fun E : Over F => exact_order E.M
  have hw1 : w ≠ 1 := by rintro rfl; norm_num at h1
  have hz' : z ∈ poles Q := by
    refine ⟨by rw [he];linarith,?_⟩
    rw [show z+((1/2:ℝ):ℂ) = w from sub_add_cancel _ _,h.eqn w hw1,
      continuation_eq_off_one h.zeta hZ hw1,hz,mul_zero]
  let v := fun (E : Over F) (x : ℝ) => g E x - c*g (base F) x
  let H := fun (E : Over F) (s : ℂ) => Ψ E s - (c:ℂ)*Φ s
  have al (E) (hE : E ∈ S) : Aligned (v E) (H E) (poles (P E)) :=
    subtract h (h' E) (hs E hE) hc
  have mem (E) (hE : E ∈ S) := (compare_order h (h' E) (hs E hE) hz').1
  have hn : phase z ≠ 0 := multiplier_ne_zero (by unfold z;rw [sub_add_cancel];linarith)
  have hh := common S v H (fun E => poles (P E)) (z := z) (c := phase z)
    (by rw [he];linarith) (by rw [he];linarith) hn
    (fun E hE => ⟨(al E hE).data,mem E hE,(al E hE).residue z (mem E hE)⟩)
    hr hk (by rwa [he])
  filter_upwards [hh,field_area S] with a ha hf
  intro l hl hl'
  let r := fun E => l E - if E = base F then c else 0
  have eq := hf (R-1) (by linarith) r
  rw [add_sub_cancel] at eq
  have ev : (fun x => ∑ E ∈ S, l E * v E x) = (fun x => ∑ E ∈ S, r E * g E x) :=
    funext fun x => change_base S hb hl' (fun E => g E x) c
  have ed : (fun i => ∑ E ∈ S, l E * diff (base F) c E i) =
      (fun i => ∑ E ∈ S, r E * centeredSplitPrimeCellScore E.M i) :=
    funext fun i => change_base S hb hl' (fun E => centeredSplitPrimeCellScore E.M i) c
  rw [ed,← eq]
  exact (ha l hl hl').trans_eq (congrArg (fun f => area f a (R*a)) ev)

include hZ hw h1 hz hb hs hc in
theorem ratio_cells (hr : 1 < R) (hk : 0 < k) (hkr : k < R*(w.re-1/2)) :
    ∀ᶠ a : ℝ in atTop, ∃ T, Full a (R*a) T ∧
      ∀ E ∈ S, 2*Real.exp (k*a) < total E a (R*a) T - c*total (base F) a (R*a) T := by
  have hp : 0 < w.re-1/2 := by linarith
  obtain ⟨r,h,h'⟩ := exists_between (max_lt hr ((div_lt_iff₀ hp).mpr hkr))
  obtain ⟨hr',hkr'⟩ := max_lt_iff.mp h
  obtain ⟨t,ht,ht'⟩ := exists_between ((div_lt_iff₀ hp).mp hkr')
  have hw' := subset_scores S ⟨_,hb⟩ (diff (base F) c) (diff_bound _ _) hk hr
    ⟨t,r,ht,hr',h',ratio_forced hZ hw h1 hz S hb hs hc hr' (hk.trans ht) ht'⟩
  filter_upwards [hw'] with a ha
  obtain ⟨T,hT,hf,hE⟩ := ha
  refine ⟨T,⟨hT,hf⟩,fun E he => ?_⟩
  refine (hE E he).trans_eq ?_
  simp only [total,diff,mul_sub,mul_left_comm _ c,sum_sub_distrib,← mul_sum]

#print axioms ratio_forced
#print axioms ratio_cells
end GreenMix
