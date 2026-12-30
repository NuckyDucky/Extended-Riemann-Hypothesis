import GreenMixAdd
import GreenMixSpectrum
import GreenMixPlan

/-! A mixture cannot give one member a fixed positive share and hide
a pole of that member. No shared zero is required in this theorem. -/
noncomputable section
namespace GreenMix
open ArtinPrimitiveRootsConjecture DyadicPrimeWindow FieldTarget Filter GreenTower
open GreenFieldEnergy GreenFixedCharge Finset Real

theorem reweight {ι : Type*} (S : Finset ι) {j : ι} (hj : j ∈ S)
    {p : ℝ} (_hp : 0 < p) (hp1 : p < 1) {l : ι → ℝ} (hl : ∀ i ∈ S, 0 ≤ l i)
    (hs : (∑ i ∈ S, l i) = 1) (hj' : p ≤ l j) :
    ∃ r : ι → ℝ, (∀ i ∈ S, 0 ≤ r i) ∧ (∑ i ∈ S, r i) = 1 ∧
      ∀ f : ι → ℝ, (∑ i ∈ S, r i * (p*f j + (1-p)*f i)) = ∑ i ∈ S, l i * f i := by
  classical
  let r := fun i => (l i - if i = j then p else 0)/(1-p)
  have h : 0 < 1-p := by linarith
  have he : ∑ i ∈ S, r i = 1 := by
    simp only [r,← sum_div,sum_sub_distrib,hs,sum_ite_eq',ite_eq_left hj]
    exact div_self h.ne'
  refine ⟨r,fun i hi => div_nonneg (sub_nonneg.mpr ?_) h.le,he,fun f => ?_⟩
  · split
    · subst i; exact hj'
    · exact hl i hi
  · have hh (i) : r i * ((1-p)*f i) = l i*f i - (if i = j then p*f i else 0) := by
      unfold r
      rw [← mul_assoc,div_mul_cancel₀ _ h.ne',sub_mul,ite_mul,zero_mul]
    simp only [mul_add,sum_add_distrib,← sum_mul,he,one_mul,hh,sum_sub_distrib,sum_ite_eq',
      ite_eq_left hj]
    ring

variable {K : Type*} [Field K] [NumberField K]

def Carries (S : Finset (Over K)) (j : Over K) (p δ u : ℝ) : Prop :=
  ∃ l : Over K → ℝ, (∀ E ∈ S, 0 ≤ l E) ∧ (∑ E ∈ S, l E) = 1 ∧ p ≤ l j ∧
    pos (fun i => ∑ E ∈ S, l E * centeredSplitPrimeCellScore E.M i)
      (u+1) (stop δ u) ≤ exp (u/2)

theorem anchor (S : Finset (Over K)) {j : Over K} (hj : j ∈ S)
    {Z : ℂ → ℂ} (hZ : IsDedekindZeta j.M Z) {w : ℂ} (hw : 1/2 < w.re)
    (h1 : w.re < 1) (hz : Z w = 0) {p R k : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (hr : 1 < R) (hk : 0 < k) (hkr : k < R*(w.re-1/2)) :
    ∀ᶠ a : ℝ in atTop, ∀ l : Over K → ℝ, (∀ E ∈ S, 0 ≤ l E) → (∑ E ∈ S, l E) = 1 →
      p ≤ l j → exp (k*a) < pos (fun i => ∑ E ∈ S, l E * centeredSplitPrimeCellScore E.M i)
        a (R*a) := by
  let g := fun E : Over K => logWindow (centeredDedekindPrimeScore E.M) (1/2)
  choose W Φ P h using fun E : Over K => spectrum E.M
  have align (E) : Aligned (g E) (Φ E) (P E) := ⟨(h E).2.1,(h E).2.2.2⟩
  let z := w - ((1/2:ℝ):ℂ)
  have he : z.re = w.re - 1/2 := by simp [z]
  have hz' : z ∈ P j := (h j).2.2.1 w hw h1
    (GreenTower.inherited j.M (AlgHom.id ℚ j.M) hZ (h j).1 (by linarith) h1 hz)
  let v := fun (E : Over K) (x : ℝ) => p*g j x + (1-p)*g E x
  let H := fun (E : Over K) (s : ℂ) => (p:ℂ)*Φ j s + ((1-p:ℝ):ℂ)*Φ E s
  have al (E) : Aligned (v E) (H E) (P j ∪ P E) :=
    (align j).add (align E) hp (sub_pos.mpr hp1)
  have hc : phase z ≠ 0 := multiplier_ne_zero (by unfold z;rw [sub_add_cancel];linarith)
  have hh := common S v H (fun E => P j ∪ P E) (z := z) (c := phase z)
    (by rw [he];linarith) (by rw [he];linarith) hc
    (fun E _ => ⟨(al E).data,Or.inl hz',(al E).residue z (Or.inl hz')⟩) hr hk (by rwa [he])
  filter_upwards [hh,field_area S] with a ha hf
  intro l hl hs hj'
  obtain ⟨r,hr,hs',heq⟩ := reweight S hj hp hp1 hl hs hj'
  have eq := hf (R-1) (by linarith) l
  rw [add_sub_cancel] at eq
  rw [← eq]
  have ee : (fun x => ∑ i ∈ S, r i * v i x) = (fun x => ∑ i ∈ S, l i * g i x) :=
    funext fun x => heq (fun i => g i x)
  exact (ha r hr hs').trans_eq (congrArg (fun f => area f a (R*a)) ee)

theorem member_bound (S : Finset (Over K)) {j : Over K} (hj : j ∈ S)
    {D ε : ℝ} (hd : 0 < D) (he : 0 < ε)
    (p : ∀ t : ℝ, ∃ u ≥ t, ∃ δ ≥ D, Carries S j ε δ u)
    {Z : ℂ → ℂ} (hZ : IsDedekindZeta j.M Z) {w : ℂ} (h1 : w.re < 1) (hz : Z w = 0) :
    w.re ≤ 1/2 + (1/2)/(1+D/2) := by
  by_contra! hl
  have hD : 0 < 1+D/2 := by positivity
  have hw : 1/2 < w.re := by linarith [show 0 < (1/2)/(1+D/2) by positivity]
  have hkr : 1/2 < (1+D/2)*(w.re-1/2) := by
    rw [mul_comm]
    exact (div_lt_iff₀ hD).mp (by linarith)
  let q := min ε (1/2)
  have hq : 0 < q := by unfold q; positivity
  have hq' : q < 1 := (min_le_right _ _).trans_lt (by norm_num)
  obtain ⟨t,ht⟩ := eventually_atTop.mp (anchor S hj hZ hw h1 hz hq hq'
    (by linarith) (by norm_num) hkr)
  obtain ⟨u,hu,δ,hδ,l,hl,hs,hj',hb⟩ := p (max t 0)
  have hu0 := (le_max_right _ _).trans hu
  have hh := ht (u+1) (by linarith [(le_max_left _ _).trans hu]) l hl hs
    ((min_le_left _ _).trans hj')
  have hle : (1+D/2)*(u+1) ≤ stop δ u := by unfold stop; nlinarith
  have hf := (hh.trans_le (GreenTower.extend _ (by nlinarith) hle)).trans_le hb
  exact (Real.exp_le_exp.mpr (by linarith : u/2 ≤ 1/2*(u+1))).not_gt hf

#print axioms reweight
#print axioms anchor
#print axioms member_bound
end GreenMix
