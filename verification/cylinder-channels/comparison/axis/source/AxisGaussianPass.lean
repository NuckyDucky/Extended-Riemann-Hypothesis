import AxisGaussianWeighted
import OrbitWindow

/-!
# From a single averaged Gaussian readout to polynomial sign sets

Use the same finite prime set and polynomial family for every allowed
shift. A small window lies in the common set, which in turn lies in
the enlarged window. Both comparisons only require nonnegative weights.
-/

namespace FieldTarget.AxisGaussian
open Filter Real Finset
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Gaussian

noncomputable def read (w : Nat.Primes → ℝ) (B V T D u : ℝ) : ℝ :=
  ∑' p : Nat.Primes, w p * (if |log p.val - T + u| ≤ D then
    weight B V (log p.val - T + u) else 0)

private theorem window (T u D : ℝ) :
    ∃ P : Finset Nat.Primes, ∀ p, p ∈ P ↔ |log p.val - T + u| ≤ D := by
  obtain ⟨P,_,_,h⟩ := OrbitWindow.interval (exp_pos (T-u-D)) (exp_pos (T-u+D))
  refine ⟨P,fun p => ?_⟩
  have hp : (0:ℝ) < p.val := by exact_mod_cast p.prop.pos
  rw [h, ← le_log_iff_exp_le hp, ← log_le_iff_le_exp hp, abs_le]
  constructor <;> rintro ⟨hl,hr⟩ <;> constructor <;> linarith only [hl,hr]

private theorem exact_sum (w : Nat.Primes → ℝ) (B V T D u : ℝ)
    {P : Finset Nat.Primes} (hp : ∀ p, p ∈ P ↔ |log p.val - T + u| ≤ D) :
    read w B V T D u = ∑ p ∈ P, w p * weight B V (log p.val - T + u) := by
  unfold read
  rw [tsum_eq_sum (s := P)]
  · refine sum_congr rfl fun p h => ?_
    rw [ite_eq_left ((hp p).mp h)]
  · intro p h
    rw [ite_eq_right (mt (hp p).mpr h), mul_zero]

private theorem sandwich (w : Nat.Primes → ℝ) (hw : ∀ p, 0 ≤ w p)
    {B V T R D u : ℝ} (hb : 0 ≤ B) (hu : 0 ≤ u) (hur : u ≤ R) (hd : 3*R ≤ D)
    {P : Finset Nat.Primes} (hp : ∀ p, p ∈ P ↔ |log p.val - T| ≤ 2*R) :
    read w B V T (R/2) u ≤ ∑ p ∈ P, w p * weight B V (log p.val - T + u) ∧
    (∑ p ∈ P, w p * weight B V (log p.val - T + u)) ≤ read w B V T D u := by
  obtain ⟨L,hl⟩ := window T u (R/2)
  obtain ⟨H,hh⟩ := window T u D
  have incl : L ⊆ P := by
    intro p h
    obtain ⟨ha,hb'⟩ := abs_le.mp ((hl p).mp h)
    exact (hp p).mpr (abs_le.mpr
      ⟨by linarith only [ha,hu,hur],by linarith only [hb',hu,hur]⟩)
  have inch : P ⊆ H := by
    intro p h
    obtain ⟨ha,hb'⟩ := abs_le.mp ((hp p).mp h)
    exact (hh p).mpr (abs_le.mpr
      ⟨by linarith only [ha,hu,hur,hd],by linarith only [hb',hu,hur,hd]⟩)
  rw [exact_sum w _ _ _ _ _ hl, exact_sum w _ _ _ _ _ hh]
  exact ⟨sum_le_sum_of_subset_of_nonneg incl (fun p _ _ =>
    mul_nonneg (hw p) (weight_nonneg hb _ _)),
    sum_le_sum_of_subset_of_nonneg inch (fun p _ _ =>
      mul_nonneg (hw p) (weight_nonneg hb _ _))⟩

private theorem mean {G : Type} [Fintype G] [Nonempty G]
    (P : Finset Nat.Primes) (w : G → Nat.Primes → ℝ) (k : Nat.Primes → ℝ) {a : ℝ}
    (ha : a ≤ ∑ p ∈ P, ((∑ g, w g p) / Fintype.card G) * k p) :
    ∃ g, a ≤ ∑ p ∈ P, w g p * k p := by
  have hc : 0 < (Fintype.card G : ℝ) := by exact_mod_cast Fintype.card_pos
  have eq : (∑ p ∈ P, ((∑ g, w g p) / Fintype.card G) * k p) =
      (∑ g, ∑ p ∈ P, w g p * k p) / Fintype.card G := by
    symm
    rw [sum_comm, Finset.sum_div]
    refine sum_congr rfl fun p _ => ?_
    rw [← sum_mul, div_mul_eq_mul_div]
  rw [eq, le_div_iff₀' hc] at ha
  by_contra! h
  have hsum := sum_lt_sum_of_nonempty (s := univ) univ_nonempty
    (fun g _ => h g)
  rw [sum_const,card_univ,nsmul_eq_mul] at hsum
  exact hsum.not_ge ha

theorem pass {G : Type} [Fintype G] [Nonempty G]
    (w : G → Nat.Primes → ℝ) (h0 : ∀ g p, 0 ≤ w g p)
    (h1 : ∀ g p, w g p ≤ log p.val / p.val) {c : ℝ} (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop, ∀ (B R D a r : ℝ),
      0 ≤ B → B ≤ T → 0 < R → 2*R ≤ T → 3*R ≤ D → exp (-T) ≤ r →
      ∃ Q : G → Polynomial ℝ, (∀ g, ((Q g).natDegree:ℝ) ≤ C*T) ∧
      ∀ u : ℝ, 0 ≤ u → u ≤ R →
        (a+6*r ≤ read (fun p => (∑ g, w g p) / Fintype.card G) B (c*T) T (R/2) u →
          ∃ g, 0 < (Q g).eval u) ∧
        ∀ g, 0 < (Q g).eval u → a+2*r ≤ read (w g) B (c*T) T D u := by
  obtain ⟨C,hC,h⟩ := weighted c hc
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with T hT
  intro B R D a r hb hbt hR hr hd he
  have hr0 : 0 < r := (exp_pos _).trans_le he
  obtain ⟨P,hp⟩ := window T 0 (2*R)
  simp only [add_zero] at hp
  have bound (g : G) (p : Nat.Primes) (_ : p ∈ P) : 0 ≤ w g p ∧ w g p ≤ 1 := by
    have hpos : (0 : ℝ) < p.val := by exact_mod_cast p.prop.pos
    exact ⟨h0 g p,(h1 g p).trans (div_le_one_of_le₀ (log_le_self hpos.le) hpos.le)⟩
  have each (g : G) := hT B hb hbt P (w g)
    (fun p hmem => ((hp p).mp hmem).trans (by linarith only [hr,hR])) (bound g)
  choose f deg err using each
  let Q (g : G) := f g - Polynomial.C (a + 4*r)
  refine ⟨Q,fun g => ?_,fun u hu hur => ?_⟩
  · have hq : (Q g).natDegree ≤ (f g).natDegree := by
      unfold Q
      exact (Polynomial.natDegree_sub_le ..).trans (by rw [Polynomial.natDegree_C,Nat.max_zero])
    exact (Nat.cast_le.mpr hq).trans (deg g)
  have hut : |u| ≤ T := by rw [abs_of_nonneg hu]; linarith only [hur,hr,hR]
  let k (p : Nat.Primes) := weight B (c*T) (log p.val - T + u)
  constructor
  · intro hgreat
    let A (p : Nat.Primes) := (∑ g, w g p) / Fintype.card G
    have ha (p) : 0 ≤ A p :=
      div_nonneg (sum_nonneg (fun g _ => h0 g p)) (by positivity)
    have hh := (sandwich A ha (V := c*T) hb hu hur hd hp).1
    obtain ⟨g,hg⟩ := mean P w k (hgreat.trans hh)
    refine ⟨g,?_⟩
    unfold Q
    rw [Polynomial.eval_sub,Polynomial.eval_C]
    have hraw := (abs_le.mp (err g u hut)).2
    unfold k at hg
    linarith only [hraw,hg,he,hr0]
  · intro g hg
    unfold Q at hg
    rw [Polynomial.eval_sub, Polynomial.eval_C] at hg
    apply le_trans _ (sandwich (w g) (h0 g) (V := c*T) hb hu hur hd hp).2
    have hraw := (abs_le.mp (err g u hut)).1
    linarith only [hraw,hg,he,hr0]

end FieldTarget.AxisGaussian

#print axioms FieldTarget.AxisGaussian.pass
