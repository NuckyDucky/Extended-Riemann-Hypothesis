import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Comp

namespace OrbFormal30

abbrev Series := ℕ → ℝ
def EvenSeries (s : Series) := ∀ n, s (2*n+1) = 0

/-- Coefficients in v of the stationarity equation, clearing π. -/
def Moving (F G : Series) :=
  ∀ n, Real.pi * F n + (if 3 ≤ n then G (n-3) else 0) = 0

theorem separate (F G : Series) (f : EvenSeries F) (g : EvenSeries G)
    (m : Moving F G) : F = 0 ∧ G = 0 := by
  have hf : F = 0 := by
    funext n
    change F n = 0
    by_cases odd : n%2=1
    · rw [show n=2*(n/2)+1 by omega]
      exact f _
    have h := m n
    split at h
    · rw [show n-3=2*((n-3)/2)+1 by omega, g, add_zero] at h
      exact (mul_eq_zero.mp h).resolve_left Real.pi_ne_zero
    · rw [add_zero] at h
      exact (mul_eq_zero.mp h).resolve_left Real.pi_ne_zero
  refine ⟨hf, ?_⟩
  funext n
  have h := m (n+3)
  simpa [hf] using h

/-- The formal minimum M has coefficients in E, while F and G are in v.
The chain rule on the frozen branch reads G(2n) = (n+1) M(n+1). -/
theorem odd_criterion (F G : Series → Series) (frozen moving M : Series)
    (origin : moving 0 = frozen 0)
    (even_f : EvenSeries frozen)
    (parity : ∀ s, s 0 = frozen 0 → EvenSeries s → EvenSeries (F s) ∧ EvenSeries (G s))
    (zero_f : F frozen = 0)
    (unique_f : ∀ s, s 0 = frozen 0 → EvenSeries s → F s = 0 → s = frozen)
    (stationary : Moving (F moving) (G moving))
    (unique_m : ∀ s, s 0 = frozen 0 → Moving (F s) (G s) → s = moving)
    (chain : ∀ n : ℕ, G frozen (2*n) = ((n:ℝ)+1)*M (n+1)) :
    EvenSeries moving ↔ ∀ n, M (n+1) = 0 := by
  constructor
  · intro e n
    obtain ⟨hf,hg⟩ := separate _ _ (parity _ origin e).1 (parity _ origin e).2 stationary
    rw [unique_f _ origin e hf] at hg
    have h := chain n
    rw [hg] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (by positivity)
  · intro c
    have hg : G frozen = 0 := by
      funext n
      change G frozen n = 0
      by_cases odd : n%2=1
      · rw [show n=2*(n/2)+1 by omega]
        exact (parity _ rfl even_f).2 _
      rw [show n=2*(n/2) by omega, chain, c, mul_zero]
    have eq := unique_m frozen rfl (by intro n; simp [zero_f, hg])
    rw [← eq]
    exact even_f

/-- §118. Coefficient equation of X Φ h′ = ν X Φ′ h, with j=0
split off using Φ(0)=1. Valid without dividing by n. -/
theorem recurrence (Φ h : ℕ → ℝ) (ν : ℝ) (n : ℕ)
    (eq : (n:ℝ)*h n + ∑ j ∈ Finset.Icc 1 n, ((n-j:ℕ):ℝ)*Φ j*h (n-j) =
      ν * ∑ j ∈ Finset.Icc 1 n, (j:ℝ)*Φ j*h (n-j)) :
    (n:ℝ)*h n = ∑ j ∈ Finset.Icc 1 n, ((ν+1)*j-n)*Φ j*h (n-j) := by
  rw [eq_sub_iff_add_eq.mpr eq, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Nat.cast_sub (Finset.mem_Icc.mp hj).2]
  ring

/-- For an odd change tangent to identity, the odd coefficients of a
composition transform by a unit triangular matrix. Its lower entries
are the odd-power coefficients of the corresponding powers of v(t). -/
theorem clock (phase shift localClock : Series) (a : ℕ → ℕ → ℝ)
    (change : ∀ n, shift (2*n+1) = localClock (2*n+1) + phase (2*n+1) +
      ∑ j ∈ Finset.range n, a n j * phase (2*j+1)) :
    (∀ n, shift (2*n+1) = localClock (2*n+1)) ↔ EvenSeries phase := by
  constructor
  · intro h n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      have z : (∑ j ∈ Finset.range n, a n j * phase (2*j+1)) = 0 := by
        exact Finset.sum_eq_zero (fun j hj => by rw [ih j (Finset.mem_range.mp hj), mul_zero])
      have e := change n
      rw [z, h n] at e
      linarith
  · intro e n
    rw [change]
    simp [show ∀ j, phase (2*j+1) = 0 from e]

#print axioms clock
/-- Printed D, Dᵀ, quotient and exact two-adic exponent for m=1,...,8.
These checks concern the arithmetic of the rows, not the construction
of the denominators from the local fold. -/
def Row (d t q v : ℕ) : Prop :=
  d = t*q ∧ 2^v ∣ d ∧ ¬ 2^(v+1) ∣ d

theorem table :
    Row 3 1 3 0 ∧
    Row 540 540 1 2 ∧
    Row 340200 340200 1 3 ∧
    Row 8164800 129600 63 6 ∧
    Row 169746192000 169746192000 1 7 ∧
    Row 79441217856000 79441217856000 1 9 ∧
    Row 476647307136000 158882435712000 3 10 ∧
    Row 204195706377062400000 18563246034278400000 11 14 := by
  unfold Row
  decide

#print axioms table
/-- §123 pointwise first variation. The hypothesis on the difference
quotient follows from an analytic family, with no claim of uniformity. -/
theorem variation (p E M : ℕ → ℝ) (M₀ M₁ : ℝ) (nz : ∀ n, E n ≠ 0)
    (scale : Filter.Tendsto (fun n => p n ^ 2 / (4*Real.pi^2) * E n)
      Filter.atTop (nhds 1))
    (slope : Filter.Tendsto (fun n => (M n-M₀)/E n)
      Filter.atTop (nhds M₁)) :
    Filter.Tendsto (fun n => p n ^ 2 / (4*Real.pi^2) * (M n-M₀))
      Filter.atTop (nhds M₁) := by
  have g := scale.mul slope
  rw [one_mul] at g
  exact g.congr (fun n => by rw [mul_assoc, mul_div_cancel₀ _ (nz n)])

#print axioms variation
/-- The stationary minimum derivative equals its partial parameter
derivative. Applied with J=M, x=x_min, E=0 and coordinates (x,E). -/
theorem envelope (J : ℝ × ℝ → ℝ) (D : ℝ × ℝ →L[ℝ] ℝ)
    (x : ℝ → ℝ) (v E : ℝ) (dx : HasDerivAt x v E)
    (diff : HasFDerivAt J D (x E, E))
    (loc : IsLocalMin (fun y => J (y,E)) (x E)) :
    HasDerivAt (fun t => J (x t,t)) (D (0,1)) E := by
  have hx := (hasDerivAt_id' (x E)).prodMk (hasDerivAt_const (x E) E)
  have hz : D (1,0) = 0 :=
    loc.hasDerivAt_eq_zero (diff.comp_hasDerivAt_of_eq (x E) hx rfl)
  have eq : D (v,1) = D (0,1) := by
    have step : (v,(1:ℝ)) = v • ((1,0) : ℝ × ℝ) + ((0,1) : ℝ × ℝ) := by
      apply Prod.ext <;> simp
    rw [step, map_add, map_smul, hz, smul_zero, zero_add]
  rw [← eq]
  exact diff.comp_hasDerivAt_of_eq E (dx.prodMk (hasDerivAt_id' E)) rfl

#print axioms envelope
#print axioms recurrence
#print axioms separate
#print axioms odd_criterion
end OrbFormal30

namespace OrbImplicit30

abbrev Series := ℕ → ℝ
abbrev Lower := (n : ℕ) → (Fin n → ℝ) → ℝ

/-- n=0 is the designated phase. At n>0 the known coefficient
depends on the strictly earlier ones, and the diagonal is H. -/
noncomputable def solve (origin H : ℝ) (a : Lower) (n : ℕ) : ℝ :=
  if n = 0 then origin
  else -a n (fun i => solve origin H a i.val) / H
termination_by n
decreasing_by exact i.isLt

def Solution (origin H : ℝ) (a : Lower) (s : Series) :=
  s 0 = origin ∧ ∀ n : ℕ, 0 < n → H*s n + a n (fun i => s i.val) = 0

theorem exists_unique (origin H : ℝ) (hH : H ≠ 0) (a : Lower) :
    ∃! s, Solution origin H a s := by
  refine ⟨solve origin H a, ⟨by rw [solve, ite_eq_left rfl], ?_⟩, ?_⟩
  · intro n hn
    rw [solve, ite_eq_right hn.ne']
    field_simp
    ring
  · intro s hs
    funext n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      rw [solve]
      split
      · subst n
        exact hs.1
      · next hn =>
        have eq : (fun i : Fin n => solve origin H a i.val) = (fun i => s i.val) :=
          funext fun i => (ih i.val i.isLt).symm
        rw [eq, eq_div_iff hH]
        linarith [hs.2 n (Nat.pos_of_ne_zero hn)]

/-- The v³ G/π perturbation depends only on already fixed coefficients. -/
noncomputable def correction (G : Lower) (n : ℕ) (x : Fin n → ℝ) : ℝ :=
  if h : 3 ≤ n then
    G (n-2) (fun i => x ⟨i.val, by omega⟩) / Real.pi
  else 0

theorem first_difference (origin H : ℝ) (hH : H ≠ 0) (a G : Lower)
    (f m : Series) (hf : Solution origin H a f)
    (hm : Solution origin H (fun n x => a n x + correction G n x) m) :
    (∀ n, n < 3 → m n = f n) ∧
    m 3 = f 3 - G 1 (fun _ => origin)/(Real.pi*H) := by
  have low : ∀ n, n < 3 → m n = f n := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro hn
      by_cases hz : n = 0
      · subst n
        exact hm.1.trans hf.1.symm
      have eq : (fun i : Fin n => m i.val) = (fun i => f i.val) :=
        funext fun i => ih i.val i.isLt (lt_trans i.isLt hn)
      have h := hm.2 n (Nat.pos_of_ne_zero hz)
      dsimp only at h
      rw [eq, correction, dite_eq_right (by omega), add_zero] at h
      apply mul_left_cancel₀ hH
      linarith [hf.2 n (Nat.pos_of_ne_zero hz)]
  refine ⟨low, ?_⟩
  have eq : (fun i : Fin 3 => m i.val) = (fun i => f i.val) :=
    funext fun i => low i.val i.isLt
  have h := hm.2 3 (by decide)
  dsimp only at h
  rw [eq, correction, dite_eq_left (by decide)] at h
  have h0 : (fun i : Fin (3-2) => f i.val) = (fun _ => origin) := by
    funext i
    rw [show i.val = 0 by omega, hf.1]
  change H*m 3 + (a 3 (fun i => f i.val) + G (3-2) (fun i => f i.val)/Real.pi) = 0 at h
  rw [h0] at h
  have hp := Real.pi_pos
  apply mul_left_cancel₀ hH
  rw [mul_sub, show H*(G 1 (fun _ => origin)/(Real.pi*H)) =
    G 1 (fun _ => origin)/Real.pi by field_simp]
  change H*m 3 + (a 3 (fun i => f i.val) + G 1 (fun _ => origin)/Real.pi) = 0 at h
  linarith [hf.2 3 (by decide)]

#print axioms exists_unique
#print axioms first_difference
/-- Parity of the frozen coefficients follows inductively because the
known lower part vanishes at odd degree on even prefixes. -/
def RespectsParity (a : Lower) : Prop :=
  ∀ n, n%2 = 1 → ∀ x : Fin n → ℝ, (∀ i : Fin n, i.val%2 = 1 → x i = 0) → a n x = 0

theorem frozen_even (origin H : ℝ) (hH : H ≠ 0) (a : Lower)
    (ha : RespectsParity a) (s : Series) (hs : Solution origin H a s) :
    OrbFormal30.EvenSeries s := by
  have all : ∀ n, n%2 = 1 → s n = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro odd
      have h := hs.2 n (by omega)
      rw [ha n odd _ (fun i hi => ih i.val i.isLt hi), add_zero] at h
      exact (mul_eq_zero.mp h).resolve_left hH
  intro n
  exact all _ (by omega)

#print axioms frozen_even

noncomputable def F (H : ℝ) (a : Lower) (s : Series) (n : ℕ) : ℝ :=
  if n = 0 then 0 else H*s n + a n (fun i => s i.val)

noncomputable def partialE (G : Lower) (s : Series) (n : ℕ) : ℝ :=
  G (n+1) (fun i => s i.val)

theorem moving_iff (origin H : ℝ) (a G : Lower) (s : Series) (hs : s 0 = origin) :
    OrbFormal30.Moving (F H a s) (partialE G s) ↔
      Solution origin H (fun n x => a n x + correction G n x) s := by
  have hp := Real.pi_pos
  have eq (n : ℕ) (hn : 0 < n) :
      Real.pi * F H a s n + (if 3 ≤ n then partialE G s (n-3) else 0) =
      Real.pi * (H*s n + (a n (fun i => s i.val) + correction G n (fun i => s i.val))) := by
    rw [F, ite_eq_right hn.ne', correction]
    by_cases h : 3 ≤ n
    · rw [ite_eq_left h, dite_eq_left h, partialE]
      rw [show n-3+1=n-2 by omega]
      field_simp
      ring
    · rw [ite_eq_right h, dite_eq_right h]
      ring
  constructor
  · intro hm
    refine ⟨hs, fun n hn => ?_⟩
    exact (mul_eq_zero.mp ((eq n hn).symm.trans (hm n))).resolve_left Real.pi_ne_zero
  · intro hm n
    by_cases hn : n = 0
    · subst n
      simp [F]
    rw [eq n (Nat.pos_of_ne_zero hn)]
    exact mul_eq_zero_of_right _ (hm.2 n (Nat.pos_of_ne_zero hn))

/-- Criterion for the actual coefficient recurrence. The uniqueness
and frozen parity hypotheses of the abstract criterion are discharged. -/
theorem criterion (origin H : ℝ) (hH : H ≠ 0) (a G : Lower)
    (ha : RespectsParity a)
    (hg : ∀ s, OrbFormal30.EvenSeries s → OrbFormal30.EvenSeries (partialE G s))
    (f m M : Series) (hf : Solution origin H a f)
    (hm : Solution origin H (fun n x => a n x + correction G n x) m)
    (chain : ∀ n : ℕ, partialE G f (2*n) = ((n:ℝ)+1)*M (n+1)) :
    OrbFormal30.EvenSeries m ↔ ∀ n, M (n+1) = 0 := by
  have branch : m 0 = f 0 := hm.1.trans hf.1.symm
  refine OrbFormal30.odd_criterion (F H a) (partialE G) f m M branch
    (frozen_even _ _ hH _ ha _ hf) ?_ ?_ ?_
    ((moving_iff _ _ _ _ _ hm.1).mpr hm) ?_ chain
  · intro s _ e
    refine ⟨?_, hg _ e⟩
    intro n
    rw [F, ite_eq_right (by omega), e, mul_zero, zero_add]
    apply ha _ (by omega)
    intro i hi
    change s i.val = 0
    rw [show i.val=2*(i.val/2)+1 by omega]
    exact e _
  · funext n
    by_cases hn : n = 0
    · simp [hn,F]
    rw [F, ite_eq_right hn]
    exact hf.2 _ (Nat.pos_of_ne_zero hn)
  · intro s h0 _ h
    apply (exists_unique _ _ hH a).unique _ hf
    refine ⟨h0.trans hf.1, ?_⟩
    intro n hn
    have he := congrFun h n
    rw [F, ite_eq_right hn.ne'] at he
    exact he
  · intro s h0 h
    exact (exists_unique _ _ hH _).unique
      ((moving_iff _ _ _ _ _ (h0.trans hf.1)).mp h) hm

#print axioms moving_iff
#print axioms criterion
end OrbImplicit30



