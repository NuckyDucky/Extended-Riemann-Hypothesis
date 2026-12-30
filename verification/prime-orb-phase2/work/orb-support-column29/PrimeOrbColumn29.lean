import PrimeOrbGrid29

/-!
# Column sums from signed two-face correlations

The two orientations are those of CylinderShop and CylinderCut. The second
is expanded directly so it never constructs a reflected Term. Integer signs
cancel before we charge a pair of faces. The input to Grid.of_exact is a
sum over the entire external alphabet, with a separate choice for each term.
-/
noncomputable section
namespace PrimeOrb.Column
open Finset FieldTarget FieldTarget.CylinderTest FieldTarget.AxisTables
open OAI.NumberTheory.Transcendence.Tensor.Diagonal.Crossing
open scoped Classical
set_option linter.concreteInstances false
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

variable {w r : ℕ} {K : Type} [Fintype K]

def cost (A B : K → Pair w → ℤ) : ℤ :=
  ∑ k, (∑ x, |A k x|) * (∑ y, |B k y|)

theorem cost_bound (A B : K → Pair w → ℤ) (W : Quad w → ℤ)
    (h : ∀ x, W x = ∑ k, A k x.1 * B k x.2) :
    ∑ x, |W x| ≤ cost A B := by
  simp_rw [h]
  apply (sum_le_sum (s := univ) (fun x _ => abs_sum_le_sum_abs (fun k => A k x.1 * B k x.2) univ)).trans
  rw [sum_comm]
  apply le_of_eq
  refine sum_congr rfl fun k _ => ?_
  rw [Fintype.sum_prod_type, sum_mul]
  simp only [abs_mul, mul_sum]

def ab (t : Term w) (k : Pair t.v) (x : Pair w) :=
  CylinderShop.top t x.1 x.2 k.1 k.2

def cd (t : Term w) (k : Pair t.v) (x : Pair w) :=
  CylinderShop.bottom t x.1 x.2 k.2 k.1

def ad (t : Term w) (k : Pair t.u) (x : Pair w) :=
  ∑ b, t.t₁ x.1 k.1 b * t.t₄ x.2 k.2 b

def cb (t : Term w) (k : Pair t.u) (x : Pair w) :=
  ∑ a, t.t₂ x.2 k.1 a * t.t₃ x.1 k.2 a

def charge (t : Term w) := min (cost (ab t) (cd t)) (cost (ad t) (cb t))

theorem split (t : Term w) (x : Quad w) :
    read t ((x.1.1,x.2.2),(x.2.1,x.1.2)) = ∑ k, ad t k x.1 * cb t k x.2 := by
  rw [Fintype.sum_prod_type]
  simp only [CylinderTest.read, Term.contract, ad, cb, mul_sum, sum_mul]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  ring

/-- Integer tables of any magnitude. Neither direction uses the width field. -/
theorem sum_le (t : Term w) : ∑ x, |read t x| ≤ charge t := by
  apply le_min
  · exact cost_bound (ab t) (cd t) (read t) fun x => CylinderShop.trace_split t _ _ _ _
  · let f : Quad w → Quad w := fun x => ((x.1.1,x.2.2),(x.2.1,x.1.2))
    have hi : Function.Involutive f := fun _ => rfl
    let e : Quad w ≃ Quad w := hi.toPerm
    rw [← e.sum_comp (fun x => |read t x|)]
    exact cost_bound (ad t) (cb t) (fun x => read t (f x)) (split t)

private theorem mass {n : ℕ} (A : Pair w → ℤ) (h : ∀ x, |A x| ≤ 2^n) :
    ∑ x, |A x| ≤ 2^(2*w+n) := by
  rw [pow_add]
  simpa only [sum_const,card_univ,nsmul_eq_mul,card_pair,Nat.cast_pow,Nat.cast_ofNat]
    using sum_le_sum (s := univ) (fun x _ => h x)

private theorem unit {n : ℕ} {f g : Label n → ℤ}
    (hf : ∀ i, |f i| ≤ 1) (hg : ∀ i, |g i| ≤ 1) :
    |∑ i, f i * g i| ≤ 2^n := by
  apply (abs_sum_le_sum_abs ..).trans
  calc
    _ ≤ ∑ _ : Label n, (1:ℤ) := by
      refine sum_le_sum fun i _ => ?_
      rw [abs_mul]
      exact (mul_le_mul (hf i) (hg i) (abs_nonneg _) zero_le_one).trans (by simp)
    _ = _ := by simp [Label]

/-- Comparison uses the internal dimensions only. -/
theorem charge_le {t : Term w} (h : Binary t) : charge t ≤ 2^(4*w + 2*(t.u+t.v)) := by
  refine (min_le_left _ _).trans ?_
  calc
    cost (ab t) (cd t) ≤ ∑ _ : Pair t.v, (2:ℤ)^(2*w+t.u) * 2^(2*w+t.u) := by
      refine sum_le_sum fun k _ => mul_le_mul (mass _ ?_) (mass _ ?_)
        (sum_nonneg fun _ _ => abs_nonneg _) (by positivity)
      · intro x
        rw [ab, CylinderShop.top, Matrix.mul_apply]
        exact unit (fun i => h.2.1 x.2 i k.1) (fun i => h.1 x.1 i k.2)
      · intro x
        rw [cd, CylinderShop.bottom, Matrix.mul_apply]
        exact unit (fun i => h.2.2.2 x.2 i k.2) (fun i => h.2.2.1 x.1 i k.1)
    _ = _ := by
      rw [sum_const, card_univ, card_pair, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat,
        ← pow_add, ← pow_add]
      congr 1
      omega

/-- Each column can use a different orientation. The grid denominator D
only needs to exceed (4w+3)Q times the charge of each column. -/
theorem rounding {C Q D : ℕ} {t : Fin r → Term w} (hq : 0 < Q) (hd : 0 < D)
    (short : (4*w+3)*Q^2 ≤ 2^(C*w))
    (small : ∀ j, (((4*w+3)*Q : ℕ) : ℤ) * charge (t j) < (D:ℤ))
    (bad : ¬ Separates C t) :
    ∃ c : Fin r → ℤ, (∀ j, 0 ≤ c j ∧ c j < (Q:ℤ)*D) ∧ ∀ x : Quad w, ∃ z : ℤ,
      |(target x : ℝ) - (∑ j, (D:ℝ)⁻¹ * ((c j * read (t j) x : ℤ) : ℝ)) - Q * (z:ℝ)| ≤
        (Q:ℝ)⁻¹ := by
  have count : Fintype.card (Quad w) < 4^(2*w+1) := by
    rw [card_quad, show (4:ℕ) = 2^2 by decide, ← pow_mul]
    exact Nat.pow_lt_pow_right (by decide) (by omega)
  apply Grid.round_grid (fun j => read (t j)) target hq hd count
  rw [show 2*(2*w+1)+1 = 4*w+3 by omega]
  apply Grid.of_exact
  · intro j
    refine (mul_le_mul_of_nonneg_left (sum_le (t j)) (Int.natCast_nonneg _)).trans_lt ?_
    have g := mul_lt_mul_of_pos_left (small j) (show (0:ℤ) < Q by exact_mod_cast hq)
    rw [Nat.cast_mul Q D]
    convert g using 1
    push_cast
    ring
  · intro f hf kill
    by_contra hz
    exact bad ⟨f,fun x => (hf x).trans (by exact_mod_cast short),kill,hz⟩

/-- Balanced signs exist for every positive width. -/
theorem balanced (hw : 0 < w) :
    ∃ f : Label w → ℤ, (∀ i, |f i| = 1) ∧ ∑ i, f i = 0 := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hw.ne'
  let e : Label (n+1) ≃ Label n × Fin 2 :=
    Fintype.equivOfCardEq (by simp [Label,pow_succ])
  let g : Label n × Fin 2 → ℤ := fun x => if x.2 = 0 then 1 else -1
  refine ⟨fun i => g (e i), fun i => ?_, ?_⟩
  · simp only [g]
    split <;> norm_num
  · rw [e.sum_comp g, Fintype.sum_prod_type]
    simp [g,Fin.sum_univ_two]

def sign (x i : Label w) : ℤ := 1 - if i = x then 2 else 0

theorem sign_abs (x i : Label w) : |sign x i| = 1 := by
  unfold sign
  split <;> norm_num

/-- A full-width family with no zero entries. Each pair of adjacent
faces contributes exactly two, however large the internal dimension. -/
def sample (f : Label w → ℤ) : Term w :=
  ⟨w,0,le_rfl,fun _ i _ => f i,fun x i _ => sign x i,
    fun _ i _ => f i,fun x i _ => sign x i,0⟩

theorem sample_binary {f : Label w → ℤ} (hf : ∀ i, |f i| = 1) : Binary (sample f) :=
  ⟨fun _ i _ => (hf i).le, fun x i _ => (sign_abs x i).le,
    fun _ i _ => (hf i).le, fun x i _ => (sign_abs x i).le⟩

private theorem cancel {f : Label w → ℤ} (hf : ∀ i, |f i| = 1)
    (hz : ∑ i, f i = 0) (x : Label w) : |∑ i, sign x i * f i| = 2 := by
  simp only [sign, sub_mul, one_mul, ite_mul, zero_mul, sum_sub_distrib, hz,
    sum_ite_eq', mem_univ, ite_true, zero_sub, abs_neg, abs_mul, hf]
  norm_num

theorem sample_across {f : Label w → ℤ} (hf : ∀ i, |f i| = 1) (hz : ∑ i, f i = 0) :
    cost (ab (sample f)) (cd (sample f)) = 2^(4*w+2) := by
  have ha (k : Pair (sample f).v) (x : Pair w) : |ab (sample f) k x| = 2 := by
    rw [ab, CylinderShop.top, Matrix.mul_apply]
    exact cancel hf hz x.2
  have hb (k : Pair (sample f).v) (x : Pair w) : |cd (sample f) k x| = 2 := by
    rw [cd, CylinderShop.bottom, Matrix.mul_apply]
    exact cancel hf hz x.2
  unfold cost
  simp only [ha,hb,sum_const,card_univ,CylinderTest.card_pair,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
  change ((2:ℤ)^(2*0)) * (2^(2*w) * 2 * (2^(2*w) * 2)) = _
  rw [show 4*w+2 = 2*w+2*w+2 by omega, pow_add, pow_add]
  ring

theorem sample_along {f : Label w → ℤ} (hf : ∀ i, |f i| = 1) :
    cost (ad (sample f)) (cb (sample f)) = 2^(6*w) := by
  have ha (k : Pair w) (x : Pair w) : |ad (sample f) k x| = 1 := by
    change |∑ _ : Label 0, f k.1 * sign x.2 k.2| = 1
    simp [Label, abs_mul, hf, sign_abs]
  have hb (k : Pair w) (x : Pair w) : |cb (sample f) k x| = 1 := by
    change |∑ _ : Label 0, sign x.2 k.1 * f k.2| = 1
    simp [Label, abs_mul, hf, sign_abs]
  change (∑ k : Pair w, (∑ x, |ad (sample f) k x|) * (∑ x, |cb (sample f) k x|)) = _
  simp only [ha,hb,sum_const,card_univ,CylinderTest.card_pair,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,mul_one]
  rw [← pow_add, ← pow_add]
  congr 1
  omega

theorem sample_read {f : Label w → ℤ} (hf : ∀ i, |f i| = 1) (hz : ∑ i, f i = 0)
    (x : Quad w) : |read (sample f) x| = 4 := by
  rw [CylinderTest.read, CylinderShop.trace_split]
  simp only [CylinderShop.top, CylinderShop.bottom, Matrix.mul_apply]
  change |∑ _ : Pair 0, (∑ i, sign x.1.2 i * f i) * (∑ i, sign x.2.2 i * f i)| = 4
  rw [sum_const, card_univ, CylinderTest.card_pair, show (2:ℕ)^(2*0) = 1 by decide,
    one_smul, abs_mul, cancel hf hz, cancel hf hz]
  norm_num

theorem strict_gain (hw : 2 ≤ w) :
    ∃ t : Term w, Binary t ∧ t.u + t.v = w ∧
      (∀ x, |read t x| = 4) ∧ (∑ x, |read t x|) = charge t ∧
      charge t = 2^(4*w+2) ∧ charge t < cost (ad t) (cb t) ∧
      cost (ad t) (cb t) = 2^(6*w) := by
  obtain ⟨f,hf,hz⟩ := balanced (show 0 < w by omega)
  have lt : (2:ℤ)^(4*w+2) < 2^(6*w) := pow_lt_pow_right₀ (by decide) (by omega)
  have he : charge (sample f) = 2^(4*w+2) := by
    rw [charge, sample_across hf hz, sample_along hf, min_eq_left lt.le]
  refine ⟨sample f, sample_binary hf, rfl, sample_read hf hz, ?_, he, ?_, sample_along hf⟩
  · simp only [sample_read hf hz, he, sum_const, card_univ, card_quad, nsmul_eq_mul,
      Nat.cast_pow, Nat.cast_ofNat]
    rw [pow_add]
    ring
  · rw [he, sample_along hf]
    exact lt

#print axioms strict_gain

#print axioms split
#print axioms sum_le
#print axioms charge_le
#print axioms rounding
end PrimeOrb.Column
end

/- Visit all used constants of the three public conclusions, including
type edges, in this check's kernel environment. A Term still carries
legality in its constructor. Avoiding the projection says nothing about
the existence of a legal family satisfying the test hypothesis. -/
open Lean
set_option maxHeartbeats 60000000 in
run_cmd do
  let roots := #[``PrimeOrb.Column.rounding, ``PrimeOrb.Column.charge_le,
    ``PrimeOrb.Column.strict_gain]
  let forbidden : List Name := [
    `FieldTarget.AxisTables.column_bound, `FieldTarget.AxisTables.column_actual,
    `FieldTarget.AxisTables.column_by_budget, `FieldTarget.AxisTables.capacity,
    `FieldTarget.CylinderTest.fit, `FieldTarget.CylinderTest.read_bound,
    `FieldTarget.CylinderTest.read_bound_by_budget, `FieldTarget.CylinderShop.flip,
    `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Crossing.Term.width,
    `OrbArithmetic.price_exists, `OrbArithmetic.price_pair,
    `FieldTarget.OrbPriceInput.local_product, `FieldTarget.OrbMatrixInput.matrix_obstruction,
    `FieldTarget.RootedPrice.direct, `FieldTarget.RootedPrice.cannot_buy,
    `FieldTarget.RootedPrice.nonTree, `FieldTarget.RootedPrice.obstruction,
    `PrimeOrb.Direct.pair, `PrimeOrb.Direct.pair_by_budget, `sorryAx]
  let required := [``PrimeOrb.Column.sum_le, ``PrimeOrb.Column.split,
    ``FieldTarget.CylinderShop.trace_split, ``PrimeOrb.Grid.of_exact, ``PrimeOrb.Grid.round_grid]
  let env := (← getEnv).toKernelEnv
  let mut seen : Std.HashSet Name := {}
  let mut todo := roots
  for root in roots do seen := seen.insert root
  let mut i := 0
  while i < todo.size do
    let n := todo[i]!
    i := i + 1
    let some ci := env.find? n | throwError "Missing declaration {n}"
    for dep in ci.getUsedConstantsAsSet do
      unless seen.contains dep do
        seen := seen.insert dep
        todo := todo.push dep
  for n in forbidden do
    if seen.contains n then throwError "Forbidden dependency {n}"
  for n in required do
    unless seen.contains n do throwError "Missing expected dependency {n}"
  logInfo m!"{roots} union with roots {seen.size}, missing 0, excluded {forbidden.length}, required {required.length}"

