import PrimeOrbDirected29
import PrimeOrbPrivateResidue29
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Prime.Infinite

/-! A simultaneous small multiplier for different cuts and different moduli. -/
noncomputable section
namespace PrimeOrb.PrivateResidue
open Finset
open scoped Classical
variable {I J : Type} [Fintype I] [Fintype J]

def Factors (M : I → I → ℤ) (r : ℕ) : Prop :=
  ∃ (K : Type) (_ : Fintype K) (L : I → K → ℤ) (R : K → I → ℤ),
    Fintype.card K = r ∧ ∀ i j, M i j = ∑ k, L i k * R k j

def scale (B g : ℕ) : ℝ := if g = 0 then 1 else Real.log g / Real.log B

private def modl (p g : ℕ) := if g = 0 then p else g
private def base (B p g : ℕ) := if g = 0 then p else B
private def digit (h : ℕ) (d : ℤ) := h / h.gcd d.natAbs
private def wt (B p g : ℕ) (d : ℤ) :=
  Real.log (digit (modl p g) d) / Real.log (base B p g)

private theorem mod_pos {p : ℕ} (hp : p.Prime) (g : ℕ) : 0 < modl p g := by
  unfold modl
  split
  · exact hp.pos
  · omega

private theorem base_pos {B p : ℕ} (hB : 1 < B) (hp : p.Prime) (g : ℕ) :
    0 < Real.log (base B p g) := by
  apply Real.log_pos
  have : 1 < base B p g := by
    unfold base
    split
    · exact hp.one_lt
    · exact hB
  exact_mod_cast this

private theorem scale_eq {B p : ℕ} (hp : p.Prime) (g : ℕ) :
    scale B g = Real.log (modl p g) / Real.log (base B p g) := by
  by_cases h : g = 0
  · simp [scale,modl,base,h,hp.log_pos.ne']
  · simp [scale,modl,base,h]

theorem scale_nonneg {B : ℕ} (hB : 1 < B) (g : ℕ) : 0 ≤ scale B g := by
  unfold scale
  split
  · exact zero_le_one
  · apply div_nonneg <;> apply Real.log_nonneg <;> exact_mod_cast (show 1 ≤ _ by omega)

theorem scale_le_one {B g : ℕ} (hB : 1 < B) (h : g ≤ B) : scale B g ≤ 1 := by
  unfold scale
  split
  · exact le_rfl
  · apply (div_le_one (Real.log_pos (by exact_mod_cast hB))).mpr
    exact Real.log_le_log (by positivity) (by exact_mod_cast h)

private theorem digit_pos {h : ℕ} (hh : 0 < h) (d : ℤ) : 0 < digit h d :=
  Nat.div_pos (Nat.le_of_dvd hh (Nat.gcd_dvd_left _ _)) (Nat.gcd_pos_of_pos_left _ hh)

private theorem weight_bounds {B p : ℕ} (hB : 1 < B) (hp : p.Prime) (g : ℕ) (d : ℤ) :
    0 ≤ wt B p g d ∧ wt B p g d ≤ scale B g := by
  have ep := digit_pos (mod_pos hp g) d
  rw [scale_eq hp]
  refine ⟨div_nonneg (Real.log_nonneg ?_) (base_pos hB hp g).le, ?_⟩
  · exact_mod_cast ep
  · exact div_le_div_of_nonneg_right (Real.log_le_log (by positivity)
      (by exact_mod_cast (Nat.div_le_self (modl p g) ((modl p g).gcd d.natAbs)))) (base_pos hB hp g).le

omit [Fintype I] in
private theorem weight_cap {B p : ℕ} (hB : 1 < B) (hp : p.Prime)
    (g : ℕ) (M : I → I → ℤ) (r : ℕ) (hM : Factors M r)
    (n : ℕ) (f : Fin n → I) (ht : ∀ i j, i < j → (g : ℤ) ∣ M (f i) (f j)) :
    (∑ i, wt B p g (M (f i) (f i))) ≤ scale B g * r := by
  obtain ⟨K,hK,L,R,hr,hm⟩ := hM
  let _ : NeZero (modl p g) := ⟨(mod_pos hp g).ne'⟩
  have ht' (i j : Fin n) (h : i < j) :
      (↑(modl p g) : ℤ) ∣ ∑ k, L (f i) k * R k (f j) := by
    rw [← hm]
    have e := ht i j h
    by_cases hg : g = 0
    · simp [hg] at e
      rw [e]
      exact dvd_zero _
    · simpa [modl,hg] using e
  have prod_le : (∏ i, digit (modl p g) (M (f i) (f i))) ≤ modl p g ^ r := by
    simp_rw [hm,← hr]
    exact private_divisors (fun i k => L (f i) k) (fun k j => R k (f j)) ht'
  let D (i : Fin n) : ℝ := digit (modl p g) (M (f i) (f i))
  have hd (i : Fin n) : 0 < D i := by
    dsimp [D]
    exact_mod_cast digit_pos (mod_pos hp g) _
  have e : ∏ i, D i ≤ (modl p g : ℝ)^r := by
    dsimp [D]
    exact_mod_cast prod_le
  have le := Real.log_le_log (prod_pos fun i _ => hd i) e
  rw [Real.log_prod (fun i _ => (hd i).ne'),Real.log_pow] at le
  unfold wt
  rw [← sum_div,scale_eq hp, mul_comm (_ / _), ← mul_div_assoc]
  exact div_le_div_of_nonneg_right le (base_pos hB hp g).le

private theorem unbounded_digit {B p : ℕ} (hp : p.Prime) (hb : B < p)
    (d : ℤ) (hd : |d| ≤ (B : ℤ)) (h : wt B p 0 d < 1) : d = 0 := by
  by_contra ne
  have nd : ¬p ∣ d.natAbs := by
    intro dvd
    have le := Nat.le_of_dvd (Int.natAbs_pos.mpr ne) dvd
    have : d.natAbs ≤ B := by exact_mod_cast (show (d.natAbs : ℤ) ≤ B by simpa using hd)
    omega
  have cp := (hp.coprime_iff_not_dvd.mpr nd).gcd_eq_one
  simp [wt,base,digit,modl,cp,hp.log_pos.ne'] at h

private theorem digit_dvd {g : ℕ} (_hg : 0 < g) (d : ℤ) :
    (g : ℤ) ∣ ↑(digit g d) * d := by
  have dd : (↑(g.gcd d.natAbs) : ℤ) ∣ d := by
    have e : (↑(g.gcd d.natAbs) : ℤ) ∣ (d.natAbs : ℤ) := by
      exact_mod_cast Nat.gcd_dvd_right g d.natAbs
    simpa using e
  obtain ⟨b,hb⟩ := dd
  refine ⟨b,?_⟩
  have e : (↑(digit g d) : ℤ) * (g.gcd d.natAbs : ℤ) = g := by
    exact_mod_cast Nat.div_mul_cancel (Nat.gcd_dvd_left g d.natAbs)
  calc
    _ = (↑(digit g d) : ℤ) * ((g.gcd d.natAbs : ℤ) * b) := congrArg (_ * ·) hb
    _ = _ := by rw [← mul_assoc,e]

def allowed (M : I → I → ℤ) (g : ℕ) (x y : I) := (g : ℤ) ∣ M x y

/-- Integer factorization lengths and counts of entries surviving private
reduction. Every column may select its own factorization. -/
theorem multiplier (M : J → I → I → ℤ) (g r : J → ℕ) {B : ℕ}
    (size : Fintype.card I = B) (hB : 1 < B)
    (diag : ∀ j x, |M j x x| ≤ (B : ℤ)) (fac : ∀ j, Factors (M j) (r j))
    (room : (∑ j, scale B (g j) * r j) *
      ((B : ℝ) + ∑ j, scale B (g j) * arcs (allowed (M j) (g j))) < (B : ℝ)^2) :
    ∃ (x : I) (m : ℕ), 0 < m ∧ m < B ∧ ∀ j, (g j : ℤ) ∣ (m : ℤ)*M j x x := by
  obtain ⟨p,hBp,hp⟩ := Nat.exists_infinite_primes (B+1)
  let W (j : J) (x : I) := wt B p (g j) (M j x x)
  obtain ⟨x,hx⟩ := small_diagonal (fun j => allowed (M j) (g j)) W
    (fun j => scale B (g j)) (fun j => scale B (g j) * r j)
    (fun j => scale_nonneg hB (g j)) (fun j x => (weight_bounds hB hp _ _).1)
    (fun j x => (weight_bounds hB hp _ _).2)
    (fun j => weight_cap hB hp (g j) (M j) (r j) (fac j)) (by omega)
    (by rw [size]; exact room)
  have zero (j : J) (hj : g j = 0) : M j x x = 0 := by
    have he : W j x ≤ ∑ k, W k x := single_le_sum
      (f := fun k => W k x) (fun k _ => (weight_bounds hB hp _ _).1) (mem_univ j)
    have e := he.trans_lt hx
    unfold W at e
    rw [hj] at e
    exact unbounded_digit hp hBp _ (diag j x) e
  let q (j : J) := digit (modl p (g j)) (M j x x)
  have hq (j : J) : 0 < q j := digit_pos (mod_pos hp (g j)) _
  have em (j : J) : W j x = Real.log (q j) / Real.log B := by
    by_cases h : g j = 0
    · simp [W,q,wt,h,zero j h,modl,digit,hp.ne_zero]
    · simp [W,wt,q,base,h]
  let m := ∏ j, q j
  have hm : 0 < m := prod_pos fun j _ => hq j
  have hmB : m < B := by
    have logB : 0 < Real.log B := Real.log_pos (by exact_mod_cast hB)
    simp_rw [em] at hx
    rw [← sum_div,div_lt_one logB] at hx
    have e : Real.log (m : ℝ) < Real.log B := by
      rw [show (m : ℝ) = ∏ j, (q j : ℝ) by simp [m],Real.log_prod (fun j _ => by
        exact_mod_cast (hq j).ne')]
      exact hx
    exact_mod_cast (Real.log_lt_log_iff (by positivity) (by positivity)).mp e
  refine ⟨x,m,hm,hmB,?_⟩
  intro j
  by_cases h : g j = 0
  · simp [zero j h]
  have hv : (g j : ℤ) ∣ (q j : ℤ)*M j x x := by
    simpa [q,modl,h] using digit_dvd (Nat.pos_of_ne_zero h) (M j x x)
  have eq : (q j : ℤ) ∣ (m : ℤ) := by
    exact_mod_cast (dvd_prod_of_mem q (mem_univ j))
  exact hv.trans (mul_dvd_mul_right eq _)

end PrimeOrb.PrivateResidue
end
#print axioms PrimeOrb.PrivateResidue.multiplier
