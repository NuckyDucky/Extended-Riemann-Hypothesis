import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Data.Nat.Multiplicity
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Choose

namespace OrbTowers30
open Finset PowerSeries

variable {R A F : Type*} [CommRing R] [CommRing A] [CommRing F] [CharP F 2]

lemma evenFactor {i n : ℕ} (hi : i < n) :
    ((n+1+i : ℕ) : F) * (n.descFactorial (n-i) : F) = 0 := by
  have h : 2 ∣ (n+1+i) * n.descFactorial (n-i) := by
    rw [show n-i = n-i-1+1 by omega, Nat.descFactorial_succ,
        show n-(n-i-1) = i+1 by omega]
    by_cases h : 2 ∣ i+1
    · exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left h _) _
    by_cases hn : 2 ∣ n+1+i
    · exact dvd_mul_of_dvd_left hn _
    have : i+1 < n := by omega
    rw [show n-i-1 = n-i-2+1 by omega, Nat.descFactorial_succ,
        show n-(n-i-2) = i+2 by omega]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right
      (dvd_mul_of_dvd_left (by omega : 2 ∣ i+2) _) _) _
  rw [← Nat.cast_mul]
  exact (CharP.cast_eq_zero_iff F 2 _).mpr h

def scaled (b : ℕ → A) (n : ℕ) := 2^n * (n.factorial : A) * b n

def Recurrence (c b : ℕ → A) : Prop :=
  b 0 = 1 ∧ ∀ n : ℕ, 2 * ((n+1 : ℕ) : A) * b (n+1) =
    -∑ i ∈ range (n+1), ((n+1+i : ℕ) : A) * c (n+1-i) * b i

lemma step (c b : ℕ → A) (h : Recurrence c b) (n : ℕ) :
    scaled b (n+1) = -∑ i ∈ range (n+1),
      ((n+1+i : ℕ) : A) * (n.descFactorial (n-i) : A) *
      (2^(n-i) * c (n-i+1)) * scaled b i := by
  unfold scaled
  rw [Nat.factorial_succ, Nat.cast_mul, pow_succ]
  calc
    _ = 2^n * (n.factorial : A) * (2 * ((n+1 : ℕ) : A) * b (n+1)) := by ring
    _ = _ := by
      rw [h.2 n, mul_neg, mul_sum]
      congr 1
      apply sum_congr rfl
      intro i hi
      have hle : i ≤ n := by simpa using hi
      have hf := Nat.factorial_mul_descFactorial (Nat.sub_le n i)
      rw [Nat.sub_sub_self hle] at hf
      rw [← hf, Nat.cast_mul, show n+1-i = n-i+1 by omega]
      conv_lhs => lhs; lhs; rw [← Nat.sub_add_cancel hle, pow_add]
      ring


lemma oddCast {n : ℕ} (h : ¬ 2 ∣ n) : (n : F) = 1 := by
  have h2 : (↑(n-1) : F) = 0 := (CharP.cast_eq_zero_iff F 2 _).mpr (by omega)
  calc
    _ = (((n-1)+1 : ℕ) : F) := by rw [Nat.sub_add_cancel (by omega : 1 ≤ n)]
    _ = 1 := by rw [Nat.cast_add, h2, zero_add, Nat.cast_one]

theorem scaled_lift (f : R →+* A) (g : R →+* F) (q : ℕ → R)
    (c b : ℕ → A) (hc : ∀ i, f (q i) = 2^i * c (i+1)) (h : Recurrence c b)
    (m : ℕ) : ∃ t : R, f t = scaled b m ∧ g t = g (q 0) ^ m := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    cases m with
    | zero => exact ⟨1, by simp [scaled, h.1], by simp⟩
    | succ n =>
      choose! t ht hg using ih
      refine ⟨-∑ i ∈ range (n+1), ((n+1+i : ℕ) : R) * (n.descFactorial (n-i) : R) *
        q (n-i) * t i, ?_, ?_⟩
      · rw [step c b h, map_neg, map_sum]
        congr 1
        apply sum_congr rfl
        intro i hi
        simp only [map_mul, map_natCast, hc, ht i (mem_range.mp hi)]
      · rw [map_neg, map_sum, sum_range_succ]
        rw [sum_eq_zero (fun i hi => by
          simp only [map_mul, map_natCast, evenFactor (mem_range.mp hi), zero_mul])]
        simp only [zero_add, map_mul, map_natCast, Nat.sub_self, Nat.descFactorial_zero,
          Nat.cast_one, mul_one, oddCast (by omega : ¬ 2 ∣ n+1+n), one_mul,
          hg n (Nat.lt_succ_self n), pow_succ']
        apply neg_eq_of_add_eq_zero_left
        rw [← two_mul, show (2 : F) = 0 by simpa using (CharP.cast_eq_zero F 2), zero_mul]

def d (m : ℕ) := 2*m-1-(Nat.digits 2 m).sum

lemma legendre (m : ℕ) (hm : 1 ≤ m) :
    d m = m-1 + multiplicity 2 m.factorial := by
  have h := Nat.prime_two.sub_one_mul_multiplicity_factorial (n := m)
  have := Nat.digit_sum_le 2 m
  unfold d
  omega

lemma gcd_specialization (D : ℕ) (hD : D ≠ 0) (N : ℤ) (q : ℚ)
    (hq : q = N / (D : ℚ)) :
    q.den ∣ D ∧ D / q.den = D.gcd N.natAbs := by
  obtain ⟨k,hk,hd⟩ := Rat.num_den_mk (q := q) (d := (D : ℤ)) (n := N)
    (by exact_mod_cast hD) (by simpa [Rat.divInt_eq_div] using hq)
  have he := congrArg Int.natAbs hd
  simp only [Int.natAbs_natCast, Int.natAbs_mul] at he
  rw [hk, Int.natAbs_mul, he, Nat.gcd_mul_left, q.reduced.symm.gcd_eq_one,
    mul_one, Nat.mul_div_cancel _ q.den_pos]
  exact ⟨dvd_mul_left _ _, rfl⟩


lemma euler (B : A⟦X⟧) (i : ℕ) :
    coeff i (X * derivative B) = (i : A) * coeff i B := by
  cases i with
  | zero => simp [coeff_zero_eq_constantCoeff]
  | succ k =>
    rw [← pow_one (X : A⟦X⟧), coeff_X_pow_mul, coeff_derivative, Nat.cast_succ, mul_comm]

lemma convolution (B Q : A⟦X⟧) (n : ℕ) :
    coeff n (B * Q) = ∑ i ∈ range (n+1), coeff i B * coeff (n-i) Q := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => coeff i B * coeff j Q)]

lemma root_recurrence (B Q : A⟦X⟧) (h0 : coeff 0 B = 1)
    (hr : (1 + X * Q) * (B * B) = 1) :
    Recurrence (fun j => coeff (j-1) Q) (fun j => coeff j B) := by
  refine ⟨h0, fun n => ?_⟩
  have hd := congrArg (derivative (R := A)) hr
  simp only [Derivation.leibniz, map_add, derivative_one, derivative_X, smul_eq_mul] at hd
  have he : derivative B + derivative B =
      -(B * (Q + X * derivative Q) + (X * derivative B) * Q + (X * derivative B) * Q) := by
    apply eq_neg_of_add_eq_zero_left
    calc
      _ = ((1 + X * Q) * (B * B)) *
        (derivative B + derivative B +
        (B * (Q + X * derivative Q) + (X * derivative B) * Q + (X * derivative B) * Q)) :=
        by rw [hr, one_mul]
      _ = 0 := by
        have hh := congrArg (fun z => (1 + X * Q) * B * z) hd
        rw [mul_zero] at hh
        convert hh using 1
        ring
  have hh := congrArg (coeff n) he
  simp only [map_neg, map_add, convolution B, convolution (X * derivative B), coeff_derivative, euler, ← sum_add_distrib] at hh
  rw [show 2 * ((n+1 : ℕ) : A) * coeff (n+1) B =
      coeff (n+1) B * (↑n + 1) + coeff (n+1) B * (↑n + 1) by rw [Nat.cast_add, Nat.cast_one]; ring,
      hh]
  congr 1
  apply sum_congr rfl
  intro i hi
  have hle : i ≤ n := by simpa using hi
  dsimp only
  rw [show n+1-i-1 = n-i by omega, Nat.cast_add, Nat.cast_add, Nat.cast_one, Nat.cast_sub hle]
  ring

lemma odd_factorial (m : ℕ) :
    ∃ u : ℕ, ¬ 2 ∣ u ∧ m.factorial = 2^multiplicity 2 m.factorial * u := by
  obtain ⟨u,hu⟩ := pow_multiplicity_dvd 2 m.factorial
  refine ⟨u, fun h => ?_, hu⟩
  have hf : FiniteMultiplicity 2 m.factorial :=
    Nat.finiteMultiplicity_iff.mpr ⟨by decide, Nat.factorial_pos m⟩
  apply hf.not_pow_dvd_of_multiplicity_lt (Nat.lt_succ_self _)
  rw [pow_succ]
  exact dvd_trans (mul_dvd_mul_left _ h) (dvd_of_eq hu.symm)

noncomputable def gamma (B : A⟦X⟧) (m : ℕ) := 2 * coeff m B

/-- Inverse square root channel. R maps into the ambient ring A and reduces to F.
Odd natural numbers are units in R. The series Q has entries c₁,c₂,... . -/
theorem channel (f : R →+* A) (g : R →+* F)
    (units : ∀ u : ℕ, ¬ 2 ∣ u → IsUnit (u : R))
    (B Q : A⟦X⟧) (h0 : coeff 0 B = 1) (hr : (1 + X * Q) * (B * B) = 1)
    (q : ℕ → R) (hq : ∀ i, f (q i) = 2^i * coeff i Q) (m : ℕ) (hm : 1 ≤ m) :
    ∃ t : R, f t = 2^d m * gamma B m ∧ g t = g (q 0)^m := by
  obtain ⟨t,ht,hred⟩ := scaled_lift f g q _ _ (fun i => by simpa using hq i)
    (root_recurrence B Q h0 hr) m
  obtain ⟨u,hu,hfac⟩ := odd_factorial m
  obtain ⟨v,hv⟩ := (units u hu).exists_right_inv
  have hgv := congrArg g hv
  rw [map_mul, map_natCast, oddCast hu, one_mul, map_one] at hgv
  have hfv := congrArg f hv
  rw [map_mul, map_natCast, map_one] at hfv
  refine ⟨t*v, ?_, by rw [map_mul,hred,hgv,mul_one]⟩
  rw [map_mul, ht, scaled, hfac, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, gamma,
      legendre m hm, pow_add]
  calc
    _ = 2^m * 2^multiplicity 2 m.factorial * coeff m B * ((u : A) * f v) := by ring
    _ = _ := by
      rw [hfv, mul_one]
      conv_lhs => lhs; lhs; rw [← Nat.sub_add_cancel hm, pow_succ]
      ring

#print axioms channel
#print axioms gcd_specialization


abbrev ZP := Polynomial ℤ
abbrev QP := Polynomial ℚ
abbrev FP := Polynomial (ZMod 2)
noncomputable def incl : ZP →+* QP := Polynomial.mapRingHom (Int.castRingHom ℚ)
noncomputable def red : ZP →+* FP := Polynomial.mapRingHom (Int.castRingHom (ZMod 2))

structure LeastDen (x : QP) (D : ℕ) (N : ZP) : Prop where
  pos : 0 < D
  clears : incl N = (D : QP) * x
  least : ∀ k : ℕ, 0 < k → ∀ P : ZP, incl P = (k : QP) * x → D ≤ k

lemma LeastDen.dvd {x : QP} {D : ℕ} {N : ZP} (h : LeastDen x D N)
    (k : ℕ) (P : ZP) (hP : incl P = (k : QP) * x) : D ∣ k := by
  apply Nat.dvd_of_mod_eq_zero
  by_contra hn
  apply (Nat.mod_lt k h.pos).not_ge
  apply h.least _ (Nat.pos_of_ne_zero hn) (P - ((k/D : ℕ) : ZP) * N)
  rw [map_sub, map_mul, map_natCast, hP, h.clears, Nat.mod_eq_sub_mul_div,
      Nat.cast_sub (Nat.mul_div_le k D), Nat.cast_mul]
  ring

lemma mult_odd (a u : ℕ) (ha : 0 < a) (hu : ¬ 2 ∣ u) :
    multiplicity 2 (a*u) = multiplicity 2 a := by
  have hfin : FiniteMultiplicity 2 (a*u) :=
    Nat.finiteMultiplicity_iff.mpr ⟨by decide, Nat.mul_pos ha (by omega)⟩
  rw [multiplicity_mul Nat.prime_two.prime hfin, multiplicity_eq_zero_of_not_dvd hu,
      add_zero]

lemma denominator {x : QP} {D : ℕ} {N : ZP} (h : LeastDen x D N)
    (m e u : ℕ) (hu : ¬ 2 ∣ u) (W : ZP)
    (hw : incl W = (u : QP) * (2^e * x)) (hr : red W = Polynomial.X^m) :
    multiplicity 2 D = e ∧ red N = Polynomial.X^m := by
  have hw' : incl W = ((2^e * u : ℕ) : QP) * x := by
    rw [hw, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    ring
  obtain ⟨k,hk⟩ := h.dvd _ _ hw'
  have he : W = (k : ZP)*N := by
    apply Polynomial.map_injective (Int.castRingHom ℚ) (by exact Int.cast_injective)
    change incl W = incl _
    rw [hw', hk, map_mul, map_natCast, h.clears, Nat.cast_mul]
    ring
  rw [he, map_mul, map_natCast] at hr
  have hko : ¬ 2 ∣ k := by
    intro hd
    rw [(CharP.cast_eq_zero_iff FP 2 k).mpr hd, zero_mul] at hr
    have hh := congrArg (Polynomial.eval (1 : ZMod 2)) hr
    simp at hh
  rw [oddCast hko, one_mul] at hr
  refine ⟨?_,hr⟩
  rw [← mult_odd D k h.pos hko, ← hk, mult_odd _ _ (by positivity) hu,
      multiplicity_pow_self_of_prime Nat.prime_two.prime]


lemma eval_map_one {S : Type*} [CommRing S] (N : ZP) :
    Polynomial.eval 1 (N.map (Int.castRingHom S)) = (↑(N.eval 1 : ℤ) : S) := by
  rw [Polynomial.eval_map]
  simp

lemma specialize {x : QP} {D : ℕ} {N : ZP} (h : LeastDen x D N)
    (m : ℕ) (hr : red N = Polynomial.X^m) :
    (x.eval 1).den ∣ D ∧ D / (x.eval 1).den = D.gcd (N.eval 1).natAbs ∧
    multiplicity 2 (x.eval 1).den = multiplicity 2 D := by
  have hx := congrArg (Polynomial.evalRingHom (1 : ℚ)) h.clears
  rw [map_mul, map_natCast] at hx
  change Polynomial.eval 1 (N.map (Int.castRingHom ℚ)) = (D : ℚ) * x.eval 1 at hx
  rw [eval_map_one] at hx
  have he : x.eval 1 = (↑(N.eval 1 : ℤ) : ℚ) / (D : ℚ) :=
    (eq_div_iff (by exact_mod_cast h.pos.ne')).mpr (by rw [mul_comm, ← hx])
  obtain ⟨h1,h2⟩ := gcd_specialization D h.pos.ne' _ _ he
  refine ⟨h1,h2,?_⟩
  have ho : ¬ 2 ∣ D / (x.eval 1).den := by
    rw [h2]
    intro hb
    have hb' := dvd_trans hb (Nat.gcd_dvd_right D (N.eval 1).natAbs)
    obtain ⟨t,ht⟩ := Int.natCast_dvd.mpr hb'
    have hh := congrArg (Polynomial.eval (1 : ZMod 2)) hr
    change Polynomial.eval 1 (N.map (Int.castRingHom (ZMod 2))) = _ at hh
    rw [eval_map_one, ht, Int.cast_mul, Int.cast_natCast, CharP.cast_eq_zero (ZMod 2) 2] at hh
    simp at hh
  have hm := mult_odd _ _ (x.eval 1).den_pos ho
  rw [Nat.mul_div_cancel' h1] at hm
  exact hm.symm

/-- Odd-denominator rationals with their mod-two residues, as a graph. -/
def Good (z : QP × FP) := ∃ u : ℕ, ¬ 2 ∣ u ∧ ∃ W : ZP,
  incl W = (u : QP) * z.1 ∧ red W = z.2

noncomputable def graph : Subring (QP × FP) where
  carrier := { z | Good z }
  zero_mem' := ⟨1, by decide, 0, by simp, by simp⟩
  one_mem' := ⟨1, by decide, 1, by simp, by simp⟩
  neg_mem' := by
    rintro a ⟨u,hu,W,hw,hr⟩
    exact ⟨u,hu,-W, by simp [hw], by simp [hr]⟩
  add_mem' := by
    rintro a b ⟨u,hu,W,hw,hr⟩ ⟨v,hv,Y,hy,hs⟩
    refine ⟨u*v, fun h => (Nat.prime_two.dvd_mul.mp h).elim hu hv,
      (v : ZP)*W + (u : ZP)*Y, ?_, ?_⟩
    · simp only [map_add,map_mul,map_natCast,hw,hy,Nat.cast_mul,Prod.fst_add]
      ring
    · simp only [map_add,map_mul,map_natCast,hr,hs,oddCast hu,oddCast hv,one_mul,Prod.snd_add]
  mul_mem' := by
    rintro a b ⟨u,hu,W,hw,hr⟩ ⟨v,hv,Y,hy,hs⟩
    refine ⟨u*v, fun h => (Nat.prime_two.dvd_mul.mp h).elim hu hv, W*Y, ?_, ?_⟩
    · simp only [map_mul,hw,hy,Nat.cast_mul,Prod.fst_mul]
      ring
    · simp [hr,hs]

noncomputable def first : graph →+* QP := (RingHom.fst QP FP).comp graph.subtype
noncomputable def second : graph →+* FP := (RingHom.snd QP FP).comp graph.subtype

lemma graph_units (u : ℕ) (hu : ¬ 2 ∣ u) : IsUnit (u : graph) := by
  have hz : (u : ℚ) ≠ 0 := by exact_mod_cast (by omega : u ≠ 0)
  have hv : (u : QP) * Polynomial.C (u : ℚ)⁻¹ = 1 := by
    rw [← map_natCast (Polynomial.C : ℚ →+* QP) u, ← map_mul, mul_inv_cancel₀ hz, map_one]
  let v : graph := ⟨(Polynomial.C (u : ℚ)⁻¹,1), u, hu, 1, by rw [map_one]; exact hv.symm,
    by rw [map_one]⟩
  refine isUnit_iff_exists_inv.mpr ⟨v,?_⟩
  apply Subtype.ext
  apply Prod.ext
  · change first ((u : graph) * v) = first 1
    rw [map_mul,map_natCast,map_one]
    exact hv
  · change second ((u : graph) * v) = second 1
    rw [map_mul,map_natCast,oddCast hu,map_one,one_mul]
    rfl

def OddIntegral (x : QP) := ∃ u : ℕ, ¬ 2 ∣ u ∧ ∃ W : ZP, incl W = (u : QP) * x

theorem main_denominators (B Q : QP⟦X⟧) (h0 : coeff 0 B = 1)
    (hr : (1 + X * Q) * (B * B) = 1)
    (h1 : 3 * coeff 0 Q = -(Polynomial.X + 2))
    (hb : ∀ i : ℕ, OddIntegral (2^i * coeff i Q))
    (m D : ℕ) (N : ZP) (hm : 1 ≤ m) (hD : LeastDen (gamma B m) D N) :
    let q := (gamma B m).eval 1
    q.den ∣ D ∧ D / q.den = D.gcd (N.eval 1).natAbs ∧
    multiplicity 2 D = d m ∧ multiplicity 2 q.den = d m ∧ red N = Polynomial.X^m := by
  have hl : ∀ i : ℕ, ∃ z : graph, first z = 2^i * coeff i Q ∧
      (i = 0 → second z = Polynomial.X) := by
    intro i
    by_cases hi : i = 0
    · subst i
      let W : ZP := -(Polynomial.X + 2)
      have hiw : incl W = (↑(3 : ℕ) : QP) * coeff 0 Q := by
        rw [show (↑(3 : ℕ) : QP) = 3 by simp, h1]
        change Polynomial.map (Int.castRingHom ℚ) (-(Polynomial.X + 2)) = _
        rw [Polynomial.map_neg, Polynomial.map_add, Polynomial.map_X]
        change -(Polynomial.X + incl 2) = _
        rw [map_ofNat]
      have hw : red W = Polynomial.X := by
        change Polynomial.map (Int.castRingHom (ZMod 2)) (-(Polynomial.X + 2)) = _
        rw [Polynomial.map_neg, Polynomial.map_add, Polynomial.map_X]
        change -(Polynomial.X + red 2) = _
        rw [map_ofNat, show (2 : FP) = 0 by simpa using CharP.cast_eq_zero FP 2, add_zero]
        apply neg_eq_of_add_eq_zero_left
        rw [← two_mul, show (2 : FP) = 0 by simpa using CharP.cast_eq_zero FP 2, zero_mul]
      refine ⟨⟨(coeff 0 Q, Polynomial.X), 3, by decide, W, hiw, hw⟩, ?_, fun _ => rfl⟩
      rw [pow_zero,one_mul]
      rfl
    · obtain ⟨u,hu,W,hw⟩ := hb i
      exact ⟨⟨(_, red W), u,hu,W,hw,rfl⟩, rfl, fun h => (hi h).elim⟩
  choose q hq hq0 using hl
  obtain ⟨t,ht,ht'⟩ := channel first second graph_units B Q h0 hr q hq m hm
  rw [hq0 0 rfl] at ht'
  obtain ⟨u,hu,W,hw,hw'⟩ := (show Good t.val from t.property)
  change incl W = (u : QP) * first t at hw
  change red W = second t at hw'
  rw [ht] at hw
  rw [ht'] at hw'
  obtain ⟨hd,hn⟩ := denominator hD m (d m) u hu W hw hw'
  obtain ⟨ha,hb',hc⟩ := specialize hD m hn
  exact ⟨ha,hb',hd,hc.trans hd,hn⟩

#print axioms main_denominators

/-- Specialization of the inverse square root is forced by the specialized C-series. -/
theorem root_specialization {B Q : QP⟦X⟧} (h0 : coeff 0 B = 1)
    (hr : (1 + X * Q) * (B * B) = 1)
    {T U : ℚ⟦X⟧} (ht : coeff 0 T = 1) (hu : (1 + X * U) * (T * T) = 1)
    (hQ : ∀ j, (coeff j Q).eval 1 = coeff j U) (m : ℕ) :
    (gamma B m).eval 1 = gamma T m := by
  let ev := Polynomial.evalRingHom (1 : ℚ)
  have he : ∀ n, ev (coeff n B) = coeff n T := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      cases n with
      | zero => rw [h0, ht, map_one]
      | succ k =>
        have hb := congrArg ev ((root_recurrence B Q h0 hr).2 k)
        have hT := (root_recurrence T U ht hu).2 k
        simp only [map_mul,map_neg,map_sum,map_natCast,map_ofNat] at hb
        apply mul_left_cancel₀ (show (2 : ℚ) * ((k+1 : ℕ) : ℚ) ≠ 0 by positivity)
        rw [hb, hT]
        congr 1
        apply sum_congr rfl
        intro i hi
        rw [ih i (mem_range.mp hi)]
        exact congrArg (fun z => ((k+1+i : ℕ) : ℚ) * z * coeff i T) (hQ _)
  change ev (2 * coeff m B) = 2 * coeff m T
  rw [map_mul, map_ofNat, he]

#print axioms root_specialization

theorem gamma_recurrence (B Q : A⟦X⟧) (h0 : coeff 0 B = 1)
    (hr : (1 + X * Q) * (B * B) = 1) (n : ℕ) :
    2 * ((n+1 : ℕ) : A) * gamma B (n+1) =
      -∑ i ∈ range (n+1), ((n+1+i : ℕ) : A) * coeff (n+1-i-1) Q * gamma B i := by
  have hh := (root_recurrence B Q h0 hr).2 n
  unfold gamma
  rw [mul_left_comm _ (2 : A) (coeff (n+1) B), hh, mul_neg, mul_sum]
  congr 1
  apply sum_congr rfl
  intro i _
  ring

#print axioms gamma_recurrence

theorem channel_exact [IsDomain F] (f : R →+* A) (hf : Function.Injective f) (g : R →+* F)
    (units : ∀ u : ℕ, ¬ 2 ∣ u → IsUnit (u : R))
    (B Q : A⟦X⟧) (h0 : coeff 0 B = 1) (hr : (1 + X * Q) * (B * B) = 1)
    (q : ℕ → R) (hq : ∀ i, f (q i) = 2^i * coeff i Q) (hn : g (q 0) ≠ 0)
    (m : ℕ) (hm : 1 ≤ m) :
    (∃ t : R, f t = 2^d m * gamma B m ∧ g t = g (q 0)^m ∧ g t ≠ 0) ∧
      ¬ ∃ y : R, f (2*y) = 2^d m * gamma B m := by
  obtain ⟨t,ht,hg⟩ := channel f g units B Q h0 hr q hq m hm
  have hne : g t ≠ 0 := by rw [hg]; exact pow_ne_zero m hn
  refine ⟨⟨t,ht,hg,hne⟩, ?_⟩
  rintro ⟨y,hy⟩
  apply hne
  rw [hf (ht.trans hy.symm),map_mul,map_ofNat,show (2 : F) = 0 by
    simpa using CharP.cast_eq_zero F 2,zero_mul]

#print axioms channel_exact
end OrbTowers30

