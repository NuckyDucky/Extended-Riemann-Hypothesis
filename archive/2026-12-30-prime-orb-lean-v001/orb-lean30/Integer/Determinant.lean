import PrimeOrbRectangle29
import Mathlib.LinearAlgebra.Matrix.Rank
import PrimeOrbRounding29
import PrimeOrbNear29
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic
noncomputable section
namespace Orb30
open MvPolynomial Finset
open scoped Classical
set_option maxHeartbeats 900000
variable {I J : Type}
abbrev Series (J : Type) := Polynomial (MvPolynomial J ℝ)

/-- A finite sum of single terms of total absolute mass at most b. -/
inductive Cost : Series J → ℝ → Prop
| atom (n : ℕ) (e : J →₀ ℕ) (a : ℝ) :
    Cost (Polynomial.monomial n (monomial e a)) |a|
| add {p q : Series J} {a b} : Cost p a → Cost q b → Cost (p+q) (a+b)
| mono {p : Series J} {a b} : Cost p a → a ≤ b → Cost p b

namespace Cost
variable {p q : Series J} {a b : ℝ}
theorem nn (h : Cost p a) : 0 ≤ a := by
  induction h with
  | atom => exact abs_nonneg _
  | add _ _ i j => exact add_nonneg i j
  | mono _ le i => exact i.trans le

theorem mul (hp : Cost p a) (hq : Cost q b) : Cost (p*q) (a*b) := by
  induction hp with
  | add _ _ i j => rw [add_mul, add_mul]; exact i.add j
  | mono _ h i => exact i.mono (mul_le_mul_of_nonneg_right h hq.nn)
  | atom n e x =>
    induction hq with
    | add _ _ i j => rw [mul_add, mul_add]; exact i.add j
    | mono _ h i => exact i.mono (mul_le_mul_of_nonneg_left h (abs_nonneg _))
    | atom m f y =>
      rw [Polynomial.monomial_mul_monomial, monomial_mul_monomial, ← abs_mul]
      exact atom _ _ _

theorem zero : Cost (0 : Series J) 0 := by simpa using atom 0 (0 : J →₀ ℕ) 0
theorem one : Cost (1 : Series J) 1 := by
  simpa [← C_apply] using atom 0 (0 : J →₀ ℕ) 1
theorem power (hp : Cost p a) (n : ℕ) : Cost (p^n) (a^n) := by
  induction n with
  | zero => simpa using (one (J:=J))
  | succ n i => rw [pow_succ, pow_succ]; exact i.mul hp

theorem sum {T : Type} (s : Finset T) (f : T → Series J) (g : T → ℝ)
    (h : ∀ i ∈ s, Cost (f i) (g i)) : Cost (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  induction s using Finset.induction_on with
  | empty => simpa using (zero (J:=J))
  | @insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h j (by simp [hj]))

theorem tail (hp : Cost p a) (e : J →₀ ℕ) (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (k : ℕ) (s : Finset ℕ) (hs : ∀ i ∈ s, k ≤ i) :
    |∑ i ∈ s, AddMonoidAlgebra.coeff (p.coeff i) e * t^i| ≤ a * t^k := by
  induction hp with
  | mono _ h i => exact i.trans (mul_le_mul_of_nonneg_right h (by positivity))
  | add _ _ i j =>
    simp only [Polynomial.coeff_add, MvPolynomial.coeff_add, add_mul, sum_add_distrib]
    exact (abs_add_le _ _).trans (add_le_add i j)
  | atom n f x =>
    by_cases hn : n ∈ s
    · rw [sum_eq_single_of_mem n hn, Polynomial.coeff_monomial, Finsupp.single_eq_same,
        coeff_monomial, abs_mul, abs_of_nonneg (show 0 ≤ t^n by positivity)]
      · exact mul_le_mul (by split <;> simp) (pow_le_pow_of_le_one ht ht' (hs n hn))
          (by positivity) (abs_nonneg _)
      · intro j _ h
        simp [Polynomial.coeff_monomial, h, Ne.symm h]
    · rw [sum_eq_zero fun j hj => by
        have h : j ≠ n := by rintro rfl; contradiction
        simp [Polynomial.coeff_monomial, h, Ne.symm h]]
      simp only [abs_zero]
      positivity
end Cost

def mass (P : MvPolynomial I ℤ) := ∑ e ∈ P.support, |(AddMonoidAlgebra.coeff P e : ℝ)|

theorem substitution (P : MvPolynomial I ℤ) (f : I → Series J)
    {B : ℝ} (hB : 1 ≤ B) (hf : ∀ i, Cost (f i) B) :
    Cost (eval₂Hom (Int.castRingHom _) f P) (mass P * B ^ P.totalDegree) := by
  conv_lhs => rw [P.as_sum, map_sum]
  unfold mass
  rw [sum_mul]
  apply Cost.sum
  intro e he
  rw [eval₂Hom_monomial]
  have h : Cost ((Int.castRingHom (Series J)) (AddMonoidAlgebra.coeff P e)) |(AddMonoidAlgebra.coeff P e : ℝ)| := by
    simpa [← C_apply, Polynomial.monomial_zero_left] using
      Cost.atom 0 (0 : J →₀ ℕ) (AddMonoidAlgebra.coeff P e : ℝ)
  have hp (s : Finset I) : Cost (∏ i ∈ s, f i ^ e i) (B ^ ∑ i ∈ s, e i) := by
    induction s using Finset.induction_on with
    | empty => simpa using (Cost.one (J:=J))
    | @insert i s hi ih =>
      rw [prod_insert hi, sum_insert hi, pow_add]
      exact ((hf i).power _).mul ih
  exact (h.mul (hp e.support)).mono
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB (le_totalDegree he)) (abs_nonneg _))

theorem small (p : Series J) {a t : ℝ} {k : ℕ} (hp : Cost p a)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (h : a*t^k < 1)
    (hz : ∀ i < k, p.coeff i = 0) (e : J →₀ ℕ) :
    |AddMonoidAlgebra.coeff (p.eval (C t)) e| < 1 := by
  rw [Polynomial.eval_eq_sum_range, coeff_sum]
  simp_rw [← map_pow, mul_comm _ (C _), coeff_C_mul, mul_comm (t^_) ]
  let s := range (p.natDegree + 1)
  rw [← sum_filter_of_ne (p := fun i => k ≤ i) (s := s) (by
    intro i _ hi
    by_contra! hk
    simp [hz i hk] at hi)]
  exact (hp.tail e t ht ht' k _ (fun _ hi => (mem_filter.mp hi).2)).trans_lt h

variable {K : Type} [Fintype K] [Fintype J]
def along (W : K → I → ℤ) (P : MvPolynomial I ℤ) (k : ℕ) : Prop :=
  ∀ (c : K → ℝ) (v : I → ℝ) (n : ℕ), n < k →
    (eval₂Hom (Int.castRingHom (Polynomial ℝ))
      (fun i => Polynomial.C (∑ j, c j * W j i) + Polynomial.C (v i) * Polynomial.X) P).coeff n = 0

def form {R : Type} [CommRing R] (x : J → R) : MvPolynomial J R :=
  ∑ j, C (x j) * X j

def pencil (u v : J → ℝ) : Series J :=
  Polynomial.C (form u) + Polynomial.C (form v) * Polynomial.X

theorem price (u v : J → ℝ) {S : ℝ} (hu : ∀ j, |u j| ≤ S) (hv : ∀ j, |v j| ≤ 1) :
    Cost (pencil u v) (Fintype.card J * (S + 1)) := by
  have aux (x : J → ℝ) (n : ℕ) (b : ℝ) (hx : ∀ j, |x j| ≤ b) :
      Cost (Polynomial.C (form x) * Polynomial.X^n) (Fintype.card J * b) := by
    unfold form
    rw [map_sum, sum_mul]
    simpa only [sum_const,card_univ,nsmul_eq_mul] using
      Cost.sum univ (fun j => Polynomial.C (C (x j) * X j) * Polynomial.X^n)
        (fun _ => b) (fun j _ => by
          rw [Polynomial.C_mul_X_pow_eq_monomial, C_mul_X_eq_monomial]
          exact (Cost.atom _ _ _).mono (hx j))
  rw [mul_add]
  simpa [pencil] using (aux u 0 S hu).add (aux v 1 1 hv)

theorem low (W : K → I → ℤ) (P : MvPolynomial I ℤ) {k : ℕ} (h : along W P k)
    (c : J → K → ℝ) (v : I → J → ℝ) (n : ℕ) (hn : n < k) :
    (eval₂Hom (Int.castRingHom (Series J))
      (fun i => pencil (fun j => ∑ l, c j l * W l i) (v i)) P).coeff n = 0 := by
  apply MvPolynomial.funext
  intro x
  rw [map_zero, ← Polynomial.coeff_map]
  change (Polynomial.mapRingHom (eval x) _).coeff n = _
  rw [map_eval₂Hom]
  have hu (i : I) : eval x (form (fun j => ∑ l, c j l * W l i)) =
      ∑ l, (∑ j, c j l * x j) * W l i := by
    simp only [form, map_sum, map_mul, eval_C, eval_X, sum_mul]
    rw [sum_comm]
    simp_rw [mul_right_comm (c _ _) (↑(W _ _)) _]
  convert h (fun l => ∑ j, c j l * x j) (fun i => eval x (form (v i))) n hn using 3
  apply eval₂Hom_congr
  · exact Subsingleton.elim _ _
  · funext i
    simp [pencil,hu]
  · rfl

theorem specialize (P : MvPolynomial I ℤ) (Y : J → I → ℤ)
    (u v : I → J → ℝ) (t : ℝ) (he : ∀ i j, u i j + v i j*t = Y j i) :
    (eval₂Hom (Int.castRingHom (Series J)) (fun i => pencil (u i) (v i)) P).eval (C t) =
      MvPolynomial.map (Int.castRingHom ℝ)
        (eval₂Hom (Int.castRingHom (MvPolynomial J ℤ)) (fun i => form (fun j => Y j i)) P) := by
  change Polynomial.evalRingHom (C t) _ = _
  rw [map_eval₂Hom,map_eval₂Hom]
  apply eval₂Hom_congr
  · exact Subsingleton.elim _ _
  · funext i
    simp only [pencil, Polynomial.coe_evalRingHom,Polynomial.eval_add,Polynomial.eval_mul,
      Polynomial.eval_C,Polynomial.eval_X, form, map_sum, map_mul, map_C, map_X, Int.coe_castRingHom,
      sum_mul, ← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    rw [← he, map_add, map_mul]
    ring
  · rfl


open PrimeOrb.IntegerWalk
variable [Fintype I] {m k : ℕ} {S : ℝ}
def box (W : K → I → ℤ) (m : ℕ) : Set (I → ℝ) :=
  {x | ∃ Y : I → ℤ, ∃ c : K → ℝ, lift Y = x ∧ (∀ j, |c j| ≤ 1) ∧
    ∀ i, |(Y i : ℝ) - ∑ j, c j * W j i| ≤ 3 / m}

theorem bounded (W : K → I → ℤ) (hm : 0 < m) :
    Near W m = Submodule.span ℝ (box W m) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨Y,c,rfl,h⟩
    let b := fun j => ⌊c j⌋
    let Z : I → ℤ := fun i => Y i - ∑ j, b j * W j i
    have hz : lift Z ∈ box W m := by
      refine ⟨Z,fun j => c j - b j,rfl,fun j => ?_,fun i => ?_⟩
      · rw [abs_le]; dsimp only [b]
        constructor <;> linarith [Int.floor_le (c j),Int.lt_floor_add_one (c j)]
      · simp only [Z,Int.cast_sub,Int.cast_sum,Int.cast_mul,sub_mul,sum_sub_distrib]
        rw [sub_sub_sub_cancel_right]
        exact h i
    have col (j : K) : lift (W j) ∈ box W m := by
      refine ⟨W j,fun l => if l = j then 1 else 0,rfl,?_,?_⟩
      · intro l; by_cases H : l = j <;> simp [H]
      · intro i; simp; positivity
    have eq : lift Y = lift Z + ∑ j, (b j : ℝ) • lift (W j) := by
      funext i
      simp [lift,Z,sum_apply]
    rw [eq]
    exact Submodule.add_mem _ (Submodule.subset_span hz)
      (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span (col j)))
  · apply Submodule.span_mono
    rintro _ ⟨Y,c,rfl,_,h⟩
    exact ⟨Y,c,rfl,h⟩

theorem row (W : K → I → ℤ) (hs : ∀ i, ∑ j, |(W j i : ℝ)| ≤ S)
    (c : K → ℝ) (hc : ∀ j, |c j| ≤ 1) (i : I) :
    |∑ l, c l * W l i| ≤ S := by
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum ?_).trans (hs i))
  intro j _
  rw [abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (hc j)

theorem bound_height (W : K → I → ℤ) (hs : ∀ i, ∑ j, |(W j i : ℝ)| ≤ S)
    {x : I → ℝ} (hx : x ∈ box W m) (i : I) : |x i| ≤ S + 3/m := by
  obtain ⟨Y,c,rfl,hc,h⟩ := hx
  unfold lift
  rw [abs_le]
  constructor <;> linarith [(abs_le.mp (row W hs c hc i)),abs_le.mp (h i)]

theorem on_family (W : K → I → ℤ) (hs : ∀ i, ∑ j, |(W j i : ℝ)| ≤ S)
    (hm : 3 ≤ m) (P : MvPolynomial I ℤ) (h : along W P k)
    (hB : 1 ≤ Fintype.card I * (S+1))
    (hsmall : mass P * (Fintype.card I * (S+1))^P.totalDegree * (3/(m:ℝ))^k < 1)
    (Y : J → I → ℤ) (c : J → K → ℝ) (hc : ∀ j l, |c j l| ≤ 1)
    (he : ∀ j i, |(Y j i : ℝ) - ∑ l, c j l * W l i| ≤ 3 / m)
    (hj : Fintype.card J ≤ Fintype.card I) (hS : 0 ≤ S) :
    eval₂Hom (Int.castRingHom (MvPolynomial J ℤ)) (fun i => form (fun j => Y j i)) P = 0 := by
  let t := 3/(m:ℝ)
  have hm' : (3:ℝ) ≤ m := by exact_mod_cast hm
  have ht : 0 < t := div_pos (by norm_num) (by linarith)
  have ht' : t ≤ 1 := (div_le_one (by linarith : (0:ℝ) < m)).mpr hm'
  let u := fun i j => ∑ l, c j l * (W l i : ℝ)
  let v := fun i j => ((Y j i : ℝ) - u i j)/t
  have hv (i : I) (j : J) : |v i j| ≤ 1 := by
    dsimp only [v]
    rw [abs_div,abs_of_pos ht,div_le_one ht]
    exact he j i
  have hf (i : I) : Cost (pencil (u i) (v i)) (Fintype.card I * (S+1)) :=
    (price _ _ (fun j => row W hs _ (hc j) i) (hv i)).mono
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hj) (by positivity))
  have hy (i : I) (j : J) : u i j + v i j*t = Y j i := by
    dsimp only [v]; rw [div_mul_cancel₀ _ ht.ne']; ring
  ext e
  have H := small _ (substitution P _ hB hf) ht.le ht' hsmall (low W P h c v) e
  rw [specialize P Y u v t hy,coeff_map,Int.coe_castRingHom] at H
  simp only [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  have : |AddMonoidAlgebra.coeff (eval₂Hom (Int.castRingHom (MvPolynomial J ℤ)) (fun i => form (fun j => Y j i)) P) e| < 1 :=
    by exact_mod_cast H
  rw [abs_lt] at this
  omega


/-- Proposition 4.1, allowing any real upper bound on the maximum row sum. -/
theorem vanishing [Nonempty I] (W : K → I → ℤ) (hs : ∀ i, ∑ j, |(W j i : ℝ)| ≤ S)
    (hm : 3 ≤ m) (P : MvPolynomial I ℤ) (h : along W P k)
    (hsmall : mass P * (Fintype.card I * (S+1))^P.totalDegree * (3/(m:ℝ))^k < 1)
    (x : I → ℝ) (hx : x ∈ Near W m) :
    eval₂Hom (Int.castRingHom ℝ) x P = 0 := by
  have hS : 0 ≤ S := (sum_nonneg fun _ _ => abs_nonneg _).trans (hs (Classical.arbitrary I))
  have hB : 1 ≤ Fintype.card I * (S+1) := one_le_mul_of_one_le_of_one_le
    (by exact_mod_cast (Fintype.card_pos (α := I))) (by linarith)
  obtain ⟨b,hb,eq,hli⟩ := exists_linearIndependent ℝ (box W m)
  let _ : Finite b := hli.finite
  letI := Fintype.ofFinite b
  have hj := hli.fintype_card_le_finrank
  rw [Module.finrank_pi] at hj
  have all (j : b) : (j : I → ℝ) ∈ box W m := hb j.property
  unfold box at all
  simp only [Set.mem_setOf_eq] at all
  choose Y c hy hc he using all
  have H := on_family W hs hm P h hB hsmall Y c hc he hj hS
  rw [bounded W (by omega),← eq,← Subtype.range_coe (s := b)] at hx
  obtain ⟨a,ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hx
  have z := congrArg (eval₂Hom (Int.castRingHom ℝ) a) H
  rw [map_zero,map_eval₂Hom] at z
  refine Eq.trans (eval₂Hom_congr (Subsingleton.elim _ _) ?_ rfl) z
  funext i
  rw [← ha]
  simp only [Finset.sum_apply]
  simp only [form,map_sum,map_mul,eval₂Hom_C,eval₂Hom_X',Int.coe_castRingHom,Pi.smul_apply,smul_eq_mul]
  apply sum_congr rfl
  intro j _
  rw [← hy j]
  simp [lift,mul_comm]

theorem detector [Nonempty I] (W : K → I → ℤ) (hs : ∀ i, ∑ j, |(W j i : ℝ)| ≤ S)
    (hm : 3 ≤ m) (P : MvPolynomial I ℤ) (h : along W P k)
    (hsmall : mass P * (Fintype.card I * (S+1))^P.totalDegree * (3/(m:ℝ))^k < 1)
    (x : I → ℤ) (hx : ∀ i, |x i| ≤ 1) {p : ℕ} (hp : Fintype.card I < 4^p)
    (hne : eval₂Hom (Int.castRingHom ℝ) (lift x) P ≠ 0) :
    ∃ f : I → ℤ, (∀ i, |f i| ≤ (((2*p+1)*m : ℕ) : ℤ)) ∧
      (∀ j, ∑ i, f i * W j i = 0) ∧ ∑ i, f i * x i ≠ 0 := by
  by_contra miss
  apply hne
  apply vanishing W hs hm P h hsmall
  apply membership
  apply walk W x (by omega) hx hp
  intro f hf hz
  by_contra hn
  exact miss ⟨f,hf,hz,hn⟩

theorem form_mass (f : I → ℤ) : mass (form f) ≤ ∑ i, |(f i : ℝ)| := by
  let s := (form f).support
  unfold mass
  calc
    _ ≤ ∑ e ∈ s, ∑ i, |(AddMonoidAlgebra.coeff (C (f i) * X i : MvPolynomial I ℤ) e : ℝ)| := by
      apply sum_le_sum
      intro e _
      rw [form,coeff_sum,Int.cast_sum]
      exact abs_sum_le_sum_abs _ _
    _ ≤ _ := by
      rw [sum_comm]
      apply sum_le_sum
      intro i _
      by_cases h : Finsupp.single i 1 ∈ s
      · rw [sum_eq_single_of_mem _ h]
        · simp only [coeff_C_mul,coeff_X_same,mul_one,le_refl]
        intro e _ he
        simp only [coeff_C_mul,coeff_X,ite_eq_right he,mul_zero,Int.cast_zero,abs_zero]
      · rw [sum_eq_zero]
        · exact abs_nonneg _
        intro e he
        have hne : e ≠ Finsupp.single i 1 := by rintro rfl; contradiction
        simp only [coeff_C_mul,coeff_X,ite_eq_right hne,mul_zero,Int.cast_zero,abs_zero]

theorem form_detect (f x : I → ℤ) (h : ∑ i, f i*x i ≠ 0) :
    eval₂Hom (Int.castRingHom ℝ) (lift x) (form f) ≠ 0 := by
  simp only [form,map_sum,map_mul,eval₂Hom_C,eval₂Hom_X',Int.coe_castRingHom,lift]
  exact_mod_cast h

theorem form_degree (f x : I → ℤ) (h : ∑ i, f i*x i ≠ 0) : (form f).totalDegree = 1 := by
  have up : (form f).totalDegree ≤ 1 := by
    apply totalDegree_finsetSum_le
    intro i _
    exact (totalDegree_mul _ _).trans (by rw [totalDegree_C,totalDegree_X])
  have low : (form f).totalDegree ≠ 0 := by
    intro z
    apply form_detect f x h
    rw [totalDegree_eq_zero_iff_eq_C.mp z, eval₂Hom_C]
    simp only [form,coeff_sum,coeff_C_mul,coeff_zero_X,mul_zero,sum_const_zero,map_zero]
  omega

theorem form_along (W : K → I → ℤ) (f : I → ℤ) (h : ∀ j, ∑ i, f i * W j i = 0) :
    along W (form f) 1 := by
  intro c v n hn
  have nz : n = 0 := by omega
  subst n
  have hz : ∀ j, ∑ i, (f i : ℝ) * W j i = 0 := fun j => by exact_mod_cast h j
  have hh (i : I) : (Int.castRingHom (Polynomial ℝ)) (f i) = Polynomial.C (f i : ℝ) := by simp
  simp only [form,map_sum,map_mul,eval₂Hom_C,eval₂Hom_X',hh]
  simp only [mul_add,← mul_assoc,← Polynomial.C_mul,Polynomial.finsetSum_coeff,Polynomial.coeff_add,Polynomial.coeff_C_zero,
    Polynomial.coeff_mul_X_zero,add_zero,mul_sum]
  rw [sum_comm]
  apply sum_eq_zero
  intro j _
  convert congrArg (fun x : ℝ => c j*x) (hz j) using 1
  · simp only [mul_sum]; apply sum_congr rfl; intros; ring
  · simp


/-- The strict smallness needed by §4.1, with no upper bound on the degree. -/
theorem pay {N B δ L : ℝ} {d q : ℕ} (hN : 3 < N)
    (hq : B+8 ≤ q * δ) (hk : δ * d ≤ k) (hpos : 0 < k)
    (hL : L ≤ N ^ (B * d)) :
    L * (N^4 * (N^3+1))^d * (3/N^(q+1))^k < 1 := by
  have hn : 1 ≤ N := by linarith
  have n : 0 < N := by linarith
  have hbase : N^4 * (N^3+1) ≤ N^8 := by
    have H : N^3+1 ≤ N^3*N := by
      nlinarith [one_le_pow₀ hn (n:=3),mul_le_mul_of_nonneg_left hN.le (show 0 ≤ N^3 by positivity)]
    exact (mul_le_mul_of_nonneg_left H (by positivity : 0 ≤ N^4)).trans (by apply le_of_eq; ring)
  have e : B * d + ((8*d : ℕ) : ℝ) ≤ ((q*k : ℕ) : ℝ) := by
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right hq (Nat.cast_nonneg (α:=ℝ) d),
      mul_le_mul_of_nonneg_left hk (Nat.cast_nonneg (α:=ℝ) q)]
  have b : L * (N^4 * (N^3+1))^d ≤ N^(q*k) := by
    refine (mul_le_mul hL (pow_le_pow_left₀ (by positivity) hbase d) (by positivity)
      (by positivity)).trans ?_
    rw [← pow_mul,← Real.rpow_natCast N (8*d),← Real.rpow_natCast N (q*k),
      ← Real.rpow_add n]
    exact Real.rpow_le_rpow_of_exponent_le hn e
  rw [div_pow,← mul_div_assoc,div_lt_one (by positivity)]
  calc
    _ ≤ N^(q*k) * 3^k := mul_le_mul_of_nonneg_right b (by positivity)
    _ < N^(q*k) * N^k := mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hN (by norm_num) hpos.ne') (by positivity)
    _ = _ := by rw [← pow_add,← pow_mul,add_mul,one_mul]

open Filter FieldTarget FieldTarget.CylinderTest FieldTarget.AxisTables
open OAI.NumberTheory.Transcendence.Tensor.Diagonal.Crossing
variable {w r D : ℕ}

def Certificates (D : ℕ) : Prop :=
  ∃ B δ : ℝ, 0 ≤ B ∧ 0 < δ ∧ δ ≤ 1 ∧ ∃ᶠ w : ℕ in atTop,
    ∀ (r : ℕ) (t : Fin r → Term w), r ≤ 2^(w/D) → (∀ j, Binary (t j)) →
    ∃ (P : MvPolynomial (Quad w) ℤ) (k : ℕ), 1 ≤ P.totalDegree ∧
      eval₂Hom (Int.castRingHom ℝ) (lift (@target w)) P ≠ 0 ∧
      mass P ≤ ((2:ℝ)^w) ^ (B * P.totalDegree) ∧
      δ * P.totalDegree ≤ k ∧ along (lists t) P k

theorem linear (sep : ∃ C : ℕ, ∃ᶠ w in atTop, Tests C D w) : Certificates D := by
  obtain ⟨C,hs⟩ := sep
  refine ⟨↑(C+4 : ℕ),1,by positivity,by norm_num,le_rfl,hs.mono ?_⟩
  intro w hw r t hr ht
  obtain ⟨f,hf,hz,hd⟩ := hw r t hr ht
  have deg := form_degree _ _ hd
  refine ⟨form f,1,deg.ge,form_detect _ _ hd,?_,by simp [deg],form_along _ _ hz⟩
  refine (form_mass f).trans ?_
  rw [deg,Nat.cast_one,mul_one,Real.rpow_natCast,← pow_mul,
    show w*(C+4) = 4*w+C*w by ring,pow_add]
  have h (i : Quad w) : |(f i : ℝ)| ≤ 2^(C*w) := by exact_mod_cast hf i
  simpa only [sum_const,card_univ,nsmul_eq_mul,card_quad,Nat.cast_pow,Nat.cast_ofNat] using
    sum_le_sum (s:=univ) (fun i _ => h i)


theorem rows (t : Fin r → Term w) (hr : r ≤ 2^(w/D)) (ht : ∀ j, Binary (t j))
    (i : Quad w) : ∑ j, |(lists t j i : ℝ)| ≤ ((2:ℝ)^w)^3 := by
  have rr : (r:ℝ) ≤ 2^w := by
    exact_mod_cast hr.trans (Nat.pow_le_pow_right (by decide) (Nat.div_le_self _ _))
  have h (j : Fin r) : |(lists t j i : ℝ)| ≤ 2^(2*w) := by
    exact_mod_cast PrimeOrb.Grid.read_small (ht j) i
  refine (sum_le_sum (s:=univ) fun j _ => h j).trans ?_
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right rr (by positivity : (0:ℝ) ≤ 2^(2*w))).trans
    (by rw [← pow_add,← pow_mul,show w+2*w=w*3 by ring])

def OutsideAt (D : ℕ) : Prop :=
  ∃ A : ℕ, ∃ᶠ w : ℕ in atTop,
    ∀ (r : ℕ) (t : Fin r → Term w), r ≤ 2^(w/D) → (∀ j, Binary (t j)) →
      lift (@target w) ∉ Near (lists t) (2^(A*w))

def NoWalkAt (D : ℕ) : Prop :=
  ∃ A : ℕ, ∃ᶠ w : ℕ in atTop,
    ∀ (r : ℕ) (t : Fin r → Term w), r ≤ 2^(w/D) → (∀ j, Binary (t j)) →
      ¬ Increments (lists t) target (2^(A*w))

theorem outside_at_fixed (sep : ∃ C : ℕ, ∃ᶠ w in atTop, Tests C D w) : OutsideAt D := by
  obtain ⟨C,h⟩ := sep
  refine ⟨C+5,(h.and_eventually (eventually_ge_atTop 2)).mono ?_⟩
  rintro w ⟨hs,hw⟩ r t hr ht
  exact outside_at hw (hs r t hr ht)

theorem no_walk (h : OutsideAt D) : NoWalkAt D := by
  obtain ⟨A,h⟩ := h
  exact ⟨A,h.mono fun _ test r t hr ht w => test r t hr ht (membership w)⟩

theorem tests (h : NoWalkAt D) : ∃ C : ℕ, ∃ᶠ w in atTop, Tests C D w := by
  obtain ⟨A,h⟩ := h
  refine ⟨A+1,(h.and_eventually (eventually_ge_atTop 5)).mono ?_⟩
  rintro w ⟨hs,hw⟩ r t hr ht
  exact test_at hw (hs r t hr ht)

theorem polynomial_outside (h : Certificates D) : OutsideAt D := by
  obtain ⟨B,δ,_,hδ,_,hh⟩ := h
  let q := ⌈(B+8)/δ⌉₊
  have hq : B+8 ≤ q * δ := (div_le_iff₀ hδ).mp (Nat.le_ceil _)
  refine ⟨q+1,(hh.and_eventually (eventually_ge_atTop 5)).mono ?_⟩
  rintro w ⟨poly,hw⟩ r t hr ht hx
  obtain ⟨P,k,hd,hne,hL,hk,hord⟩ := poly r t hr ht
  have hk' : 0 < k := by
    have H : (0:ℝ) < k := lt_of_lt_of_le (by positivity) hk
    exact_mod_cast H
  have hn : 3 < (2:ℝ)^w := lt_of_lt_of_le (by norm_num : (3:ℝ) < 2^5)
    (pow_le_pow_right₀ (by norm_num) hw)
  have hm : 3 ≤ (2:ℕ)^((q+1)*w) :=
    le_trans (by decide : 3 ≤ (2:ℕ)^5)
      (Nat.pow_le_pow_right (by decide) (by rw [add_mul,one_mul]; omega))
  have : Nonempty (Quad w) := Fintype.card_pos_iff.mp (by rw [card_quad]; positivity)
  apply hne
  refine vanishing (lists t) (rows t hr ht) hm P hord ?_ _ hx
  rw [card_quad]
  push_cast
  rw [show 4*w=w*4 by ring,show (q+1)*w=w*(q+1) by ring,pow_mul,pow_mul (2:ℝ) w (q+1)]
  exact pay hn hq hk hk' hL

theorem cofinal (D : ℕ) :
    ((∃ C : ℕ, ∃ᶠ w in atTop, Tests C D w) ↔ OutsideAt D) ∧
    (OutsideAt D ↔ NoWalkAt D) :=
  ⟨⟨outside_at_fixed,fun h => tests (no_walk h)⟩,⟨no_walk,fun h => outside_at_fixed (tests h)⟩⟩

theorem polycof (D : ℕ) :
    (∃ C : ℕ, ∃ᶠ w in atTop, Tests C D w) ↔ Certificates D :=
  ⟨linear,fun h => tests (no_walk (polynomial_outside h))⟩

#print axioms PrimeOrb.IntegerWalk.walk
#print axioms PrimeOrb.IntegerWalk.chain
#print axioms PrimeOrb.IntegerWalk.kill
#print axioms bounded
#print axioms bound_height
#print axioms vanishing
#print axioms detector
#print axioms cofinal
#print axioms polycof
end Orb30






end

noncomputable section
namespace Orb30.Cut
open MvPolynomial Finset Equiv
open scoped Classical
set_option maxHeartbeats 1200000
variable {I : Type} [Fintype I] [DecidableEq I]

def P (I : Type) [Fintype I] [DecidableEq I] : MvPolynomial (I × I) ℤ :=
  (Matrix.of fun i j : I => (X (i,j) : MvPolynomial (I × I) ℤ)).det

def expo (σ : Perm I) := ∑ j : I, Finsupp.single (σ j,j) (1 : ℕ)

theorem entry (σ : Perm I) (i j : I) :
    expo σ (i,j) = if σ j = i then 1 else 0 := by
  rw [expo,Finsupp.finsetSum_apply,sum_eq_single j]
  · simp [Finsupp.single_apply,eq_comm]
  · intro a _ ha; simp [Finsupp.single_apply,ha]
  · simp

theorem distinct : Function.Injective (expo (I:=I)) := by
  intro σ τ h
  ext j
  have hh := congrArg (fun e : (I × I) →₀ ℕ => e (σ j,j)) h
  simpa [entry,eq_comm] using hh

theorem terms : P I = ∑ σ : Perm I, monomial (expo σ) (Perm.sign σ : ℤ) := by
  rw [P, Matrix.det_apply']
  refine sum_congr rfl fun σ _ => ?_
  rw [expo,monomial_sum_index]
  simp only [Matrix.of_apply, map_intCast]
  rfl

theorem at_term (σ : Perm I) :
    AddMonoidAlgebra.coeff (P I) (expo σ) = (Perm.sign σ : ℤ) := by
  rw [terms, coeff_sum,sum_eq_single σ]
  · simp
  · intro τ _ h
    have he : expo σ ≠ expo τ := fun he => h (distinct he.symm)
    simp [coeff_monomial,he,Ne.symm he]
  · simp

theorem support_eq : (P I).support = univ.image expo := by
  ext e
  rw [mem_support_iff,mem_image]
  constructor
  · intro h
    by_contra! h'
    apply h
    rw [terms,coeff_sum]
    apply sum_eq_zero
    intro σ hσ
    have he := h' σ hσ
    simp [coeff_monomial,he,Ne.symm he]
  · rintro ⟨σ,_,rfl⟩
    rw [at_term]
    exact Units.ne_zero _

theorem exact_mass : mass (P I) = ((Fintype.card I).factorial : ℝ) := by
  rw [mass,support_eq,sum_image distinct.injOn]
  have h (σ : Perm I) : |(AddMonoidAlgebra.coeff (P I) (expo σ) : ℝ)| = 1 := by
    rw [at_term]
    rcases Int.units_eq_one_or (Perm.sign σ) with h|h <;> simp [h]
  simp [h,Fintype.card_perm]

theorem exact_degree : (P I).totalDegree = Fintype.card I := by
  have h (σ : Perm I) : (expo σ).sum (fun _ e => e) = Fintype.card I := by
    rw [Finsupp.sum_fintype _ _ (by simp),Fintype.sum_prod_type,sum_comm]
    simp [entry]
  apply le_antisymm
  · rw [totalDegree,support_eq]
    apply Finset.sup_le
    intro e he
    obtain ⟨σ,_,rfl⟩ := mem_image.mp he
    exact (h σ).le
  · rw [← h (1 : Perm I)]
    apply le_totalDegree
    rw [support_eq]; exact mem_image_of_mem _ (mem_univ _)

theorem specialize {A : Type} [CommRing A] (x : I × I → A) :
    eval₂Hom (Int.castRingHom A) x (P I) = (Matrix.of fun i j : I => x (i,j)).det := by
  rw [P,RingHom.map_det]
  congr 1
  ext i j
  simp [eval₂Hom_X']

#print axioms exact_mass
#print axioms exact_degree
#print axioms specialize


def mixed (Y Z : Matrix I I ℝ) (s : Finset I) :=
  Matrix.of fun i j => if j ∈ s then Z i j else Y i j

open Polynomial in
theorem expand (Y Z : Matrix I I ℝ) :
    (Matrix.of fun i j => Polynomial.C (Y i j) + Polynomial.C (Z i j) * Polynomial.X).det =
      ∑ s : Finset I, Polynomial.C (mixed Y Z s).det * Polynomial.X^s.card := by
  rw [Matrix.det_apply']
  simp only [Matrix.of_apply, add_comm (Polynomial.C _) (_ * Polynomial.X),
    Fintype.prod_add,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  rw [Matrix.det_apply',map_sum,sum_mul]
  refine sum_congr rfl fun σ _ => ?_
  rw [map_mul,map_intCast,map_prod,← Finset.prod_mul_prod_compl s
    (fun i => Polynomial.C (mixed Y Z s (σ i) i))]
  have a : (∏ i ∈ s, Polynomial.C (mixed Y Z s (σ i) i)) =
      ∏ i ∈ s, Polynomial.C (Z (σ i) i) := by
    refine prod_congr rfl fun i hi => ?_; simp [mixed,hi]
  have b : (∏ i ∈ sᶜ, Polynomial.C (mixed Y Z s (σ i) i)) =
      ∏ i ∈ sᶜ, Polynomial.C (Y (σ i) i) := by
    refine prod_congr rfl fun i hi => ?_; simp [mixed,mem_compl.mp hi]
  rw [a,b,prod_mul_distrib,prod_const]
  ring

/-- Each replaced column needs one additional coordinate in the middle space. -/
theorem mixed_zero {J : Type} [Fintype J] (A : Matrix I J ℝ) (B : Matrix J I ℝ)
    (Z : Matrix I I ℝ) (s : Finset I) (h : s.card < Fintype.card I - Fintype.card J) :
    (mixed (A*B) Z s).det = 0 := by
  let U : Matrix I (J ⊕ ↥s) ℝ := Matrix.of fun i => Sum.elim (A i) (fun j => Z i j.val)
  let V : Matrix (J ⊕ ↥s) I ℝ := Matrix.of (Sum.elim
    (fun a j => if j ∈ s then 0 else B a j)
    (fun a j => if j = a.val then 1 else 0))
  have e : mixed (A*B) Z s = U*V := by
    ext i j
    rw [Matrix.mul_apply,Fintype.sum_sum_type]
    by_cases hj : j ∈ s
    · simp only [U,V,mixed,Matrix.of_apply,Sum.elim_inl,Sum.elim_inr,ite_eq_left hj,
        mul_zero,sum_const_zero,zero_add]
      rw [sum_eq_single_of_mem (⟨j,hj⟩ : ↥s) (mem_univ _)]
      · simp
      intro a _ ha
      have ne : j ≠ a.val := fun h' => ha (Subtype.ext h'.symm)
      simp [ne]
    · have hh (a : ↥s) : j ≠ a.val := fun h' => hj (h'.symm ▸ a.property)
      simp [U,V,mixed,hj,hh,Matrix.mul_apply]
  rw [e]
  by_contra hz
  have H := (Matrix.rank_mul_le_left U V).trans (Matrix.rank_le_card_width U)
  rw [Matrix.rank_of_det_ne_zero hz,Fintype.card_sum,Fintype.card_coe] at H
  omega

theorem order {J : Type} [Fintype J] (A : Matrix I J ℝ) (B : Matrix J I ℝ)
    (Z : Matrix I I ℝ) (n : ℕ) (hn : n < Fintype.card I - Fintype.card J) :
    (Matrix.of fun i j => Polynomial.C ((A*B) i j) + Polynomial.C (Z i j) * Polynomial.X).det.coeff n = 0 := by
  rw [expand,Polynomial.finsetSum_coeff]
  apply sum_eq_zero
  intro s _
  by_cases hs : s.card < Fintype.card I - Fintype.card J
  · simp only [mixed_zero A B Z s hs,map_zero,zero_mul,Polynomial.coeff_zero]
  · rw [Polynomial.coeff_mul_X_pow',ite_eq_right (by omega)]

#print axioms expand
#print axioms mixed_zero
#print axioms order

open FieldTarget FieldTarget.CylinderTest FieldTarget.AxisTables PrimeOrb.IntegerWalk
open OAI.NumberTheory.Transcendence.Tensor.Diagonal.Crossing
variable {w r : ℕ}
abbrev Ports (t : Fin r → Term w) := Σ j, Pair (t j).v
def R (t : Fin r → Term w) : ℕ := ∑ j, 4^(t j).v

theorem ports_card (t : Fin r → Term w) : Fintype.card (Ports t) = R t := by
  simp [Ports,R,Fintype.card_sigma,Pair,Label,← mul_pow]

def U (t : Term w) (p : Pair w) (k : Pair t.v) :=
  CylinderShop.top t p.1 p.2 k.1 k.2
def V (t : Term w) (k : Pair t.v) (p : Pair w) :=
  CylinderShop.bottom t p.1 p.2 k.2 k.1

theorem factors (t : Term w) (ht : Binary t) (x y : Pair w) (k : Pair t.v) :
    |U t x k| ≤ 2^w ∧ |V t k y| ≤ 2^w ∧
    CylinderTest.read t (x,y) = ∑ a, U t x a * V t a y := by
  refine ⟨?_,?_,CylinderShop.trace_split _ _ _ _ _⟩
  · simpa [U] using PrimeOrb.Rectangle.bound_top (PrimeOrb.Rectangle.bits ht) x.1 x.2 k.1 k.2
  · rw [V,CylinderShop.bottom,Matrix.mul_apply]
    apply (abs_sum_le_sum_abs ..).trans
    calc
      _ ≤ ∑ _ : Label t.u, (1:ℤ) * 1 := by
        refine sum_le_sum fun i _ => ?_
        rw [abs_mul]
        first
        | exact mul_le_mul (ht.2.2.1 _ _ _) (ht.2.2.2 _ _ _) (abs_nonneg _) (by decide)
        | exact mul_le_mul (ht.2.2.2 _ _ _) (ht.2.2.1 _ _ _) (abs_nonneg _) (by decide)
      _ = 2^t.u := by simp [Label]
      _ ≤ _ := pow_le_pow_right₀ (by decide) ((Nat.le_add_right _ _).trans t.width)

def left (t : Fin r → Term w) (c : Fin r → ℝ) : Matrix (Pair w) (Ports t) ℝ :=
  Matrix.of fun x k => c k.1 * U (t k.1) x k.2
def right (t : Fin r → Term w) : Matrix (Ports t) (Pair w) ℝ :=
  Matrix.of fun k y => V (t k.1) k.2 y

theorem product (t : Fin r → Term w) (c : Fin r → ℝ) (x y : Pair w) :
    (left t c * right t) x y = ∑ j, c j * lists t j (x,y) := by
  rw [Matrix.mul_apply,Fintype.sum_sigma]
  simp only [left,right,Matrix.of_apply,lists,CylinderTest.read,CylinderShop.trace_split,
    Int.cast_sum,Int.cast_mul,mul_sum,U,V,mul_assoc]

theorem span_rank (t : Fin r → Term w) (c : Fin r → ℝ) :
    (Matrix.of fun x y : Pair w => ∑ j, c j * lists t j (x,y)).rank ≤ R t := by
  have e : (Matrix.of fun x y : Pair w => ∑ j, c j * lists t j (x,y)) =
      left t c * right t := by ext i j; exact (product t c i j).symm
  rw [e,← ports_card]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_card_width _)

theorem target_det (w : ℕ) :
    eval₂Hom (Int.castRingHom ℝ) (lift (@target w)) (P (Pair w)) = 1 := by
  rw [specialize]
  have e : (Matrix.of fun i j : Pair w => lift (@target w) (i,j)) = 1 := by
    ext i j; simp [lift,target,Matrix.one_apply,Prod.ext_iff]
  rw [e,Matrix.det_one]

theorem vanish_order (t : Fin r → Term w) (c : Fin r → ℝ) (v : Quad w → ℝ)
    (n : ℕ) (hn : n < Fintype.card (Pair w) - R t) :
    (eval₂Hom (Int.castRingHom (Polynomial ℝ))
      (fun i => Polynomial.C (∑ j, c j * lists t j i) + Polynomial.C (v i) * Polynomial.X)
      (P (Pair w))).coeff n = 0 := by
  rw [specialize]
  rw [← ports_card] at hn
  have H := order (left t c) (right t) (Matrix.of fun i j => v (i,j)) n hn
  simp only [product, Matrix.of_apply] at H
  exact H

#print axioms factors
#print axioms span_rank
#print axioms target_det
#print axioms vanish_order
end Orb30.Cut
end


noncomputable section
namespace Orb30.Cut
open MvPolynomial Finset FieldTarget FieldTarget.CylinderTest FieldTarget.AxisTables PrimeOrb.IntegerWalk
open OAI.NumberTheory.Transcendence.Tensor.Diagonal.Crossing
open scoped Classical
set_option maxHeartbeats 1200000
variable {w r : ℕ}

theorem factorial_bound (w : ℕ) :
    mass (P (Pair w)) ≤ ((2:ℝ)^w) ^ ((2:ℝ) * (P (Pair w)).totalDegree) := by
  rw [exact_mass,exact_degree]
  have h : Fintype.card (Pair w) = (2^w)^2 := by simp [Pair,Label,pow_two]
  have key (n : ℕ) : (2:ℝ) * n = ((2*n : ℕ) : ℝ) := by simp
  rw [key,Real.rpow_natCast,pow_mul]
  have hc : ((2:ℝ)^w)^2 = (Fintype.card (Pair w) : ℝ) := by rw [h]; norm_cast
  rw [hc]
  exact_mod_cast Nat.factorial_le_pow (Fintype.card (Pair w))

theorem determinant_test (t : Fin r → Term w) (ht : ∀ j, Binary (t j))
    (hw : 5 ≤ w) (hr : r ≤ 2^w) (δ : ℝ) (hδ : 0 < δ)
    (hR : (R t : ℝ) ≤ (1-δ) * Fintype.card (Pair w)) :
    Separates (2 + ⌈10/δ⌉₊) t := by
  let q := ⌈10/δ⌉₊
  let n := Fintype.card (Pair w)
  let k := n - R t
  have hq : (2:ℝ)+8 ≤ q * δ := by
    rw [show (2:ℝ)+8=10 by norm_num]
    exact (div_le_iff₀ hδ).mp (Nat.le_ceil _)
  have hn0 : 0 < n := by unfold n; rw [card_pair]; positivity
  have hn' : (0:ℝ) < n := by exact_mod_cast hn0
  have hrn : R t < n := by
    have h : (R t : ℝ) < n := by change (R t : ℝ) ≤ (1-δ) * n at hR; nlinarith
    exact_mod_cast h
  have hk : δ * (P (Pair w)).totalDegree ≤ k := by
    rw [exact_degree,show k = n - R t from rfl,Nat.cast_sub hrn.le]
    change (R t : ℝ) ≤ (1-δ)*n at hR
    change δ * n ≤ _
    linarith
  have hk' : 0 < k := Nat.sub_pos_of_lt hrn
  have hn : 3 < (2:ℝ)^w := lt_of_lt_of_le (by norm_num : (3:ℝ) < 2^5)
    (pow_le_pow_right₀ (by norm_num) hw)
  have hm : 3 ≤ (2:ℕ)^((q+1)*w) :=
    le_trans (by decide : 3 ≤ (2:ℕ)^5)
      (Nat.pow_le_pow_right (by decide) (by rw [add_mul,one_mul]; omega))
  have hrow := rows (D:=1) t (by simpa using hr) ht
  have : Nonempty (Quad w) := Fintype.card_pos_iff.mp (by rw [card_quad]; positivity)
  rw [show 2+⌈10/δ⌉₊ = q+1+1 by unfold q; omega]
  apply test_at hw
  intro walk
  have hx := membership walk
  apply one_ne_zero (α:=ℝ)
  rw [← target_det w]
  refine vanishing (k:=k) (lists t) hrow hm _ (vanish_order t) ?_ _ hx
  rw [card_quad]
  push_cast
  rw [show 4*w=w*4 by ring,show (q+1)*w=w*(q+1) by ring,pow_mul,pow_mul (2:ℝ) w (q+1)]
  exact pay hn hq hk hk' (factorial_bound w)
#print axioms factorial_bound
#print axioms determinant_test
end Orb30.Cut
end

