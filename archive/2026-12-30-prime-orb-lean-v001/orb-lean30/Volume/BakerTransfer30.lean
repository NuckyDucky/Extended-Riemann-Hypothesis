import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Supplement
import Weighted
import Mathlib.NumberTheory.LSeries.WeakPNT
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Analysis.Complex.ExponentialBounds

namespace Orb30.Energy
open Equiv
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000
abbrev G := Perm (Fin 3)
def P (g : G) : Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.of fun i j => if g j = i then 1 else 0
def H (i : Fin 3) : G := if i=0 then swap 1 2 else if i=1 then swap 2 0 else swap 0 1
def ν (g : G) : ℤ := 3 - ((Finset.univ.filter fun i => g i = i).card:ℤ)
def μ (g : G) := ν g - 2
def energy (g : G) : ℤ :=
  ∑ k, ∑ i, ∑ j, ((P g * P (H k) - P (H k) * P g) i j)^2

lemma mul (g h : G) : P g * P h = P (g*h) := by
  ext i j
  simp [P,Matrix.mul_apply]
  by_cases hi : g (h j) = i <;> simp [hi]

/-- The swap indexed by k fixes exactly k. -/
lemma slots : ∀ k i, H k i = i ↔ k = i := by decide +kernel

lemma summed : ∀ g : G,
    (∑ k, ∑ i, ∑ j, (P (g * H k) i j - P (H k * g) i j)^2) = 6*ν g := by
  decide +kernel

lemma square : ∀ g : G, ν (g^2) = ν g * (ν g - 2) ∧
    ν (g^2) = 3 * max (μ g) 0 ∧ ν (g^2) = 1 + μ g + (Perm.sign g : ℤˣ).val := by
  decide +kernel

theorem energy_eq (g : G) :
    energy g = 6*ν g ∧ ν (g^2) = ν g * (ν g - 2) ∧
    ν (g^2) = 3 * max (μ g) 0 ∧ ν (g^2) = 1 + μ g + (Perm.sign g : ℤˣ).val := by
  refine ⟨?_,square g⟩
  simp only [energy,mul,Matrix.sub_apply,summed]
#print axioms slots
#print axioms energy_eq
end Orb30.Energy


namespace Orb30.Triples
noncomputable section
structure Face where
  x : ℝ
  y : ℝ
def z (a : Face) := -a.x-a.y
def R (a : Face) : Face := ⟨a.y,z a⟩
def C (a : Face) := a.x^3 + a.y^3 + (z a)^3
def T (a : Face) := a.x^2*a.y + a.y^2*z a + (z a)^2*a.x
def D (a b : Face) := (a.x-b.x)^2 + (a.y-b.y)^2 + (z a-z b)^2
def dot (a b : Face) := a.x*b.x + a.y*b.y + z a*z b

lemma D_zero {a b : Face} (h : D a b = 0) : a = b := by
  obtain ⟨x,y⟩ := a
  obtain ⟨u,v⟩ := b
  simp only [D] at h
  have hx : x = u := by nlinarith [sq_nonneg (y-v),sq_nonneg (z ⟨x,y⟩ - z ⟨u,v⟩)]
  have hy : y = v := by nlinarith [sq_nonneg (x-u),sq_nonneg (z ⟨x,y⟩ - z ⟨u,v⟩)]
  rw [hx,hy]

/- The product of the three squared distances vanishes for equal readings. -/
set_option maxHeartbeats 1000000 in
lemma reference {a b : Face} (hc : C a = C b) (ht : T a = T b) :
    a = b ∨ a = R b ∨ a = R (R b) := by
  have hh : D a b * D a (R b) * D a (R (R b)) =
      2*(3*(C a-C b)^2 + (2*(T a-T b)+(C a-C b))^2) := by
    simp only [D,R,C,T,z]
    ring
  rw [hc,ht,sub_self,sub_self] at hh
  norm_num at hh
  rcases hh with (h|h)|h
  · exact Or.inl (D_zero h)
  · exact Or.inr (Or.inl (D_zero h))
  · exact Or.inr (Or.inr (D_zero h))

lemma pair {a p q : Face} (ha : a.x ≠ 0 ∨ a.y ≠ 0)
    (h : dot p a = dot q a) (k : dot p (R a) = dot q (R a)) : p = q := by
  have hd : 3*(a.x^2+a.x*a.y+a.y^2) ≠ 0 := by
    rcases ha with h|h <;> nlinarith [sq_pos_of_ne_zero h,sq_nonneg (a.x+a.y),
      sq_nonneg a.x,sq_nonneg a.y]
  simp only [dot,R,z] at h k
  obtain ⟨u,v⟩ := p
  obtain ⟨w,t⟩ := q
  dsimp at h k
  have hx : u = w := by
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show 3*(a.x^2+a.x*a.y+a.y^2)*(u-w) = 0 by
      linear_combination (2*a.x+a.y)*h + (a.x+2*a.y)*k)).resolve_left hd
  have hy : v = t := by
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show 3*(a.x^2+a.x*a.y+a.y^2)*(v-t) = 0 by
      linear_combination (a.y-a.x)*h - (2*a.x+a.y)*k)).resolve_left hd
  rw [hx,hy]

lemma rot (p a : Face) : dot (R p) (R a) = dot p a := by
  simp only [R,dot,z]
  ring

theorem triples {ι : Type*} {a b : Face} (p q : ι → Face)
    (ha : a.x ≠ 0 ∨ a.y ≠ 0) (hc : C a = C b) (ht : T a = T b)
    (h : ∀ i, dot (p i) a = dot (q i) b)
    (k : ∀ i, dot (p i) (R a) = dot (q i) (R b)) :
    (a = b ∧ ∀ i, p i = q i) ∨ (a = R b ∧ ∀ i, p i = R (q i)) ∨
    (a = R (R b) ∧ ∀ i, p i = R (R (q i))) := by
  rcases reference hc ht with rfl|rfl|rfl
  · exact Or.inl ⟨rfl,fun i => pair ha (h i) (k i)⟩
  · refine Or.inr (Or.inl ⟨rfl,fun i => pair ha ?_ ?_⟩)
    · rw [rot,h]
    · rw [rot,k]
  refine Or.inr (Or.inr ⟨rfl,fun i => pair ha ?_ ?_⟩)
  · rw [rot,rot,h]
  · rw [rot,rot,k]

#print axioms triples
end
end Orb30.Triples


namespace Orb30.Endpoint
open Filter Real

/-- Numerical part of the varying allowance. β=c²/d and B=4d+13.
The first conclusion gives the nonnegative-slack condition from the
regular length lower bound. The second absorbs the full endpoint price. -/
theorem ordinary {C α β B : ℝ} (hα : 0 < α) (hβ : α < β) :
    ∀ᶠ M : ℝ in atTop, ∀ b : ℝ, 1 ≤ b →
      C * √(log M) + B ≤ β * log M ∧
      (3/2 + 2/b^37) * exp (C * √(log M) + B) * M^(-β) ≤ M^(-α) := by
  let δ := β - α
  have hd : 0 < δ := sub_pos.mpr hβ
  filter_upwards [eventually_ge_atTop (1:ℝ),tendsto_log_atTop.eventually
    (eventually_ge_atTop ((C^2/δ + 2*B + 6)/δ))] with M hM hl
  intro b hb
  have h0 : 0 < M := by linarith
  have hL := log_nonneg hM
  have h1 : C^2/δ + 2*B + 6 ≤ log M * δ := (div_le_iff₀ hd).mp hl
  have h2 : 2*C*√(log M) ≤ δ*log M + C^2/δ := by
    rw [add_comm (δ*log M),← sub_le_iff_le_add,le_div_iff₀ hd]
    nlinarith only [sq_nonneg (δ * √(log M) - C),
      congrArg (fun t => δ^2*t) (sq_sqrt hL)]
  have h3 : C * √(log M) + B + 3 ≤ (β-α)*log M := by
    change _ ≤ δ*log M
    linarith
  constructor
  · nlinarith
  have hu : 3/2 + 2/b^37 ≤ exp 3 := by
    have h4 : 1 ≤ b^37 := one_le_pow₀ hb
    have h5 : 2/b^37 ≤ 2 := by rw [div_le_iff₀ (by linarith : 0 < b^37)];linarith
    linarith [Real.add_one_le_exp (3:ℝ)]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hu (exp_pos _).le)
    (Real.rpow_nonneg h0.le _)).trans ?_
  rw [rpow_def_of_pos h0,rpow_def_of_pos h0,← exp_add,← exp_add,exp_le_exp]
  linarith

#print axioms ordinary
end Orb30.Endpoint

namespace Orb30.BakerTransfer
open Finset Weighted Real

/-- Statement of Matveev.Baker.baker, kept explicit until linked. -/
def Input : Prop :=
  ∀ {n : ℕ} (α ℓ : Fin n → ℂ), (∀ i, IsAlgebraic ℚ (α i)) →
    (∀ i, Complex.exp (ℓ i) = α i) → LinearIndependent ℚ ℓ →
    ∀ (β₀ : ℂ) (β : Fin n → ℂ), IsAlgebraic ℚ β₀ → (∀ i, IsAlgebraic ℚ (β i)) →
    β₀ + ∑ i, β i * ℓ i = 0 → β₀ = 0 ∧ β = 0

lemma alg_sep (B : Input) {S : Finset ℕ} (hs : ∀ q ∈ S, Nat.Prime q)
    (c : ℕ → ℝ) (hc : ∀ q, IsAlgebraic ℚ (c q))
    (hz : ∑ q ∈ S, c q * log q = 0) (p : ℕ) (hp : p ∈ S) : c p = 0 := by
  classical
  let e := S.equivFin.symm
  let ℓ (i : Fin S.card) : ℂ := (log ((e i).val:ℝ) : ℂ)
  have rewriteSum (f : ℕ → ℝ) :
      ∑ i, (f (e i).val : ℂ) * ℓ i = ((∑ q ∈ S, f q * log q:ℝ):ℂ) := by
    rw [← S.sum_attach (fun q => f q * log q),← univ_eq_attach,
      ← Equiv.sum_comp e (fun j : S => f j.val * log j.val)]
    simp [ℓ]
  have hi : LinearIndependent ℚ ℓ := by
    apply Fintype.linearIndependent_iff.mpr
    intro g h i
    let f (q : ℕ) := if hq : q ∈ S then g (e.symm ⟨q,hq⟩) else 0
    have hf (j : Fin S.card) : f (e j).val = g j := by simp [f,(e j).property]
    have hh : ∑ q ∈ S, (f q : ℝ) * log q = 0 := by
      apply Complex.ofReal_injective
      rw [Complex.ofReal_zero,← rewriteSum (fun q => (f q:ℝ))]
      simpa [hf,Rat.smul_def] using h
    rw [← hf i]
    exact rational_sep hs (e i).property f hh
  have he (i : Fin S.card) : Complex.exp (ℓ i) = ((e i).val:ℂ) := by
    have hx : 0 < ((e i).val:ℝ) := by exact_mod_cast (hs _ (e i).property).pos
    unfold ℓ
    rw [← Complex.ofReal_exp,exp_log hx,Complex.ofReal_natCast]
  have hc' (i : Fin S.card) : IsAlgebraic ℚ (c (e i).val:ℂ) :=
    (IsIntegral.map (IsScalarTower.toAlgHom ℚ ℝ ℂ) (hc (e i).val).isIntegral).isAlgebraic
  have h := (B (fun i => ((e i).val:ℂ)) ℓ (fun i => isAlgebraic_natCast _) he hi
    0 (fun i => (c (e i).val:ℂ)) (isAlgebraic_zero) hc'
      (by rw [zero_add,rewriteSum c,hz,Complex.ofReal_zero])).2
  simpa using congrFun h (e.symm ⟨p,hp⟩)

theorem identify14 (B : Input) {a d : ℕ} (ha : 2 ≤ a) (had : a < d) {m n : ℕ → ℤ}
    (hm : ∀ p ∈ primes a d, mark (m p)) (hn : ∀ p ∈ primes a d, mark (n p)) :
    (U a d m = U a d n ↔ UW a d m = UW a d n) ∧
    (UW a d m = UW a d n ↔ ∀ p : ℕ, p.Prime → p ≠ 23 → a < 2*p → p < d → m p = n p) := by
  have hw := weighted_iff ha had hm hn
  refine ⟨⟨?_,?_⟩,hw⟩
  · intro he
    apply hw.mpr
    intro p hp h23 h1 h2
    have hp' : p ∈ primes a d := mem_filter.mpr ⟨mem_range.mpr h2,hp,h23,h1⟩
    by_contra hn'
    obtain ⟨c,hc,hne,hz⟩ := Supplement.collision ha had hm hn he hp' hn'
    exact hne (alg_sep B (fun _ h => (mem_filter.mp h).2.1) c hc hz p hp')
  intro hw'
  apply ordinary_of_agree ha had
  intro p hp
  obtain ⟨h2,hp,h23,h1⟩ := mem_filter.mp hp
  exact hw.mp hw' p hp h23 h1 (mem_range.mp h2)

#print axioms alg_sep
#print axioms identify14
end Orb30.BakerTransfer
noncomputable section
namespace Orb30.Pulses
open MeasureTheory Real Finset Orb30.Supplement
open Orb30.Weighted (W kernel_integral primitiveWeight)
open scoped Filter Classical

def good (p : ℕ) := Nat.Prime p ∧ p ≠ 23
instance (p : ℕ) : Decidable (good p) := by unfold good; infer_instance
def I (p : ℕ) := Set.Ioc (log (p:ℝ)) (log (2*p:ℝ))
def price (p : ℕ) := ((p:ℝ)-1)/p^2 * log p
def pulse (p : ℕ) := (I p).indicator (fun u => log p * (W u * exp (-u/2)))
def ω (D : Set ℝ) (p : ℕ) := ∫ u in D, pulse p u
def trace (m : ℕ → ℤ) (u : ℝ) :=
  exp (-u/2) * ∑' p : ℕ, if good p ∧ u ∈ I p then (m p:ℝ)*log p else 0
def positive (D : Set ℝ) (m : ℕ → ℤ) := ∫ u in D, W u * max (trace m u) 0
def negative (D : Set ℝ) (m : ℕ → ℤ) := ∫ u in D, W u * max (-trace m u) 0

variable {D : Set ℝ} {p : ℕ} {S T : Finset ℕ} {m : ℕ → ℤ}

lemma W_pos {u : ℝ} (hu : log 2 ≤ u) : 0 < W u := by
  have h : W u = (2 * exp u - 8/3) * exp (-3*u/2) := by
    rw [W, sub_mul, mul_assoc, ← exp_add, show u + -3*u/2 = -u/2 by ring]
  rw [h]
  have := (log_le_iff_le_exp (by norm_num : (0:ℝ) < 2)).mp hu
  exact mul_pos (by linarith) (exp_pos _)

lemma pulse_nonneg (hp : good p) (u : ℝ) : 0 ≤ pulse p u := by
  have h2 : 2 ≤ (p:ℝ) := by exact_mod_cast hp.1.two_le
  by_cases h : u ∈ I p
  · rw [pulse,Set.indicator_of_mem h]
    have hW := W_pos ((log_le_log (by norm_num) h2).trans h.1.le)
    exact mul_nonneg (log_nonneg (by linarith)) (mul_pos hW (exp_pos _)).le
  simp [pulse,h]

lemma pulse_int (p : ℕ) : Integrable (pulse p) := by
  apply (integrable_indicator_iff measurableSet_Ioc).mpr
  apply Continuous.integrableOn_Ioc
  unfold W
  fun_prop

lemma observed (D : Set ℝ) (p : ℕ) :
    ω D p = log p * ∫ u in D ∩ I p, W u * exp (-u/2) := by
  rw [ω,pulse,setIntegral_indicator (show MeasurableSet (I p) from measurableSet_Ioc),integral_const_mul]

lemma full (hp : good p) : (∫ u, pulse p u) = price p := by
  have h0 : 0 < (p:ℝ) := by exact_mod_cast hp.1.pos
  have hl := log_le_log h0 (show (p:ℝ) ≤ 2*p by linarith)
  rw [pulse,integral_indicator (show MeasurableSet (I p) from measurableSet_Ioc),integral_const_mul,I,
      ← intervalIntegral.integral_of_le hl,kernel_integral,exp_log h0,exp_log (by positivity)]
  unfold price primitiveWeight
  field_simp
  ring

lemma bounds (D : Set ℝ) (hp : good p) : 0 ≤ ω D p ∧ ω D p ≤ price p := by
  rw [ω, ← full hp]
  exact ⟨integral_nonneg (pulse_nonneg hp),setIntegral_le_integral (pulse_int p)
    (Filter.Eventually.of_forall (pulse_nonneg hp))⟩

lemma covered (hp : good p) (hd : I p ≤ᵐ[MeasureTheory.volume] D) : ω D p = price p := by
  rw [ω,← full hp,pulse,setIntegral_indicator (show MeasurableSet (I p) from measurableSet_Ioc),integral_indicator (show MeasurableSet (I p) from measurableSet_Ioc)]
  apply setIntegral_congr_set
  filter_upwards [hd] with u h
  exact ⟨fun x => x.2,fun h' => ⟨h h',h'⟩⟩

def covers (D : Set ℝ) (T : Finset ℕ) := ∀ p, good p → ∀ u ∈ D, u ∈ I p → p ∈ T

lemma finite_cover (hd : BddAbove D) (hs : ∀ p ∈ S, good p) :
    ∃ T : Finset ℕ, S ⊆ T ∧ (∀ p ∈ T, good p) ∧ covers D T := by
  obtain ⟨b,hb⟩ := hd
  refine ⟨S ∪ (range ⌈exp b⌉₊).filter good, subset_union_left,?_,?_⟩
  · intro q hq
    exact (mem_union.mp hq).elim (hs q) fun h => (mem_filter.mp h).2
  intro q hq u hu hi
  have h0 : 0 < (q:ℝ) := by exact_mod_cast hq.1.pos
  have hl := (log_lt_iff_lt_exp h0).mp (lt_of_lt_of_le hi.1 (hb hu))
  exact mem_union_right _ (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_ceil.mpr hl),hq⟩)

lemma trace_eq (ht : ∀ p ∈ T, good p) (hc : covers D T) {u : ℝ} (hu : u ∈ D) :
    W u * trace m u = ∑ p ∈ T, (m p:ℝ) * pulse p u := by
  unfold trace
  rw [tsum_eq_sum (s:=T) (by
    intro p h
    exact ite_eq_right (fun (e : good p ∧ u ∈ I p) => h (hc p e.1 u hu e.2))),← mul_assoc,mul_sum]
  apply sum_congr rfl
  intro q hq
  by_cases hi : u ∈ I q
  · simp [ht q hq,hi,pulse]
    ring
  simp [hi,pulse]

#print axioms covered
#print axioms finite_cover
#print axioms trace_eq

lemma integrated (hD : MeasurableSet D) (h2 : ∀ u ∈ D, log 2 ≤ u)
    (ht : ∀ p ∈ T, good p) (hc : covers D T) (hm : ∀ p ∈ T, mark (m p)) :
    net T m (ω D) = positive D m - negative D m ∧
    3 * positive D m ≤ turnSum T m (ω D) := by
  let g (u : ℝ) := ∑ p ∈ T, (m p:ℝ) * pulse p u
  have hp : positive D m = ∫ u in D, max (g u) 0 := by
    apply setIntegral_congr_fun hD
    intro u hu
    dsimp only
    rw [mul_max_of_nonneg _ _ (W_pos (h2 u hu)).le,mul_zero,trace_eq ht hc hu]
  have hn : negative D m = ∫ u in D, max (-g u) 0 := by
    apply setIntegral_congr_fun hD
    intro u hu
    dsimp only
    rw [mul_max_of_nonneg _ _ (W_pos (h2 u hu)).le,mul_zero,mul_neg,trace_eq ht hc hu]
  rw [hp,hn]
  exact pulse_integral (MeasureTheory.volume.restrict D) hm pulse
    (fun p _ => (pulse_int p).integrableOn) (fun p hp' => pulse_nonneg (ht p hp'))

/-- For every finite set containing the positive observed support, contributions
from outside the set vanish even if a pulse meets D on a null set. -/
lemma support_integral (hD : MeasurableSet D) (hd : BddAbove D)
    (h2 : ∀ u ∈ D, log 2 ≤ u) (hs : ∀ p ∈ S, good p)
    (hm : ∀ p, good p → mark (m p)) (supp : ∀ p, good p → 0 < ω D p → p ∈ S) :
    net S m (ω D) = positive D m - negative D m ∧
    3 * positive D m ≤ turnSum S m (ω D) := by
  obtain ⟨T,hst,ht,hc⟩ := finite_cover hd hs
  have h := integrated hD h2 ht hc (fun p hp => hm p (ht p hp))
  have van (q : ℕ) (hq : q ∈ T) (hn : q ∉ S) : ω D q = 0 :=
    le_antisymm (le_of_not_gt (fun e => hn (supp q (ht q hq) e))) (bounds D (ht q hq)).1
  have e1 : net S m (ω D) = net T m (ω D) := by
    apply sum_subset hst
    intro q hq hn
    rw [van q hq hn,mul_zero]
  have e2 : turnSum S m (ω D) = turnSum T m (ω D) := by
    unfold turnSum
    congr 1
    apply sum_subset hst
    intro q hq hn
    simp [van q hq hn]
  rwa [e1,e2]

theorem observed_mass (hD : MeasurableSet D) (hd : BddAbove D)
    (h2 : ∀ u ∈ D, log 2 ≤ u) (hm : ∀ p, good p → mark (m p)) :
    ∃ T : Finset ℕ, (∀ p ∈ T, good p) ∧ covers D T ∧
      turnSum T m (ω D) = 2*evenSum T m (ω D) + (positive D m - negative D m) := by
  obtain ⟨T,_,ht,hc⟩ := finite_cover (S:=∅) hd (by simp)
  have hm' := fun p hp => hm p (ht p hp)
  refine ⟨T,ht,hc,?_⟩
  rw [mass hm', (integrated hD h2 ht hc hm').1]

theorem section18 (hD : MeasurableSet D) (hd : BddAbove D)
    (h2 : ∀ u ∈ D, log 2 ≤ u) (hs : ∀ p ∈ S, good p)
    (hm : ∀ p, good p → mark (m p)) (supp : ∀ p, good p → 0 < ω D p → p ∈ S) :
    let M := positive D m - negative D m
    let E := evenSum S m (ω D)
    turnSum S m (ω D) = 2*E+M ∧
    3*positive D m ≤ turnSum S m price ∧
    turnSum S m price ≤ 3*(∑ p ∈ S, price p) - (∑ p ∈ S, ω D p) + M ∧
    2*E+M ≤ turnSum S m price ∧
    turnSum S m price ≤ 2*E+M + 3*(evenSum S m price-E) ∧
    ((∀ p ∈ S, I p ≤ᵐ[MeasureTheory.volume] D) →
      turnSum S m price = 2*evenSum S m price + M) := by
  have hm' := fun p hp => hm p (hs p hp)
  obtain ⟨he,hp⟩ := support_integral hD hd h2 hs hm supp
  obtain ⟨hb,hc,ha⟩ := mass_bounds hm' (ω D) price
    (fun p h => (bounds D (hs p h)).1) (fun p h => (bounds D (hs p h)).2)
  rw [mass hm'] at hp
  dsimp only
  rw [← he]
  refine ⟨mass hm' _,hp.trans hb,ha,hb,hc,?_⟩
  intro hfull
  rw [mass hm']
  congr 1
  apply sum_congr rfl
  intro p h
  rw [covered (hs p h) (hfull p h)]

#print axioms observed
#print axioms bounds
#print axioms support_integral
#print axioms observed_mass
#print axioms section18

/-- Prefix sums of the repeating word 2,-1,-1 on even positions. -/
def count (S : Finset ℕ) (k : ℕ) := (S.filter (· < k)).card
def saw (S : Finset ℕ) (k : ℕ) : ℝ := ((2 * count S k) % 3 : ℕ)
def A (S : Finset ℕ) (k : ℕ) : ℤ := if k ∈ S then 1 else 0
def B (S : Finset ℕ) (k : ℕ) : ℤ := if k ∈ S then if count S k % 3 = 0 then 1 else -2 else 0

lemma saw_bounds (S : Finset ℕ) (k : ℕ) : 0 ≤ saw S k ∧ saw S k ≤ 2 := by
  unfold saw
  exact_mod_cast (show 0 ≤ 2*count S k%3 ∧ 2*count S k%3 ≤ 2 by omega)

lemma count_step (S : Finset ℕ) (k : ℕ) :
    count S (k+1) = count S k + if k ∈ S then 1 else 0 := by
  unfold count
  by_cases h : k ∈ S
  · have e : S.filter (· < k+1) = insert k (S.filter (· < k)) := by
      ext i
      simp only [mem_filter,mem_insert]
      by_cases hi : i = k
      · simp [hi,h]
      · grind
    rw [e,card_insert_of_notMem (by simp),ite_eq_left h]
  have e : S.filter (· < k+1) = S.filter (· < k) := by
    ext i
    simp only [mem_filter]
    grind
  rw [e,ite_eq_right h,add_zero]

lemma saw_step (S : Finset ℕ) (k : ℕ) :
    saw S (k+1) - saw S k = (A S k:ℝ) + B S k := by
  unfold saw A B
  rw [count_step]
  by_cases h : k ∈ S
  · rw [ite_eq_left h,ite_eq_left h,ite_eq_left h]
    have he : 2 * count S k % 3 = (2 * (count S k % 3)) % 3 := by rw [Nat.mul_mod 2 (count S k)]
    split_ifs with hc
    · exact_mod_cast (show ((2 * (count S k+1)%3:ℕ):ℤ) - ((2*count S k%3:ℕ):ℤ) = (1:ℤ)+1 by omega)
    · exact_mod_cast (show ((2 * (count S k+1)%3:ℕ):ℤ) - ((2*count S k%3:ℕ):ℤ) = (1:ℤ)+(-2) by omega)
  simp [h]

def walk (S : Finset ℕ) (f : ℕ → ℝ) (a b : ℕ) :=
    ∑ k ∈ Ico a b, (saw S (k+1) - saw S k) * f k

lemma rising (S : Finset ℕ) (f : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b)
    (hf : ∀ i, a ≤ i → 0 ≤ f i) (hi : ∀ i, a ≤ i → f i ≤ f (i+1)) :
    (saw S b - 2) * f b ≤ walk S f a b ∧ walk S f a b ≤ saw S b * f b := by
  induction b, hab using Nat.le_induction with
  | base =>
    simp only [walk,Ico_self,sum_empty]
    exact ⟨mul_nonpos_of_nonpos_of_nonneg (by linarith [(saw_bounds S a).2]) (hf a le_rfl),
      mul_nonneg (saw_bounds S a).1 (hf a le_rfl)⟩
  | succ b hab ih =>
    have e : walk S f a (b+1) = walk S f a b + (saw S (b+1)-saw S b)*f b :=
      sum_Ico_succ_top hab _
    have h0 := (saw_bounds S (b+1)).1
    have h2 := (saw_bounds S (b+1)).2
    rw [e]
    constructor
    · nlinarith [ih.1,mul_le_mul_of_nonpos_left (hi b hab) (sub_nonpos.mpr h2)]
    · nlinarith [ih.2,mul_le_mul_of_nonneg_left (hi b hab) h0]

lemma falling (S : Finset ℕ) (f : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b)
    (hf : ∀ i, a ≤ i → 0 ≤ f i) (hi : ∀ i, a ≤ i → f (i+1) ≤ f i) :
    -(saw S a)*f a ≤ walk S f a b ∧ walk S f a b ≤ (2 - saw S a)*f a := by
  induction hab using Nat.decreasingInduction with
  | self =>
    simp only [walk,Ico_self,sum_empty,neg_mul]
    exact ⟨neg_nonpos.mpr (mul_nonneg (saw_bounds S b).1 (hf b le_rfl)),
      mul_nonneg (sub_nonneg.mpr (saw_bounds S b).2) (hf b le_rfl)⟩
  | of_succ a ha ih =>
    have e : walk S f a b = (saw S (a+1)-saw S a)*f a + walk S f (a+1) b :=
      sum_eq_sum_Ico_succ_bot ha _
    have h := ih (fun i h => hf i (by omega)) (fun i h => hi i (by omega))
    rw [e]
    constructor
    · nlinarith [h.1,mul_le_mul_of_nonneg_left (hi a le_rfl) (saw_bounds S (a+1)).1]
    · nlinarith [h.2,mul_le_mul_of_nonneg_left (hi a le_rfl)
        (sub_nonneg.mpr (saw_bounds S (a+1)).2)]

lemma lambda_fall {i : ℕ} (hi : 23 ≤ i) : price (i+1) ≤ price i := by
  have aux (x : ℝ) (hx : 23 ≤ x) : (x+1-1)/(x+1)^2 * log (x+1) ≤ (x-1)/x^2 * log x := by
    have h0 : 0 < x := by linarith
    have h2 : 2 ≤ log x := by
      rw [le_log_iff_exp_le h0,show (2:ℝ)=1+1 by norm_num,exp_add]
      nlinarith [exp_one_lt_three, exp_pos 1]
    have h1 := log_le_sub_one_of_pos (show (0:ℝ)<(x+1)/x by positivity)
    rw [log_div (by positivity) h0.ne'] at h1
    have h3 : log (x+1) ≤ log x + 1/x := by
      rw [add_div,div_self h0.ne'] at h1
      linarith
    refine le_trans (mul_le_mul_of_nonneg_left h3 (by
      exact div_nonneg (by linarith) (by positivity))) ?_
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right h2 (show 0 ≤ x^2-x-1 by nlinarith)]
  simpa only [price,Nat.cast_add,Nat.cast_one] using aux i (by exact_mod_cast hi)

def band (X : ℕ) := (Ioc X (2*X)).filter good

lemma parity (S : Finset ℕ) (k : ℕ) :
    mark (A S k) ∧ mark (B S k) ∧ (A S k ≠ 0 ↔ k ∈ S) ∧ (B S k ≠ 0 ↔ k ∈ S) := by
  unfold A B mark
  split_ifs <;> simp_all

lemma band_error {X : ℕ} (hx : 23 < X) (hs : S ⊆ band X) :
    |turnSum (band X) (A S) price - turnSum (band X) (B S) price -
      2*evenSum (band X) (A S) price| ≤ 2 * log (2*X) / X := by
  let a := X+1
  let b := 2*X+1
  have eq : turnSum (band X) (A S) price - turnSum (band X) (B S) price -
      2*evenSum (band X) (A S) price = -walk S price a b := by
    unfold turnSum evenSum band walk
    rw [sum_filter,sum_filter,sum_filter,← Ico_add_one_add_one_eq_Ioc]
    simp only [mul_sum,← sum_sub_distrib,← sum_neg_distrib]
    apply sum_congr rfl
    intro i hi
    rw [saw_step]
    by_cases h : i ∈ S
    · have hg := (mem_filter.mp (hs h)).2
      by_cases hv : count S i % 3 = 0 <;> norm_num [A,B,h,hg,hv]; ring
    simp [A,B,h]
  have hpos (k : ℕ) (hk : a ≤ k) : 0 ≤ price k := by
    have hk' : 1 ≤ (k:ℝ) := by exact_mod_cast (show 1 ≤ k by unfold a at hk; omega)
    exact mul_nonneg (div_nonneg (by linarith) (by positivity)) (log_nonneg hk')
  have h := falling S price (show a ≤ b by unfold a b;omega) hpos
      (fun k hk => lambda_fall (by unfold a at hk;omega))
  have ha : price a ≤ log (2*X) / X := by
    have hX : 0 < (X:ℝ) := by exact_mod_cast (show 0 < X by omega)
    have hx' : (X:ℝ) ≤ a := by exact_mod_cast (show X ≤ a by unfold a;omega)
    have ha' : 1 ≤ (a:ℝ) := by exact_mod_cast (show 1 ≤ a by unfold a;omega)
    have hu : (a:ℝ) ≤ 2*X := by exact_mod_cast (show a ≤ 2*X by unfold a;omega)
    have h0 : 0 < (a:ℝ) := by linarith
    rw [price,show log (2*(X:ℝ))/X = (X:ℝ)⁻¹ * log (2*X) by ring]
    ·
        apply mul_le_mul _ (log_le_log h0 hu) (log_nonneg ha') (by positivity)
        field_simp
        nlinarith
  rw [eq,abs_neg,abs_le]
  obtain ⟨h0,h2⟩ := saw_bounds S a
  rw [mul_div_assoc]
  constructor <;> nlinarith [h.1,h.2,hpos a le_rfl]

#print axioms saw_step
#print axioms rising
#print axioms falling
#print axioms lambda_fall
#print axioms band_error

variable {X : ℕ}
def L (X : ℕ) (i : ℕ) := log (max 1 (min (i:ℝ) (2*X)))

lemma active_iff (hp : good p) (u : ℝ) :
    u ∈ I p ↔ p ∈ Ico ⌈exp u/2⌉₊ ⌈exp u⌉₊ := by
  have h0 : 0 < (p:ℝ) := by exact_mod_cast hp.1.pos
  rw [I,Set.mem_Ioc,mem_Ico,log_lt_iff_lt_exp h0,le_log_iff_exp_le (by positivity),
    Nat.ceil_le,Nat.lt_ceil]
  constructor <;> rintro ⟨h1,h2⟩ <;> constructor <;> linarith

lemma dyadic_trace (S : Finset ℕ) (hs : ∀ i ∈ S, good i)
    (hm : ∀ i, i ∉ S → m i = 0) (u : ℝ) :
    trace m u = exp (-u/2) * ∑ p ∈ Ico ⌈exp u/2⌉₊ ⌈exp u⌉₊, (m p:ℝ)*log p := by
  unfold trace
  rw [tsum_eq_sum (s:=Ico ⌈exp u/2⌉₊ ⌈exp u⌉₊) (by
    intro p he
    split
    · rename_i h
      exact False.elim (he ((active_iff h.1 u).mp h.2))
    · rfl)]
  congr 1
  apply sum_congr rfl
  intro i hi
  by_cases h : i ∈ S
  · exact ite_eq_left ⟨hs i h,(active_iff (hs i h) u).mpr hi⟩
  simp [hm i h]

theorem pointwise (hx : 23 < X) (hs : S ⊆ band X) (u : ℝ) :
    abs (|trace (A S) u| - |trace (B S) u|) ≤ |trace (A S) u + trace (B S) u| ∧
    |trace (A S) u + trace (B S) u| ≤ (2*log (2*X))*exp (-u/2) := by
  constructor
  · simpa [sub_neg_eq_add] using abs_abs_sub_abs_le_abs_sub (trace (A S) u) (-trace (B S) u)
  let a := ⌈exp u/2⌉₊
  let b := ⌈exp u⌉₊
  have hab : a ≤ b := Nat.ceil_mono (show exp u / 2 ≤ exp u by linarith [exp_pos u])
  have hgood (i : ℕ) (hi : i ∈ S) : good i := (mem_filter.mp (hs hi)).2
  have eq : trace (A S) u + trace (B S) u = exp (-u/2) * walk S (L X) a b := by
    rw [dyadic_trace S hgood (m:=A S) (fun i hi => by simp [A,hi]),
      dyadic_trace S hgood (m:=B S) (fun i hi => by simp [B,hi]), ← mul_add,← sum_add_distrib]
    congr 1
    unfold walk
    apply sum_congr rfl
    intro i _
    rw [saw_step]
    by_cases hi : i ∈ S
    · have h := mem_Ioc.mp (mem_filter.mp (hs hi)).1
      have hl : 1 ≤ (i:ℝ) := by exact_mod_cast (show 1 ≤ i by omega)
      have hr : (i:ℝ) ≤ 2*X := by exact_mod_cast h.2
      rw [L,min_eq_left hr,max_eq_right hl,add_mul]
    simp [A,B,hi]
  have hf (i : ℕ) (_ : a ≤ i) : 0 ≤ L X i := log_nonneg (le_max_left _ _)
  have hi (i : ℕ) (_ : a ≤ i) : L X i ≤ L X (i+1) := by
    apply log_le_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
    exact max_le_max le_rfl (min_le_min (by exact_mod_cast Nat.le_succ i) le_rfl)
  have he := rising S (L X) hab hf hi
  have hb : L X b ≤ log (2*X) := by
    apply log_le_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
    exact max_le (by exact_mod_cast (show 1 ≤ 2*X by omega)) (min_le_right _ _)
  rw [eq,abs_mul,abs_of_pos (exp_pos _),mul_comm]
  apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
  obtain ⟨h0,h2⟩ := saw_bounds S b
  rw [abs_le]
  constructor <;> nlinarith [he.1,he.2,hf b hab]

#print axioms pointwise

def window (X : ℕ) := Set.Ioc (log (X:ℝ)) (log (4*X:ℝ))
def total (X : ℕ) (m : ℕ → ℤ) (v : ℝ → ℝ) := ∫ u in window X, v u * |trace m u|

lemma trace_finite (hm : ∀ p, p ∉ S → m p = 0) (hs : ∀ p ∈ S, good p)
    (v : ℝ → ℝ) (u : ℝ) : v u * trace m u = ∑ p ∈ S, (I p).indicator
      (fun t => (m p:ℝ) * log p * (v t * exp (-t/2))) u := by
  unfold trace
  rw [tsum_eq_sum (s:=S) (by intro p hp; simp [hm p hp]),← mul_assoc,mul_sum]
  apply sum_congr rfl
  intro p hp
  by_cases h : u ∈ I p
  · simp [hs p hp,h];ring
  simp [h]

lemma total_int (hm : ∀ p, p ∉ S → m p = 0) (hs : ∀ p ∈ S, good p)
    {v : ℝ → ℝ} (hv : Continuous v) (hn : ∀ u ∈ D, 0 ≤ v u)
    (hD : MeasurableSet D) : IntegrableOn (fun u => v u * |trace m u|) D := by
  have ht : Integrable (fun u => v u * trace m u) := by
    simp_rw [trace_finite hm hs v]
    apply integrable_finsetSum
    intro p _
    apply (integrable_indicator_iff (show MeasurableSet (I p) from measurableSet_Ioc)).mpr
    apply Continuous.integrableOn_Ioc
    fun_prop
  rw [integrableOn_congr_fun (g:=fun u => |v u * trace m u|) (by
    intro u hu; simp [abs_mul,abs_of_nonneg (hn u hu)]) hD]
  exact ht.abs.integrableOn

lemma window_lower (hx : 23 < X) (u : ℝ) (h : u ∈ window X) : log 2 ≤ u :=
  (log_le_log (by norm_num) (by exact_mod_cast (show 2 ≤ X by omega))).trans h.1.le

lemma total_bound (hx : 23 < X) (hs : S ⊆ band X)
    {v : ℝ → ℝ} (hv : Continuous v) (hn : ∀ u ∈ window X, 0 ≤ v u) :
    |total X (A S) v - total X (B S) v| ≤
      2*log (2*X) * ∫ u in window X, v u * exp (-u/2) := by
  have hgood (p : ℕ) (hp : p ∈ S) := (mem_filter.mp (hs hp)).2
  have h1 := total_int (m:=A S) (fun p hp => by simp [A,hp]) hgood hv hn measurableSet_Ioc
  have h2 := total_int (m:=B S) (fun p hp => by simp [B,hp]) hgood hv hn measurableSet_Ioc
  unfold total
  rw [← integral_sub h1 h2,← Real.norm_eq_abs,← integral_const_mul]
  refine (MeasureTheory.norm_integral_le_integral_norm _).trans ?_
  apply setIntegral_mono_on (h1.sub h2).norm (Continuous.integrableOn_Ioc (by fun_prop)) measurableSet_Ioc
  intro u hu
  simp only [Pi.sub_apply,Real.norm_eq_abs,← mul_sub,abs_mul,abs_of_nonneg (hn u hu)]
  have hb := (pointwise hx hs u).1.trans (pointwise hx hs u).2
  exact (mul_le_mul_of_nonneg_left hb (hn u hu)).trans_eq (by ring)

lemma ordinary_kernel (hx : 23 < X) :
    (∫ u in window X, (1:ℝ)*exp (-u/2)) = 1/√(X:ℝ) := by
  have h0 : 0 < (X:ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hl := log_le_log h0 (show (X:ℝ) ≤ 4*X by linarith)
  have ha (t : ℝ) (ht : 0 < t) : exp ((-1/2)*log t) = 1/√t := by
    have h : exp ((1/2)*log t) = √t := by
      symm
      apply (Real.sqrt_eq_iff_eq_sq ht.le (exp_pos _).le).mpr
      rw [sq, ← exp_add, show (1/2)*log t+(1/2)*log t=log t by ring,exp_log ht]
    rw [neg_div,neg_mul,exp_neg,h,one_div]
  rw [show (fun u : ℝ => (1:ℝ)*exp (-u/2)) = (fun u => exp ((-1/2)*u)) by
    funext u; rw [one_mul,show -u/2=(-1/2)*u by ring]]
  rw [window,← intervalIntegral.integral_of_le hl,
      intervalIntegral.integral_comp_mul_left Real.exp (by norm_num : (-1/2:ℝ) ≠ 0),
      integral_exp,smul_eq_mul,ha _ (by positivity),ha _ h0,
      Real.sqrt_mul (by norm_num), show √(4:ℝ)=2 by exact (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num)]
  ring

lemma weighted_kernel (hx : 23 < X) :
    (∫ u in window X, W u*exp (-u/2)) = 3/(2*(X:ℝ)) - 5/(4*(X:ℝ)^2) := by
  have h0 : 0 < (X:ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hl := log_le_log h0 (show (X:ℝ) ≤ 4*X by linarith)
  rw [window,← intervalIntegral.integral_of_le hl,kernel_integral,exp_log h0,
    exp_log (by positivity)]
  unfold primitiveWeight
  field_simp
  ring

#print axioms total_bound
#print axioms ordinary_kernel
#print axioms weighted_kernel

theorem construction (hx : 23 < X) (hs : S ⊆ band X) :
    (∀ p, mark (A S p) ∧ mark (B S p) ∧ (A S p ≠ 0 ↔ p ∈ S) ∧ (B S p ≠ 0 ↔ p ∈ S)) ∧
    |total X (A S) (fun _ => 1) - total X (B S) (fun _ => 1)| ≤
      2*log (2*X) / √(X:ℝ) ∧
    |total X (A S) W - total X (B S) W| ≤
      2*log (2*X) * (3/(2*(X:ℝ))-5/(4*(X:ℝ)^2)) ∧
    |turnSum (band X) (A S) price - turnSum (band X) (B S) price -
      2*evenSum (band X) (A S) price| ≤ 2 * log (2*X) / X := by
  refine ⟨parity S,?_,?_,band_error hx hs⟩
  · have h := total_bound hx hs (v:=fun _ => 1) continuous_const (fun _ _ => le_rfl.trans zero_le_one)
    rw [ordinary_kernel hx,← mul_div_assoc,mul_one] at h
    exact h
  · have h := total_bound hx hs (v:=W) (by unfold W;fun_prop)
      (fun u hu => (W_pos (window_lower hx u hu)).le)
    rw [weighted_kernel hx] at h
    exact h
#print axioms construction

lemma complete (hx : 23 < X) (hp : p ∈ band X) : ω (window X) p = price p := by
  obtain ⟨hb,hg⟩ := mem_filter.mp hp
  obtain ⟨h1,h2⟩ := mem_Ioc.mp hb
  have h0 : 0 < (X:ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hp0 : 0 < (p:ℝ) := by exact_mod_cast hg.1.pos
  apply covered hg
  filter_upwards with u h
  exact ⟨lt_trans (log_lt_log h0 (by exact_mod_cast h1)) h.1,
    h.2.trans (log_le_log (by positivity) (by exact_mod_cast (show 2*p ≤ 4*X by omega)))⟩

lemma signed_complete (hx : 23 < X) (hm : ∀ p ∈ band X, mark (m p))
    (hz : ∀ p, p ∉ band X → m p = 0) :
    net (band X) m price = positive (window X) m - negative (window X) m ∧
      0 ≤ positive (window X) m ∧ positive (window X) m ≤ evenSum (band X) m price := by
  have hg (p : ℕ) (hp : p ∈ band X) := (mem_filter.mp hp).2
  let g (u : ℝ) := ∑ p ∈ band X, (m p:ℝ) * pulse p u
  have he (u : ℝ) : W u * trace m u = g u := by
    rw [trace_finite hz hg]
    apply sum_congr rfl
    intro i _
    by_cases h : u ∈ I i
    · simp [pulse,h]; ring
    simp [pulse,h]
  have hp : positive (window X) m = ∫ u in window X, max (g u) 0 := by
    apply setIntegral_congr_fun measurableSet_Ioc
    intro u hu
    dsimp only
    rw [mul_max_of_nonneg _ _ (W_pos (window_lower hx u hu)).le,mul_zero,he]
  have hn : negative (window X) m = ∫ u in window X, max (-g u) 0 := by
    apply setIntegral_congr_fun measurableSet_Ioc
    intro u hu
    dsimp only
    rw [mul_max_of_nonneg _ _ (W_pos (window_lower hx u hu)).le,mul_zero,mul_neg,he]
  have h : net (band X) m (ω (window X)) = positive (window X) m - negative (window X) m ∧
      3 * positive (window X) m ≤ turnSum (band X) m (ω (window X)) := by
    rw [hp,hn]
    exact pulse_integral (MeasureTheory.volume.restrict (window X)) hm pulse
      (fun p _ => (pulse_int p).integrableOn) (fun p h => pulse_nonneg (hg p h))
  refine ⟨?_,?_,?_⟩
  · rw [← h.1]
    apply sum_congr rfl
    intro i hi
    rw [complete hx hi]
  · rw [hp]
    exact integral_nonneg fun _ => le_max_right _ _
  have hb : turnSum (band X) m (ω (window X)) ≤ 3 * evenSum (band X) m price := by
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply sum_le_sum
    intro i hi
    have h0 := (bounds (window X) (hg i hi)).1
    rw [← complete hx hi]
    rcases hm i hi with e|e|e <;> norm_num [e]; exact h0
  linarith [h.2]

lemma total_eq (hx : 23 < X) (hz : ∀ p, p ∉ band X → m p = 0) :
    total X m W = positive (window X) m + negative (window X) m := by
  have hg (p : ℕ) (hp : p ∈ band X) := (mem_filter.mp hp).2
  have hi : Integrable (fun u => W u * trace m u) := by
    simp_rw [trace_finite hz hg W]
    apply integrable_finsetSum
    intro p _
    apply (integrable_indicator_iff (show MeasurableSet (I p) from measurableSet_Ioc)).mpr
    apply Continuous.integrableOn_Ioc
    unfold W
    fun_prop
  have hW (u : ℝ) (hu : u ∈ window X) := (W_pos (window_lower hx u hu)).le
  have hp : positive (window X) m = ∫ u in window X, max (W u * trace m u) 0 := by
    apply setIntegral_congr_fun measurableSet_Ioc
    intro u hu
    dsimp only
    rw [mul_max_of_nonneg _ _ (hW u hu),mul_zero]
  have hn : negative (window X) m = ∫ u in window X, max (-(W u * trace m u)) 0 := by
    apply setIntegral_congr_fun measurableSet_Ioc
    intro u hu
    dsimp only
    rw [mul_max_of_nonneg _ _ (hW u hu),mul_zero,mul_neg]
  rw [hp,hn,← integral_add hi.pos_part.integrableOn hi.neg_part.integrableOn]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro u hu
  dsimp only
  rw [show W u * |trace m u| = |W u * trace m u| by rw [abs_mul,abs_of_nonneg (hW u hu)]]
  rcases le_total 0 (W u * trace m u) with h|h
  · rw [abs_of_nonneg h,max_eq_left h,max_eq_right (neg_nonpos.mpr h),add_zero]
  · rw [abs_of_nonpos h,max_eq_right h,max_eq_left (neg_nonneg.mpr h),zero_add]

theorem universal (hx : 23 < X) {n : ℕ → ℤ}
    (hm : ∀ p ∈ band X, mark (m p)) (hn : ∀ p ∈ band X, mark (n p))
    (hz : ∀ p, p ∉ band X → m p = 0) (hy : ∀ p, p ∉ band X → n p = 0)
    (same : ∀ p ∈ band X, m p ≠ 0 ↔ n p ≠ 0) :
    |turnSum (band X) m price - turnSum (band X) n price| ≤
      2 * evenSum (band X) m price + |total X m W - total X n W| := by
  obtain ⟨he,h0,h1⟩ := signed_complete hx hm hz
  obtain ⟨he',h0',h1'⟩ := signed_complete hx hn hy
  rw [total_eq hx hz, total_eq hx hy]
  exact limitation hm hn same price he he' h0 h0' h1 h1'

#print axioms universal

open Filter Topology
def θratio (n : ℕ) : ℝ := Chebyshev.theta n / n
def raw (X : ℕ) : ℝ := ∑ p ∈ band X, log (p:ℝ) / p
def remainder (X : ℕ) :=
  ∑ i ∈ Ico X (2*X), (θratio i - 1) / ((i:ℝ)+1)

lemma θ_step (n : ℕ) : Chebyshev.theta (n+1:ℕ) = Chebyshev.theta n +
    (if Nat.Prime (n+1) then log ((n+1:ℕ):ℝ) else 0) := by
  rw [Chebyshev.theta,Chebyshev.theta,Nat.floor_natCast,Nat.floor_natCast,
      sum_filter,sum_filter,← Ico_add_one_add_one_eq_Ioc,← Ico_add_one_add_one_eq_Ioc,
      sum_Ico_succ_top (by omega : 0+1 ≤ n+1)]

lemma raw_identity (hx : 23 < X) :
    raw X = θratio (2*X) - θratio X + ((harmonic (2*X):ℝ) - harmonic X) + remainder X := by
  let H (n : ℕ) := (harmonic n : ℝ)
  rw [raw,band,sum_filter,← Ico_add_one_add_one_eq_Ioc,
      ← sum_Ico_add', ← sum_Ico_sub θratio (by omega : X ≤ 2*X),
      show ((harmonic (2*X):ℝ)-harmonic X) = ∑ i ∈ Ico X (2*X), (H (i+1)-H i)
        from (sum_Ico_sub H (by omega)).symm, remainder,← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  have hi' := (mem_Ico.mp hi).1
  have hi0 : 0 < (i:ℝ) := by exact_mod_cast (show 0 < i by omega)
  have hne : i+1 ≠ 23 := by omega
  unfold H θratio good
  rw [harmonic_succ,θ_step]
  simp only [hne,ne_eq,not_false_eq_true,and_true]
  push_cast
  split <;> field_simp <;> ring

lemma θ_limit : Tendsto θratio atTop (𝓝 1) :=
  Chebyshev.tendsto_theta_div_atTop.comp tendsto_natCast_atTop_atTop

lemma remainder_limit : Tendsto remainder atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨N,hN⟩ := eventually_atTop.1 ((Metric.tendsto_nhds.mp θ_limit) (ε/2) (by positivity))
  filter_upwards [eventually_ge_atTop N,eventually_gt_atTop 0] with X hX h0
  have h0' : 0 < (X:ℝ) := by exact_mod_cast h0
  rw [Real.dist_eq,sub_zero,remainder]
  calc
    _ ≤ ∑ i ∈ Ico X (2*X), |(θratio i - 1) / ((i:ℝ)+1)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ Ico X (2*X), (ε/2) / (X:ℝ) := by
      apply sum_le_sum
      intro i hi
      have hi' := (mem_Ico.mp hi).1
      have hiR : (X:ℝ) ≤ i := by exact_mod_cast hi'
      rw [abs_div,abs_of_pos (by positivity : (0:ℝ) < i+1)]
      have hb := hN i (hX.trans hi')
      rw [Real.dist_eq] at hb
      exact div_le_div₀ (by positivity) hb.le h0' (by linarith)
    _ = ε/2 := by
      rw [sum_const,Nat.card_Ico,show 2*X-X = X by omega,nsmul_eq_mul]
      field_simp
    _ < ε := by linarith

lemma doubling : Tendsto (fun n : ℕ => 2*n) atTop atTop :=
  tendsto_atTop_mono (fun n => (by omega : n ≤ 2*n)) tendsto_id

lemma harmonic_limit : Tendsto (fun X : ℕ => (harmonic (2*X):ℝ) - harmonic X)
    atTop (𝓝 (log 2)) := by
  have h := ((tendsto_harmonic_sub_log.comp doubling).sub tendsto_harmonic_sub_log).add
    (tendsto_const_nhds (x:=log 2))
  rw [sub_self,zero_add] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with X hX
  simp only [Function.comp_apply,Nat.cast_mul,Nat.cast_ofNat]
  rw [Real.log_mul (by norm_num) (by positivity)]
  ring

lemma raw_limit : Tendsto raw atTop (𝓝 (log 2)) := by
  have h := (((θ_limit.comp doubling).sub θ_limit).add harmonic_limit).add remainder_limit
  rw [sub_self,zero_add,add_zero] at h
  exact h.congr' (by filter_upwards [eventually_gt_atTop 23] with X hX; exact (raw_identity hX).symm)

lemma price_limit : Tendsto (fun X => ∑ p ∈ band X, price p) atTop (𝓝 (log 2)) := by
  have ht := raw_limit.div_atTop tendsto_natCast_atTop_atTop
  have h : Tendsto (fun X => raw X - ∑ p ∈ band X, price p) atTop (𝓝 0) := by
    apply squeeze_zero' _ _ ht
    · filter_upwards with X
      rw [raw,← sum_sub_distrib]
      apply sum_nonneg
      intro p hp
      have h1 := (mem_filter.mp hp).2.1
      have h0 : (0:ℝ) < p := by exact_mod_cast h1.pos
      have h2 := log_nonneg (show (1:ℝ) ≤ p by exact_mod_cast h1.one_lt.le)
      unfold price
      field_simp
      linarith
    filter_upwards [eventually_gt_atTop 0] with X hX
    have hx : (0:ℝ) < X := by exact_mod_cast hX
    rw [raw,← sum_sub_distrib,sum_div]
    apply sum_le_sum
    intro p hp
    have hlt : (X:ℝ) < p := by exact_mod_cast (mem_Ioc.mp (mem_filter.mp hp).1).1
    have h0 := hx.trans hlt
    have h2 := log_nonneg (show (1:ℝ) ≤ p by exact_mod_cast (mem_filter.mp hp).2.1.one_lt.le)
    unfold price
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right hlt.le h2]
  simpa using raw_limit.sub h

lemma error_limit : Tendsto (fun X : ℕ => 2*log (2*X) / X) atTop (𝓝 0) := by
  have h := (isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
    (tendsto_natCast_atTop_atTop.comp doubling)).const_mul 4
  rw [mul_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with X hX
  simp only [Function.comp_apply,id_eq,Nat.cast_mul,Nat.cast_ofNat]
  field_simp
  ring

theorem all_even : Tendsto (fun X => turnSum (band X) (A (band X)) price -
      turnSum (band X) (B (band X)) price) atTop (𝓝 (2*log 2)) := by
  have h : Tendsto (fun X => turnSum (band X) (A (band X)) price -
      turnSum (band X) (B (band X)) price - 2*(∑ p ∈ band X, price p)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) ?_ error_limit
    filter_upwards [eventually_gt_atTop 23] with X hx
    have e : evenSum (band X) (A (band X)) price = ∑ p ∈ band X, price p := by
      apply sum_congr rfl
      intro p hp
      simp [A,hp]
    rw [Real.norm_eq_abs,← e]
    exact band_error hx (Subset.rfl)
  simpa using h.add (price_limit.const_mul 2)

#print axioms raw_identity
#print axioms price_limit
#print axioms all_even
end Orb30.Pulses
end

namespace Orb30.Profile
open Finset
/-- If the signs of two adjacent prefixes change, one of them is small.
The profile bound forces both prefixes to be small. -/
lemma crossing {a b c d δ w : ℝ} (hp : abs (|a|-|b|) ≤ δ)
    (hx : |c-a| ≤ w) (hy : |d-b| ≤ w)
    (h : (0 ≤ a*b ∧ c*d < 0) ∨ (a*b < 0 ∧ 0 ≤ c*d)) :
    |a| ≤ w+δ ∧ |b| ≤ w+δ := by
  have hw := (abs_nonneg _).trans hx
  have e : |a| ≤ w ∨ |b| ≤ w := by
    by_contra! hbad
    rw [abs_le] at hx hy
    have alt {x : ℝ} (hx : w < |x|) : w < x ∨ x < -w := by
      by_contra! hn
      exact (not_le.mpr hx) (abs_le.mpr ⟨hn.2,hn.1⟩)
    rcases alt hbad.1 with h1|h1 <;> rcases alt hbad.2 with h2|h2
    · have h3 := mul_pos (by linarith : 0 < a) (by linarith : 0 < b)
      have h4 := mul_pos (by linarith : 0 < c) (by linarith : 0 < d)
      rcases h with h|h <;> linarith
    · have h3 := mul_neg_of_pos_of_neg (by linarith : 0 < a) (by linarith : b < 0)
      have h4 := mul_neg_of_pos_of_neg (by linarith : 0 < c) (by linarith : d < 0)
      rcases h with h|h <;> linarith
    · have h3 := mul_neg_of_neg_of_pos (by linarith : a < 0) (by linarith : 0 < b)
      have h4 := mul_neg_of_neg_of_pos (by linarith : c < 0) (by linarith : 0 < d)
      rcases h with h|h <;> linarith
    · have h3 := mul_pos_of_neg_of_neg (by linarith : a < 0) (by linarith : b < 0)
      have h4 := mul_pos_of_neg_of_neg (by linarith : c < 0) (by linarith : d < 0)
      rcases h with h|h <;> linarith
  rw [abs_le] at hp
  rcases e with h|h <;> constructor <;> linarith

lemma signs {a b δ : ℝ} (h : abs (|a|-|b|) ≤ δ) :
    (0 ≤ a*b → |a-b| ≤ δ) ∧ (a*b < 0 → |a+b| ≤ δ) := by
  constructor
  · intro e
    rcases mul_nonneg_iff.mp e with ⟨h1,h2⟩|⟨h1,h2⟩
    · rwa [abs_of_nonneg h1,abs_of_nonneg h2] at h
    rwa [abs_of_nonpos h1,abs_of_nonpos h2,show -a- -b = -(a-b) by ring,abs_neg] at h
  intro e
  rcases mul_neg_iff.mp e with ⟨h1,h2⟩|⟨h1,h2⟩
  · rw [abs_of_pos h1,abs_of_neg h2,sub_neg_eq_add] at h
    exact h
  rw [abs_of_neg h1,abs_of_pos h2,show -a-b = -(a+b) by ring,abs_neg] at h
  exact h

lemma change_idx {i j : ℕ} (hij : i ≤ j) (P : ℕ → Prop) (h : ¬(P i ↔ P j)) :
    ∃ k, i ≤ k ∧ k < j ∧ ¬(P k ↔ P (k+1)) := by
  by_contra! he
  apply h
  clear h
  induction j,hij using Nat.le_induction with
  | base => rfl
  | succ j hj ih =>
    exact (ih (fun k hk hkj => he k hk (by omega))).trans (he j hj (by omega))

/- Finite version of the factor two profile estimate. T is a cumulative
log-prime mass and w bounds a single step. No differentiation is needed. -/
set_option maxHeartbeats 900000 in
theorem profile {i j : ℕ} (hij : i ≤ j) (A B T : ℕ → ℝ) {δ w : ℝ}
    (hw : 0 ≤ w) (ht : Monotone T)
    (ha : ∀ k l, i ≤ k → k ≤ l → l ≤ j → A l - A k ≤ T l - T k)
    (hb : ∀ k l, i ≤ k → k ≤ l → l ≤ j → B l - B k ≤ T l - T k)
    (hs : ∀ k, i ≤ k → k < j → |A (k+1)-A k| ≤ w ∧ |B (k+1)-B k| ≤ w)
    (hp : ∀ k, i ≤ k → k ≤ j → abs (|A k| - |B k|) ≤ δ) :
    |(A j-B j)-(A i-B i)| ≤ 2*(T j-T i)+4*δ+2*w := by
  have hd := (abs_nonneg _).trans (hp i le_rfl hij)
  have hm := ht hij
  have hi := signs (hp i le_rfl hij)
  have hj := signs (hp j hij le_rfl)
  let P (k : ℕ) := 0 ≤ A k*B k
  have small (h : ¬(P i ↔ P j)) :
      ∃ k, i ≤ k ∧ k ≤ j ∧ |A k| ≤ w+δ ∧ |B k| ≤ w+δ := by
    obtain ⟨k,h1,h2,h3⟩ := change_idx hij P h
    refine ⟨k,h1,h2.le,crossing (hp k h1 h2.le) (hs k h1 h2).1 (hs k h1 h2).2 ?_⟩
    unfold P at h3
    by_cases e : 0 ≤ A k*B k
    · exact Or.inl ⟨e,lt_of_not_ge (fun he => h3 (iff_of_true e he))⟩
    exact Or.inr ⟨lt_of_not_ge e,of_not_not (fun he => h3 (iff_of_false e he))⟩
  rw [abs_le]
  by_cases pi : P i <;> by_cases pj : P j
  · constructor <;> linarith [abs_le.mp (hi.1 pi),abs_le.mp (hj.1 pj)]
  · obtain ⟨k,hk,hl,h1,h2⟩ := small (fun e => pj (e.mp pi))
    constructor <;> linarith [abs_le.mp h1,abs_le.mp h2,abs_le.mp (hi.1 pi),
      abs_le.mp (hj.2 (lt_of_not_ge pj)),ha k j hk hl le_rfl,hb k j hk hl le_rfl,ht hk]
  · obtain ⟨k,hk,hl,h1,h2⟩ := small (fun e => pi (e.mpr pj))
    constructor <;> linarith [abs_le.mp h1,abs_le.mp h2,abs_le.mp (hj.1 pj),
      abs_le.mp (hi.2 (lt_of_not_ge pi)),ha i k le_rfl hk hl,hb i k le_rfl hk hl,ht hl]
  constructor <;> linarith [abs_le.mp (hi.2 (lt_of_not_ge pi)),
    abs_le.mp (hj.2 (lt_of_not_ge pj)),ha i j le_rfl hij le_rfl,hb i j le_rfl hij le_rfl]
#print axioms profile

open Filter Topology
/-- Passage from the finite profile estimate to the limiting sharp
increment estimate. The endpoint values and mass can use any subsequence. -/
lemma sharp_increment {a b c d m : ℝ} {A B C D M δ w : ℕ → ℝ}
    (ha : Tendsto A atTop (𝓝 a)) (hb : Tendsto B atTop (𝓝 b))
    (hc : Tendsto C atTop (𝓝 c)) (hd : Tendsto D atTop (𝓝 d))
    (hm : Tendsto M atTop (𝓝 m)) (hp : Tendsto δ atTop (𝓝 0)) (hw : Tendsto w atTop (𝓝 0))
    (h : ∀ᶠ n in atTop, |(A n-B n)-(C n-D n)| ≤ 2*M n+4*δ n+2*w n) :
    |(a-b)-(c-d)| ≤ 2*m := by
  have hx := ((ha.sub hb).sub (hc.sub hd)).abs
  have hy := ((hm.const_mul 2).add (hp.const_mul 4)).add (hw.const_mul 2)
  simpa only [mul_zero, add_zero] using le_of_tendsto_of_tendsto hx hy h

#print axioms sharp_increment
end Orb30.Profile

namespace Orb30.Median
open Finset
/-- A nearest-prefix cut with discrepancy at most the largest single
weight. This also allows zero weights and the empty list. -/
theorem cut (f : ℕ → ℝ) (n : ℕ) {w : ℝ} (hw : 0 ≤ w)
    (hf : ∀ i < n, 0 ≤ f i ∧ f i ≤ w) :
    ∃ k ≤ n, |2*(∑ i ∈ range k, f i) - ∑ i ∈ range n, f i| ≤ w := by
  let D (k : ℕ) := 2*(∑ i ∈ range k, f i) - ∑ i ∈ range n, f i
  have ht : 0 ≤ ∑ i ∈ range n, f i := sum_nonneg fun i hi => (hf i (mem_range.mp hi)).1
  have hm : ∃ k : ℕ, 0 ≤ D k := ⟨n,by unfold D; linarith⟩
  let k := Nat.find hm
  have hkn : k ≤ n := Nat.find_min' hm (by unfold D; linarith)
  have hk : 0 ≤ D k := Nat.find_spec hm
  by_cases h : D k ≤ w
  · exact ⟨k,hkn,(abs_of_nonneg hk).trans_le h⟩
  have k0 : k ≠ 0 := by
    intro he
    rw [he] at h
    simp only [D,range_zero,sum_empty] at h
    linarith
  have hs : ¬0 ≤ D (k-1) := Nat.find_min hm (show k-1 < k by omega)
  have he : D k = D (k-1) + 2*f (k-1) := by
    have hu : (∑ i ∈ range k, f i) = (∑ i ∈ range (k-1), f i) + f (k-1) := by
      simpa only [Nat.sub_add_cancel (show 1 ≤ k by omega)] using sum_range_succ f (k-1)
    unfold D
    rw [hu]
    ring
  refine ⟨k-1,by omega,?_⟩
  change |D (k-1)| ≤ w
  rw [abs_le]
  constructor <;> linarith [(hf (k-1) (by omega)).2]

#print axioms cut
end Orb30.Median
