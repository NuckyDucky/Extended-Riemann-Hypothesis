import Transfer30
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Analysis.PSeries
import Mathlib.Tactic.LinearCombination
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Tactic.NormNum.Prime

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.Data.Nat.Prime.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.FieldSimp


namespace OrbCharacter30
open Finset Filter Topology
noncomputable section
local instance : Fact (Nat.Prime 23) := ⟨by norm_num⟩

/-- B(k) is the partial sum through the residue k in one period. -/
def B (x : ZMod 23) : ℤ :=
  match x.val with
  | 0 | 22 => 0
  | 1 | 21 => 1
  | 2 | 20 => 2
  | 3 | 5 | 7 | 11 | 15 | 17 | 19 => 3
  | 9 | 13 => 5
  | _ => 4

set_option maxHeartbeats 800000 in
theorem table : ∀ x : ZMod 23,
    0 ≤ B x ∧ B x ≤ 5 ∧
    (x+1=0 → B (x+1)-B x=0) ∧
    ((x+1)^11=1 → B (x+1)-B x=1) ∧
    ((x+1)^11= -1 → B (x+1)-B x= -1) := by decide +kernel

def chi (n : ℕ) : ℤ := legendreSym 23 n
theorem step (n : ℕ) : chi (n+1) = B ((n:ZMod 23)+1) - B n := by
  obtain ⟨_,_,h₀,h₁,h₂⟩ := table n
  have hp : (chi (n+1) : ZMod 23) = ((n:ZMod 23)+1)^11 := by
    unfold chi
    rw [legendreSym.eq_pow]
    norm_num
  by_cases h : (((↑(n+1 : ℕ) : ℤ) : ZMod 23)) = 0
  · rw [chi,(legendreSym.eq_zero_iff _ _).mpr h]
    exact (h₀ (by simpa using h)).symm
  rcases legendreSym.eq_one_or_neg_one 23 h with h|h
  · change chi (n+1) = 1 at h
    rw [h] at hp ⊢
    exact (h₁ (by simpa using hp.symm)).symm
  · change chi (n+1) = -1 at h
    rw [h] at hp ⊢
    exact (h₂ (by simpa using hp.symm)).symm

theorem partial_sum (N : ℕ) : ∑ i ∈ range N, chi (i+1) = B N := by
  induction N with
  | zero => rw [sum_range_zero]; rfl
  | succ N ih =>
    rw [sum_range_succ,ih,step,Nat.cast_succ]
    ring

def w (n : ℕ) := 1 / Real.sqrt ((n:ℝ)+1)
def c (n : ℕ) : ℝ := B n
def W (N : ℕ) := ∑ n ∈ range N, w n
def S (N : ℕ) := ∑ n ∈ range N, (chi (n+1):ℝ) * w n
def A (N : ℕ) := S N - c N * w N

theorem weights : Antitone w ∧ ∀ n, 0 ≤ w n := by
  constructor
  · intro i j h
    unfold w
    gcongr
  · intro n
    unfold w
    positivity

theorem difference (n : ℕ) :
    S (n+1) = S n + (c (n+1)-c n)*w n := by
  unfold S c
  rw [sum_range_succ,step,Nat.cast_succ,Int.cast_sub]

theorem bounds (n : ℕ) : 0 ≤ c n ∧ c n ≤ 5 ∧ c n ≤ (n:ℝ) := by
  have ht := table n
  unfold c
  refine ⟨by exact_mod_cast ht.1,by exact_mod_cast ht.2.1,?_⟩
  by_cases h : 5 ≤ n
  · exact le_trans (by exact_mod_cast ht.2.1 : (B n:ℝ) ≤ 5) (by exact_mod_cast h)
  have hf : ∀ n : Fin 5, B n.val ≤ (n.val:ℤ) := by decide +kernel
  exact_mod_cast hf ⟨n,by omega⟩

theorem monotone : Monotone A := by
  apply monotone_nat_of_le_succ
  intro n
  unfold A
  rw [difference]
  linarith [mul_le_mul_of_nonneg_left (weights.1 (Nat.le_succ n)) (bounds (n+1)).1]

/-- Exact finite summation by parts using min(5,n) for the upper envelope. -/
theorem majorant (n : ℕ) : S n + ((min n 5:ℕ)-c n)*w n ≤ W (min n 5) := by
  induction n with
  | zero =>
    have e : c 0 = 0 := by unfold c; rw [show B (↑(0:ℕ))=0 by decide,Int.cast_zero]
    simp [S,W,e]
  | succ n ih =>
    have hb : c (n+1) ≤ ((min (n+1) 5 : ℕ):ℝ) := by
      rw [Nat.cast_min]
      exact le_min (bounds _).2.2 (by exact_mod_cast (bounds (n+1)).2.1)
    have ht := mul_le_mul_of_nonneg_left (weights.1 (Nat.le_succ n)) (sub_nonneg.mpr hb)
    rw [difference]
    by_cases h : n < 5
    · rw [min_eq_left (by omega : n+1 ≤ 5)] at ht ⊢
      rw [min_eq_left h.le] at ih
      unfold W at *
      rw [sum_range_succ]
      push_cast at *
      linarith
    · rw [min_eq_right (by omega : 5 ≤ n+1)] at ht ⊢
      rw [min_eq_right (by omega : 5 ≤ n)] at ih
      linarith

theorem upper (n : ℕ) : S n ≤ W 5 := by
  have h : c n ≤ ((min n 5:ℕ):ℝ) := by
    rw [Nat.cast_min]
    exact le_min (bounds _).2.2 (by exact_mod_cast (bounds n).2.1)
  have hw : Monotone W := by
    apply monotone_nat_of_le_succ
    intro k
    unfold W
    rw [sum_range_succ]
    exact le_add_of_nonneg_right (weights.2 k)
  exact (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr h) (weights.2 n))).trans
    ((majorant n).trans (hw (min_le_right _ _)))

def L := ⨆ n, A n
theorem upper_L : L ≤ W 5 := by
  apply ciSup_le
  intro n
  exact (sub_le_self _ (mul_nonneg (bounds n).1 (weights.2 n))).trans (upper n)

theorem ordered : Tendsto S atTop (𝓝 L) := by
  have h : BddAbove (Set.range A) := by
    refine ⟨W 5,?_⟩
    rintro _ ⟨n,rfl⟩
    exact (sub_le_self _ (mul_nonneg (bounds n).1 (weights.2 n))).trans (upper n)
  have ha : Tendsto A atTop (𝓝 L) := tendsto_atTop_ciSup monotone h
  have hw : Tendsto w atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (Real.tendsto_sqrt_atTop.comp (tendsto_atTop_add_const_right atTop (1:ℝ) tendsto_natCast_atTop_atTop))
  have he : Tendsto (fun n => c n * w n) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (show Tendsto (fun n => 5 * w n) atTop (𝓝 0) by simpa using hw.const_mul 5)
    · exact fun n => mul_nonneg (bounds n).1 (weights.2 n)
    · exact fun n => mul_le_mul_of_nonneg_right (bounds n).2.1 (weights.2 n)
  simpa [A,Function.comp_def] using ha.add he

theorem sign (z C d : ℝ) (hz : z < 0) (hc : 0 < C)
    (hd : 0 < d) (hu : d < 1) (h : Real.cos d = d) :
    ((z-1) - d/3 * (z*L-1) - d/3 * (C-1))/2 < -1/4 :=
  OrbComposite30.sign_from_series z L C d hz hc upper_L hd hu h

/-- Pairing adjacent terms of eta at 1/2. -/
def pair (j : ℕ) := w (2*j) - w (2*j+1)
def eta := ∑' j, pair j
def zeta := eta / (1 - Real.sqrt 2)

theorem eta_sum : Summable pair := by
  have h (n : ℕ) : (∑ i ∈ range n, pair i) + w (2*n) ≤ w 0 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ,pair]
      linarith [weights.1 (by omega : 2*n+1 ≤ 2*(n+1))]
  apply summable_of_sum_range_le (c := w 0)
  · exact fun i => sub_nonneg.mpr (weights.1 (by omega : 2*i ≤ 2*i+1))
  · intro n
    exact le_trans (le_add_of_nonneg_right (weights.2 _)) (h n)

theorem zeta_negative : zeta < 0 := by
  have hh : 1 < Real.sqrt 2 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have h₀ : 0 < pair 0 := by
    norm_num [pair,w]
    exact inv_lt_one_of_one_lt₀ hh
  have he : 0 < eta :=
    h₀.trans_le (eta_sum.le_tsum 0 (fun i _ => sub_nonneg.mpr
      (weights.1 (by omega : 2*i ≤ 2*i+1))))
  exact div_neg_of_pos_of_neg he (sub_neg.mpr hh)

#print axioms eta_sum
#print axioms zeta_negative

#print axioms table
#print axioms step
#print axioms partial_sum
#print axioms weights
#print axioms difference
#print axioms bounds
#print axioms monotone
#print axioms majorant
#print axioms upper
#print axioms upper_L
#print axioms ordered
#print axioms sign
end
end OrbCharacter30

noncomputable section
namespace OrbTheta30
open scoped Real
open MeasureTheory

def Q₀ (z : ℤ × ℤ) : ℕ := (z.1^2 + z.1*z.2 + 6*z.2^2).toNat
def Q₁ (z : ℤ × ℤ) : ℕ := (2*z.1^2 + z.1*z.2 + 3*z.2^2).toNat
def length (z : ℤ × ℤ) := z.1.natAbs + z.2.natAbs

theorem forms (z : ℤ × ℤ) : length z ≤ Q₀ z ∧ 2 * length z ≤ Q₁ z := by
  rcases z with ⟨x,y⟩
  have h₁ : |x| ≤ x^2 := by simpa using Int.natAbs_le_self_sq x
  have h₂ : |y| ≤ y^2 := by simpa using Int.natAbs_le_self_sq y
  have h₃ : |x| + |y| ≤ x^2+x*y+6*y^2 ∧
      2*(|x|+|y|) ≤ 2*x^2+x*y+3*y^2 := by
    by_cases hy : y = 0
    · subst y
      norm_num
      exact h₁
    have hh : 1 ≤ y^2 := by
      rcases lt_or_gt_of_ne hy with h|h
      · nlinarith [show y ≤ -1 by omega]
      · nlinarith [show 1 ≤ y by omega]
    have hh' : 2*|x| ≤ x^2+1 := by
      rcases le_total 0 x with h|h
      · rw [abs_of_nonneg h]; nlinarith [sq_nonneg (x-1)]
      · rw [abs_of_nonpos h]; nlinarith [sq_nonneg (x+1)]
    constructor <;> linarith [sq_nonneg (x+y)]
  simp only [length,Q₀,Q₁]
  rw [← Int.natCast_natAbs,← Int.natCast_natAbs] at h₃
  omega

def line (q : ℝ) (x : ℤ) := q^x.natAbs

theorem line_sum {q : ℝ} (h : 0 ≤ q) (hu : q < 1) :
    HasSum (line q) ((1+q)/(1-q)) := by
  have hg := hasSum_geometric_of_lt_one h hu
  have h₁ : HasSum (fun n : ℕ => line q n) (1-q)⁻¹ := by simpa [line] using hg
  have h₂ : HasSum (fun n : ℕ => line q (-(n+1:ℤ))) ((1-q)⁻¹*q) := by
    simpa only [line, Int.natAbs_neg, ← Int.natCast_succ, Int.natAbs_natCast, pow_succ] using hg.mul_right q
  rw [show (1+q)/(1-q)=(1-q)⁻¹+(1-q)⁻¹*q by ring]
  exact HasSum.of_nat_of_neg_add_one h₁ h₂

def theta (Q : ℤ × ℤ → ℕ) (q : ℝ) := ∑' z, q^(Q z)

theorem lattice (Q : ℤ × ℤ → ℕ) (hs : ∀ z, length z ≤ Q z)
    {q : ℝ} (h : 0 ≤ q) (hu : q < 1) :
    Summable (fun z => q^(Q z)) ∧ theta Q q ≤ ((1+q)/(1-q))^2 := by
  have hl := line_sum h hu
  have hp : ∀ x, 0 ≤ line q x := by intro x; unfold line; positivity
  have hprod := hl.summable.mul_of_nonneg hl.summable hp hp
  have he (z : ℤ × ℤ) : q^(Q z) ≤ line q z.1 * line q z.2 := by
    rw [line,line,← pow_add]
    exact pow_le_pow_of_le_one h hu.le (hs z)
  have hsum := hprod.of_nonneg_of_le (fun z => pow_nonneg h (Q z)) he
  refine ⟨hsum,?_⟩
  rw [sq,← hl.tsum_eq,hl.summable.tsum_mul_tsum hl.summable hprod]
  exact hsum.tsum_le_tsum he hprod

theorem principal {q : ℝ} (h : 0 ≤ q) (hu : q < 1) :
    1+2*q ≤ theta Q₀ q := by
  have hsum := (lattice Q₀ (fun z => (forms z).1) h hu).1
  have hs := hsum.sum_le_tsum ({(0,0),(1,0),(-1,0)} : Finset (ℤ × ℤ))
    (fun z _ => pow_nonneg h _)
  change 1+2*q ≤ ∑' z, q^(Q₀ z)
  refine le_trans ?_ hs
  norm_num [Q₀]
  linarith

theorem secondary {q : ℝ} (h : 0 < q) (hu : q ≤ 3/10) :
    theta Q₁ q < 1+2*q := by
  have he := lattice length (fun _ => le_rfl) (sq_nonneg q)
    (show q^2 < 1 by nlinarith)
  have ht : q < 1 := by linarith
  have hs := (lattice Q₁ (fun z => by have := (forms z).2; omega) h.le ht).1
  have hlt : theta Q₁ q ≤ theta length (q^2) := by
    refine hs.tsum_le_tsum (fun z => ?_) he.1
    rw [← pow_mul]
    exact pow_le_pow_of_le_one h.le ht.le (forms z).2
  refine (hlt.trans he.2).trans_lt ?_
  have hc : 0 < 1-q^2 := by nlinarith
  rw [div_pow,div_lt_iff₀ (by positivity : 0 < (1-q^2)^2)]
  have hmain : 0 < (1-q^2)^2 - 2*q := by nlinarith [sq_nonneg (q^2)]
  linarith [mul_pos h hmain]

def base (v : ℝ) := Real.exp (-(2*π*Real.exp v/Real.sqrt 23))
theorem base_small {v : ℝ} (hv : 0 ≤ v) : base v ≤ 3/10 := by
  have hs : Real.sqrt 23 ≤ 24/5 := by
    apply (Real.sqrt_le_iff).mpr
    norm_num
  have hv' : 1 ≤ Real.exp v := Real.one_le_exp_iff.mpr hv
  have ha : 5/4 ≤ 2*π*Real.exp v / Real.sqrt 23 := by
    apply (le_div_iff₀ (by positivity : 0 < Real.sqrt 23)).mpr
    nlinarith [Real.pi_gt_three,mul_le_mul_of_nonneg_left hv' Real.pi_pos.le]
  have hex := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 5/4) 5
  norm_num [Finset.sum_range_succ,Nat.factorial] at hex
  rw [base,Real.exp_neg,inv_eq_one_div,div_le_iff₀ (Real.exp_pos _)]
  linarith [Real.exp_le_exp.mpr ha]

def kernel (v : ℝ) := Real.exp (v/2) * ((theta Q₀ (base v) - theta Q₁ (base v))/2)
theorem kernel_pos {v : ℝ} (hv : 0 ≤ v) : 0 < kernel v := by
  have h : 0 < base v := Real.exp_pos _
  have hu := base_small hv
  have he := (secondary h hu).trans_le (principal h.le (by linarith))
  exact mul_pos (Real.exp_pos _) (div_pos (sub_pos.mpr he) (by norm_num))

/-- Half-line integral after folding at v=0. -/
def folded := 2 * ∫ v in Set.Ici (0:ℝ), kernel v
theorem folded_nonneg : 0 ≤ folded := by
  apply mul_nonneg (by norm_num : (0:ℝ) ≤ 2)
  apply setIntegral_nonneg measurableSet_Ici
  exact fun v hv => (kernel_pos hv).le

theorem uniform_lattice (Q : ℤ × ℤ → ℕ) (hs : ∀ z, length z ≤ Q z) :
    ContinuousOn (fun v => theta Q (base v)) (Set.Ici 0) := by
  have hc : Continuous base := by
    unfold base
    fun_prop
  apply continuousOn_tsum (f := fun z v => (base v)^(Q z))
    (fun z => (hc.pow _).continuousOn)
    (lattice Q hs (by norm_num : (0:ℝ) ≤ 3/10) (by norm_num)).1
  intro z v hv
  have hp : 0 < base v := Real.exp_pos _
  rw [Real.norm_of_nonneg (by positivity)]
  exact pow_le_pow_left₀ hp.le (base_small hv) _

theorem kernel_cont : ContinuousOn kernel (Set.Ici 0) := by
  have h₀ := uniform_lattice Q₀ (fun z => (forms z).1)
  have h₁ := uniform_lattice Q₁ (fun z => by have := (forms z).2; omega)
  exact (show Continuous (fun v : ℝ => Real.exp (v/2)) by fun_prop).continuousOn.mul
    ((h₀.sub h₁).div_const 2)

theorem decay {v : ℝ} (hv : 0 ≤ v) :
    kernel v ≤ 5 * Real.exp ((-1/2)*v) := by
  let q := base v
  have h : 0 < q := Real.exp_pos _
  have hu : q ≤ 3/10 := base_small hv
  have h₀ := (lattice Q₀ (fun z => (forms z).1) h.le (by linarith)).2
  have hl : 1 ≤ theta Q₁ q := by
    have hsum := (lattice Q₁ (fun z => by have := (forms z).2; omega) h.le
      (by linarith)).1
    have he := hsum.le_tsum (0,0) (fun z _ => pow_nonneg h.le _)
    simpa [theta, Q₁] using he
  have hb : (theta Q₀ q - theta Q₁ q)/2 ≤ 5*q := by
    have hp : 0 < 1-q := by linarith
    rw [div_pow,le_div_iff₀ (by positivity : 0 < (1-q)^2)] at h₀
    have hx : (1+q)^2 ≤ (1+10*q)*(1-q)^2 := by
      nlinarith [mul_nonneg h.le (show 0 ≤ (1-q)^2 - 2/5 by nlinarith)]
    have hh := (le_of_mul_le_mul_right (h₀.trans hx) (by positivity : 0 < (1-q)^2))
    linarith
  have hq : q ≤ Real.exp (-v) := by
    apply Real.exp_le_exp.mpr
    have hs : Real.sqrt 23 ≤ 5 := (Real.sqrt_le_iff.mpr (by norm_num))
    have hv' := Real.add_one_le_exp v
    apply neg_le_neg
    rw [le_div_iff₀ (by positivity : 0 < Real.sqrt 23)]
    nlinarith [Real.pi_gt_three,mul_le_mul_of_nonneg_left hs hv,
      mul_le_mul_of_nonneg_left (show (3:ℝ) ≤ π by linarith [Real.pi_gt_three]) (Real.exp_pos v).le]
  calc
    kernel v ≤ Real.exp (v/2) * (5*q) := mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le
    _ ≤ Real.exp (v/2) * (5*Real.exp (-v)) := by gcongr
    _ = _ := by rw [mul_left_comm, ← Real.exp_add]; ring_nf

theorem kernel_integrable : IntegrableOn kernel (Set.Ici 0) := by
  have hh : IntegrableOn (fun v => Real.exp ((-1/2)*v)) (Set.Ici (0:ℝ)) :=
    Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi (integrableOn_exp_mul_Ioi (by norm_num) _)
  apply (hh.const_mul 5).mono' (kernel_cont.aestronglyMeasurable measurableSet_Ici)
  filter_upwards [ae_restrict_mem measurableSet_Ici] with v hv
  rw [Real.norm_of_nonneg (kernel_pos hv).le]
  exact decay hv

theorem folded_pos : 0 < folded := by
  apply mul_pos (by norm_num : (0:ℝ)<2)
  have h : 0 ≤ᵐ[volume.restrict (Set.Ici (0:ℝ))] kernel := by
    filter_upwards [ae_restrict_mem measurableSet_Ici] with v hv
    exact (kernel_pos hv).le
  apply (setIntegral_pos_iff_support_of_nonneg_ae h kernel_integrable).mpr
  have sub : Set.Ioo (0:ℝ) 1 ⊆ Function.support kernel ∩ Set.Ici 0 :=
    fun v hv => ⟨(kernel_pos hv.1.le).ne',hv.1.le⟩
  exact lt_of_lt_of_le (by simp [Real.volume_Ioo]) (measure_mono sub)

#print axioms uniform_lattice
#print axioms kernel_cont
#print axioms decay
#print axioms kernel_integrable
#print axioms folded_pos
#print axioms forms
#print axioms line_sum
#print axioms lattice
#print axioms principal
#print axioms secondary
#print axioms base_small
#print axioms kernel_pos
#print axioms folded_nonneg
end OrbTheta30
end

namespace OrbExact30
noncomputable section
open Finset
open scoped Classical

inductive Row
  | split | swap | cycle | ramified
  deriving DecidableEq

def Row.character : Row → ℝ
  | .split | .cycle => 1
  | .swap => -1
  | .ramified => 0

def Row.prime : Row → ℝ
  | .split => 4
  | .ramified => 2
  | _ => 0

def Row.square : Row → ℝ
  | .split => 6
  | _ => 2

def Row.density : Row → ℕ → ℝ
  | .split,_ => 1
  | .swap,j => if 2 ∣ j then 1 else 0
  | .cycle,j => if 3 ∣ j then 1 else 0
  | .ramified,_ => 1/2

/-- The local data required from form representations. In particular
the exceptional prime 23 has the value two in both rows. -/
structure Forms (r : ℕ → ℝ) (g : ℕ → Row) : Prop where
  prime : ∀ p : ℕ, p.Prime → r p = (g p).prime
  square : ∀ p : ℕ, p.Prime → r (p^2) = (g p).square

def b (d : ℝ) (r : ℕ → ℝ) (n : ℕ) := 1-d*r n/4
def lam (d : ℝ) (g : ℕ → Row) (n : ℕ) :=
  if IsPrimePow n then (1-d*(g n.minFac).density (n.factorization n.minFac)) *
      Real.log (n.minFac:ℝ) else 0

def square (n : ℕ) := n.minFac^2=n

theorem square_iff (n : ℕ) (hn : 2 ≤ n) :
    square n ↔ ∃ p : ℕ, p.Prime ∧ n=p^2 := by
  constructor
  · exact fun h => ⟨n.minFac,Nat.minFac_prime (by omega),Eq.symm h⟩
  · rintro ⟨p,hp,rfl⟩
    rw [square,hp.pow_minFac (by decide : 2≠0)]

theorem higher (n : ℕ) (hn : 2 ≤ n) :
    (¬n.Prime ∧ ¬square n ∧ IsPrimePow n) ↔
    ∃ p j : ℕ, p.Prime ∧ 3 ≤ j ∧ n=p^j := by
  constructor
  · rintro ⟨h₁,h₂,h₃⟩
    let j := n.factorization n.minFac
    have he : n.minFac^j = n := h₃.minFac_pow_factorization_eq
    have hp := Nat.minFac_prime (by omega : n ≠ 1)
    refine ⟨n.minFac,j,hp,?_,he.symm⟩
    by_contra! hh
    have h0 : 0 ≤ j := Nat.zero_le _
    interval_cases j
    · simp at he; omega
    · rw [pow_one] at he; apply h₁; exact he ▸ hp
    · exact h₂ he
  · rintro ⟨p,j,hp,hj,rfl⟩
    refine ⟨Nat.Prime.not_prime_pow (by omega),?_,hp.isPrimePow.pow (by omega)⟩
    rw [square,hp.pow_minFac (by omega : j≠0)]
    exact ne_of_lt (pow_lt_pow_right₀ hp.one_lt (by omega))

variable {r : ℕ → ℝ} {g : ℕ → Row}

theorem prime_local (h : Forms r g) (d : ℝ) (p : ℕ) (hp : p.Prime) :
    lam d g p = b d r p * Real.log p := by
  rw [lam,ite_eq_left hp.isPrimePow, hp.minFac_eq, hp.factorization_self, b,h.prime p hp]
  cases g p <;> norm_num only [Row.density,Row.prime] <;> norm_num
  ring_nf
  simp

theorem square_local (h : Forms r g) (d : ℝ) (p : ℕ) (hp : p.Prime) :
    lam d g (p^2) - d/2 * (g p).character * Real.log p = b d r (p^2) * Real.log p := by
  rw [lam,ite_eq_left (hp.isPrimePow.pow (by decide : 2≠0)),hp.pow_minFac (by decide : 2≠0),
    Nat.factorization_pow_self hp, b,h.square p hp]
  cases g p <;> norm_num only [Row.density,Row.square,Row.character] <;> norm_num <;> ring_nf
  simp

def weight (τ : ℝ) (n : ℕ) := if square n then τ else 1
def composite (τ d : ℝ) (r : ℕ → ℝ) (n : ℕ) :=
  if n.Prime then 0 else -weight τ n * b d r n * Real.log n
def squares (d : ℝ) (g : ℕ → Row) (n : ℕ) :=
  if square n then d/2 * (g n.minFac).character * Real.log n.minFac else 0
def powers (d : ℝ) (g : ℕ → Row) (n : ℕ) :=
  if ¬n.Prime ∧ ¬square n ∧ IsPrimePow n then lam d g n else 0

theorem local_correction (h : Forms r g) (d : ℝ) (n : ℕ) (hn : 2 ≤ n) :
    composite (1/2) d r n =
      lam d g n - b d r n * Real.log n - squares d g n - powers d g n := by
  by_cases hp : n.Prime
  · have hs : ¬square n := by
      rintro he
      obtain ⟨p,_,eq⟩ := (square_iff n hn).mp he
      rw [eq] at hp
      exact Nat.Prime.not_prime_pow le_rfl hp
    simp [composite,hp,prime_local h d n hp,squares,hs,powers]
  by_cases hs : square n
  · obtain ⟨p,hp',rfl⟩ := (square_iff n hn).mp hs
    simp only [composite,ite_eq_right hp,weight,ite_eq_left hs,squares,powers,
      ite_eq_right (show ¬(¬(p^2).Prime ∧ ¬square (p^2) ∧ IsPrimePow (p^2)) from fun h => h.2.1 hs),hp'.pow_minFac (by decide : 2≠0)]
    rw [Nat.cast_pow,Real.log_pow]
    push_cast
    linarith [square_local h d p hp']
  by_cases hi : IsPrimePow n
  · simp [composite,hp,weight,hs,squares,powers,hi]
  · simp [composite,hp,weight,hs,squares,powers,hi,lam]

def indices (R X : ℝ) := (Icc 2 ⌊R*X⌋₊).filter fun n : ℕ => (n:ℝ)<R*X
def read (R X : ℝ) (Φ : ℝ → ℝ) (a : ℕ → ℝ) :=
  ∑ n ∈ indices R X, a n / Real.sqrt n * Φ (Real.log (n/X))

/-- §98.1, exact finite identity. The n=1 term vanishes, and all
terms on the right use the same strict cutoff. -/
theorem correction (h : Forms r g) (d R X : ℝ) (Φ : ℝ → ℝ) :
    read R X Φ (composite (1/2) d r) =
      read R X Φ (lam d g) - read R X Φ (fun n => b d r n * Real.log n) -
      read R X Φ (squares d g) - read R X Φ (powers d g) := by
  unfold read
  rw [← sum_sub_distrib,← sum_sub_distrib,← sum_sub_distrib]
  refine sum_congr rfl fun n hn => ?_
  rw [local_correction h d n (mem_Icc.mp (mem_filter.mp hn).1).1]
  ring

theorem weight_change (τ d R X : ℝ) (Φ : ℝ → ℝ) :
    read R X Φ (composite τ d r) - read R X Φ (composite 1 d r) =
      (1-τ) * read R X Φ (fun n => if square n then
        2 * b d r n * Real.log (n.minFac:ℝ) else 0) := by
  unfold read
  rw [← sum_sub_distrib,mul_sum]
  refine sum_congr rfl fun n hn => ?_
  by_cases hs : square n
  · obtain ⟨p,hp,rfl⟩ := (square_iff n (mem_Icc.mp (mem_filter.mp hn).1).1).mp hs
    have hnp := Nat.Prime.not_prime_pow (x:=p) (by decide : 2 ≤ 2)
    simp only [composite,ite_eq_right hnp,weight,ite_eq_left hs,hp.pow_minFac (by decide : 2≠0),
      Nat.cast_pow,Real.log_pow]
    push_cast
    ring
  · simp [composite,weight,hs]

#print axioms square_iff
#print axioms higher
#print axioms prime_local
#print axioms square_local
#print axioms local_correction
#print axioms correction
#print axioms weight_change
end
end OrbExact30

namespace OrbComposite30
open Filter

noncomputable section
def U (ε x : ℝ) := x^((2:ℝ)/13) * (1+Real.log x)^((4+ε)/13)
def rowBound (ε x : ℝ) := x^((2:ℝ)/15) * (1+Real.log x)^((4+ε)/15)

theorem clear (ε p : ℝ) (hp : 1 ≤ p) : U ε p ^13 = p^2 * (1+Real.log p)^(4+ε) := by
  have ha := Real.log_nonneg hp
  have h₀ : 0 ≤ p := by linarith
  have h₁ : 0 ≤ 1 + Real.log p := by linarith
  unfold U
  rw [mul_pow,← Real.rpow_mul_natCast h₀,← Real.rpow_mul_natCast h₁]
  push_cast
  rw [show (2:ℝ)/13*13 = ((2:ℕ):ℝ) by norm_num,Real.rpow_natCast,
    show (4+ε)/13*13 = 4+ε by ring]

theorem support (ε R X p k : ℝ) (he : 0 < ε) (hr : 0 < R) (hr' : R < 2)
    (hx : 2 ≤ X) (hp : 2 ≤ p) (hk : 2 ≤ k)
    (hs : k < R * min (X/p) (U ε p)) :
    p < R*X/2 ∧ R*X/2 < X ∧ k < R * rowBound ε X := by
  have hp' : 0 < p := by linarith
  have hx' : 0 < X := by linarith
  have hk' : 0 < k := by linarith
  have ha : p*k < R*X := by
    have hm := hs.trans_le (mul_le_mul_of_nonneg_left (min_le_left _ _) hr.le)
    rw [← mul_div_assoc,lt_div_iff₀ hp', mul_comm k] at hm
    exact hm
  have hpk : p < X := by nlinarith
  have hu := hs.trans_le (mul_le_mul_of_nonneg_left (min_le_right _ _) hr.le)
  have hh : k^13 ≤ R^13 * p^2 * (1+Real.log X)^(4+ε) := by
    have ht := pow_le_pow_left₀ hk'.le hu.le 13
    rw [mul_pow,clear ε p (by linarith), ← mul_assoc] at ht
    have hlog : 0 ≤ 1 + Real.log p := by linarith [Real.log_nonneg (by linarith : 1 ≤ p)]
    have hm := Real.rpow_le_rpow hlog (add_le_add_right (Real.log_le_log hp' hpk.le) 1) (by linarith : 0 ≤ 4+ε)
    exact ht.trans (mul_le_mul_of_nonneg_left hm (by positivity))
  have hlog : 0 < 1+Real.log X := by linarith [Real.log_nonneg (by linarith : 1 ≤ X)]
  obtain ⟨h₁,h₂,h₃⟩ := small p k X R _ hp' hx' hk hr hr' ha hh (by positivity)
  refine ⟨h₁,h₂,?_⟩
  unfold rowBound
  apply (pow_lt_pow_iff_left₀ hk'.le (by positivity) (by decide : 15 ≠ 0)).mp
  rw [mul_pow,mul_pow,← Real.rpow_mul_natCast hx'.le,← Real.rpow_mul_natCast hlog.le]
  push_cast
  rw [show (2:ℝ)/15*15 = ((2:ℕ):ℝ) by norm_num,Real.rpow_natCast,
    show (4+ε)/15*15 = 4+ε by ring, ← mul_assoc]
  exact h₃

theorem eventual (ε R : ℝ) (hr : 0 < R) :
    ∀ᶠ p : ℝ in atTop, R * U ε p < p := by
  let A := Real.exp 1
  have ha : 0 < A := Real.exp_pos _
  have hh := (isLittleO_log_rpow_rpow_atTop (4+ε) (by norm_num : (0:ℝ)<11)).bound
    (by positivity : 0 < 1/(2*R^13*A^11))
  obtain ⟨M,hM⟩ := eventually_atTop.1 hh
  filter_upwards [eventually_ge_atTop (M/A),eventually_ge_atTop 1] with p hp h₁
  have hp' : 0 < p := by linarith
  have hlog : 0 < 1+Real.log p := by linarith [Real.log_nonneg h₁]
  have h₂ := hM (A*p) (by rw [mul_comm]; exact (div_le_iff₀ ha).mp hp)
  rw [Real.log_mul ha.ne' hp'.ne',show Real.log A=1 by exact Real.log_exp _,
    Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
    show (11:ℝ)=((11:ℕ):ℝ) by norm_num, Real.rpow_natCast,mul_pow] at h₂
  have hb : R^13 * (1+Real.log p)^(4+ε) ≤ p^11/2 := by
    have hc : 1/(2*R^13*A^11)*(A^11*p^11) = p^11/2/R^13 := by field_simp
    rw [hc,le_div_iff₀ (by positivity : 0 < R^13),mul_comm] at h₂
    exact h₂
  have hu : 0 < U ε p := by unfold U; positivity
  apply (pow_lt_pow_iff_left₀ (by positivity) hp'.le (by decide : 13 ≠ 0)).mp
  rw [mul_pow,clear ε p h₁]
  linarith [mul_le_mul_of_nonneg_right hb (sq_nonneg p),show 0 < p^13 by positivity]

theorem large_product (ε R : ℝ) (he : 0 < ε) (hr : 0 < R) :
    ∃ B : ℝ, ∀ p k : ℝ, 2 ≤ p → 2 ≤ k → k < R*U ε p → B < p*k → k < p := by
  obtain ⟨M,hM⟩ := eventually_atTop.1 (eventual ε R hr)
  let A := max M 2
  have hA : 2 ≤ A := le_max_right M 2
  refine ⟨A*(R*U ε A),fun p k hp hk hcut hb => ?_⟩
  by_cases ha : M ≤ p
  · exact hcut.trans (hM p ha)
  have hpA : p ≤ A := le_trans (not_le.mp ha).le (le_max_left M 2)
  have h₀ : 0 < p := by linarith
  have h₁ : 0 < 1+Real.log p := by linarith [Real.log_nonneg (by linarith : 1 ≤ p)]
  have hm : U ε p ≤ U ε A := by
    unfold U
    have h₂ := Real.log_le_log h₀ hpA
    gcongr
  have hu : 0 < U ε A := lt_of_lt_of_le (by unfold U; positivity) hm
  exact False.elim (not_le.mpr hb (mul_le_mul hpA
    (hcut.le.trans (mul_le_mul_of_nonneg_left hm hr.le)) (by linarith) (by linarith)))

#print axioms clear
#print axioms support
#print axioms eventual
#print axioms large_product
end
end OrbComposite30

namespace OrbCharacter30
open scoped Real
noncomputable section

/-- Central value in the folded Mellin normalization of §100.
Gamma(1/2) is written as sqrt π. -/
def centralC := OrbTheta30.folded / (Real.sqrt (Real.sqrt 23 / (2*π)) * Real.sqrt π)
def kappa (d : ℝ) := ((zeta-1) - d/3 * (zeta*L-1) - d/3*(centralC-1))/2
theorem central_pos : 0 < centralC :=
  div_pos OrbTheta30.folded_pos (by positivity)

theorem kappa_sign (d : ℝ) (hd : 0 < d) (hu : d < 1) (h : Real.cos d = d) :
    kappa d < -1/4 :=
  sign zeta centralC d zeta_negative central_pos hd hu h

theorem log_term (d X C D E : ℝ) (hd : 0 < d) (hu : d < 1) (h : Real.cos d = d)
    (hx : 1 < X) (hc : |C| ≤ E) (he : |C + D + kappa d * Real.log X| ≤ E) :
    |D - (-kappa d) * Real.log X| ≤ 2*E ∧ Real.log X / 4 - 2*E < D := by
  have hs := mul_lt_mul_of_pos_right (kappa_sign d hd hu h) (Real.log_pos hx)
  rw [abs_le] at hc he
  rw [abs_le]
  constructor
  · constructor <;> linarith
  · linarith

#print axioms central_pos
#print axioms kappa_sign
#print axioms log_term
end
end OrbCharacter30


namespace OrbParity30
open Polynomial

/-- §105. The approximation requirement is on the full integer interval,
independently of which integers occur as Frobenius traces. -/
theorem degree (p : ℝ) (hp : 0 < p) (P : Polynomial ℝ)
    (ha : ∀ a : ℤ, |(a:ℝ)| ≤ 2*Real.sqrt p →
       |P.eval (a / Real.sqrt p) - (-1:ℝ)^a| < 1) :
    2 * ⌊2*Real.sqrt p⌋₊ ≤ P.natDegree := by
  classical
  let m := ⌊2*Real.sqrt p⌋₊
  have hm : (m:ℝ) ≤ 2*Real.sqrt p := Nat.floor_le (by positivity)
  have hr : 0 < Real.sqrt p := Real.sqrt_pos.mpr hp
  have hP : P ≠ 0 := by
    intro h
    have hh := ha 0 (by simp)
    simp [h] at hh
  let a (i : Fin (2*m)) := (i.val:ℤ) - (m:ℤ)
  let x (k : ℤ) := (k:ℝ) / Real.sqrt p
  have hroot (i : Fin (2*m)) :
      ∃ y ∈ Set.Ioo (x (a i)) (x (a i+1)), P.eval y = 0 := by
    have hi : (i.val:ℝ)+1 ≤ 2*(m:ℝ) := by exact_mod_cast Nat.succ_le_of_lt i.isLt
    have hb : |(a i:ℝ)| ≤ 2*Real.sqrt p := by
      unfold a
      push_cast
      rw [abs_le]
      constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) i.val]
    have hc : |((a i+1:ℤ):ℝ)| ≤ 2*Real.sqrt p := by
      unfold a
      push_cast
      rw [abs_le]
      constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) i.val]
    have h₁ := abs_lt.mp (ha (a i) hb)
    have h₂ := abs_lt.mp (ha (a i+1) hc)
    rw [zpow_add₀ (by norm_num : (-1:ℝ)≠0),zpow_one,mul_neg_one] at h₂
    have hxy : x (a i) ≤ x (a i+1) := by
      unfold x
      exact div_le_div_of_nonneg_right (by push_cast; linarith) hr.le
    have hev : (-1:ℝ)^(a i)=1 ∨ (-1:ℝ)^(a i)= -1 := by
      rw [neg_one_zpow_eq_ite]
      split <;> simp
    rcases hev with h|h
    · apply intermediate_value_Ioo' hxy P.continuous.continuousOn
      unfold x
      constructor <;> linarith
    · apply intermediate_value_Ioo hxy P.continuous.continuousOn
      unfold x
      constructor <;> linarith
  choose y hy hz using hroot
  have hmono : StrictMono y := by
    intro i j hij
    have hstep : x (a i+1) ≤ x (a j) := by
      apply div_le_div_of_nonneg_right _ hr.le
      exact_mod_cast (show a i+1 ≤ a j by unfold a; omega)
    exact (hy i).2.trans (hstep.trans_lt (hy j).1)
  let f : Fin (2*m) ↪ ℝ := ⟨y,hmono.injective⟩
  have hsub : (Finset.univ.map f).val ⊆ P.roots := by
    intro z h
    change z ∈ Finset.univ.map f at h
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp h
    exact (Polynomial.mem_roots hP).mpr (hz i)
  simpa [m] using Polynomial.card_le_degree_of_subset_roots hsub

#print axioms degree
end OrbParity30

namespace OrbExact30
open Finset
open scoped Classical
noncomputable section

/-- A single absolutely summable function pays all j≥3 independently of X. -/
def envelope (u : ℕ × ℕ) : ℝ :=
  (4 * (u.1:ℝ)^((-5:ℝ)/4)) * ((Real.sqrt 2)⁻¹)^u.2

theorem envelope_sum : Summable envelope := by
  have hs := (Real.summable_nat_rpow.mpr (by norm_num : (-5:ℝ)/4 < -1)).mul_left 4
  have hg := hasSum_geometric_of_lt_one (by positivity : 0 ≤ (Real.sqrt 2)⁻¹)
    (inv_lt_one_of_one_lt₀ ((Real.lt_sqrt (by norm_num)).mpr (by norm_num)))
  exact hs.mul_of_nonneg hg.summable (fun i => by positivity) (fun i => by positivity)

theorem tail_bound (p j : ℕ) (hp : 2 ≤ p) :
    Real.log p / Real.sqrt ((p:ℝ)^(j+3)) ≤ envelope (p,j) := by
  have ht : (2:ℝ) ≤ p := by exact_mod_cast hp
  have hp' : 0 < (p:ℝ) := by linarith
  have hl : 0 ≤ Real.log p := Real.log_nonneg (by linarith)
  have he : Real.log p / (p:ℝ)^((3:ℝ)/2) ≤ 4 * (p:ℝ)^((-5:ℝ)/4) := by
    rw [div_le_iff₀ (by positivity : 0 < (p:ℝ)^((3:ℝ)/2)),mul_assoc,← Real.rpow_add hp']
    norm_num
    linarith [Real.log_le_rpow_div hp'.le (by norm_num : (0:ℝ)<1/4)]
  have hq : (Real.sqrt p)⁻¹ ≤ (Real.sqrt 2)⁻¹ :=
    inv_anti₀ (by positivity) (Real.sqrt_le_sqrt ht)
  have hroot : Real.sqrt ((p:ℝ)^(j+3)) = (p:ℝ)^((3:ℝ)/2) * (Real.sqrt p)^j := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_natCast_mul hp'.le,Real.sqrt_eq_rpow,
      ← Real.rpow_mul_natCast hp'.le,← Real.rpow_add hp']
    push_cast
    congr 1
    ring
  rw [hroot,div_mul_eq_div_div,div_eq_mul_inv _ ((Real.sqrt p)^j),← inv_pow]
  exact mul_le_mul he (pow_le_pow_left₀ (by positivity) hq j) (by positivity) (by positivity)

def High (n : ℕ) := ¬n.Prime ∧ ¬square n ∧ IsPrimePow n
def code (n : ℕ) := (n.minFac,n.factorization n.minFac - 3)

theorem code_eq {n : ℕ} (hn : 2 ≤ n) (hi : High n) :
    n = (code n).1 ^ ((code n).2+3) := by
  obtain ⟨p,j,hp,hj,rfl⟩ := (higher n hn).mp hi
  unfold code
  simp only [hp.pow_minFac (by omega : j ≠ 0),Nat.factorization_pow_self hp,Nat.sub_add_cancel hj]

theorem bound_powers (g : ℕ → Row) (Φ : ℝ → ℝ) (d R X M : ℝ)
    (hd : 0 ≤ d) (hd' : d ≤ 1) (hM : 0 ≤ M) (hΦ : ∀ v, |Φ v| ≤ M) :
    |read R X Φ (powers d g)| ≤ M * ∑' u, envelope u := by
  let T := (indices R X).filter High
  have hT (n : ℕ) (hn : n ∈ T) : 2 ≤ n ∧ High n :=
    ⟨(mem_Icc.mp (mem_filter.mp (mem_filter.mp hn).1).1).1,(mem_filter.mp hn).2⟩
  have hi : Set.InjOn code (↑T : Set ℕ) := by
    intro n hn m hm h
    have he := code_eq (hT n hn).1 (hT n hn).2
    rw [h] at he
    exact he.trans (code_eq (hT m hm).1 (hT m hm).2).symm
  have hr : read R X Φ (powers d g) =
      ∑ n ∈ T, lam d g n / Real.sqrt n * Φ (Real.log (n / X)) := by
    unfold T read
    rw [sum_filter]
    refine sum_congr rfl fun n _ => ?_
    by_cases hh : High n
    · rw [ite_eq_left hh,powers,ite_eq_left (show ¬n.Prime ∧ ¬square n ∧ IsPrimePow n from hh)]
    · rw [ite_eq_right hh,powers,ite_eq_right (show ¬(¬n.Prime ∧ ¬square n ∧ IsPrimePow n) from hh)]
      simp
  rw [hr]
  apply le_trans (abs_sum_le_sum_abs _ _)
  have hh := envelope_sum.sum_le_tsum (T.image code)
    (fun u _ => by unfold envelope; positivity)
  apply le_trans _ (mul_le_mul_of_nonneg_left hh hM)
  rw [sum_image hi,mul_sum]
  refine sum_le_sum fun n hn => ?_
  obtain ⟨ht,hh'⟩ := hT n hn
  have hp := (Nat.minFac_prime (by omega : n≠1)).two_le
  have hl : 0 ≤ Real.log n.minFac := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n.minFac))
  have hrow : ∀ a i, 0 ≤ 1-d*Row.density a i ∧ 1-d*Row.density a i ≤ 1 := by
    intro a i
    cases a <;> simp only [Row.density] <;> (try split_ifs) <;> constructor <;> linarith
  have ha : |lam d g n| ≤ Real.log n.minFac := by
    rw [lam,ite_eq_left hh'.2.2,abs_of_nonneg (mul_nonneg (hrow _ _).1 hl)]
    exact mul_le_of_le_one_left hl (hrow _ _).2
  rw [abs_mul,mul_comm M,abs_div,abs_of_nonneg (Real.sqrt_nonneg _)]
  apply mul_le_mul _ (hΦ _) (abs_nonneg _) (by unfold envelope; positivity)
  apply le_trans (div_le_div_of_nonneg_right ha (Real.sqrt_nonneg _))
  have he := code_eq ht hh'
  have he' : (n:ℝ) = ((code n).1:ℝ)^((code n).2+3) := by exact_mod_cast he
  rw [he']
  exact tail_bound _ _ hp

#print axioms envelope_sum
#print axioms tail_bound
#print axioms code_eq
#print axioms bound_powers
end
end OrbExact30

namespace OrbCenter30
open HurwitzZeta Complex MeasureTheory Set
open scoped Real
noncomputable section
abbrev P := hurwitzEvenFEPair 0

theorem kernel_lower {x : ℝ} (hx : 0 < x) : 1 ≤ evenKernel 0 x := by
  have hs := hasSum_int_evenKernel 0 hx
  have he := hs.summable.le_tsum 0 (fun n _ => (Real.exp_pos _).le)
  rw [hs.tsum_eq] at he
  simpa using he

theorem modified_nonnegative {x : ℝ} (hx : 0 < x) : 0 ≤ (P.f_modif x).re := by
  rcases lt_trichotomy x 1 with h|h|h
  · have he := Real.rpow_pos_of_pos hx (1/2:ℝ)
    have hi : x ^ (-(1/2):ℝ) ≤ evenKernel 0 x := by
      rw [Real.rpow_neg hx.le,evenKernel_functional_equation, ← evenKernel_eq_cosKernel_of_zero,one_div (x^(1/2:ℝ))]
      exact le_mul_of_one_le_right (inv_nonneg.mpr he.le) (kernel_lower (x := 1/x) (by positivity))
    simp only [WeakFEPair.f_modif,Pi.add_apply,indicator_of_notMem (notMem_Ioi.mpr h.le),
      indicator_of_mem (mem_Ioo.mpr ⟨hx,h⟩),zero_add]
    simpa [P,hurwitzEvenFEPair] using sub_nonneg.mpr hi
  · subst x
    simp [WeakFEPair.f_modif]
  · simp only [WeakFEPair.f_modif,Pi.add_apply,indicator_of_mem (mem_Ioi.mpr h),
      indicator_of_notMem (notMem_Ioo_of_ge h.le),add_zero]
    simpa [P,hurwitzEvenFEPair] using sub_nonneg.mpr (kernel_lower hx)

def term (s x : ℝ) := ((x:ℂ)^((s:ℂ)-1)) • P.f_modif x
theorem integral_term (s : ℝ) : IntegrableOn (term s) (Ioi 0) :=
  (P.isStrongFEPair_toStrongFEPair.hasMellin (s:ℂ)).1

theorem re_term (s : ℝ) {x : ℝ} (hx : 0 < x) :
    (term s x).re = x^(s-1) * (P.f_modif x).re := by
  unfold term
  rw [smul_eq_mul, ← ofReal_one, ← ofReal_sub, ← ofReal_cpow hx.le, re_ofReal_mul]

theorem integrate (s : ℝ) :
    ∫ x in Ioi (0:ℝ), (term s x).re = (P.Λ₀ s).re := by
  exact integral_re (integral_term s)

theorem comparison :
    (P.Λ₀ (((1/4:ℝ):ℂ))).re ≤ (P.Λ₀ ((1:ℝ):ℂ)).re + (P.Λ₀ (((-1/2:ℝ):ℂ))).re := by
  rw [← integrate,← integrate,← integrate]
  have h₁ : IntegrableOn (fun x => (term 1 x).re) (Ioi 0) := (integral_term 1).re
  have h₂ : IntegrableOn (fun x => (term (-1/2) x).re) (Ioi 0) := (integral_term (-1/2)).re
  rw [← integral_add h₁ h₂]
  apply integral_mono_ae (integral_term _).re (h₁.add h₂)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  change (term (1/4) x).re ≤ (term 1 x).re + (term (-1/2) x).re
  rw [re_term _ hx,re_term _ hx,re_term _ hx,← add_mul]
  apply mul_le_mul_of_nonneg_right _ (modified_nonnegative hx)
  have hp : 0 < x := hx
  rcases le_total 1 x with h|h
  · exact le_add_of_le_of_nonneg (Real.rpow_le_rpow_of_exponent_le h (by norm_num)) (by positivity)
  · exact le_add_of_nonneg_of_le (by positivity)
      (Real.rpow_le_rpow_of_exponent_ge hp h (by norm_num))

theorem whole_bound :
    (completedRiemannZeta₀ (1/2)).re ≤ 2*(completedRiemannZeta₀ 2).re := by
  have h (s : ℂ) : 2 * (completedRiemannZeta₀ s).re = (P.Λ₀ (s/2)).re := by
    rw [completedRiemannZeta₀,completedHurwitzZetaEven₀]
    change 2 * (P.Λ₀ (s/2)/2).re = _
    rw [div_ofNat_re]
    ring
  have h₁ := h (1/2)
  have h₂ := h 2
  have h₃ := h (1-2)
  rw [completedRiemannZeta₀_one_sub] at h₃
  have hh := comparison
  rw [show (((1/4:ℝ):ℂ)) = (1/2)/2 by push_cast; ring,
    show (((-1/2:ℝ):ℂ)) = (1-2)/2 by push_cast; ring,
    show (((1:ℝ):ℂ)) = 2/2 by norm_num] at hh
  linarith only [h₁,h₂,h₃,hh]

theorem value_two : completedRiemannZeta₀ 2 = (π:ℂ)/6 - 1/2 := by
  have hp : (π:ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_pos.ne'
  have hg : Gammaℝ 2 = (π:ℂ)⁻¹ := by
    rw [Gammaℝ_def,neg_div,div_self (by norm_num : (2:ℂ)≠0),Gamma_one,cpow_neg_one,mul_one]
  have he := riemannZeta_def_of_ne_zero (by norm_num : (2:ℂ) ≠ 0)
  rw [riemannZeta_two,completedRiemannZeta_eq,hg] at he
  have ht := (eq_div_iff (inv_ne_zero hp)).mp he
  rw [show (π:ℂ)^2/6 * (π:ℂ)⁻¹ = π/6 by field_simp] at ht
  rw [show (1:ℂ)/(1-2) = -1 by norm_num] at ht
  linear_combination -ht

theorem actual_zeta_neg : (riemannZeta (1/2)).re < 0 := by
  have hh := whole_bound
  rw [value_two] at hh
  have hu : (completedRiemannZeta (1/2)).re < 0 := by
    rw [completedRiemannZeta_eq]
    norm_num [Complex.div_re] at hh ⊢
    linarith [Real.pi_lt_four]
  let a := π^(-(1/2:ℝ)/2) * Real.Gamma ((1/2:ℝ)/2)
  have ha : 0 < a := mul_pos (by positivity) (Real.Gamma_pos_of_pos (by norm_num))
  have he : Gammaℝ (1/2) = (a:ℂ) := by
    unfold a
    rw [Gammaℝ_def,ofReal_mul,← Gamma_ofReal,ofReal_cpow Real.pi_pos.le]
    push_cast
    rfl
  rw [riemannZeta_def_of_ne_zero (by norm_num : (1/2:ℂ) ≠ 0),he,div_ofReal_re]
  exact div_neg_of_neg_of_pos hu ha

#print axioms kernel_lower
#print axioms modified_nonnegative
#print axioms integral_term
#print axioms re_term
#print axioms integrate
#print axioms comparison
#print axioms whole_bound
#print axioms value_two
#print axioms actual_zeta_neg
end
end OrbCenter30

namespace OrbCharacter30
noncomputable section
def actual_kappa (d : ℝ) := (((riemannZeta (1/2)).re-1) - d/3 * ((riemannZeta (1/2)).re*L-1) - d/3*(centralC-1))/2


theorem actual_kappa_sign (d : ℝ) (hd : 0 < d) (hu : d < 1) (h : Real.cos d = d) :
    actual_kappa d < -1/4 :=
  sign (riemannZeta (1/2)).re centralC d OrbCenter30.actual_zeta_neg central_pos hd hu h

theorem actual_log_term (d X C D E : ℝ) (hd : 0 < d) (hu : d < 1) (h : Real.cos d = d)
    (hx : 1 < X) (hc : |C| ≤ E) (he : |C + D + actual_kappa d * Real.log X| ≤ E) :
    |D - (-actual_kappa d) * Real.log X| ≤ 2*E ∧ Real.log X / 4 - 2*E < D := by
  have hs := mul_lt_mul_of_pos_right (actual_kappa_sign d hd hu h) (Real.log_pos hx)
  rw [abs_le] at hc he
  rw [abs_le]
  constructor
  · constructor <;> linarith
  · linarith


#print axioms actual_kappa_sign
#print axioms actual_log_term

end
end OrbCharacter30

namespace OrbExact30
open Finset
open scoped Classical
noncomputable section

def reps (n : ℕ) : Finset (ℤ × ℤ) :=
  ((Icc (-(n:ℤ)) n) ×ˢ (Icc (-(n:ℤ)) n)).filter fun z => OrbTheta30.Q₀ z = n
def principalCount (n : ℕ) : ℝ := (reps n).card

theorem reps_exact (n : ℕ) (z : ℤ × ℤ) : z ∈ reps n ↔ OrbTheta30.Q₀ z = n := by
  rw [reps,mem_filter]
  refine ⟨And.right,fun he => ⟨?_,he⟩⟩
  have h := (OrbTheta30.forms z).1
  rw [he] at h
  unfold OrbTheta30.length at h
  rw [mem_product,mem_Icc,mem_Icc]
  omega

def window (X : ℝ) := (indices ((16/15)^8) X).filter fun n : ℕ => X < (n:ℝ)

theorem window_exact (X : ℝ) (n : ℕ) :
    n ∈ window X ↔ 2 ≤ n ∧ X < (n:ℝ) ∧ (n:ℝ) < (16/15)^8 * X := by
  simp only [window,indices,mem_filter,mem_Icc]
  refine ⟨fun h => ⟨h.1.1.1,h.2,h.1.2⟩,fun ⟨ht,hx,hu⟩ => ?_⟩
  exact ⟨⟨⟨ht,Nat.le_floor hu.le⟩,hu⟩,hx⟩

theorem factors {X : ℝ} {n p : ℕ} (hn : n ∈ window X) (hc : ¬ n.Prime)
    (hp : p.Prime) (hd : p ∣ n) : (p:ℝ) < X := by
  obtain ⟨ht,hx,hu⟩ := (window_exact X n).mp hn
  have hx' : 0 < X := by linarith [(show (0:ℝ) < n by exact_mod_cast (by omega : 0 < n))]
  have hk : 2*p ≤ n := by
    obtain ⟨k,hk⟩ := hd
    have h₀ : k ≠ 0 := by intro h; simp [h] at hk; omega
    have h₁ : k ≠ 1 := by intro h; simp [h] at hk; exact hc (hk.symm ▸ hp)
    rw [hk,mul_comm 2]
    exact Nat.mul_le_mul_left _ (by omega)
  have hl : 2*(p:ℝ) ≤ n := by exact_mod_cast hk
  linarith

def gridRead (J : ℝ → ℝ) (X : ℝ) (a : ℕ → ℝ) :=
  Real.sqrt X * ∑ n ∈ window X, a n * Real.log n / n * J (Real.log (n/X))
def coeff (τ d : ℝ) (n : ℕ) :=
  if n.Prime then 0 else -weight τ n * b d principalCount n
def fullPrime (d : ℝ) (n : ℕ) := if n.Prime then b d principalCount n else 0
def sqPart (d : ℝ) (n : ℕ) := if square n then b d principalCount n else 0

theorem close_identity (J : ℝ → ℝ) (X d : ℝ) :
    gridRead J X (fullPrime d) - gridRead J X (coeff 1 d) =
      gridRead J X (b d principalCount) := by
  unfold gridRead
  rw [← mul_sub,← sum_sub_distrib]
  congr 1
  refine sum_congr rfl fun n _ => ?_
  by_cases hp : n.Prime <;> simp [fullPrime,coeff,weight,hp]
  ring

theorem change_identity (J : ℝ → ℝ) (X τ d : ℝ) :
    gridRead J X (coeff τ d) - gridRead J X (coeff 1 d) =
      (1-τ)*gridRead J X (sqPart d) := by
  unfold gridRead
  rw [← mul_sub,← sum_sub_distrib,mul_left_comm (1-τ)]
  congr 1
  rw [mul_sum]
  refine sum_congr rfl fun n hn => ?_
  by_cases hs : square n
  · obtain ⟨p,_,rfl⟩ := (square_iff n ((window_exact X n).mp hn).1).mp hs
    have hnp := Nat.Prime.not_prime_pow (x:=p) (by decide : 2 ≤ 2)
    simp only [coeff,ite_eq_right hnp,weight,ite_eq_left hs,sqPart]
    ring
  · simp [coeff,weight,sqPart,hs]

def accumulate (J : ℝ → ℝ) (Δ : ℕ → ℝ) (m : ℕ) (s : ℝ) (a : ℕ → ℝ) :=
  ∑ k ∈ Icc 1 m, Δ k * gridRead J ((k:ℝ)^s) a

theorem exact_drift (J : ℝ → ℝ) (Δ : ℕ → ℝ) (m : ℕ) (s τ d Γ E F : ℝ)
    (hf : |accumulate J Δ m s (coeff 1 d) +
      Γ * (1-2*d/3) * (s*Real.log (m+1)) / 2| ≤ E)
    (hs : |accumulate J Δ m s (sqPart d) -
      Γ * (1-2*d/3) * (s*Real.log (m+1))| ≤ F) :
    |accumulate J Δ m s (coeff τ d) -
      (1/2-τ) * Γ * (1-2*d/3) * (s*Real.log (m+1))| ≤ E + |1-τ| * F := by
  have hi : accumulate J Δ m s (coeff τ d) - accumulate J Δ m s (coeff 1 d) =
      (1-τ)*accumulate J Δ m s (sqPart d) := by
    unfold accumulate
    rw [← sum_sub_distrib,mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [← mul_sub,change_identity,mul_left_comm]
  apply OrbComposite30.drift _ _ τ Γ d (s*Real.log (m+1)) E (|1-τ| * F) hf
  rw [hi,show (1-τ)*Γ*(1-2*d/3)*(s*Real.log (m+1)) = (1-τ)*(Γ*(1-2*d/3)*(s*Real.log (m+1))) by ring,← mul_sub,abs_mul]
  exact mul_le_mul_of_nonneg_left hs (abs_nonneg _)

def squarePrimes (R X : ℝ) := ((indices R X).filter square).image Nat.minFac

theorem prime_window (R X : ℝ) (p : ℕ) :
    p ∈ squarePrimes R X ↔ p.Prime ∧ (p:ℝ)^2 < R*X := by
  rw [squarePrimes,mem_image]
  constructor
  · rintro ⟨n,hn,rfl⟩
    obtain ⟨hi,hs⟩ := mem_filter.mp hn
    obtain ⟨ht,hu⟩ := mem_filter.mp hi
    refine ⟨Nat.minFac_prime (by have := (mem_Icc.mp ht).1; omega),?_⟩
    rw [← Nat.cast_pow,show n.minFac^2=n from hs]
    exact hu
  · rintro ⟨hp,hu⟩
    have h : ((p^2:ℕ):ℝ) < R*X := by simpa using hu
    have hl : 2 ≤ p^2 := by nlinarith [hp.two_le]
    refine ⟨p^2,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hl,Nat.le_floor h.le⟩,h⟩,
      (square_iff _ hl).mpr ⟨p,hp,rfl⟩⟩,hp.pow_minFac (by decide : 2≠0)⟩

theorem character_sum {g : ℕ → Row} (hc : ∀ p : ℕ, p.Prime →
    (g p).character = (OrbCharacter30.chi p:ℝ)) (R X d : ℝ) (Φ : ℝ → ℝ) :
    read R X Φ (squares d g) = d/2 * ∑ p ∈ squarePrimes R X,
      (OrbCharacter30.chi p:ℝ) * Real.log p / p * Φ (Real.log ((p:ℝ)^2/X)) := by
  have hi : Set.InjOn Nat.minFac (↑((indices R X).filter square) : Set ℕ) := by
    intro n hn m hm he
    have ha : n.minFac^2=n := (mem_filter.mp hn).2
    have hb : m.minFac^2=m := (mem_filter.mp hm).2
    exact ha.symm.trans ((congrArg (fun x : ℕ => x^2) he).trans hb)
  rw [squarePrimes,sum_image hi,mul_sum,sum_filter,read]
  refine sum_congr rfl fun n hn => ?_
  by_cases hs : square n
  · have hl := (mem_Icc.mp (mem_filter.mp hn).1).1
    have hp := Nat.minFac_prime (show n≠1 by omega)
    have he : (n.minFac:ℝ)^2=(n:ℝ) := by exact_mod_cast (show n.minFac^2=n from hs)
    have hr : Real.sqrt n = n.minFac := by
      exact (congrArg Real.sqrt he.symm).trans (Real.sqrt_sq (by positivity))
    rw [squares,ite_eq_left hs,ite_eq_left hs,hc _ hp,hr,he]
    ring
  · simp [squares,hs]

#print axioms prime_window
#print axioms character_sum
#print axioms reps_exact
#print axioms window_exact
#print axioms factors
#print axioms close_identity
#print axioms change_identity
#print axioms exact_drift
end
end OrbExact30

namespace OrbExact30
open Filter Topology OrbComposite30 OrbCharacter30
open scoped Classical
noncomputable section

def cofactorSum (R ε d X : ℝ) (Φ : ℝ → ℝ) :=
  ∑ p ∈ (indices (R/2) X).filter Nat.Prime,
    let Y := min (X/p) (U ε p)
    ∑ k ∈ indices R Y, b d principalCount (p*k) * Real.log p / Real.sqrt ((p:ℝ)*k) *
      Φ (Real.log (k/Y))

theorem all_cofactors {R X ε : ℝ} (hr : 0<R) (hr' : R<2) (hx : 2≤X) (he : 0<ε)
    {p k : ℕ} (hp : p.Prime) (hk : k ∈ indices R (min (X/p) (U ε p))) :
    p ∈ (indices (R/2) X).filter Nat.Prime ∧ (p:ℝ) < X ∧
      (k:ℝ) < R * rowBound ε X := by
  obtain ⟨hki,hk'⟩ := Finset.mem_filter.mp hk
  have hk₂ := (Finset.mem_Icc.mp hki).1
  obtain ⟨ha,hb,hc⟩ := support ε R X p k he hr hr' hx (by exact_mod_cast hp.two_le)
    (by exact_mod_cast hk₂) hk'
  have ha' : (p:ℝ) < R/2*X := by linarith
  exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨hp.two_le,Nat.le_floor ha'.le⟩,ha'⟩,hp⟩,ha.trans hb,hc⟩

theorem positive_main (R ε d A B : ℝ) (Φ : ℝ → ℝ)
    (hd : 0 < d) (hu : d < 1) (h : Real.cos d = d)
    (hc : ∀ᶠ X : ℝ in atTop, |read R X Φ (composite (1/2) d principalCount)| ≤ A)
    (he : ∀ᶠ X : ℝ in atTop, |read R X Φ (composite (1/2) d principalCount) +
      cofactorSum R ε d X Φ + actual_kappa d * Real.log X| ≤ B) :
    0 < -actual_kappa d ∧
    (∀ᶠ X : ℝ in atTop, |cofactorSum R ε d X Φ - (-actual_kappa d)*Real.log X| ≤ A+B) ∧
    Tendsto (fun X => cofactorSum R ε d X Φ) atTop atTop := by
  have hsign := actual_kappa_sign d hd hu h
  have hres : ∀ᶠ X : ℝ in atTop, |cofactorSum R ε d X Φ - (-actual_kappa d)*Real.log X| ≤ A+B := by
    filter_upwards [hc,he] with X hc' he'
    rw [abs_le] at hc' he' ⊢
    constructor <;> linarith
  refine ⟨by linarith,hres,tendsto_atTop.2 fun M => ?_⟩
  filter_upwards [hres,Real.tendsto_log_atTop.eventually (eventually_ge_atTop (4*(M+A+B))),
    eventually_ge_atTop (1:ℝ)] with X hX hlog hx
  rw [abs_le] at hX
  have hs := mul_le_mul_of_nonneg_right hsign.le (Real.log_nonneg hx)
  change M ≤ cofactorSum R ε d X Φ
  change 4*(M+A+B) ≤ Real.log X at hlog
  linarith

#print axioms all_cofactors
#print axioms positive_main
end
end OrbExact30

