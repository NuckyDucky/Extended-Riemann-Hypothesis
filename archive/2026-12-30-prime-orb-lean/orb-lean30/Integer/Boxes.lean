import PrimeOrbEquivalent29
import PrimeOrbFlagSelect29
import PrimeOrbFast29
import PrimeOrbRectangle29
import PrimeOrbNear29
import PrimeOrbEndpoint29
import PrimeOrbRounding29
open Finset FieldTarget FieldTarget.CylinderTest FieldTarget.AxisTables
open OAI.NumberTheory.Transcendence.Tensor.Diagonal.Crossing
open scoped Classical
namespace Orb30
set_option maxHeartbeats 1000000

/-- §5.1. Work in base N directly to retain the equality endpoint. -/
theorem arbitrary_box {I K : Type} [Fintype I] [Fintype K]
    (W : K → I → ℤ) {N C a : ℕ} (hn : 2 ≤ N) (hc : 1 ≤ C) (ha : 1 ≤ a)
    (hi : 1 ≤ Fintype.card I) (cost : ∀ k, ∑ i, |W k i| ≤ (N:ℤ)^a)
    (room : (C+a)*Fintype.card K ≤ C*Fintype.card I) :
    PrimeOrb.Box.SmallKernel W (N^C) := by
  apply PrimeOrb.Box.box W _ (fun _ => N^a)
  · intro k
    simpa using cost k
  rw [prod_const,card_univ]
  by_cases hq : Fintype.card K = 0
  · rw [hq,pow_zero]
    exact one_lt_pow₀ (by exact Nat.succ_lt_succ (pow_pos (by omega : 0 < N) _)) (by omega)
  have le : Fintype.card K ≤ Fintype.card I := by
    apply le_of_mul_le_mul_left _ hc
    exact (Nat.mul_le_mul_right _ (Nat.le_add_right C a)).trans room
  have pq : a*Fintype.card K ≤ C*(Fintype.card I-Fintype.card K) := by
    rw [Nat.mul_sub]
    rw [add_mul] at room
    omega
  calc
    _ < ((N^C+1)*N^a)^Fintype.card K := by
      apply Nat.pow_lt_pow_left _ hq
      rw [add_mul,one_mul]
      exact Nat.add_lt_add_left (one_lt_pow₀ (by omega : 1 < N) (by omega : a ≠ 0)) _
    _ = (N^C+1)^Fintype.card K * N^(a*Fintype.card K) := by rw [mul_pow,pow_mul]
    _ ≤ (N^C+1)^Fintype.card K * (N^C+1)^(Fintype.card I-Fintype.card K) := by
      apply Nat.mul_le_mul_left
      refine (Nat.pow_le_pow_right (by omega : 0 < N) pq).trans ?_
      rw [pow_mul]
      exact Nat.pow_le_pow_left (Nat.le_succ _) _
    _ = _ := by rw [← pow_add,Nat.add_sub_of_le le]

/-- §5.2. The rectangle supplier can choose the cheaper count per column. -/
theorem direct {w r C : ℕ} (hw : 1 ≤ w) (hc : 1 ≤ C)
    (t : Fin r → Term w) (ht : ∀ j, Binary (t j))
    (room : (C+3)*(∑ j, 4^(t j).v) ≤ C*((2^w)^2)) :
    Separates C t := by
  apply PrimeOrb.Rectangle.rectangle hw (le_refl w) t (fun j => PrimeOrb.Rectangle.bits (ht j))
    (Nat.mul_pos hc hw) (Nat.le_succ _)
  have h : (∑ j, PrimeOrb.Rectangle.rows (t j) w) ≤ ∑ j, 4^(t j).v := by
    refine sum_le_sum (fun j _ => ?_)
    rw [show 4 = (2:ℕ)^2 by rfl,← pow_mul]
    exact min_le_left _ _
  rw [show C*w+(2*w+w+2*0) = w*(C+3) by ring,
    show w+w=w*2 by omega, pow_mul]
  calc
    _ ≤ (w*(C+3)) * ∑ j, 4^(t j).v := Nat.mul_le_mul_left _ h
    _ = w*((C+3) * ∑ j, 4^(t j).v) := by ring
    _ ≤ w*(C*((2^w)^2)) := Nat.mul_le_mul_left _ room
    _ = _ := by ring
#print axioms arbitrary_box
#print axioms direct

open PrimeOrb.IntegerWalk
def column : Unit → Bool → ℤ := fun _ i => if i then 32 else 1
def probe : Bool → ℤ := fun i => if i then -1 else 32

theorem exactly (f : Bool → ℤ) :
    ((∀ j, ∑ i, f i * column j i = 0) ∧ f false ≠ 0) ↔
      ∃ t : ℤ, t ≠ 0 ∧ f false = 32*t ∧ f true = -t := by
  simp only [column,Fintype.sum_bool,ite_true,Bool.false_eq_true,ite_false,mul_one]
  constructor
  · rintro ⟨h,hn⟩
    specialize h ()
    exact ⟨-f true,by omega,by omega,by omega⟩
  · rintro ⟨t,ht,h1,h2⟩
    exact ⟨fun _ => by omega,by omega⟩

theorem threshold99 : Near column 99 = ⊤ := by
  have h1 : lift (column ()) ∈ Near column 99 := by
    apply Submodule.subset_span
    refine ⟨column (),fun _ => 1,rfl,?_⟩
    intro i; simp; positivity
  let Y := fun i : Bool => (if i then 1 else 0 : ℤ)
  have h2 : lift Y ∈ Near column 99 := by
    apply Submodule.subset_span
    refine ⟨Y,fun _ => 1/33,rfl,?_⟩
    intro i; cases i <;> norm_num [Y,column]
  refine top_unique ?_
  intro v _
  have eq : v = v false • lift (column ()) + (v true - 32*v false) • lift Y := by
    funext i; cases i <;> norm_num [Y,lift,column] <;> ring
  rw [eq]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ h1) (Submodule.smul_mem _ _ h2)

theorem threshold100 : Near column 100 = Submodule.span ℝ {lift (column ())} := by
  apply le_antisymm
  · intro v hv
    have h := kill column probe (by decide : 0 < 100)
      (by norm_num [Fintype.sum_bool,probe]) (by intro j; norm_num [Fintype.sum_bool,column,probe]) v hv
    norm_num [Fintype.sum_bool,probe] at h
    refine Submodule.mem_span_singleton.mpr ⟨v false,?_⟩
    funext i; cases i <;> norm_num [lift,column] <;> linarith
  · apply Submodule.span_le.mpr
    rintro _ (rfl : _ = lift (column ()))
    apply Submodule.subset_span
    refine ⟨column (),fun _ => 1,rfl,?_⟩
    intro i; simp; positivity
#print axioms exactly
#print axioms threshold99
#print axioms threshold100



open PrimeOrb
variable {w C D A r : ℕ}

/-- At saturation the tested diagonal has an even number of equal-parity summands. -/
theorem parity_end (hw : 0 < w) {J : Type} [Fintype J] (W : J → Quad w → ℤ)
    (b : J → ℝ) (f : Quad w → ℤ) (hf : ∀ i, |f i| ≤ 2^(C*w))
    (kill : ∀ j, ∑ i, f i * W j i = 0)
    (approx : ∀ i, ∃ z : ℤ,
      |(target i : ℝ) - ∑ j, b j * (W j i : ℝ) - 2^((C+4)*w)*(z : ℝ)| ≤
      ((2:ℝ)^((C+4)*w))⁻¹) :
    ∑ i, f i * target i = 0 := by
  let Q := (2:ℤ)^((C+4)*w)
  let B := (2:ℤ)^(C*w)
  have hQ : 0 < Q := by unfold Q; positivity
  have cap : ∑ _i : Quad w, B = Q := by
    rw [sum_const,card_univ,nsmul_eq_mul,card_quad]
    unfold Q B
    push_cast
    rw [← pow_add,add_mul,add_comm]
  have le := sum_le_sum (s:=univ) (fun i _ => hf i)
  rcases le.lt_or_eq with lt|eq
  · refine detect target W f b Q ?_ (lt.trans_eq cap) kill ?_
    · intro i; unfold target; split <;> simp
    · simpa [Q] using approx
  have sat (i : Quad w) : |f i| = B :=
    (sum_eq_sum_iff_of_le (fun i _ => hf i)).mp eq i (mem_univ _)
  let T := ∑ i, f i * target i
  have diag : T = ∑ i : Pair w, f (i,i) := by
    unfold T
    rw [Fintype.sum_prod_type]
    apply sum_congr rfl
    intro i _
    rw [sum_eq_single i]
    · simp [target]
    · intro j _ hji
      have h : ¬(i.1 = j.1 ∧ i.2 = j.2) := fun he => hji (Prod.ext he.1 he.2).symm
      simp [target,h]
    · simp
  have count : Fintype.card (Pair w) = 2^(2*w) := by simp [Pair, Label,two_mul,pow_add]
  have small : |T| < Q := by
    rw [diag]
    refine (abs_sum_le_sum_abs _ _).trans_lt ?_
    simp only [sat,sum_const,card_univ,count,nsmul_eq_mul,B,Q]
    push_cast
    rw [← pow_add,add_mul,add_comm]
    exact pow_lt_pow_right₀ (by decide) (by omega)
  have ev : 2 ∣ T := by
    have e : 2 ∣ ∑ i : Pair w, (f (i,i) - B) := by
      apply Finset.dvd_sum
      intro i _
      have := sat (i,i)
      rcases le_total 0 (f (i,i)) with h|h
      · rw [abs_of_nonneg h] at this; rw [this,sub_self]; exact dvd_zero _
      · rw [abs_of_nonpos h] at this; exact ⟨f (i,i),by linarith⟩
    rw [sum_sub_distrib,← diag,sum_const,card_univ,count,nsmul_eq_mul] at e
    push_cast at e
    exact (dvd_sub_left (dvd_mul_of_dvd_left (dvd_pow_self _ (by omega : 2*w ≠ 0)) B)).mp e
  choose z hz using approx
  let Z := ∑ i, f i * z i
  have zero : (∑ i, (f i:ℝ) * (∑ j, b j * W j i)) = 0 := by
    simp_rw [Finset.mul_sum, mul_left_comm ((f _):ℝ) (b _)]
    rw [sum_comm]
    exact sum_eq_zero fun j _ => by
      rw [← Finset.mul_sum]
      have z : (∑ i, (f i:ℝ) * W j i) = 0 := by exact_mod_cast kill j
      rw [z,mul_zero]
  have bound : |(T:ℝ) - Q * (Z:ℝ)| ≤ 1 := by
    unfold T Z
    push_cast
    rw [← sub_zero (∑ i, (f i : ℝ) * target i), ← zero,mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
    apply (abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ _i : Quad w, (B:ℝ)*(Q:ℝ)⁻¹ := by
        apply sum_le_sum
        intro i _
        rw [mul_left_comm (Q:ℝ) (f i : ℝ),← mul_sub,← mul_sub,abs_mul]
        have hb : |(f i:ℝ)| = B := by exact_mod_cast sat i
        rw [hb]
        exact mul_le_mul_of_nonneg_left (by simpa [Q] using hz i) (by unfold B; positivity)
      _ ≤ 1 := by
        rw [← sum_mul,← Int.cast_sum,cap,mul_inv_cancel₀ (by positivity)]
  have absle : |T-Q*Z| ≤ 1 := by exact_mod_cast bound
  have qeven : 2 ∣ Q := dvd_pow_self _ (by nlinarith : (C+4)*w ≠ 0)
  have zz : T = Q*Z := by
    have := dvd_sub ev (dvd_mul_of_dvd_left qeven Z)
    rw [abs_le] at absle
    omega
  have triv : Z = 0 := by
    by_contra hn
    rw [zz,abs_mul,abs_of_pos hQ] at small
    exact (not_le.mpr small) (le_mul_of_one_le_right hQ.le (show 1 ≤ |Z| from Int.one_le_abs hn))
  exact zz.trans (by rw [triv,mul_zero])

#print axioms parity_end

/-- Both finite-width implications use the exact denominator of §8.2. -/
theorem rules (hw : 0 < w) :
    (¬ RootedPrice.Fit A D w → Tests (2*A+3) D w) ∧
    (Tests C D w → ¬ RootedPrice.Fit (C+4) D w) := by
  refine ⟨fun miss => Classical.byContradiction fun bad => miss (Grid.fit hw bad),?_⟩
  rintro test ⟨l,code,inj,r,t,c,hr,ht,_,ok⟩
  obtain ⟨f,hf,hz,ne⟩ := test r t hr ht
  let E : ℝ := 2 ^ (-((((C+4)+9)*w : ℕ) : ℤ))
  refine ne (parity_end hw (fun j => CylinderTest.read (t j)) (fun j => E * (c j:ℝ)) f hf hz ?_)
  rintro ⟨⟨a,b⟩,d,g⟩
  obtain ⟨z,h⟩ := ok a b d g
  refine ⟨z,?_⟩
  simpa only [CylinderWire.crossing_eq,inj.eq_iff,CylinderTest.read,target,Int.cast_ite,Int.cast_one,
    Int.cast_zero,Int.cast_pow,Int.cast_ofNat,Int.cast_mul,CylinderShop.around,E,mul_assoc] using h

open Filter OAI.NumberTheory.Transcendence.Tensor.Diagonal
open Patch PrimeOrb.Square

/-- The paper's C+4, including C=0. -/
theorem square (hD : 0 < D) (tests : ∃ᶠ w in atTop, Tests C D w) :
    ∃ᶠ w in atTop, ∀ P : Polygon 4 w 4, Input P →
      ∀ H ≤ 2^(w/(reserve D*8)), Holds P (C+4) D H := by
  refine (tests.and_eventually ((eventually_gt_atTop 0).and (late hD))).mono ?_
  rintro w ⟨test,hw,large,scale⟩ P p H height
  have low (k) (hk : k ≤ w/reserve D) : ¬ Loose P k ((C+4)*w) (w/(D+1)) H := by
    intro loose
    obtain ⟨I,fin,t,b,count,small,app⟩ := columns p loose
    obtain ⟨f,box,kill,ne⟩ := DigitBudget.lift test t small
      ((Nat.mul_le_mul_right _ count).trans (allocate hD (le_refl _) hk scale height))
    refine ne (parity_end hw (fun i => CylinderTest.read (t i)) b f box kill ?_)
    intro i
    obtain ⟨_,⟨z,rfl⟩,hz⟩ := app i
    refine ⟨z,?_⟩
    rw [Below,zpow_neg,zpow_natCast] at hz
    exact hz
  refine ⟨low,fun J hj h => ?_⟩
  rcases every (reserve_pos hD) large hj with small|rem
  · exact low _ small h.loose
  · exact low _ rem (residual p h)

#print axioms rules
#print axioms square
#print axioms PrimeOrb.Square.uniform_iff
#print axioms PrimeOrb.Square.loose_iff
#print axioms PrimeOrb.Square.hard_iff
#print axioms PrimeOrb.Square.columns
#print axioms PrimeOrb.Grid.rule
#print axioms PrimeOrb.Flat.replace
#print axioms OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Polygon.Spot.child_flow
#print axioms PrimeOrb.Flags.two
#print axioms PrimeOrb.Flat.descend
#print axioms PrimeOrb.Fast.failed_patch_by_energy
#print axioms PrimeOrb.Cofinal.menu
#print axioms PrimeOrb.Cofinal.from_tests
#print axioms PrimeOrb.HardWeb.pair
#print axioms PrimeOrb.LooseWeb.separation
#print axioms PrimeOrb.Descent.failed_patch_by_energy
#print axioms PrimeOrb.Cofinal.separation
#print axioms PrimeOrb.Dense.example100
#print axioms PrimeOrb.Dense.near_linear
#print axioms PrimeOrb.Four.of_failure
#print axioms PrimeOrb.Four.pair
#print axioms FieldTarget.CylinderTest.equivalence
#print PrimeOrb.Descent.divisor
#check @PrimeOrb.Four.pair
#check @PrimeOrb.Descent.failed_patch_by_energy
#check @PrimeOrb.Cofinal.from_tests
#check @PrimeOrb.Grid.rule
#check @PrimeOrb.Square.columns
#check @PrimeOrb.Flat.descend
#check @PrimeOrb.Flags.two
#check @OrbArithmetic.price_pair
end Orb30


