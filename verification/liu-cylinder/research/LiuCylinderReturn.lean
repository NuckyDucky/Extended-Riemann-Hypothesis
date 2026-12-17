import LiuThirty
import CylinderPrimePowerInversion
import DedekindCyclicSubgroupWeights

/-! Two-way readings for pp. 100–102, 127–136 and 177–184 of Liu.
Here turn and reverseTurn are tags for two ordered slots. There is no
identification of the A5 conjugacy classes with the S3 permutations. -/
noncomputable section
namespace CylinderWeilTrace.Liu
open FieldTarget PrimeHorn.InnerPaint Finset ArithmeticFunction
open scoped Classical

def label (x y : ℤ) : Quaternion ℤ :=
  (x : Quaternion ℤ) * interaction .turn + (y : Quaternion ℤ) * interaction .reverseTurn

theorem components (x y : ℤ) :
    label x y = ⟨3*(x+y),3*(x-y),3*(x-y),-3*(x-y)⟩ := by
  unfold label
  rw [interaction_table.2.1,interaction_table.2.2.1]
  apply Quaternion.ext <;> simp <;> ring

theorem read (x y : ℤ) : (label x y).re + (label x y).imI = 6*x ∧
    (label x y).re - (label x y).imI = 6*y := by
  rw [components]
  change 3*(x+y)+3*(x-y)=6*x ∧ 3*(x+y)-3*(x-y)=6*y
  constructor <;> ring

theorem distinct (x y a b : ℤ) : label x y = label a b ↔ x = a ∧ y = b := by
  constructor
  · intro h
    have h1 := read x y
    rw [h] at h1
    have h2 := read a b
    omega
  · rintro ⟨rfl,rfl⟩
    rfl

theorem order_test (x y : ℤ) :
    0 ≤ x ∧ 0 ≤ y ↔ |(label x y).imI| < (label x y).re + 6 := by
  rw [components]
  change _ ↔ |3*(x-y)| < 3*(x+y)+6
  rw [abs_lt]
  omega

theorem ordered_swap (b : ℤ) :
    (label b (-b)).re = 0 ∧ (label b (-b)).imI = 6*b := by
  rw [components]
  change 3*(b + -b) = 0 ∧ 3*(b - -b) = 6*b
  constructor <;> ring

theorem multiplying_tags :
    interaction .turn * interaction .reverseTurn =
    interaction .reverseTurn * interaction .turn := by
  rw [interaction_table.2.1,interaction_table.2.2.1]
  rfl

def paintPair (d : List ℤ) := label (d[0]?.getD 0) (d[1]?.getD 0)
theorem old_scores :
    ((LiuAllocation.scan true true).2.map Prod.fst).map
      (fun d => (paintPair (d.drop 7)).imI) = [-12,0,12] := by
  rw [LiuAllocation.two_rows.2]
  simp [paintPair,components]

theorem refined_score : (LiuThirty.choices 17).map paintPair = [0] := by
  rw [LiuThirty.seventeen]
  simp [paintPair,label]

theorem nonsingular :
    (2955138674:ℤ)*1161231136-2835116588*1218051922 = -21720169660928472 := by
  norm_num

/-- Fixed-coset tests are blind even after an arbitrary power and conjugation. -/
theorem same_subgroups {G : Type} [Group G] (g : G) (hg : g^5 = 1) (k : ℕ)
    (H : Subgroup G) (x : G) :
    x⁻¹*g^k*x ∈ H ↔ x⁻¹*(g^2)^k*x ∈ H := by
  have e : (g^2)^k = (g^k)^2 := by rw [← pow_mul,← pow_mul,mul_comm 2 k]
  have cp (n : ℕ) : (x⁻¹*g^k*x)^n = x⁻¹*(g^k)^n*x := by
    simpa only [inv_inv] using (conj_pow (i:=n) (a:=x⁻¹) (b:=g^k))
  rw [e, ← cp]
  constructor
  · exact fun h => H.pow_mem h 2
  · intro h
    have h6 := H.pow_mem h 3
    have h5 : (x⁻¹*g^k*x)^5 = 1 := by
      rw [cp,← pow_mul,mul_comm k 5,pow_mul,hg,one_pow,mul_one,inv_mul_cancel]
    rw [← pow_mul, show 2*3 = (5+1:ℕ) by rfl,pow_succ,h5,one_mul] at h6
    exact h6

theorem same_counts {G : Type} [Group G] [Fintype G] (g : G) (hg : g^5=1)
    (k : ℕ) (c : CyclicSubgroups G → ℤ) :
    (∑ H : CyclicSubgroups G, c H * ∑ x : G, if x⁻¹*g^k*x ∈ H.val then (1:ℤ) else 0) =
    ∑ H : CyclicSubgroups G, c H * ∑ x : G, if x⁻¹*(g^2)^k*x ∈ H.val then (1:ℤ) else 0 := by
  simp_rw [same_subgroups g hg k]

def residue (a : ZMod 5) : ℤ := if a=0 then 0 else if a=1 ∨ a=4 then 1 else -1
def chi (k : ℕ) := residue k
theorem chi_mul (m n : ℕ) : chi (m*n) = chi m * chi n := by
  have h : ∀ a b : ZMod 5, residue (a*b) = residue a * residue b := by decide +kernel
  unfold chi
  rw [Nat.cast_mul,h]

/-- Prime coefficient recovered from a tower carrying the order-five sign rule. -/
theorem five_inverse (b : ℤ) (k : ℕ) :
    (∑ d ∈ k.divisors, moebius d * chi d * (chi (k/d) * b)) =
      if k=1 then b else 0 := by
  have hs : (∑ d ∈ k.divisors, moebius d) = if k = 1 then 1 else 0 := by
    have h := congrArg (fun f : ArithmeticFunction ℤ ↦ f k) moebius_mul_coe_zeta
    simpa only [coe_mul_zeta_apply, ArithmeticFunction.one_apply] using h
  calc
    _ = ∑ d ∈ k.divisors, moebius d * (chi k * b) := by
      apply sum_congr rfl
      intro d hd
      rw [← mul_assoc, mul_assoc (moebius d) (chi d), ← chi_mul,
        Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd),mul_assoc]
    _ = _ := by
      rw [← sum_mul, hs]
      split_ifs with h
      · subst k
        rw [show chi 1 = 1 by decide +kernel,one_mul,one_mul]
      · simp

/-- Augmentation and equal-degree contrast, in the cylinder sign convention. -/
def aug (g : RootPerm) (r : ZMod 12) (k : ℕ) :=
  powerMark g r k - sexticRelativeMark g k
def balanced (g : RootPerm) (r : ZMod 12) (k : ℕ) :=
  powerMark g r k - 4*sexticRelativeMark g k

theorem channels (g : RootPerm) (r : ZMod 12) (k : ℕ) :
    aug g r k = (if r^k=1 then 3 else -1) * sexticRelativeMark g k ∧
    balanced g r k = (if r^k=1 then 0 else -4) * sexticRelativeMark g k ∧
    3*powerMark g r k = 4*aug g r k - balanced g r k ∧
    3*sexticRelativeMark g k = aug g r k - balanced g r k := by
  unfold aug balanced powerMark sexticRelativeMark
  split <;> exact ⟨by ring,by ring,by ring,by ring⟩

theorem even_cancel (g : RootPerm) (r : ZMod 12) (hr : r^2=1) (k : ℕ) :
    balanced g r (2*k) = 0 ∧ aug g r (2*k) = 3*sexticRelativeMark g (2*k) := by
  rw [(channels g r _).2.1,(channels g r _).1,pow_mul,hr,one_pow]
  simp
end CylinderWeilTrace.Liu
end
#print axioms CylinderWeilTrace.Liu.distinct
#print axioms CylinderWeilTrace.Liu.order_test
#print axioms CylinderWeilTrace.Liu.old_scores
#print axioms CylinderWeilTrace.Liu.refined_score
#print axioms CylinderWeilTrace.Liu.same_counts
#print axioms CylinderWeilTrace.Liu.five_inverse
#print axioms CylinderWeilTrace.Liu.channels
#print axioms CylinderWeilTrace.Liu.even_cancel
