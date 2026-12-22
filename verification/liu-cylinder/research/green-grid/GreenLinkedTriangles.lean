import GreenMeanExchange
import GreenQuaternionMark

/-! The same previous mark may enter either child, with unrelated coefficients.
Use the K-coordinate in units of the signed net. The existing integrated
quaternion uses the K-coordinate multiplied by Triad.s. -/
noncomputable section
namespace GreenLinkedTriangles
open Finset GreenQuaternionMark GreenMeanExchange GreenWindowTensor
open GreenPrimeGram GreenWaveCell FieldTarget DyadicPrimeWindow SuperZetaResearch.LiuComparison
open PrimeHorn PrimeHorn.AllRanks

def axis : Quaternion ℝ →ₗ[ℝ] ℝ where
  toFun x := x.imK
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def ink (i j x : ℝ) : Quaternion ℝ := ⟨0,i,j,x⟩

theorem pure_ink (i j x : ℝ) : (ink i j x).re = 0 ∧ axis (ink i j x) = x :=
  ⟨rfl,rfl⟩

variable {ι : Type} (S : Finset ι) (z : ι → Quaternion ℝ) (a b : ι → ℝ)

def side := ∑ i ∈ S, a i • z i

theorem pure_side (hz : ∀ i ∈ S, (z i).re = 0) : (side S z a).re = 0 := by
  let re : Quaternion ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun x => x.re, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  change re (side S z a) = 0
  rw [side,map_sum]
  refine sum_eq_zero fun i hi => ?_
  rw [map_smul, show re (z i) = 0 from hz i hi, smul_zero]

theorem signed_sum :
    axis (side S z a) = ∑ i ∈ S, a i * axis (z i) := by
  simp only [side,map_sum,map_smul,smul_eq_mul]

theorem both :
    side S z a + side S z b = side S z (fun i => a i + b i) ∧
    side S z a - side S z b = side S z (fun i => a i - b i) := by
  simp only [side,add_smul,sub_smul,sum_add_distrib,sum_sub_distrib,and_self]

/-- The sum and marked contrast recover both entire child quaternions. -/
theorem children (l r : Quaternion ℝ) :
    (1/2 : ℝ) • (l+r+unmark (mark (l-r))) = l ∧
    (1/2 : ℝ) • (l+r-unmark (mark (l-r))) = r := by
  rw [recover, show l+r+(l-r) = l+l by abel, show l+r-(l-r) = r+r by abel]
  simp only [smul_add,← add_smul,show (1/2:ℝ)+1/2 = 1 by norm_num,one_smul,and_self]

def fee (parent : Quaternion ℝ) (w : DualNumber (Quaternion ℝ)) :=
  max (Real.sqrt ((axis (unmark w))^2) - |axis parent|) 0 / 2

theorem price (l r : Quaternion ℝ) :
    fee (l+r) (mark (l-r)) = GreenJoin.fee (axis l) (axis r) := by
  rw [fee,recover,map_sub,map_add,Real.sqrt_sq_eq_abs,← GreenMeanTree.root_fee]
  rw [GreenMeanTree.fee,GreenMeanTree.mag,GreenMeanTree.marked,GreenMeanMark.magnitude]

theorem product :
    let l := side S z a
    let r := side S z b
    let f := fee (l+r) (mark (l-r))
    f * (f+|axis (l+r)|) =
      max (-(∑ i ∈ S, ∑ j ∈ S, (a i*axis (z i)) * (b j*axis (z j)))) 0 := by
  dsimp only
  rw [price,map_add,GreenTensorFee.fee_product,signed_sum,signed_sum,sum_mul]
  simp only [mul_sum]

def contrast (L R : ℝ) := ∑ i ∈ S, (a i/L - b i/R) * axis (z i)

theorem normalized (L R : ℝ) :
    contrast S z a b L R = axis (side S z a)/L - axis (side S z b)/R := by
  rw [contrast,signed_sum,signed_sum,sum_div,sum_div,← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by ring

theorem cancel (L R : ℝ) (h : ∀ i ∈ S, a i/L = b i/R) :
    contrast S z a b L R = 0 := by
  exact sum_eq_zero fun i hi => by rw [h i hi, sub_self,zero_mul]

theorem exchange (L R : ℝ) :
    change L R (axis (side S z a)) (axis (side S z b)) =
      L*R/(L+R) * (contrast S z a b L R)^2 := by rw [normalized,change]

section History
open GreenWavePaint
variable [Fintype ι] [DecidableEq ι] {V Y : Type}

/-- Allow weights to depend on source, tag, exponent and previous reading. -/
theorem previous (r : Rule V ι Y) (history : V → Y → Quaternion ℝ)
    (w : ι → Quaternion ℝ → ℝ) :
    let f := r.read history
    let g := fun i => history (r.source i) (r.exponent i)
    side r.tags.toFinset f (fun i => w i (f i)) =
      side r.tags.toFinset g (fun i => w i (g i)) := by
  dsimp only [side]
  exact sum_congr rfl fun i hi => by rw [r.read_eq history i (List.mem_toFinset.mp hi)]
end History

/-- The same prime amplitude is weighted by its two actual overlap lengths. -/
def prime (i j : ℕ → ℝ) (p : ℕ) := ink (i p) (j p) (discriminant23PrimeLogWeight p)
def weight (u v : ℝ) (p : ℕ) := ∑ m ∈ s u v, if p ∈ cellIndices m then h u v m else 0
def table (u v w : ℝ) := s u v ∪ s v w

theorem actual_side (i j : ℕ → ℝ) {u v : ℝ} {T : Finset ℕ} (ht : s u v ⊆ T) :
    axis (side (indices T) (prime i j) (weight u v)) = net u v := by
  rw [signed_sum,net,GreenSignFit.D]
  simp only [weight,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun m hm => ?_
  rw [← sum_F T (ht hm),mul_sum]
  refine sum_congr rfl fun p _ => ?_
  change (if p ∈ cellIndices m then h u v m else 0) * discriminant23PrimeLogWeight p = _
  by_cases hp : p ∈ cellIndices m <;> simp [F,hp]

theorem integrated (i j : ℕ → ℝ) {u v : ℝ} {T : Finset ℕ} (ht : s u v ⊆ T) :
    axis (side (indices T) (prime i j) (weight u v)) =
      (q u v).imK / FieldTarget.CylinderThesis.Triad.s := by
  rw [actual_side i j ht,q,(FieldTarget.Spire.Block.read _ _ _).2.2]

theorem actual_fee (P : PlaceChoices) (i j : ℕ → ℝ) {u v w : ℝ}
    (hu : 0 ≤ u) (hv : u ≤ v) (hw : v ≤ w) :
    let I := indices (table u v w)
    let l := side I (prime i j) (weight u v)
    let r := side I (prime i j) (weight v w)
    area P u w = area P u v + area P v w + fee (l+r) (mark (l-r)) := by
  dsimp only
  rw [price,actual_side i j (u := u) (v := v) (T := table u v w) subset_union_left,
    actual_side i j (u := v) (v := w) (T := table u v w) subset_union_right]
  exact GreenBalanceTransfer.area_join P hu hv hw

theorem actual_exchange (i j : ℕ → ℝ) {u v w : ℝ}
    (hu : 0 ≤ u) (hv : u ≤ v) (hw : v ≤ w) :
    let L := mass u v
    let R := mass v w
    let c := contrast (indices (table u v w)) (prime i j) (weight u v) (weight v w) L R
    fit u w = fit u v + fit v w + L*R/(L+R) * c^2 := by
  dsimp only
  rw [← exchange,actual_side i j (u := u) (v := v) (T := table u v w) subset_union_left,
    actual_side i j (u := v) (v := w) (T := table u v w) subset_union_right]
  rw [GreenBalanceTransfer.fit_eq,GreenBalanceTransfer.fit_eq,GreenBalanceTransfer.fit_eq,
    (GreenBalanceTransfer.append hu hv hw).1,(GreenBalanceTransfer.append hu hv hw).2]
  exact GreenMeanExchange.split (GreenBalanceTransfer.abs_net _ _) (GreenBalanceTransfer.abs_net _ _)

#print axioms pure_ink
#print axioms pure_side
#print axioms signed_sum
#print axioms both
#print axioms children
#print axioms price
#print axioms product
#print axioms normalized
#print axioms cancel
#print axioms exchange
#print axioms previous
#print axioms actual_side
#print axioms integrated
#print axioms actual_fee
#print axioms actual_exchange
end GreenLinkedTriangles
