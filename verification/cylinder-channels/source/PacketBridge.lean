import CylinderTwelve
import PacketPairs

namespace CylinderBand.Twelve
open PrimeHorn FieldTarget.PrimePairs.ClassReadout
open scoped Classical
noncomputable section

def res (r : ℕ) : Fin 4 :=
  if r = 1 then 0 else if r = 5 then 1 else if r = 7 then 2 else 3

def col : Kind → Fin 3
  | .identity => 0
  | .swap => 1
  | .turn => 2

def ix (i : Label) : Idx := (res i.1, col i.2)

theorem ix_size (i : Label) : multiplicity (ix i) = size i := by
  rcases i with ⟨r,k⟩
  cases k <;> norm_num [ix,multiplicity,col,size,Kind.size]

theorem ix_inj : Set.InjOn ix (labels : Set Label) := by
  rintro ⟨r,k⟩ hr ⟨s,j⟩ hs hh
  have h := congrArg Prod.fst hh
  have g := congrArg Prod.snd hh
  change res r = res s at h
  change col k = col j at g
  have hk : k=j := by
    cases k <;> cases j <;> simp only [col] at g <;> first | rfl | omega
  have hr' : r ∈ ({1,5,7,11} : Finset ℕ) := (Finset.mem_product.mp hr).1
  have hs' : s ∈ ({1,5,7,11} : Finset ℕ) := (Finset.mem_product.mp hs).1
  simp only [Finset.mem_insert,Finset.mem_singleton] at hr' hs'
  have undo (t : ℕ) (ht : t = 1 ∨ t = 5 ∨ t = 7 ∨ t = 11) :
      ![1,5,7,11] (res t) = t := by
    rcases ht with rfl|rfl|rfl|rfl <;> rfl
  have h' : r=s := (undo r hr').symm.trans ((congrArg ![1,5,7,11] h).trans (undo s hs'))
  rw [h',hk]

def dot (i j : Label) := (∑ k, M (ix i) k * M (ix j) k)/24

theorem dot_as_class {i j : Label} (hi : i ∈ labels) (hj : j ∈ labels) :
    dot i j = if i=j then 1/size i else 0 := by
  simp only [dot,row_dot,ix_size,show ix i = ix j ↔ i = j from ⟨ix_inj hi hj,congrArg ix⟩]

theorem dot_packet (P : PlaceChoices) {p q : ℕ} (hp : unit12 p) (hq : unit12 q) (w : ℝ) :
    w * dot (paintAt P p) (paintAt P q) =
    project p (FieldTarget.PrimePairs.TwistPaint.twist q w) * corr P p q := by
  rw [packet_pair P hp hq,dot_as_class (paint_mem P hp) (paint_mem P hq)]
  split <;> ring

def gramTest (P : PlaceChoices) (N H : ℕ) (T R l : ℝ) :=
  let a := T-2*R
  let b := T+2*R
  (∑ p ∈ sample N, ∑ q ∈ (sample N).filter (fun q => ¬ closePair H p q),
    term primeFactor a b l p q * dot (paintAt P p) (paintAt P q)) +
  (24 * ((l*(1/24))^2 * max (Real.exp b-Real.exp a) 0) -
    2*(l*(1/24)) * ∑ p ∈ sample N, primeFactor p * kernel a b l p p)

theorem gramTest_eq (P : PlaceChoices) (N H : ℕ) (T R l : ℝ) :
    gramTest P N H T R l = test P N H T R l := by
  rw [← packetTest_eq]
  unfold gramTest packetTest
  refine congrArg (fun z : ℝ => z + _) (Finset.sum_congr rfl ?_)
  intro p hp
  refine Finset.sum_congr rfl fun q hq => ?_
  exact dot_packet P (sample_unit N p hp) (sample_unit N q (Finset.mem_filter.mp hq).1) _

theorem independent (P P' : PlaceChoices) (p : ℕ) :
    signedPrimeCoefficient P p = signedPrimeCoefficient P' p := by
  by_cases h : p.Prime ∧ p ≠ 23
  · have hlog := Real.log_pos (show 1 < (p:ℝ) by exact_mod_cast h.1.one_lt)
    apply mul_right_cancel₀ hlog.ne'
    rw [signedPrimeCoefficient_mul_log,signedPrimeCoefficient_mul_log]
  · simp [signedPrimeCoefficient,h]

theorem test_independent (P P' : PlaceChoices) (N H : ℕ) (T R l : ℝ) :
    test P N H T R l = test P' N H T R l := by
  have h : paintAt P = paintAt P' := by
    funext p
    simp only [paintAt,kindAt,independent P P' p]
  unfold test
  rw [h]

end
end CylinderBand.Twelve
#print axioms CylinderBand.Twelve.ix_size
#print axioms CylinderBand.Twelve.ix_inj
#print axioms CylinderBand.Twelve.dot_as_class
#print axioms CylinderBand.Twelve.dot_packet
#print axioms CylinderBand.Twelve.gramTest_eq
#print axioms CylinderBand.Twelve.independent
#print axioms CylinderBand.Twelve.test_independent
