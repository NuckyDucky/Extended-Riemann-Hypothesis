import PrimeOrbFlat29
import PrimeOrbRounding29
import PrimeOrbCofinal29

/-!
# A sufficient obstruction with arbitrary scale and site count

Only a single family of integer polygons is needed. The scale divisor
can be prescribed independently of the number of sites. The height
chosen by the induction is uniform across all sufficiently late widths.
Precision arithmetic follows the fixed-denominator descent of
PrimeOrbDepth29, using the precision calculus of OpenAI math,
Tensor/Diagonal/PatchStraighten, Apache-2.0, revision
0a7d702ba75db81ba09de7600adeefcd637588c1.
-/
noncomputable section
namespace PrimeOrb
open PrimeOrb.Descent
open Filter FieldTarget FieldTarget.CylinderTest
open OAI.NumberTheory.Transcendence.Tensor.Diagonal
open Patch Patch.Polygon Crossing
set_option linter.concreteInstances false
set_option maxHeartbeats 1800000
set_option maxRecDepth 6500

/-- One scale and one count rate precede every choice of leaf height.
The recurring input may depend on the proposed height. -/
def HardWeb : Prop :=
  ∃ N C A D J : ℕ, 0 < D ∧ 0 < J ∧ ∀ H : ℕ, ∃ᶠ w in atTop,
    ∃ (s : ℕ) (P : Polygon N w s), P.Small C ∧ ¬ Flat P (w/J) (A*w) (w/D) H

def LooseWeb : Prop :=
  ∃ N C A D J : ℕ, 0 < D ∧ 0 < J ∧ ∀ H : ℕ, ∃ᶠ w in atTop,
    ∃ (s : ℕ) (P : Polygon N w s), P.Small C ∧ ¬ Loose P (w/J) (A*w) (w/D) H

theorem LooseWeb.hard (h : LooseWeb) : HardWeb := by
  obtain ⟨N,C,A,D,J,hd,hj,f⟩ := h
  refine ⟨N,C,A,D,J,hd,hj,fun H => (f H).mono ?_⟩
  rintro w ⟨s,P,hP,fail⟩
  exact ⟨s,P,hP,fun t => fail t.loose⟩

namespace Flat

theorem descend (N J D : ℕ) (hJ : 0 < J) (hD : 0 < D) (depth : ℕ) :
    ∀ C A : ℕ, ∃ c H : ℕ, ∀ᶠ w in atTop, ¬ Tests c D (w/J) →
      ∀ s : ℕ,
      ∀ P : Polygon N w s, P.Small C → P.energy < depth * (2*(w/J)) →
        Flat P (w/J) (A*w) (depth*((w/J)/D)) H := by
  induction depth with
  | zero =>
    intro C A
    refine ⟨0,0,Eventually.of_forall fun w _ s P _ h => ?_⟩
    simp at h
  | succ depth ih =>
    intro C A
    let R := (2*C+A)*J+1
    let B := 2*R+7
    let M := B/J+1+A+2
    obtain ⟨c,H,hchild⟩ := ih (C+4*B+4) M
    refine ⟨max c (2*R+1),max C (B+H),?_⟩
    filter_upwards [hchild, eventually_ge_atTop (5*J), eventually_ge_atTop (R*J)] with w smaller ge5 geR bad
    have child := smaller (weaken (le_max_left ..) le_rfl hD bad)
    have hw := Grid.rule ((Nat.le_div_iff_mul_le hJ).mpr ge5)
      (weaken (le_max_right ..) le_rfl hD bad)
    intro s P hP hen
    let k := w/J
    have hk : k ≤ w := Nat.div_le_self ..
    have hwpos : 0 < w := by omega
    by_cases plan : Noncrossing (P.web.Fat k)
    · exact single (size hP (le_max_left ..)) plan
    obtain ⟨S⟩ := spot plan
    obtain ⟨r,t,hr,ht,test⟩ := hw
    refine replace S hP hk (H := H) (B := B) (prec := R*k) (m := M*w) (d₂ := depth*(k/D))
      t ht ?_ ?_ hr ?_ ?_ ?_ ?_ ?_
    · intro z
      obtain ⟨v,hv⟩ := test (S.a z) (S.b z) (S.c z) (S.d z)
      refine ⟨(2:ℝ)^((R*k : ℕ) : ℤ) * v, ⟨v,rfl⟩, ?_⟩
      rw [Below,zpow_neg,zpow_natCast,Spot.test]
      push_cast
      by_cases e : S.a z = S.c z ∧ S.b z = S.d z
      · simp only [ite_eq_left e] at hv ⊢
        exact hv
      · simp only [ite_eq_right e] at hv ⊢
        exact hv
    · intro Q hQ drop
      rw [Nat.succ_mul] at hen
      exact child s Q hQ (Nat.add_lt_add_iff_right.mp (drop.trans_lt hen))
    · rw [Nat.succ_mul,add_comm]
    · have hR : R ≤ k := (Nat.le_div_iff_mul_le hJ).mpr geR
      have rem : (2*C+A)*(w%J)+1 ≤ k :=
        (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.mod_lt w hJ).le) 1).trans hR
      calc
        _ = (2*C+A)*w+1 := by ring
        _ = (2*C+A)*(w%J+J*k)+1 :=
          congrArg (fun x => (2*C+A)*x+1) (Nat.mod_add_div w J).symm
        _ = (2*C+A)*(w%J)+1 + ((2*C+A)*J)*k := by ring
        _ ≤ k + ((2*C+A)*J)*k := Nat.add_le_add_right rem _
        _ = R*k := by unfold R; ring
    · have b : B ≤ (B/J+1)*J := by
        rw [add_mul,one_mul,mul_comm (B/J)]
        have := Nat.mod_add_div B J
        have := Nat.mod_lt B hJ
        omega
      have hB : B*k ≤ (B/J+1)*w := calc
        _ ≤ (B/J+1)*J*k := Nat.mul_le_mul_right _ b
        _ = (B/J+1)*(J*k) := mul_assoc ..
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_div_le ..)
      change B*k+(k/D+_) ≤ M*w
      unfold M
      rw [Nat.add_mul (B/J+1+A) 2 w,Nat.add_mul (B/J+1) A w]
      have := (Nat.div_le_self k D).trans hk
      omega
    · exact (Nat.le_add_left ..).trans (le_max_right ..)
    · refine le_trans ?_ (Nat.mul_le_mul_right w (le_max_right C (B+H)))
      rw [Nat.add_mul B H w]
      exact Nat.add_le_add_right (Nat.mul_le_mul_left _ hk) _

theorem budget {depth J d D : ℕ} (hD : 0 < D) (enough : depth*D ≤ J*d) (w : ℕ) :
    depth*((w/J)/d) ≤ w/D := by
  rw [Nat.div_div_eq_div_mul,Nat.le_div_iff_mul_le hD]
  calc
    _ = (depth*D)*(w/(J*d)) := by ring
    _ ≤ (J*d)*(w/(J*d)) := Nat.mul_le_mul_right _ enough
    _ ≤ w := Nat.mul_div_le ..

theorem budget_iff (depth J d D : ℕ) (hj : 0 < J) (hd : 0 < d) (hD : 0 < D) :
    (∀ᶠ w : ℕ in atTop, depth*((w/J)/d) ≤ w/D) ↔ depth*D ≤ J*d := by
  constructor
  · intro h
    obtain ⟨a,ha⟩ := eventually_atTop.mp h
    have pos := Nat.mul_pos hj hd
    have hh := ha ((a+1)*(J*d)) ((Nat.le_succ a).trans (Nat.le_mul_of_pos_right _ pos))
    rw [Nat.div_div_eq_div_mul,Nat.mul_div_cancel _ pos,Nat.le_div_iff_mul_le hD] at hh
    apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos a)
    exact (by rw [show (a+1)*(depth*D) = depth*(a+1)*D by ring]; exact hh)
  · exact fun h => Eventually.of_forall (budget hD h)

theorem truncate (N J C A D : ℕ) (hJ : 0 < J) (hD : 0 < D) :
    ∃ c H d : ℕ, 0 < d ∧ ∀ᶠ w in atTop, ¬ Tests c d (w/J) →
      ∀ (s : ℕ) (P : Polygon N w s), P.Small C → Flat P (w/J) (A*w) (w/D) H := by
  let M := Energy.cap N
  let t := Energy.steps M J
  let d := (t*D-1)/J+1
  have hd : 0 < d := Nat.succ_pos _
  have fits : t*D ≤ J*d := by
    have hh : (t*D-1)/J < d := Nat.lt_succ_self _
    rw [Nat.div_lt_iff_lt_mul hJ, mul_comm d] at hh
    omega
  have pays : ∀ᶠ w : ℕ in atTop, M*w < t*(2*(w/J)) :=
    (Energy.least M J t hJ).mpr le_rfl
  obtain ⟨c,H,ih⟩ := descend N J d hJ hd t C A
  refine ⟨c,H,d,hd,?_⟩
  filter_upwards [pays,ih] with w paid work fail s P hP
  exact more (work fail s P hP ((Energy.bound P.web hP.load).trans_lt paid))
    (budget hD fits w)

end Flat

theorem HardWeb.separation (h : HardWeb) : Separation := by
  obtain ⟨N,C,A,D,J,hD,hJ,bad⟩ := h
  obtain ⟨c,H,d,hd,step⟩ := Flat.truncate N J C A D hJ hD
  refine ⟨c,d,hd,Cofinal.quotient hJ (bad H) ?_⟩
  filter_upwards [step] with w run impossible
  obtain ⟨s,P,hP,fail⟩ := impossible
  by_contra missing
  exact fail (run missing s P hP)

theorem LooseWeb.separation (h : LooseWeb) : Separation := h.hard.separation

theorem HardWeb.pair (h : HardWeb) : type_of% (@OrbArithmetic.price_pair) :=
  Cofinal.from_tests h.separation

end PrimeOrb
end

#print axioms PrimeOrb.Flat.budget_iff
#print axioms PrimeOrb.Flat.truncate
#print axioms PrimeOrb.HardWeb.separation
#print axioms PrimeOrb.LooseWeb.separation
#print axioms PrimeOrb.HardWeb.pair
