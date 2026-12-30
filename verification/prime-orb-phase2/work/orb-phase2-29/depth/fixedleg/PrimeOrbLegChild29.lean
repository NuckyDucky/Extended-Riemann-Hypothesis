import PrimeOrbLegCut29

/-! Track interval cut costs, terminal loads and the actual scaled term.
Adapted from PrimeOrbRounding29, PrimeOrbEnergy29, PrimeOrbPatchChild29
and OpenAI math, Tensor/Diagonal/PatchUncross, revision
0a7d702ba75db81ba09de7600adeefcd637588c1 (Apache-2.0). -/

noncomputable section
namespace PrimeOrb.Leg
open OAI.NumberTheory.Transcendence.Tensor.Diagonal
open Crossing
set_option maxHeartbeats 2400000
set_option maxRecDepth 6500
set_option linter.concreteInstances false

section Scaling
open Finset Filter FieldTarget FieldTarget.CylinderTest FieldTarget.AxisTables PrimeOrb.Grid
open scoped Classical
variable {w A D : ℕ}

structure Scaled (t : Term w) (B E : ℕ) : Prop where
  exp : |t.e| ≤ ((E*w:ℕ):ℤ)
  first : ∀ x i a, |t.t₁ x i a| ≤ 2^(B*w)
  second : ∀ x i a, |t.t₂ x i a| ≤ 1
  third : ∀ x i a, |t.t₃ x i a| ≤ 1
  fourth : ∀ x i a, |t.t₄ x i a| ≤ 1

theorem rule (hw : 5 ≤ w) (h : ¬ Tests (2*A+1) D w) :
    ∃ (r : ℕ) (t : Fin r → Term w),
      r ≤ 2 ^ (w / D) ∧ (∀ i, Scaled (t i) (2*A+7) (A+7)) ∧
      ∀ a b d f : Label w, ∃ z : ℤ,
        |(if a = d ∧ b = f then (1:ℝ) else 0)
          - (∑ i, (2:ℝ)^(t i).e * ↑((t i).contract a b d f))
          - 2^(A*w)*z| ≤ (2^(A*w):ℝ)⁻¹ := by
  unfold Tests at h
  push Not at h
  obtain ⟨r,t,hr,ht,bad⟩ := h
  obtain ⟨c,hc,ok⟩ := dyadic A w 1 (narrow hw) (card_quad w) (fun j => CylinderTest.read (t j))
    target (fun j => read_small (ht j)) (fun f hf hz => by
      by_contra ne
      exact bad ⟨f,hf,hz,ne⟩)
  let e := -(((A+7)*w : ℕ):ℤ)
  refine ⟨r,fun i => scale_by_budget (t i) (c i) e,hr,
    fun i => ⟨?_,(small_scaled (A := A) (P := 7) (ht i) (hc i)).2.1,
      (ht i).2.1,(ht i).2.2.1,(ht i).2.2.2⟩,?_⟩
  · change |-(((A+7)*w : ℕ):ℤ)| ≤ _
    rw [abs_neg,abs_of_nonneg (by positivity)]
  intro a b d g
  obtain ⟨z,hz⟩ := ok ((a,b),(d,g))
  refine ⟨z,?_⟩
  have hh (i : Fin r) : (scale_by_budget (t i) (c i) e).contract a b d g =
      c i * CylinderTest.read (t i) ((a,b),(d,g)) := by
    simp only [CylinderTest.read,Term.contract,scale_by_budget,mul_sum,mul_assoc]
    rfl
  have he (i : Fin r) : (scale_by_budget (t i) (c i) e).e = -(((A+(6+1))*w : ℕ):ℤ) := rfl
  simp only [hh,he]
  by_cases same : a = d ∧ b = g
  · simpa only [target,ite_eq_left same,Int.cast_one] using hz
  · simpa only [target,ite_eq_right same,Int.cast_zero] using hz

end Scaling

open Patch Polygon Polygon.Spot
variable {N w s k C B E J : ℕ} {P : Polygon N w s}

/-- The two sides of a cyclic cut cannot alternate on four ordered sites. -/
def crossing (a b : ℕ) (e : Edge N) : ℕ := if Edge.cuts (band a b) e then 1 else 0

theorem interval (q : Patch.Quad N) (a b : ℕ) :
    q.horiz (crossing a b) ≤ q.cross (crossing a b) ∧
    q.vert (crossing a b) ≤ q.cross (crossing a b) := by
  have := q.ab
  have := q.bc
  have := q.cd
  cases ha : band a b q.a <;> cases hb : band a b q.b <;>
    cases hc : band a b q.c <;> cases hd : band a b q.d <;>
    simp [Patch.Quad.horiz,Patch.Quad.vert,Patch.Quad.cross,crossing,Edge.cuts,
      Patch.Quad.e13,Patch.Quad.e24,Patch.Quad.e12,Patch.Quad.e23,Patch.Quad.e34,
      Patch.Quad.e14,ha,hb,hc,hd] <;> simp [band] at ha hb hc hd <;> omega

theorem pay {u v : ℕ} (q : Patch.Quad N) (f : Edge N → ℕ)
    (legal : u+v ≤ k) (hh : q.horiz f ≤ q.cross f) (hv : q.vert f ≤ q.cross f) :
    u*q.horiz f + v*q.vert f ≤ k*q.cross f := by
  calc
    _ ≤ u*q.cross f + v*q.cross f :=
      Nat.add_le_add (Nat.mul_le_mul_left _ hh) (Nat.mul_le_mul_left _ hv)
    _ ≤ _ := by rw [← add_mul]; exact Nat.mul_le_mul_right _ legal

theorem charge_eq (X : Space) (W : Web N X) (a b : ℕ) :
    charge W a b = W.cost (crossing a b) := by
  simp [charge, Web.cost,crossing,mul_ite]

def rate (B J : ℕ) := (B-1)/J+1

theorem rate_bound (B : ℕ) (hJ : 0 < J) (hk : k = w/J) : B*k ≤ rate B J*w := by
  have h : B ≤ rate B J*J := by
    unfold rate
    rw [add_mul,one_mul,mul_comm ((B-1)/J)]
    have := Nat.mod_add_div (B-1) J
    have := Nat.mod_lt (B-1) hJ
    omega
  refine (Nat.mul_le_mul_right k h).trans ?_
  rw [mul_assoc,hk]
  exact Nat.mul_le_mul_left _ (Nat.mul_div_le ..)

theorem weight (spt : P.Spot k) (t : Term k) (ht : Scaled t B E)
    (z : P.All.el) (r : Tuple t) : |spt.weight t z r| ≤ 2^(B*k) := by
  unfold Spot.weight
  rw [abs_mul,abs_mul,abs_mul]
  refine (mul_le_of_le_one_right (by positivity) (ht.fourth ..)).trans ?_
  refine (mul_le_of_le_one_right (by positivity) (ht.third ..)).trans ?_
  exact (mul_le_of_le_one_right (by positivity) (ht.second ..)).trans (ht.first ..)

theorem child (spt : P.Spot k) (t : Term k) (budget : t.u+t.v ≤ k)
    (hk : k = w/J) (hJ : 0 < J) (hB : 4 ≤ B) (hP : P.Small C) (ht : Scaled t B E) :
    ∃ Q : Polygon N w s, Q.Small (C+rate B J) ∧ Q.energy + 2*k ≤ P.energy ∧
      (∀ i, Q.web.cost (inc i) ≤ P.web.cost (inc i)) ∧
      (∀ a b, charge Q.web a b ≤ charge P.web a b) ∧
      ∀ x, Q.eval x = ∑ y : P.Ω.el, spt.kernel (x,y) * spt.resolved t (x,y) := by
  classical
  obtain ⟨W,ok,cost⟩ := spt.new_web t
  let Q : Polygon N w s := ⟨_, W, _, spt.sep t⟩
  have inc_le (i) : W.cost (inc i) ≤ P.web.cost (inc i) := by
    rw [cost,spt.cost]
    exact Nat.add_le_add_left (pay spt.q _ budget (spt.q.horiz_inc i).le (spt.q.vert_inc i).le) _
  have bits := rate_bound B hJ hk
  refine ⟨Q, ⟨?_,?_,fun i => (inc_le i).trans (hP.load i)⟩, ?_, inc_le, ?_, fun x => ?_⟩
  · change Fintype.card (P.Ω.el × (spt.aux t).el) ≤ _
    rw [Fintype.card_prod]
    refine (Nat.mul_le_mul hP.card (spt.aux_by_budget t budget)).trans ?_
    rw [← pow_add,add_mul]
    exact Nat.pow_le_pow_right (by decide) (Nat.add_le_add_left
      ((Nat.mul_le_mul_right k hB).trans bits) _)
  · intro z
    change |spt.newKernel t z| ≤ _
    rw [newKernel, abs_mul]
    refine (mul_le_mul (hP.weight _) (weight spt t ht ..)
      (abs_nonneg _) (by positivity)).trans ?_
    rw [← pow_add,add_mul]
    exact pow_le_pow_right₀ (by decide) (Nat.add_le_add_left bits _)
  · change W.cost _ + 2*k ≤ P.web.cost _
    rw [cost, spt.cost, add_assoc]
    exact add_le_add le_rfl (PrimeOrb.PatchGap.drop_two spt.q budget)
  · intro a b
    change charge W a b ≤ _
    rw [charge_eq,charge_eq,cost,spt.cost]
    exact Nat.add_le_add_left (pay spt.q _ budget (interval spt.q a b).1 (interval spt.q a b).2) _
  · change (∑ p : P.Ω.el × Tuple t,
      if W.Ok (x,p) then P.g (x,p.1) * spt.weight t (x,p.1) p.2 else 0) = _
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    erw [spt.contract t (x,y), Finset.mul_sum]
    refine Finset.sum_congr rfl (fun r _ => ?_)
    simp only [kernel, ite_mul, zero_mul]
    simp only [mul_ite, mul_zero, ← ite_and]
    exact if_congr (ok (x,y,r)) rfl rfl

theorem approx (spot : P.Spot k) (hP : P.Small C) (hk : k = w/J) (hJ : 0 < J) (hB : 4 ≤ B)
    {r prec n m d d₁ d₂ : ℕ}
    (t : Fin r → Term k) (ht : ∀ i, Scaled (t i) B E)
    (htest : ∀ z, Almost prec (spot.test z)
      (∑ i, (2:ℝ)^(t i).e * (spot.resolved (t i) z : ℝ)))
    (ih : ∀ Q : Polygon N w s,
      Q.Small (C+rate B J) → (∀ i, Q.web.cost (inc i) ≤ P.web.cost (inc i)) →
      (∀ a b, charge Q.web a b ≤ charge P.web a b) → Q.energy + 2*k ≤ P.energy → Q.Approx m d₂)
    (hr : r ≤ 2^d₁) (hd : d₁+d₂ ≤ d)
    (hp : C*w + (C*w + (n+1)) ≤ prec)
    (hm : E*k + (d₁ + (n+1)) ≤ m) :
    P.Approx n d := by
  choose Q hQ he hl hc eq using fun i => child spot (t i) (FieldTarget.AxisTables.capacity (t i)) hk hJ hB hP (ht i)
  refine Approx.combine (fun i => (t i).e) (fun i => (ht i).exp) Q
    (fun i => ih _ (hQ i) (hl i) (hc i) (he i)) ?_ hr hd hm
  intro x
  rw [spot.eval_test]
  simp only [eq, Int.cast_sum, Int.cast_mul, Finset.mul_sum]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin r)))]
  refine Almost.sum (fun y => ?_) hP.card le_rfl
  have hb : |spot.kernel (x,y)| ≤ 2^(C*w) := by
    unfold Spot.kernel
    split
    · exact hP.weight _
    · rw [abs_zero]; positivity
  simp only [mul_left_comm _ (spot.kernel (x,y) : ℝ), ← Finset.mul_sum]
  exact (htest _).scale ((Above.int _).mono (by omega)) (Below.int hb) hp

end PrimeOrb.Leg
end
#print axioms PrimeOrb.Leg.rule
#print axioms PrimeOrb.Leg.interval
#print axioms PrimeOrb.Leg.child
#print axioms PrimeOrb.Leg.approx
