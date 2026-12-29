import PrimeOrbLegChild29

/-!
# Fixed-leg placement in the price proof

The list and mask proofs follow PrimeOrbDepth29. The extension by zero
uses OpenAI math, Tensor/Diagonal/PatchFinish, revision
0a7d702ba75db81ba09de7600adeefcd637588c1 (Apache-2.0).
-/
noncomputable section
namespace PrimeOrb.Leg
open PrimeOrb.Descent
open Filter FieldTarget FieldTarget.CylinderTest
open OAI.NumberTheory.Transcendence.Tensor.Diagonal
open Patch Patch.Polygon Crossing
open private Patch.Piece.masked Patch.Piece.Bounds.masked
  Patch.mask_id Patch.partition_mask Patch.Legal Patch.to_bdy
  from OAI.NumberTheory.Transcendence.Tensor.Diagonal.PatchFinish
set_option linter.concreteInstances false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6500

/-- All size constants are chosen independently of w. -/
def height (J : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | h+1, C, A =>
    let R := (2*C+A)*J+1
    max (height J h (C+rate (2*R+7) J) (rate (R+7) J+A+2)) (2*R+1)

theorem descend (N J D : ℕ) (hJ : 0 < J) (hN : J = limit N) (hD : 0 < D) (depth : ℕ) :
    ∀ C A : ℕ, ∀ᶠ w in atTop, ¬ Tests (height J depth C A) D (w/J) →
      ∀ s : ℕ, 0 < s → s ≤ N →
      ∀ P : Polygon N w s, P.Small C → (∀ i, P.web.cost (inc i) ≤ 5*w) →
        P.energy < depth * (2*(w/J)) → P.Approx (A*w) (depth*((w/J)/D)) := by
  induction depth with
  | zero =>
    intro C A
    refine Eventually.of_forall fun w _ s _ _ P _ _ h => ?_
    simp at h
  | succ depth ih =>
    intro C A
    let R := (2*C+A)*J+1
    let B := 2*R+7
    let E := R+7
    let M := rate E J+A+2
    have hchild := ih (C+rate B J) M
    filter_upwards [hchild, eventually_ge_atTop (5*J), eventually_ge_atTop (R*J),
      eventually_exp (2*C+333) 2 (J*D) (Nat.mul_pos hJ hD),
      eventually_exp (2*C+333) 2 (J*3) (Nat.mul_pos hJ (by decide))]
        with w smaller ge5 geR grows save bad
    change ¬Tests (max (height J depth (C+rate B J) M) (2*R+1)) D (w/J) at bad
    have child := smaller (weaken (le_max_left ..) le_rfl hD bad)
    have hw := Leg.rule ((Nat.le_div_iff_mul_le hJ).mpr ge5)
      (weaken (le_max_right ..) le_rfl hD bad)
    intro s hs hsN P hP load hen
    let k := w/J
    have hk : k ≤ w := Nat.div_le_self ..
    have hwpos : 0 < w := by omega
    by_cases plan : Noncrossing (P.web.Fat k)
    · rw [add_mul] at grows save
      rw [← Nat.div_div_eq_div_mul] at save
      have enough : 2*C*w+radius w+2 ≤ 2^(k/3) := by unfold radius k; omega
      refine Cut.approximate (Leg.thin hP load (by rw [← hN]) hs hsN enough plan)
        (radius_small w) hP ?_
      refine (show 2*C*w+1 ≤ 2^(w/(J*D)) by omega).trans ?_
      rw [← Nat.div_div_eq_div_mul]
      exact Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_left _ (by omega))
    obtain ⟨S⟩ := spot plan
    obtain ⟨r,t,hr,ht,test⟩ := hw
    refine Leg.approx S hP (J := J) (B := B) (E := E) rfl hJ (by unfold B; omega)
      (prec := R*k) (m := M*w) (d₂ := depth*(k/D)) t ht ?_ ?_ hr ?_ ?_ ?_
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
    · intro Q hQ hl _ drop
      rw [Nat.succ_mul] at hen
      exact child s hs hsN Q hQ (fun i => (hl i).trans (load i)) (Nat.add_lt_add_iff_right.mp (drop.trans_lt hen))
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
    · have hE : E*k ≤ rate E J*w := rate_bound E hJ rfl
      change E*k+(k/D+_) ≤ M*w
      unfold M
      rw [Nat.add_mul (rate E J+A) 2 w,Nat.add_mul (rate E J) A w]
      have := (Nat.div_le_self k D).trans hk
      omega

def depth (K : ℕ) := 5*K^3*limit (4*K)+1

def denominator (K : ℕ) := Depth.divisor (depth K) (limit (4*K))

def bound (K A : ℕ) := height (limit (4*K)) (depth K) K A

theorem threshold (K : ℕ) :
    (∀ᶠ w : ℕ in atTop, 10*K^3*w < depth K*(2*(w/limit (4*K)))) := by
  apply (Energy.least _ _ _ (pos (4*K))).mpr
  unfold Energy.steps depth
  rw [show 10*K^3*limit (4*K) = 2*(5*K^3*limit (4*K)) by ring]
  omega

theorem list (K D : ℕ) (hD : 0 < D) :
    (∀ᶠ w : ℕ in atTop, depth K*((w/limit (4*K))/D) < 2*w) ↔ denominator K ≤ D :=
  Depth.list_iff _ _ _ (pos _) hD

theorem polynomial (K : ℕ) : denominator K ≤ (5*K^3+1)/2+1 := by
  let J := limit (4*K)
  have hJ : 0 < J := pos _
  change (5*K^3*J+1)/(2*J)+1 ≤ _
  rw [Nat.succ_le_iff,Nat.div_lt_iff_lt_mul (by omega : 0 < 2*J),← mul_assoc]
  have h : 5*K^3+2 ≤ ((5*K^3+1)/2+1)*2 := by omega
  have b := Nat.mul_le_mul_right J h
  rw [add_mul] at b
  omega

theorem smaller (N : ℕ) : limit N ≤ Cut.divisor N := by
  have h (a : ℕ) : Cut.count (N-a) ≤ Cut.count N :=
    Nat.div_le_div_right (Nat.mul_le_mul (Nat.sub_le ..) (Nat.sub_le ..))
  have := h 2
  have := h 1
  unfold limit Cut.divisor
  omega

theorem straighten (K A : ℕ) :
    ∀ᶠ w in atTop, ¬ Tests (bound K A) (denominator K) (w/limit (4*K)) →
      ∀ s : ℕ, 0 < s → s ≤ 4*K →
      ∀ P : Polygon (4*K) w s, P.Small K → (∀ i, P.web.cost (inc i) ≤ 5*w) →
        P.energy ≤ 10*K^3*w → P.Approx (A*w) (2*w-1) := by
  let J := limit (4*K)
  have hJ : 0 < J := pos _
  have hD : 0 < denominator K := Nat.succ_pos _
  have fits := (list K (denominator K) hD).mpr le_rfl
  have ih := descend (4*K) J _ hJ rfl hD (depth K) K A
  filter_upwards [ih,threshold K,fits] with w h paid fit bad
  intro s hs hsN P hP load he
  obtain ⟨I,inst,t,hc,ht,eq⟩ := h bad s hs hsN P hP load (he.trans_lt paid)
  change depth K*((w/J)/denominator K) < 2*w at fit
  exact ⟨I,inst,t,hc.trans (Nat.pow_le_pow_right (by decide) (by omega)),ht,eq⟩

theorem failed_patch (K L H : ℕ) :
    ∀ᶠ w in atTop, ¬ CanExpand K (12000*K+3) L H w →
      Tests (bound K (L+H)) (denominator K) (w/limit (4*K)) := by
  classical
  let M := 12000*K+3
  have h := straighten K (L+H)
  filter_upwards [h, eventually_ge_atTop 1,
    eventually_exp (2*M) 2 1 (by decide)] with w atWidth hw grow fail
  by_contra bad
  have straight := atWidth bad
  apply fail
  intro V _ hK G r hr s hs leg hinj stub
  have hsK := leg_bound hK hinj
  have hm : 12000*K*w+(2*w-1)+2 ≤ M*w := by
    unfold M
    rw [add_mul]
    omega
  obtain ⟨P,hp,en,load,pe⟩ := Leg.initial hK G r hr leg hinj stub
  obtain ⟨J,_,u,hc,hu,eq⟩ := Depth.clip_list (straight s hs hsK P hp load en) hp hs hsK hm
  let σ := (Fintype.equivFin J).symm
  refine ⟨_, fun i => Patch.Piece.masked w (u (σ i)), hc.trans ?_, fun i => Patch.Piece.Bounds.masked w (hu _), fun x => ?_⟩
  · rw [Nat.div_one, mul_assoc] at grow
    have hb : (2:ℕ)^w ≤ 2^(2*w-1) := Nat.pow_le_pow_right (by decide) (by omega)
    calc
      _ ≤ 2^(2*w-1) + 2^(2*w-1) := by omega
      _ = 2^(2*w-1+1) := by rw [pow_succ,mul_two]
      _ = 2^(2*w) := by rw [Nat.sub_add_cancel (by omega : 1 ≤ 2*w)]
  · conv => lhs; rw [← Patch.mask_id w r leg hr]
    simp only [Patch.Piece.masked, Piece.eval, Patch.partition_mask]
    by_cases hx : Patch.Legal w x
    · simp only [ite_eq_left hx]
      obtain ⟨y,rfl⟩ := Patch.to_bdy w x hx
      rw [← pe, eq]
      exact (σ.sum_comp (fun i => (u i).term y)).symm
    · simp [hx]


theorem separation (f : Cofinal.Failure) : Separation := by
  obtain ⟨K,L,H,bad⟩ := f
  exact ⟨bound K (L+H),denominator K,Nat.succ_pos _,
    Cofinal.quotient (pos _) bad (Leg.failed_patch K L H)⟩

theorem pair (f : Cofinal.Failure) : type_of% (@OrbArithmetic.price_pair) :=
  Cofinal.from_tests (separation f)

theorem closed : type_of% (@OrbArithmetic.price_pair) := pair Barrier.failure

end PrimeOrb.Leg
end

#print axioms PrimeOrb.Leg.descend
#print axioms PrimeOrb.Leg.polynomial
#print axioms PrimeOrb.Leg.smaller
#print axioms PrimeOrb.Leg.failed_patch
#print axioms PrimeOrb.Leg.separation
#print axioms PrimeOrb.Leg.pair
#print axioms PrimeOrb.Leg.closed

example : type_of% (@OrbArithmetic.price_pair) := @PrimeOrb.Leg.closed
