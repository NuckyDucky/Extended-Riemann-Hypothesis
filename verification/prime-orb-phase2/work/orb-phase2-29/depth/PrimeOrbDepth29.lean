import PrimeOrbDepthInitial29
import PrimeOrbRounding29
import Fixed

/-!
# Fixed list denominator with an exact clipping allowance

The induction uses the reductions in PrimeOrbFast29 and PrimeOrbEnergy29.
The clipping and mask verifications are adapted from OpenAI math,
Tensor/Diagonal/PatchFinish, at revision
0a7d702ba75db81ba09de7600adeefcd637588c1 (Apache-2.0).
-/
noncomputable section
namespace PrimeOrb.Depth
open PrimeOrb.Descent
open Filter FieldTarget FieldTarget.CylinderTest
open OAI.NumberTheory.Transcendence.Tensor.Diagonal
open Patch Patch.Polygon Crossing
open private Patch.clip Patch.edge_expansion Patch.Piece.masked
  Patch.Piece.Bounds.masked Patch.mask_id Patch.partition_mask Patch.Legal Patch.to_bdy
  from OAI.NumberTheory.Transcendence.Tensor.Diagonal.PatchFinish
set_option linter.concreteInstances false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6500

/-- A single choice of D works for all recursive calls. The full width w
is retained by the children, so their bit counts simply add at each level. -/
theorem descend (N J D : ℕ) (hJ : 0 < J) (hN : J = Cut.divisor N) (hD : 0 < D) (depth : ℕ) :
    ∀ C A : ℕ, ∃ c : ℕ, ∀ᶠ w in atTop, ¬ Tests c D (w/J) →
      ∀ s : ℕ, 0 < s → s ≤ N →
      ∀ P : Polygon N w s, P.Small C → P.energy < depth * (2*(w/J)) →
        P.Approx (A*w) (depth*((w/J)/D)) := by
  induction depth with
  | zero =>
    intro C A
    refine ⟨0,Eventually.of_forall fun w _ s _ _ P _ h => ?_⟩
    simp at h
  | succ depth ih =>
    intro C A
    let R := (2*C+A)*J+1
    let B := 2*R+7
    let M := B/J+1+A+2
    obtain ⟨c,hchild⟩ := ih (C+4*B+4) M
    refine ⟨max c (2*R+1),?_⟩
    filter_upwards [hchild, eventually_ge_atTop (5*J), eventually_ge_atTop (R*J),
      eventually_exp (2*C+332) 2 (J*D) (Nat.mul_pos hJ hD),
      eventually_exp (2*C+332) 2 J hJ] with w smaller ge5 geR grows save bad
    have child := smaller (weaken (le_max_left ..) le_rfl hD bad)
    have hw := Grid.rule ((Nat.le_div_iff_mul_le hJ).mpr ge5)
      (weaken (le_max_right ..) le_rfl hD bad)
    intro s hs hsN P hP hen
    let k := w/J
    have hk : k ≤ w := Nat.div_le_self ..
    have hwpos : 0 < w := by omega
    by_cases plan : Noncrossing (P.web.Fat k)
    · rw [add_mul] at grows save
      refine Cut.approximate (Cut.thin hP (by rw [← hN]) hs hsN save plan) (by omega) hP ?_
      refine (show 2*C*w+1 ≤ 2^(w/(J*D)) by omega).trans ?_
      rw [← Nat.div_div_eq_div_mul]
      exact Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_left _ (by omega))
    obtain ⟨S⟩ := spot plan
    obtain ⟨r,t,hr,ht,test⟩ := hw
    refine S.approx_by_energy hP hk (B := B) (prec := R*k) (m := M*w) (d₂ := depth*(k/D))
      t ht ?_ ?_ hr ?_ ?_ ?_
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
      exact child s hs hsN Q hQ (Nat.add_lt_add_iff_right.mp (drop.trans_lt hen))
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

/-- Smallest fixed test denominator for this depth and quotient J,
allowing strictly fewer than 2w list bits. -/
def divisor (depth J : ℕ) := depth / (2*J) + 1

theorem list_iff (depth J D : ℕ) (hJ : 0 < J) (hD : 0 < D) :
    (∀ᶠ w : ℕ in atTop, depth*((w/J)/D) < 2*w) ↔ divisor depth J ≤ D := by
  have hd : 0 < J*D := Nat.mul_pos hJ hD
  have bound : divisor depth J ≤ D ↔ depth < 2*(J*D) := by
    unfold divisor
    rw [Nat.succ_le_iff, Nat.div_lt_iff_lt_mul (by omega : 0 < 2*J)]
    rw [mul_comm D,mul_assoc]
  rw [bound]
  constructor
  · intro h
    obtain ⟨a,ha⟩ := eventually_atTop.mp h
    have hh := ha ((a+1)*(J*D)) ((Nat.le_succ a).trans (Nat.le_mul_of_pos_right _ hd))
    rw [Nat.div_div_eq_div_mul,Nat.mul_div_cancel _ hd] at hh
    by_contra! bad
    exact (not_le_of_gt hh) (calc
      _ = 2*(J*D)*(a+1) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ bad)
  · intro h
    filter_upwards [eventually_ge_atTop (J*D)] with w hw
    have hw' : 0 < w/(J*D) := (Nat.le_div_iff_mul_le hd).mpr (by simpa using hw)
    rw [Nat.div_div_eq_div_mul]
    calc
      _ < 2*(J*D)*(w/(J*D)) := Nat.mul_lt_mul_of_pos_right h hw'
      _ = 2*((J*D)*(w/(J*D))) := mul_assoc ..
      _ ≤ 2*w := Nat.mul_le_mul_left _ (Nat.mul_div_le ..)

def denominator (K : ℕ) :=
  let J := Cut.divisor (4*K)
  divisor (Energy.steps (cap K) J) J

theorem polynomial (K : ℕ) : denominator K ≤ 3*K^3+1 := by
  let J := Cut.divisor (4*K)
  have hJ : 0 < J := Cut.divisor_pos _
  change (cap K * J / 2 + 1)/(2*J) + 1 ≤ 3*K^3+1
  rw [Nat.succ_le_iff,Nat.div_lt_iff_lt_mul (by omega : 0 < 2*J)]
  have h : cap K * J ≤ 12*K^3*J := Nat.mul_le_mul_right _ (cap_bound K)
  rw [show (3*K^3+1)*(2*J) = 6*K^3*J+2*J by ring]
  rw [show 12*K^3*J = 2*(6*K^3*J) by ring] at h
  omega

theorem straighten (K A : ℕ) :
    ∃ c : ℕ, ∀ᶠ w in atTop, ¬ Tests c (denominator K) (w/Cut.divisor (4*K)) →
      ∀ s : ℕ, 0 < s → s ≤ 4*K →
      ∀ P : Polygon (4*K) w s, P.Small K → P.energy ≤ cap K*w →
        P.Approx (A*w) (2*w-1) := by
  let J := Cut.divisor (4*K)
  have hJ : 0 < J := Cut.divisor_pos _
  let depth := Energy.steps (cap K) J
  have hD : 0 < denominator K := Nat.succ_pos _
  have pays := (Energy.least (cap K) J depth hJ).mpr le_rfl
  have fits := (list_iff depth J (denominator K) hJ hD).mpr le_rfl
  obtain ⟨c,ih⟩ := descend (4*K) J (denominator K) hJ rfl hD depth K A
  refine ⟨c,?_⟩
  filter_upwards [ih,pays,fits] with w h paid fit bad
  intro s hs hsN P hP he
  obtain ⟨I,inst,t,hc,ht,eq⟩ := h bad s hs hsN P hP (he.trans_lt paid)
  exact ⟨I,inst,t,hc.trans (Nat.pow_le_pow_right (by decide) (by omega)),ht,eq⟩

variable {K M L H w s : ℕ}
/-- Use the actual bit allowance d in the clipping lemma. -/
theorem clip_list {N d : ℕ} {P : Polygon N w s}
    (ha : P.Approx ((L+H)*w) d)
    (hp : P.Small K) (hs : 0 < s) (hsK : s ≤ 4*K)
    (hm : 12000*K*w+d+2 ≤ M*w) :
    ∃ (J : Type) (_ : Fintype J) (u : J → Piece s),
      Fintype.card J ≤ 2^d + 2*(M*w+1) ∧
      (∀ i, (u i).Bounds K M L H w) ∧
      ∀ x, (P.eval x : ℝ) = ∑ i, (u i).term x := by
  rw [add_mul] at ha
  obtain ⟨I,_,t,hc,ht,eq⟩ := ha
  have hx (x) : |P.eval x| ≤ 2^(12000*K*w) :=
    (hp.eval_bound x).trans (pow_le_pow_right₀ (by decide) (Nat.mul_le_mul_right _ (by omega)))
  have hb i (x : Bdy w s) :
      Below ((t i).e + ((12000*K*w : ℕ) : ℤ)) ((t i).term x) := by
    refine (Below.pow (t i).e).mul (Below.int ?_)
    refine (Map.abs_partition_le _ _ _ _ (ht i)).trans (pow_le_pow_right₀ (by decide) ?_)
    rw [Nat.card_fin]
    have hn : (t i).n ≤ 12*K := (t i).size.trans (by omega)
    exact (Nat.mul_le_mul_left (1000*w) hn).trans (by exact le_of_eq (by ring))
  choose y z hy hz dec using fun x =>
    Patch.clip (P.eval x) (fun i => (t i).e) (fun i => (t i).term x) (hx x)
      (fun i => ⟨_,rfl⟩) (fun i => hb i x) hc (L*w) (H*w) (M*w) hm (eq x)
  obtain ⟨a,ba,ey⟩ := Patch.edge_expansion (L := L) (H := H) hs hsK y hy _ (.inl rfl)
  obtain ⟨b,bb,ez⟩ := Patch.edge_expansion (L := L) (H := H) hs hsK z hz _ (.inr rfl)
  let R := {i : I // -((L*w : ℕ) : ℤ) ≤ (t i).e ∧ (t i).e ≤ ((H*w : ℕ) : ℤ)}
  refine ⟨_, inferInstance, Sum.elim (fun i : R => t i) (Sum.elim a b), ?_, ?_, ?_⟩
  · rw [Fintype.card_sum,Fintype.card_sum,Fintype.card_fin,two_mul]
    exact add_le_add ((Fintype.card_subtype_le _).trans hc) le_rfl
  · rintro (i|i|i)
    · change (t i).Bounds ..
      have mem := i.property
      simp only [Nat.cast_mul] at mem
      refine ⟨by rw [neg_mul]; exact mem.1, mem.2.trans ?_, (ht i).mono ?_, fun _ _ => ht i⟩
      · exact_mod_cast Nat.mul_le_mul_right w (Nat.le_add_right H M)
      · exact Nat.mul_le_mul_right _ (by omega)
    · exact ba i
    · exact bb i
  · intro x
    rw [dec, ey, ez, Fintype.sum_sum_type,Fintype.sum_sum_type]
    rfl

theorem failed_patch (K L H : ℕ) :
    ∃ c : ℕ, ∀ᶠ w in atTop, ¬ CanExpand K (12000*K+3) L H w →
      Tests c (denominator K) (w/Cut.divisor (4*K)) := by
  classical
  let M := 12000*K+3
  obtain ⟨c,h⟩ := straighten K (L+H)
  refine ⟨c,?_⟩
  filter_upwards [h, eventually_ge_atTop 1,
    eventually_exp (2*M) 2 1 (by decide)] with w atWidth hw grow fail
  by_contra bad
  have straight := atWidth bad
  apply fail
  intro V _ hK G r hr s hs leg hinj _
  have hsK := leg_bound hK hinj
  have hm : 12000*K*w+(2*w-1)+2 ≤ M*w := by
    unfold M
    rw [add_mul]
    omega
  obtain ⟨P,hp,en,_,pe⟩ := Depth.initial hK G r hr hs leg hinj
  obtain ⟨J,_,u,hc,hu,eq⟩ := clip_list (straight s hs hsK P hp en) hp hs hsK hm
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
  obtain ⟨C,step⟩ := Depth.failed_patch K L H
  exact ⟨C,denominator K,Nat.succ_pos _,Cofinal.quotient (Cut.divisor_pos _) bad step⟩

theorem pair (f : Cofinal.Failure) : type_of% (@OrbArithmetic.price_pair) :=
  Cofinal.from_tests (separation f)

theorem closed : type_of% (@OrbArithmetic.price_pair) := pair Barrier.failure

end PrimeOrb.Depth
end

#print axioms PrimeOrb.Depth.list_iff
#print axioms PrimeOrb.Depth.polynomial
#print axioms PrimeOrb.Depth.clip_list
#print axioms PrimeOrb.Depth.descend
#print axioms PrimeOrb.Depth.failed_patch
#print axioms PrimeOrb.Depth.separation
#print axioms PrimeOrb.Depth.pair
#print axioms PrimeOrb.Depth.closed

example : type_of% (@OrbArithmetic.price_pair) := @PrimeOrb.Depth.closed
