import PrimeOrbCut29
import PrimeOrbRounding29
import Fixed

/-!
# Combining the sharper interval bound and the thinner dyadic grid

The unchanged parts of the induction and the mask identity are adapted
from PrimeOrbEnergy29 and OpenAI math, Tensor/Diagonal/PatchFinish,
revision 0a7d702ba75db81ba09de7600adeefcd637588c1 (Apache-2.0).
-/

noncomputable section
namespace PrimeOrb.Fast
open PrimeOrb.Descent
open Filter FieldTarget FieldTarget.CylinderTest
open OAI.NumberTheory.Transcendence.Tensor.Diagonal
open Patch Patch.Polygon Crossing
open private Patch.Polygon.Approx.exact_expansion Patch.Piece.masked
  Patch.Piece.Bounds.masked Patch.mask_id Patch.partition_mask Patch.Legal Patch.to_bdy
  from OAI.NumberTheory.Transcendence.Tensor.Diagonal.PatchFinish
set_option linter.concreteInstances false
set_option maxHeartbeats 1600000
set_option maxRecDepth 6500

theorem descend_by_energy (N J : ℕ) (hJ : 0 < J) (hN : J = Cut.divisor N) (depth : ℕ) :
    ∀ (C A D : ℕ), 0 < D → ∃ c d : ℕ, 0 < d ∧ ∀ᶠ w in atTop,
      ¬ Tests c d (w/J) →
      ∀ s : ℕ, 0 < s → s ≤ N →
      ∀ P : Polygon N w s, P.Small C → P.energy < depth * (2*(w/J)) →
        P.Approx (A*w) (w/D) := by
  induction depth with
  | zero =>
    intro C A D _
    refine ⟨0,1,one_pos,Eventually.of_forall fun w _ s _ _ P _ h => ?_⟩
    simp at h
  | succ depth ih =>
    intro C A D hD
    let R := (C+C+A+1) * (2*J)
    let B := 2*R+7
    obtain ⟨c,d,hd,hchild⟩ := ih (C+4*B+4) (B+A+2) (D*2) (by omega)
    refine ⟨max c (2*R+1),max d (D*2),hd.trans_le (le_max_left ..),?_⟩
    filter_upwards [hchild, eventually_ge_atTop (5*J), eventually_exp (2*C+332) 2 D hD,
      eventually_exp (2*C+332) 2 J hJ] with w smaller ge5 grows save bad
    have ge : J ≤ w := by omega
    have child := smaller (weaken (le_max_left ..) (le_max_left ..) hd bad)
    have hw := Grid.rule ((Nat.le_div_iff_mul_le hJ).mpr ge5)
      (weaken (le_max_right ..) (le_max_right ..) (by omega : 0 < D*2) bad)
    intro s hs hsN P hP hen
    let k := w/J
    have hk : k ≤ w := Nat.div_le_self ..
    have hwpos : 0 < w := hJ.trans_le ge
    by_cases plan : Noncrossing (P.web.Fat k)
    · rw [add_mul] at grows save
      exact Cut.approximate (Cut.thin hP (by rw [← hN]) hs hsN save plan) (by omega) hP (by omega)
    obtain ⟨S⟩ := spot plan
    obtain ⟨r,t,hr,ht,test⟩ := hw
    have kd : k/(D*2) ≤ w/(D*2) := Nat.div_le_div_right hk
    refine S.approx_by_energy hP hk (B := B) (prec := R*k) (m := (B+A+2)*w) (d₂ := w/(D*2))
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
    · change k/(D*2)+_ ≤ _
      rw [← Nat.div_div_eq_div_mul w] at kd ⊢
      omega
    · calc
        _ ≤ (C+C+A+1)*w := by rw [add_mul,add_mul,add_mul]; omega
        _ ≤ R*k := by
          rw [show R*k = (C+C+A+1)*(2*J*k) from mul_assoc ..]
          exact Nat.mul_le_mul_left _ (div_lower w J hJ ge)
    · change _ + (k/(D*2) + _) ≤ _
      rw [Nat.add_mul (B+A) 2 w, Nat.add_mul B A w]
      have := Nat.mul_le_mul_left B hk
      have := (Nat.div_le_self k (D*2)).trans hk
      omega

theorem straighten_by_energy (N C A : ℕ) :
    ∃ c d : ℕ, 0 < d ∧ ∀ᶠ w in atTop, ¬ Tests c d (w/Cut.divisor N) →
      ∀ s : ℕ, 0 < s → s ≤ N →
      ∀ P : Polygon N w s, P.Small C → P.Approx (A*w) w := by
  let J := Cut.divisor N
  have hJ : 0 < J := Cut.divisor_pos _
  let cap := Energy.cap N

  let depth := Energy.steps cap J
  have pays : ∀ᶠ w : ℕ in atTop, cap*w < depth*(2*(w/J)) :=
    (Energy.least cap J depth hJ).mpr le_rfl
  obtain ⟨c,d,hd,ih⟩ := descend_by_energy N J hJ rfl depth C A 1 (by decide)
  refine ⟨c,d,hd,?_⟩
  filter_upwards [ih, pays] with w h paid bad
  intro s hs hsN P hP
  have he : P.energy < depth*(2*(w/J)) := calc
    _ ≤ cap*w := Energy.bound P.web hP.load
    _ < _ := paid
  simpa using h bad s hs hsN P hP he

theorem failed_patch_by_energy (K L H : ℕ) :
    ∃ c d : ℕ, 0 < d ∧ ∀ᶠ w in atTop, ¬ CanExpand K (12000*K+3) L H w →
      Tests c d (w/Cut.divisor (4*K)) := by
  classical
  let M := 12000*K+3
  obtain ⟨c,d,hd,h⟩ := straighten_by_energy (4*K) K (L+H)
  refine ⟨c,d,hd,?_⟩
  filter_upwards [h, eventually_ge_atTop 1,
    eventually_exp (2*M) 2 1 (by decide)] with w atWidth hw grow fail
  by_contra bad
  have straight := atWidth bad
  apply fail
  intro V _ hK G r hr s hs leg hinj _
  have hsK := leg_bound hK hinj
  have hm : 12000*K*w+w+2 ≤ M*w := by
    unfold M
    rw [add_mul]
    omega
  obtain ⟨P,hp,pe⟩ := initial hK G r hr leg hinj
  obtain ⟨J,_,u,hc,hu,eq⟩ := Patch.Polygon.Approx.exact_expansion (straight s hs hsK P hp) hp hs hsK hm
  let σ := (Fintype.equivFin J).symm
  refine ⟨_, fun i => Patch.Piece.masked w (u (σ i)), hc.trans ?_, fun i => Patch.Piece.Bounds.masked w (hu _), fun x => ?_⟩
  · rw [Nat.div_one, mul_assoc] at grow
    calc
      _ ≤ 2^w + 2^w := by omega
      _ = 2^(w+1) := by rw [pow_succ, mul_two]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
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
  obtain ⟨C,D,hD,step⟩ := failed_patch_by_energy K L H
  exact ⟨C,D,hD,Cofinal.quotient (Cut.divisor_pos _) bad step⟩

theorem pair (f : Cofinal.Failure) : type_of% (@OrbArithmetic.price_pair) :=
  Cofinal.from_tests (separation f)

theorem closed : type_of% (@OrbArithmetic.price_pair) := pair Barrier.failure

end PrimeOrb.Fast
end

#print axioms PrimeOrb.Fast.descend_by_energy
#print axioms PrimeOrb.Fast.failed_patch_by_energy
#print axioms PrimeOrb.Fast.separation
#print axioms PrimeOrb.Fast.pair
#print axioms PrimeOrb.Fast.closed

example : type_of% (@OrbArithmetic.price_pair) := @PrimeOrb.Fast.closed
