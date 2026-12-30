import Batteries.Tactic.OpenPrivate
import OrbSeparation
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.PatchStraighten
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.PatchInitial
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.PatchFinish

/-!
# Local integer tests from a failed patch

The finite induction and assembly here adapt PatchStraighten and PatchFinish
in OpenAI math Tensor/Diagonal, revision 0a7d702ba75db81ba09de7600adeefcd637588c1
(Apache-2.0). We use a single width in the entire descent. At each precision
the original pointwise cylinder fit converts the same obstruction to a
local rule with its own height budget.
-/
noncomputable section
namespace PrimeOrb.Descent
open Filter FieldTarget FieldTarget.CylinderTest
open OAI.NumberTheory.Transcendence.Tensor.Diagonal
open Patch Patch.Polygon Crossing
open private Patch.Polygon.Approx.exact_expansion Patch.Piece.masked
  Patch.Piece.Bounds.masked Patch.mask_id Patch.partition_mask Patch.Legal Patch.to_bdy
  from OAI.NumberTheory.Transcendence.Tensor.Diagonal.PatchFinish
set_option linter.concreteInstances false
set_option maxHeartbeats 1600000
set_option maxRecDepth 6500

theorem weaken {K E C D w : ℕ} (hk : K ≤ C) (he : E ≤ D) (pos : 0 < E)
    (bad : ¬ Tests C D w) : ¬ Tests K E w := by
  intro good
  apply bad
  intro r t hr ht
  have h : w / D ≤ w / E := Nat.div_le_div_left he pos
  exact larger (good r t (hr.trans (Nat.pow_le_pow_right (by decide) h)) ht) hk

theorem descend (N J : ℕ) (hJ : 0 < J) (hN : N*N ≤ J) (depth : ℕ) :
    ∀ (C A D : ℕ), 0 < D → ∃ c d : ℕ, 0 < d ∧ ∀ᶠ w in atTop,
      ¬ Tests c d (w/J) →
      ∀ s : ℕ, 0 < s → s ≤ N →
      ∀ P : Polygon N w s, P.Small C → P.energy < depth * (w/J) →
        P.Approx (A*w) (w/D) := by
  induction depth with
  | zero =>
    intro C A D _
    refine ⟨0,1,one_pos,Eventually.of_forall fun w _ s _ _ P _ h => ?_⟩
    simp at h
  | succ depth ih =>
    intro C A D hD
    let R := (C+C+A+1) * (2*J)
    let B := 2*R+9
    obtain ⟨c,d,hd,hchild⟩ := ih (C+4*B+4) (B+A+2) (D*2) (by omega)
    refine ⟨max c (2*R+3),max d (D*2),hd.trans_le (le_max_left ..),?_⟩
    filter_upwards [hchild, eventually_ge_atTop J, eventually_exp (2*C+100) 2 D hD]
      with w smaller ge grows bad
    have child := smaller (weaken (le_max_left ..) (le_max_left ..) hd bad)
    have hw := RootedPrice.local_rule (fit (Nat.div_pos ge hJ)
      (weaken (le_max_right ..) (le_max_right ..) (by omega : 0 < D*2) bad))
    intro s hs hsN P hP hen
    let k := w/J
    have hk : k ≤ w := Nat.div_le_self ..
    have hwpos : 0 < w := hJ.trans_le ge
    by_cases plan : Noncrossing (P.web.Fat k)
    · have hkN : (N*N)*k ≤ w :=
        (Nat.mul_le_mul_right k hN).trans (Nat.mul_div_le ..)
      rw [add_mul] at grows
      have gd : w/D ≤ w := Nat.div_le_self ..
      have save := grows.trans (Nat.pow_le_pow_right (by decide)
        (show w/D ≤ 35*w by omega))
      exact Approx.of_thin (hP.thin hkN hs hsN save plan) hP (by omega)
    obtain ⟨S⟩ := spot plan
    obtain ⟨r,t,hr,ht,test⟩ := hw
    have kd : k/(D*2) ≤ w/(D*2) := Nat.div_le_div_right hk
    refine S.approx hP hk (B := B) (prec := R*k) (m := (B+A+2)*w) (d₂ := w/(D*2))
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

theorem straighten (N C A : ℕ) :
    ∃ c d : ℕ, 0 < d ∧ ∀ᶠ w in atTop, ¬ Tests c d (w/(N*N+1)) →
      ∀ s : ℕ, 0 < s → s ≤ N →
      ∀ P : Polygon N w s, P.Small C → P.Approx (A*w) w := by
  let J := N*N+1
  have hJ : 0 < J := Nat.succ_pos _
  let cap := (N*N) * (32 * (N*N))

  obtain ⟨c,d,hd,ih⟩ := descend N J hJ (Nat.le_succ _) (cap*(2*J)+1) C A 1 (by decide)
  refine ⟨c,d,hd,?_⟩
  filter_upwards [ih, eventually_ge_atTop J] with w h hw bad
  intro s hs hsN P hP
  have he : P.energy < (cap*(2*J)+1) * (w/J) := calc
    _ ≤ (N*N) * (32*w*(N*N)) := energy_le P.web hP.load
    _ = cap*w := by unfold cap; ring
    _ ≤ cap*(2*J) * (w/J) := by
      rw [mul_assoc cap]
      exact Nat.mul_le_mul_left _ (div_lower w J hJ hw)
    _ < _ := Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (Nat.div_pos hw hJ)
  simpa using h bad s hs hsN P hP he

def divisor (K : ℕ) := (4*K)*(4*K)+1

theorem failed_patch (K L H : ℕ) :
    ∃ c d : ℕ, 0 < d ∧ ∀ᶠ w in atTop, ¬ CanExpand K (12000*K+3) L H w →
      Tests c d (w/divisor K) := by
  classical
  let M := 12000*K+3
  obtain ⟨c,d,hd,h⟩ := straighten (4*K) K (L+H)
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

end PrimeOrb.Descent
end
#print axioms PrimeOrb.Descent.weaken
#print axioms PrimeOrb.Descent.descend
#print axioms PrimeOrb.Descent.straighten
#print axioms PrimeOrb.Descent.failed_patch
