import PrimeOrbFlatten29
import PrimeOrbCut29
import Fixed

/-!
# Connecting cofinal failure to the web obstruction

The first implication uses the mask identity and exact expansion from
PrimeOrbFast29 and OpenAI math, Tensor/Diagonal/PatchFinish, Apache-2.0,
revision 0a7d702ba75db81ba09de7600adeefcd637588c1.
The second uses exactly 2Hw+1 pieces per leaf.
-/
noncomputable section
namespace PrimeOrb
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


theorem Cofinal.Failure.polygon (h : Cofinal.Failure) : Cofinal.HardPolygon := by
  classical
  obtain ⟨K,L,H,h⟩ := h
  let M := 12000*K+3
  refine ⟨4*K,K,L+H,1,one_pos,?_⟩
  refine (h.and_eventually ((eventually_ge_atTop 1).and
    (eventually_exp (2*M) 2 1 (by decide)))).mono ?_
  rintro w ⟨fail,hw,grow⟩
  by_contra! bad
  have straight (s) (hs : 0 < s) (hsK : s ≤ 4*K) (P : Polygon (4*K) w s)
      (hp : P.Small K) : P.Approx ((L+H)*w) w := by
    simpa only [Nat.div_one] using bad s hs hsK P hp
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

theorem Flat.decoder {N w s H n d e : ℕ} {P : Polygon N w s}
    (h : Flat P (w/Cut.divisor N) n d H)
    (hs : 0 < s) (hsN : s ≤ N) (save : (2*H)*w+332*w+2 ≤ 2^(w/Cut.divisor N))
    (pay : 2^d*(2*H*w+1) ≤ 2^e) : P.Approx n e := by
  obtain ⟨I,fin,Q,c,hc,ht,a⟩ := h
  have thin (i : I) := Cut.thin (ht i).1 rfl hs hsN save (ht i).2.1
  choose t width _ eq using fun i => (thin i).expand (c i) _ (ht i).1.eval_bound
  refine ⟨I × Fin (2*H*w+1),inferInstance,fun z => t z.1 z.2,?_,?_,?_⟩
  · rw [Fintype.card_prod,Fintype.card_fin]
    exact (Nat.mul_le_mul_right _ hc).trans pay
  · exact fun z => (width z.1 z.2).mono (by omega)
  · intro x
    rw [Fintype.sum_prod_type]
    simp_rw [← eq]
    exact a x

theorem Cofinal.HardPolygon.web (h : Cofinal.HardPolygon) : HardWeb := by
  obtain ⟨N,C,A,D,hD,h⟩ := h
  let J := Cut.divisor N
  have hJ : 0 < J := Cut.divisor_pos _
  have hd : 0 < D*2 := by omega
  refine ⟨N,C,A,D*2,J,hd,hJ,fun H => ?_⟩
  refine (h.and_eventually ((eventually_exp (2*H+332) 2 J hJ).and
    (eventually_exp (2*H) 1 (D*2) hd))).mono ?_
  rintro w ⟨⟨s,hs,hsN,P,hP,fail⟩,save,grow⟩
  refine ⟨s,P,hP,fun flat => fail (Flat.decoder flat hs hsN ?_ ?_)⟩
  · rwa [add_mul] at save
  · refine (Nat.mul_le_mul_left _ grow).trans ?_
    rw [← pow_add, ← Nat.div_div_eq_div_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)

theorem Cofinal.Failure.web (h : Cofinal.Failure) : HardWeb := h.polygon.web

theorem HardWeb.control : type_of% (@OrbArithmetic.price_pair) := Barrier.failure.web.pair

end PrimeOrb
end

#print axioms PrimeOrb.Cofinal.Failure.polygon
#print axioms PrimeOrb.Flat.decoder
#print axioms PrimeOrb.Cofinal.HardPolygon.web
#print axioms PrimeOrb.HardWeb.control
