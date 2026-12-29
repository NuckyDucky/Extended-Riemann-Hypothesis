import OrbBit29
import OrbFold29
import OrbMergeWidth29
import OrbSixTurn29

/-! A tight route pairs its last bit with one bit on the other diagonal.
Only one such signed identity is needed, regardless of either width. -/
noncomputable section
namespace PrimeOrb.Merge29
open OAI.NumberTheory.Transcendence.Tensor.Diagonal.Crossing
open PrimeOrb.Six29 Finset
open scoped Classical
set_option maxHeartbeats 2200000

variable {w x y z t d e p q : ℕ} {M : ℤ}
    (F : Faces w x y z t d e)

def Exact (M : ℤ) (n : ℕ) : Prop :=
  ∃ T : Label n → Term w, (∀ i, Height (T i) M) ∧
    ∀ a b c g, (∑ r, ∑ s, F.slice r s a b c g) = ∑ i, (T i).contract a b c g

theorem direct (hm : 0 ≤ M) (hf : F.Bounded M) (rt : Routing29.Routes x y z t d w 0) :
    Exact F M e := by
  obtain ⟨p,q,hpq,hw⟩ := rt
  have hpq' : p+q = d := by omega
  let E : (Label p × Label q) ≃ Label d :=
    Fintype.equivOfCardEq (by simp only [Label,Fintype.card_prod,Fintype.card_fin,← pow_add,hpq'])
  choose T ht using fun s : Label e =>
    outer F hw (le_max_left _ _) (le_max_left _ _) (le_max_right _ _) (le_max_right _ _)
      (h := 0) (fun i => E i.1) hm hf (s,⟨0,by decide⟩)
  refine ⟨T,fun i => (ht i).2.2.1,?_⟩
  intro a b c g
  rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  rw [(ht s).2.2.2, ← E.sum_comp (fun r => F.slice r s a b c g), Fintype.sum_prod_type]

theorem one (hm : 0 ≤ M) (hf : F.Bounded M)
    (pack : ((Label p × Label q) × Fin 2) ≃ Label d)
    (hw : max (x+p) (z+q) + max (y+p) (t+q) + 1 ≤ w)
    (s : Fin 2 → Label e) :
    ∃ T : Fin 2 → Term w, (∀ i, Height (T i) M) ∧
      ∀ a b c g, (∑ r, ∑ h : Fin 2, F.slice r (s h) a b c g) =
        ∑ i, (T i).contract a b c g := by
  obtain ⟨A,B,C,D,ha,hb,hc,hd,h⟩ := Fold29.fold F hm hf pack s
  obtain ⟨T,ht,eq⟩ := Bit29.merge hw (capacity (le_max_left _ _)) (capacity (le_max_left _ _))
    (capacity (le_max_right _ _)) (capacity (le_max_right _ _)) A B C D hm ha hb hc hd
  exact ⟨T,ht,fun a b c g => (h a b c g).trans (eq a b c g)⟩

private theorem bitEquiv {a b : ℕ} (he : a+1 = b) :
    Fintype.card (Label a × Fin 2) = Fintype.card (Label b) := by
  rw [Fintype.card_prod, Fintype.card_fin]
  simp only [Label,Fintype.card_fin,← he,pow_succ]

theorem pair_bits (hm : 0 ≤ M) (hf : F.Bounded M)
    (he : 0 < e) (hh : p+q+1 = d)
    (hw : max (x+p) (z+q) + max (y+p) (t+q) + 1 ≤ w) : Exact F M e := by
  let R : ((Label p × Label q) × Fin 2) ≃ Label d :=
    Fintype.equivOfCardEq (by simp only [Label,Fintype.card_prod,Fintype.card_fin,
      ← hh, pow_add,pow_one])
  let S : (Label (e-1) × Fin 2) ≃ Label e := Fintype.equivOfCardEq (bitEquiv (by omega))
  choose T ht using fun v : Label (e-1) => one F hm hf R hw (fun h => S (v,h))
  refine ⟨fun s => T (S.symm s).1 (S.symm s).2,fun i => (ht _).1 _,?_⟩
  intro a b c g
  rw [sum_comm, ← S.sum_comp (fun s => ∑ r, F.slice r s a b c g),
    ← S.sum_comp (fun s => (T (S.symm s).1 (S.symm s).2).contract a b c g)]
  simp only [Fintype.sum_prod_type, Equiv.symm_apply_apply]
  refine sum_congr rfl fun v _ => ?_
  rw [sum_comm]
  exact (ht v).2 a b c g

theorem oriented (hm : 0 ≤ M) (hf : F.Bounded M) (hd : 0 < d) (he : 0 < e)
    (h₀ : x+t+d ≤ w) (h₂ : y+z+d ≤ w) (h₁ : x+y+e ≤ w) (h₃ : z+t+e ≤ w) :
    Exact F M e := by
  rcases MergeWidth29.alternative hd he h₀ h₂ h₁ h₃ with h|⟨p,q,hpq,hw⟩
  · exact direct F hm hf h
  · exact pair_bits F hm hf he hpq hw

theorem positive (hm : 0 ≤ M) (hf : F.Bounded M) (hd : 0 < d) (he : 0 < e)
    (h₀ : x+t+d ≤ w) (h₂ : y+z+d ≤ w) (h₁ : x+y+e ≤ w) (h₃ : z+t+e ≤ w) :
    Exact F M (min d e) := by
  by_cases le : e ≤ d
  · rw [min_eq_right le]
    exact oriented F hm hf hd he h₀ h₂ h₁ h₃
  rw [min_eq_left (by omega : d ≤ e)]
  obtain ⟨T,ht,hs⟩ := oriented F.turn hm (turn_bound F hf) he hd
    (by omega) (by omega) (by omega) (by omega)
  refine ⟨fun i => restore (T i),fun i => restore_height _ (ht i),?_⟩
  intro a b c g
  rw [sum_comm]
  simp only [turn_slice F,restore_contract]
  exact hs b c g a

#print axioms direct
#print axioms one
#print axioms pair_bits
#print axioms oriented
#print axioms positive
end PrimeOrb.Merge29
end
