import OrbMerge29
import OrbFourTerms29

/-! Price of a four-site leaf. With two positive diagonals the smaller
one accounts for the whole outer list. A vanishing diagonal may still
leave one routing bit. -/
namespace PrimeOrb.Sharper29
open OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch
open OAI.NumberTheory.Transcendence.Tensor.Diagonal.Crossing
open PrimeOrb.Web29 PrimeOrb.PolygonTerms29

variable {w H k : ℕ} (P : Polygon 4 w 4) (a b c d : Label w → Msg w)
    (hp : P.Small H) (load : ∀ i, P.web.cost (inc i) ≤ w)
    (nc : Noncrossing (P.web.Fat k))

def AtMost (H N : ℕ) : Prop :=
  ∃ n ≤ N, ∃ t : Fin n → Term w,
    (∀ i, (t i).Small (2*H)) ∧ (∀ i, (t i).e = 0) ∧
      ∀ x y z l, P.eval ![a x,b y,c z,d l] = ∑ i, (t i).contract x y z l

include hp load nc in
theorem account :
    AtMost P a b c d H (2^(max 1 (smallWidth P))) := by
  obtain ⟨h₀,h₂,h₁,h₃,hk⟩ := Trace29.routing_inputs P load nc
  obtain ⟨F,hf,he⟩ := four_faces P a b c d hp
  have hn : (0:ℤ) ≤ 2^(2*H*w) := pow_nonneg (by decide) _
  by_cases pos : 0 < min (P.web.d e02) (P.web.d e13)
  · obtain ⟨T,ht,hs⟩ := Merge29.positive F hn hf (by omega) (by omega) h₀ h₂ h₁ h₃
    refine ⟨2^(smallWidth P),Nat.pow_le_pow_right (by decide : 0 < (2:ℕ))
      (le_max_right _ _),T,fun i => term_small (ht i),fun i => (ht i).1,?_⟩
    exact fun x y z l => (he x y z l).trans (hs x y z l)
  obtain ⟨h,_,_,hc,T,ht,hs⟩ := Six29.six_min F (k := 1) h₀ h₂ h₁ h₃
    (by omega) hn hf
  let E := (Fintype.equivFin (Label (smallWidth P) × Label h)).symm
  refine ⟨_,hc.trans (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (le_max_left _ _)),
    fun i => T (E i),fun i => term_small (ht _),fun i => (ht _).1,?_⟩
  intro x y z l
  exact ((he x y z l).trans (hs x y z l)).trans
    (E.sum_comp (fun o => (T o).contract x y z l)).symm

include hp load nc in
theorem saving (h : 2 ≤ k) : AtMost P a b c d H (2^(k-1)) := by
  obtain ⟨_,_,_,_,hk⟩ := Trace29.routing_inputs P load nc
  obtain ⟨n,hn,t,ht⟩ := account P a b c d hp load nc
  refine ⟨n,hn.trans (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) ?_),t,ht⟩
  unfold smallWidth
  omega

#print axioms account
#print axioms saving
end PrimeOrb.Sharper29
