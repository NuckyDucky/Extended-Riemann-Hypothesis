import PrimeOrbBroadcastGrouping29

/-! Failure forces all size bounds on the same patch. -/
open OAI.NumberTheory.Transcendence.Tensor.Diagonal
open Patch Crossing

noncomputable section
namespace PrimeOrb.Broadcast

variable {K M L H w : ℕ}

theorem enough (hw : 4 ≤ w) (hk : K < w) : w*K+1 ≤ 2^w := by
  have sq (a : ℕ) (ha : 4 ≤ a) : a*a ≤ 2^a := by
    induction a,ha using Nat.le_induction with
    | base => decide
    | succ a ha ih =>
      have := Nat.mul_le_mul_left a ha
      rw [pow_succ,Nat.succ_mul,Nat.mul_succ]
      omega
  have := Nat.mul_le_mul_left w hk
  rw [Nat.mul_succ] at this
  exact le_trans (by omega) (sq w hw)

def Large (K M L H w : ℕ) : Prop :=
  ∃ (V : Type) (_ : Finite V) (A : Map V) (r : V → LocalRule)
    (s : ℕ) (leg : Fin s → Dart V),
    Nat.card V ≤ K ∧ (∀ v, (r v).Small w) ∧ 0 < s ∧
    Function.Injective leg ∧ (∀ i, A.flip (leg i) = leg i) ∧
    ¬ Pays A r leg K M L H w ∧
    1003 ≤ Nat.card V ∧ 1002 ≤ Nat.card (Boundary leg) ∧
    2^(1002*w) < Nat.card {z // active A r leg z} ∧
    2^(1001*w) < Nat.card (Output A r leg) ∧
    ∀ d : ℕ, (w*Nat.card V+1)*2^d ≤ 2^(2*w) →
      2^(d+1000*w) < Nat.card (Output A r leg)

theorem witness (h : ¬ CanExpand K M L H w)
    (cap : K ≤ H+M) (size : w*K+1 ≤ 2^w) : Large K M L H w := by
  classical
  by_contra none
  apply h
  intro V _ hv A r hr s hs leg inj fixed
  change Pays A r leg K M L H w
  by_contra bad
  have hc : Nat.card V ≤ H+M := hv.trans cap
  have sz := (Nat.add_le_add_right (Nat.mul_le_mul_left w hv) 1).trans size
  have big : 2^(1002*w) < Nat.card {z // active A r leg z} :=
    lt_of_not_ge fun n => bad (low_support A r leg hr hs n)
  have broad (d : ℕ) (hd : (w*Nat.card V+1)*2^d ≤ 2^(2*w)) :
      2^(d+1000*w) < Nat.card (Output A r leg) :=
    lt_of_not_ge fun n => bad (grouped A r leg hr hs n hd hc)
  refine none ⟨V,inferInstance,A,r,s,leg,hv,hr,hs,inj,fixed,bad,?_,?_,big,?_,broad⟩
  · by_contra! thin
    have le : w*Nat.card V ≤ 1002*w := by
      rw [Nat.mul_comm]
      exact Nat.mul_le_mul_right _ (by omega)
    exact big.not_ge ((population A r leg hr).trans (Nat.pow_le_pow_right (by decide) le))
  · by_contra! thin
    exact bad (local_bound A r leg hr hs (by omega) sz hc)
  · rw [show 1001*w = w+1000*w by omega]
    refine broad _ ?_
    rw [two_mul,pow_add]
    exact Nat.mul_le_mul_right _ sz

theorem iff_large (cap : K ≤ H+M) (hw : 4 ≤ w) (hk : K < w) :
    ¬ CanExpand K M L H w ↔ Large K M L H w := by
  refine ⟨fun h => witness h cap (enough hw hk),?_⟩
  rintro ⟨V,_,A,r,s,leg,hv,hr,hs,inj,fixed,bad,_⟩ ok
  exact bad (ok hv A r hr hs leg inj fixed)

theorem price_window (K L H : ℕ) {w : ℕ} (hw : max 4 (K+1) ≤ w) :
    ¬ CanExpand K (12000*K+3) L H w ↔ Large K (12000*K+3) L H w :=
  iff_large (by omega) (by omega) (by omega)

end PrimeOrb.Broadcast
end

#print axioms PrimeOrb.Broadcast.witness
#print axioms PrimeOrb.Broadcast.iff_large
#print axioms PrimeOrb.Broadcast.price_window
