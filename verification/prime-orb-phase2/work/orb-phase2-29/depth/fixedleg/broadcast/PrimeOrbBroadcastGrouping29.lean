import PrimeOrbBroadcastExpansion29

/-!
# Grouping the outputs before broadcasting

Sum the signs first. Only distinct boundary words with nonzero net
coefficient need to be transmitted. Position j of the resulting signed
binary expansion is the exponent of the corresponding disks.
-/
open OAI.NumberTheory.Transcendence.Tensor.Diagonal
open Patch Crossing

noncomputable section
namespace PrimeOrb.Broadcast

variable {d K M L H w s : ℕ} {V : Type} [Finite V]
variable (A : Map V) (r : V → LocalRule) (leg : Fin s → Dart V)

/-- The actual support can be smaller than either the set of boundary
words or the set of nonzero global states. -/
abbrev Output := {x : Fin s → Signal // A.partition r leg x ≠ 0}

abbrev Boundary (l : Fin s → Dart V) := {v : V // ∃ i, (l i).1 = v}

theorem emit (x : Output A r leg) :
    ∃ z : ∀ v, (r v).state, ∀ i, LocalRule.messages r z (leg i) = x.val i := by
  classical
  let _ := Fintype.ofFinite V
  let _ := Fintype.ofFinite (∀ v, (r v).state)
  by_contra! neg
  apply x.property
  rw [A.partition_eq]
  refine Finset.sum_eq_zero fun z _ => ite_eq_right (fun hz => ?_)
  obtain ⟨i,hi⟩ := neg z
  exact hi (hz.leg i)

theorem words (hr : ∀ v, (r v).Small w) :
    Finite (Output A r leg) ∧ Nat.card (Output A r leg) ≤ 2^(w * Nat.card (Boundary leg)) := by
  classical
  choose z hz using emit A r leg
  let f (x : Output A r leg) (v : Boundary leg) := z x v.val
  have inj : Function.Injective f := by
    intro x y eq
    apply Subtype.ext
    funext i
    rw [← hz x i,← hz y i]
    exact congrArg (fun t => (r (leg i).1).msg t (leg i).2)
      (congrFun eq ⟨_,i,rfl⟩)
  let _ : Finite (Output A r leg) := Finite.of_injective f inj
  exact ⟨inferInstance,(Nat.card_le_card_of_injective f inj).trans
    (LocalRule.card_states (r := fun v : Boundary leg => r v.val) (fun v => hr v.val))⟩

def Pays (K M L H w : ℕ) : Prop :=
    ∃ (c : ℕ) (t : Fin c → Piece s),
      c ≤ 2^(2*w) ∧ (∀ i, (t i).Bounds K M L H w) ∧
      ∀ x : Fin s → Signal, (A.partition r leg x : ℝ) =
        ∑ i, (2 : ℝ) ^ (t i).e * (t i).eval x

theorem grouped (hr : ∀ v, (r v).Small w) (hs : 0 < s)
    (hc : Nat.card (Output A r leg) ≤ 2^(d+1000*w))
    (size : (w*Nat.card V+1)*2^d ≤ 2^(2*w))
    (cap : Nat.card V ≤ H+M) :
    Pays A r leg K M L H w := by
  classical
  let n := w*Nat.card V
  let I := Output A r leg
  let _ : Finite I := (words A r leg hr).1
  let _ := Fintype.ofFinite I
  have fit (i : I) (j : Fin s) : Fits (1000*w) (i.val j) := by
    obtain ⟨z,hz⟩ := emit A r leg i
    rw [← hz j]
    exact Fits.mono (d := w) ⟨(hr _).fst _ _,(hr _).snd _ _⟩ (by omega)
  choose g hg eg using fun i : I =>
    exists_digits n (A.partition r leg i.val) (A.abs_partition_le r leg i.val hr)
  choose u he hu eq using fun j : Fin (n+1) =>
    list hs (fun i : I => i.val) fit (fun i => g i j) (fun i => hg i j) hc
  let T := Fin (n+1) × Label d
  let t : T → Piece s := fun p => { u p.1 p.2 with e := p.1.val }
  have bounds (p : T) : (t p).Bounds K M L H w := by
    have small (v) : ((t p).rule v).Small (1000*w) := hu p.1 p.2 v
    refine ⟨?_,?_,fun v => (small v).mono (Nat.mul_le_mul_right w (by omega)),
      fun _ _ => small⟩
    · change -(L:ℤ)*w ≤ (p.1.val:ℤ)
      rw [neg_mul]
      exact (neg_nonpos.mpr (by positivity)).trans (Int.ofNat_nonneg _)
    · have hp : p.1.val ≤ w*Nat.card V := Nat.le_of_lt_succ p.1.isLt
      have hc' := hp.trans (Nat.mul_le_mul_left w cap)
      rw [Nat.mul_comm] at hc'
      change (p.1.val:ℤ) ≤ ((H:ℤ)+M)*w
      exact_mod_cast hc'
  have net (x : Fin s → Signal) :
      A.partition r leg x = ∑ i : I, A.partition r leg i.val *
        (if i.val = x then 1 else 0) := by
    by_cases h : A.partition r leg x = 0
    · rw [h]
      symm
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [ite_eq_right (show i.val ≠ x from fun e => i.property (e.symm ▸ h)),mul_zero]
    · let i : I := ⟨x,h⟩
      rw [Finset.sum_eq_single i]
      · simp [i]
      · intro j _ hj
        rw [ite_eq_right (show j.val ≠ x from fun e => hj (Subtype.ext e)),mul_zero]
      · simp
  let σ := (Fintype.equivFin T).symm
  refine ⟨_,fun i => t (σ i),?_,fun i => bounds _,fun x => ?_⟩
  · rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
    exact size
  · have dec : A.partition r leg x =
        ∑ j : Fin (n+1), (2:ℤ)^j.val * ∑ i, (u j i).eval x := by
      rw [net]
      simp only [eg,Finset.sum_mul,mul_assoc]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.mul_sum,eq j x]
    rw [dec,σ.sum_comp (fun i => (2:ℝ)^(t i).e * ((t i).eval x : ℝ)),
      Fintype.sum_prod_type]
    simp only [t,Piece.eval,zpow_natCast,Int.cast_sum,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,
      Finset.mul_sum]

theorem local_bound (hr : ∀ v, (r v).Small w) (hs : 0 < s)
    (hc : Nat.card (Boundary leg) ≤ 1001)
    (size : w*Nat.card V+1 ≤ 2^w) (cap : Nat.card V ≤ H+M) :
    Pays A r leg K M L H w := by
  refine grouped A r leg hr hs (d := w) ?_ ?_ cap
  · refine (words A r leg hr).2.trans (Nat.pow_le_pow_right (by decide) ?_)
    rw [Nat.mul_comm]
    exact (Nat.mul_le_mul_right _ hc).trans (by omega)
  · rw [two_mul,pow_add]
    exact Nat.mul_le_mul_right _ size

end PrimeOrb.Broadcast
end

#print axioms PrimeOrb.Broadcast.emit
#print axioms PrimeOrb.Broadcast.words
#print axioms PrimeOrb.Broadcast.grouped
#print axioms PrimeOrb.Broadcast.local_bound
