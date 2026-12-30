import PrimeOrbBroadcast29

/-!
# Exact expansion by broadcasting global states

Split a bounded signed population across a list of disks. Only the number
of internally compatible nonzero states matters. All summands have exponent
zero. No assumptions on the designated darts are needed in the construction.
-/
open OAI.NumberTheory.Transcendence.Tensor.Diagonal
open Patch Crossing

noncomputable section
namespace PrimeOrb.Broadcast

variable {b d K M L H w s : ℕ}
variable {I V : Type}

theorem list [Fintype I] (hs : 0 < s) (f : I → Fin s → Signal)
    (fit : ∀ i j, Fits b (f i j)) (g : I → ℤ) (hg : ∀ i, |g i| ≤ 1)
    (hc : Nat.card I ≤ 2^(d+b)) :
    ∃ t : Label d → Piece s, (∀ i, (t i).e = 0) ∧
      (∀ i v, ((t i).rule v).Small b) ∧
      ∀ x, (∑ i, g i * (if f i = x then 1 else 0)) = ∑ i, (t i).eval x := by
  classical
  obtain ⟨e⟩ : Nonempty (I ↪ Label d × Label b) := Function.Embedding.nonempty_of_card_le (by
    rw [Fintype.card_eq_nat_card (α:=I), Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin, ← pow_add]
    exact hc)
  let F := Function.extend e f (fun _ _ => (0,0))
  let G := Function.extend e g 0
  have fit' (z j) : Fits b (F z j) := by
    by_cases hz : z ∈ Set.range e
    · obtain ⟨i,rfl⟩ := hz
      unfold F
      rw [e.injective.extend_apply]
      exact fit i j
    · unfold F
      rw [Function.extend_apply' _ _ _ hz]
      exact ⟨Nat.two_pow_pos b,Nat.two_pow_pos b⟩
  have hg' (z) : |G z| ≤ 1 := by
    by_cases hz : z ∈ Set.range e
    · obtain ⟨i,rfl⟩ := hz
      unfold G
      rw [e.injective.extend_apply]
      exact hg i
    · unfold G
      rw [Function.extend_apply' _ _ _ hz]
      simp
  choose t he ht eq using fun i : Label d =>
    disk hs (fun j : Label b => F (i,j)) (fun j => fit' (i,j))
      (fun j => G (i,j)) (fun j => hg' (i,j))
  refine ⟨t,he,ht,fun x => ?_⟩
  simp only [eq]
  let z : Label d × Label b → ℤ := fun p => G p * (if F p = x then 1 else 0)
  rw [← Fintype.sum_prod_type z]
  refine Fintype.sum_of_injective e e.injective _ _ (fun j hj => ?_) (fun i => ?_)
  · unfold z G
    rw [Function.extend_apply' g _ _ hj]
    simp
  · unfold z F G
    rw [e.injective.extend_apply,e.injective.extend_apply]

variable [Finite V] (A : Map V) (r : V → LocalRule) (leg : Fin s → Dart V)

def active (z : ∀ v, (r v).state) : Prop :=
  (∀ a : Dart V, a ∉ Set.range leg →
    LocalRule.messages r z (A.flip a) = (LocalRule.messages r z a).swap) ∧
  (∀ v, (r v).wt (z v) ≠ 0)

theorem population (hr : ∀ v, (r v).Small w) :
    Nat.card {z // active A r leg z} ≤ 2^(w*Nat.card V) :=
  (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective).trans
    (LocalRule.card_states hr)

theorem build (hr : ∀ v, (r v).Small w) (hs : 0 < s) (hwb : w ≤ b)
    (hc : Nat.card {z // active A r leg z} ≤ 2^(d+b)) :
    ∃ t : Label d → Piece s, (∀ i, (t i).e = 0) ∧
      (∀ i v, ((t i).rule v).Small b) ∧
      ∀ x, A.partition r leg x = ∑ i, (t i).eval x := by
  classical
  let _ := Fintype.ofFinite V
  let _ := Fintype.ofFinite (∀ v, (r v).state)
  let I := {z // active A r leg z}
  let _ := Fintype.ofFinite I
  let f : I → Fin s → Signal := fun z j => LocalRule.messages r z.val (leg j)
  let g : I → ℤ := fun z => ∏ v, (r v).wt (z.val v)
  have fit (i : I) (j : Fin s) : Fits b (f i j) :=
    Fits.mono (d := w) ⟨(hr _).fst _ _,(hr _).snd _ _⟩ hwb
  obtain ⟨t,he,ht,eq⟩ := list hs f fit g (fun z => LocalRule.abs_prod_wt hr z.val) hc
  refine ⟨t,he,ht,fun x => ?_⟩
  rw [← eq,A.partition_eq]
  symm
  refine Fintype.sum_of_injective (@Subtype.val _ (active A r leg)) Subtype.val_injective _ _
    (fun z hz => ?_) (fun i => ?_)
  · split
    next h =>
      have zero : ¬ ∀ v, (r v).wt (z v) ≠ 0 :=
        fun nz => hz ⟨⟨z,h.flip,nz⟩,rfl⟩
      push Not at zero
      obtain ⟨v,hv⟩ := zero
      exact Finset.prod_eq_zero (Finset.mem_univ v) hv
    · rfl
  · have h : A.Matched leg x (LocalRule.messages r i.val) ↔ f i = x :=
      ⟨fun t => funext t.leg,fun e => ⟨i.property.1,congrFun e⟩⟩
    by_cases e : f i = x
    · rw [ite_eq_left (h.mpr e),ite_eq_left e,mul_one]
    · rw [ite_eq_right (mt h.mp e),ite_eq_right e,mul_zero]

/-- Sufficient conditions for the original list specification with a given
per-disk width b and external d-bit index. -/
theorem sized (hr : ∀ v, (r v).Small w) (hs : 0 < s) (hwb : w ≤ b)
    (hc : Nat.card {z // active A r leg z} ≤ 2^(d+b)) (hd : d ≤ 2*w)
    (hw : b ≤ 1000*(K+1)*w) (hn : M < L → 0 < H → b ≤ 1000*w) :
    ∃ (c : ℕ) (t : Fin c → Piece s),
      c ≤ 2^(2*w) ∧ (∀ i, (t i).Bounds K M L H w) ∧
      ∀ x : Fin s → Signal, (A.partition r leg x : ℝ) =
        ∑ i, (2 : ℝ) ^ (t i).e * (t i).eval x := by
  obtain ⟨t,he,ht,eq⟩ := build A r leg hr hs hwb hc
  refine ⟨_,t,Nat.pow_le_pow_right (by decide) hd,fun i => ?_,fun x => ?_⟩
  · refine ⟨?_,?_,fun v => (ht i v).mono hw,?_⟩
    · rw [he,neg_mul]
      exact neg_nonpos.mpr (by positivity)
    · rw [he]
      positivity
    · intro lo hi v
      rw [he] at lo hi
      have hl : M < L := by
        by_contra! h
        have h' : 0 ≤ -(L:ℤ)+M := by omega
        exact lo.not_ge (mul_nonneg h' (by positivity))
      have hh : 0 < H := by
        by_contra! h
        simp [show H = 0 by omega] at hi
      exact (ht i v).mono (hn hl hh)
  · rw [eq]
    simp only [he,zpow_zero,one_mul,Int.cast_sum]

theorem low_support (hr : ∀ v, (r v).Small w) (hs : 0 < s)
    (hc : Nat.card {z // active A r leg z} ≤ 2^(1002*w)) :
    ∃ (c : ℕ) (t : Fin c → Piece s),
      c ≤ 2^(2*w) ∧ (∀ i, (t i).Bounds K M L H w) ∧
      ∀ x : Fin s → Signal, (A.partition r leg x : ℝ) =
        ∑ i, (2 : ℝ) ^ (t i).e * (t i).eval x := by
  exact sized A r leg hr hs (b := 1000*w) (d := 2*w) (by omega)
    (by rwa [show 2*w+1000*w = 1002*w by omega]) le_rfl
    (Nat.mul_le_mul_right w (by omega)) (fun _ _ => le_rfl)

theorem small (hK : K ≤ 1002) : CanExpand K M L H w := by
  intro V _ hv A r hr s hs leg _ _
  apply sized A r leg hr hs (b := 1000*w) (d := (K-1000)*w) (by omega)
  · refine (population A r leg hr).trans (Nat.pow_le_pow_right (by decide) ?_)
    rw [Nat.mul_comm w, ← Nat.add_mul]
    exact Nat.mul_le_mul_right _ (by omega)
  · exact Nat.mul_le_mul_right _ (by omega)
  · exact Nat.mul_le_mul_right _ (by omega)
  · exact fun _ _ => le_rfl

theorem edge (h : L ≤ M ∨ H = 0 ∨ w = 0) : CanExpand K M L H w := by
  intro V _ hv A r hr s hs leg _ _
  apply sized A r leg hr hs (b := 1000*(K+1)*w) (d := 0)
  · exact (Nat.one_mul w).symm.le.trans (Nat.mul_le_mul_right w (by omega))
  · refine (population A r leg hr).trans (Nat.pow_le_pow_right (by decide) ?_)
    rw [zero_add,Nat.mul_comm w]
    exact Nat.mul_le_mul_right _ (by omega)
  · omega
  · exact le_rfl
  · intro hl hh
    simp [show w = 0 by omega]

theorem failure (f : ¬ CanExpand K M L H w) :
    1003 ≤ K ∧ M < L ∧ 0 < H ∧ 0 < w := by
  have hK : ¬ K ≤ 1002 := fun h => f (small h)
  have h : ¬(L ≤ M ∨ H = 0 ∨ w = 0) := fun he => f (edge he)
  omega

end PrimeOrb.Broadcast
end
#print axioms PrimeOrb.Broadcast.list
#print axioms PrimeOrb.Broadcast.population
#print axioms PrimeOrb.Broadcast.build
#print axioms PrimeOrb.Broadcast.sized
#print axioms PrimeOrb.Broadcast.low_support
#print axioms PrimeOrb.Broadcast.small
#print axioms PrimeOrb.Broadcast.edge
#print axioms PrimeOrb.Broadcast.failure
