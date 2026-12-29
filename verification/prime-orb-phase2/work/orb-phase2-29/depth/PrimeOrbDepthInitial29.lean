import PrimeOrbDepthRotate29

/-!
# A polygon with small initial energy

The local state space and the verification of the partition are adapted
from OpenAI math, Tensor/Diagonal/PatchInitial at revision
0a7d702ba75db81ba09de7600adeefcd637588c1 (Apache-2.0).
-/
noncomputable section
namespace PrimeOrb.Depth
open OAI.NumberTheory.Transcendence.Tensor.Diagonal
open Patch Crossing Finset
set_option linter.concreteInstances false
set_option maxRecDepth 6500
set_option maxHeartbeats 2400000
variable {V I : Type} {w s K : ℕ}

theorem range_le {X A B : Type} [Finite A] (f : X → B) (g : X → A)
    (h : ∀ x y, g x = g y → f x = f y) : Nat.card (Set.range f) ≤ Nat.card A := by
  choose a ha using fun x : Set.range f => x.property
  refine Nat.card_le_card_of_injective (fun x => g (a x)) (fun x y e => Subtype.ext ?_)
  exact (ha x).symm.trans ((h _ _ e).trans (ha y))

theorem eight (idx pos : V → ℕ) (inj : Function.Injective idx)
    (p2 : ∀ u v, pos u = pos v → idx u/2 = idx v/2)
    {f : I → Dart V} (hf : Function.Injective f) (T : Finset I) (p : ℕ) :
    ∑ i ∈ T, hit p (pos (f i).1) ≤ 8 := by
  let t := T.filter (fun i => p = pos (f i).1)
  let e (i : t) : Port × Fin 2 := ((f i).2,⟨idx (f i).1%2, Nat.mod_lt _ (by decide)⟩)
  have he : Function.Injective e := by
    intro i j h
    apply Subtype.ext
    apply hf
    apply Prod.ext
    · apply inj
      have := p2 (f i).1 (f j).1
        (((mem_filter.mp i.property).2).symm.trans (mem_filter.mp j.property).2)
      have hmod : idx (f i).1%2 = idx (f j).1%2 := congrArg (fun z => z.2.val) h
      omega
    · exact congrArg Prod.fst h
  rw [show ∑ i ∈ T, hit p (pos (f i).1) = ∑ _i ∈ t, (1:ℕ) from
    (sum_filter (fun i => p = pos (f i).1) (fun _ => (1:ℕ))).symm]
  simpa [Port] using Fintype.card_le_of_injective _ he

theorem one_terminal (s p : ℕ) : ∑ i : Fin s, hit p i.val ≤ 1 := by
  let t := (univ : Finset (Fin s)).filter (fun i => p = i.val)
  have ht : Function.Injective (fun _ : t => ()) :=
    fun i j _ => Subtype.ext (Fin.ext
      (((mem_filter.mp i.property).2).symm.trans (mem_filter.mp j.property).2))
  rw [show ∑ i : Fin s, hit p i.val = ∑ _i ∈ t, (1:ℕ) from
    (sum_filter (fun i : Fin s => p = i.val) (fun _ => (1:ℕ))).symm]
  simpa using Fintype.card_le_of_injective _ ht

theorem initial [Finite V] (hK : Nat.card V ≤ K)
    (G : Map V) (r : V → LocalRule) (hr : ∀ v, (r v).Small w)
    (hs : 0 < s) (leg : Fin s → Dart V) (hinj : Function.Injective leg) :
    ∃ P : Polygon (4*K) w s, P.Small K ∧ P.energy ≤ cap K * w ∧
      (∀ p, P.web.cost (inc p) ≤ 17*w) ∧
      ∀ x, P.eval x = G.partition r leg (encode x) := by
  classical
  let := Fintype.ofFinite V
  let := Fintype.ofFinite (∀ v, (r v).state)
  let T := (univ : Finset (Dart V)).filter (fun d => d ∉ Set.range leg)
  have legs : (univ : Finset (Dart V)).filter (fun d => d ∈ Set.range leg) =
      univ.image leg := by ext d; simp [Set.mem_range]
  have count : T.card+s ≤ 4*K := by
    have h := card_filter_add_card_filter_not (s := (univ : Finset (Dart V)))
      (fun d => d ∈ Set.range leg)
    rw [legs,card_image_of_injective _ hinj,card_univ, Fintype.card_fin,card_univ,
      Fintype.card_prod, Fintype.card_fin,Fintype.card_eq_nat_card] at h
    change s+T.card = _ at h
    omega
  let idx (v) := ((Fintype.equivFin V) v).val
  have hi (v) : idx v < K :=
    ((Fintype.equivFin V v).isLt).trans_le (by rw [Fintype.card_eq_nat_card]; exact hK)
  have inj : Function.Injective idx :=
    fun _ _ h => (Fintype.equivFin V).injective (Fin.ext h)
  obtain ⟨t,ht,cheap⟩ := pick T count (fun d => idx (G.flip d).1) (fun d => idx d.1)
    (fun i => idx (leg i).1) (fun _ => hi _) (fun _ => hi _) (fun _ => hi _) (by omega)
  let pos (v) := rot (4*K) t (idx v/2)
  have posN (v) : pos v < 4*K := rot_lt ht (by have := hi v; omega)
  have p2 (u v) : pos u = pos v → idx u/2 = idx v/2 :=
    rot_inj t (by have := hi u; omega) (by have := hi v; omega)
  let place := onDart pos
  let Ω := Space.family pos (fun v => (r v).state)
  let Y := Joint w s Ω
  have local_state (v) : Local (pos v) (fun z : Y.el => z.2 v) := fun _ _ _ => rfl
  let msg (d : Dart V) (z : Y.el) : Msg w :=
    (⟨_, (hr d.1).fst (z.2 d.1) d.2⟩, ⟨_, (hr d.1).snd (z.2 d.1) d.2⟩)
  have hm (d) : Local (pos d.1) (msg d) :=
    (local_state d.1).post (fun u =>
      ((⟨_, (hr d.1).fst u d.2⟩, ⟨_, (hr d.1).snd u d.2⟩) : Msg w))
  have hterminal (i : Fin s) : Local i.val (fun z : Y.el => z.1 i) := fun _ _ _ => rfl
  have few (d) : Nat.card (Set.range (msg d)) ≤ 2^w := by
    refine (range_le _ (fun z : Y.el => z.2 d.1) ?_).trans (hr d.1).card
    intro x y e
    simp only [msg,e]
  obtain ⟨W₀,ok₀,cost₀⟩ := Web.zero (N := 4*K) (X := Y)
  obtain ⟨W₁,M₁,hM₁,ok₁,cost₁,en₁⟩ := links W₀ T
    (place ∘ G.flip) place (fun _ => posN _) (fun _ => posN _)
    (a := fun d => msg (G.flip d)) (b := fun d z => (msg d z).swap)
    (fun _ => hm _) (fun _ => (hm _).post Prod.swap) (fun _ => few _)
  obtain ⟨W,M,hM,ok,cost,en⟩ := links W₁ univ (place ∘ leg) (fun i => (i.val,0))
    (fun _ => posN _) (fun i => i.isLt.trans_le (leg_bound hK hinj))
    (a := fun i => msg (leg i)) (fun _ => hm _) hterminal (fun _ => few _)
  have matched (x : Bdy w s) (y : Ω.el) :
      W.Ok (x,y) ∧ (M (x,y) ∧ M₁ (x,y)) ↔ G.Matched leg (encode x) (LocalRule.messages r y) := by
    let z : Y.el := (x,y)
    change W.Ok z ∧ (M z ∧ M₁ z) ↔ _
    rw [← and_assoc, ok z, and_right_comm, ok₁ z]
    simp only [ok₀ z,true_and,T,mem_filter,mem_univ,forall_const]
    exact ⟨fun h => ⟨h.1,h.2⟩, fun h => ⟨h.flip,h.leg⟩⟩
  have load (p : ℕ) : W.cost (inc p) ≤ 17*w := by
    have full : (∑ d ∈ T, hit p (pos d.1)) + (∑ i, hit p (pos (leg i).1)) =
        ∑ d : Dart V, hit p (pos d.1) := by
      have h := sum_filter_add_sum_filter_not (univ : Finset (Dart V))
        (fun d => d ∈ Set.range leg) (fun d => hit p (pos d.1))
      rw [legs,sum_image hinj.injOn,add_comm] at h
      exact h
    have h₁ := eight idx pos inj p2 G.involutive.injective T p
    have h₂ := eight idx pos inj p2 (f := id) Function.injective_id univ p
    have h₃ := one_terminal s p
    rw [cost,cost₁,cost₀,zero_add,← mul_add,mul_comm 17]
    refine Nat.mul_le_mul_left _ ?_
    rw [sum_add_distrib,sum_add_distrib]
    change ((∑ d ∈ T, hit p (pos (G.flip d).1)) + ∑ d ∈ T, hit p (pos d.1)) +
      ((∑ i, hit p (pos (leg i).1)) + ∑ i : Fin s, hit p i.val) ≤ 17
    simp only [id] at h₂
    omega
  let g (z : Y.el) := ∏ v, (r v).wt (z.2 v)
  have sep : Separable g := by
    intro S z u
    unfold g
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun v _ => ((local_state v).post (r v).wt).separable S z u
  let g' (z : Y.el) := if M z ∧ M₁ z then g z else 0
  let P : Polygon (4*K) w s := ⟨Ω, W, g',
    fun S => (sep S).mask _ ((hM.and hM₁) S)⟩
  refine ⟨P, ⟨?_, ?_, fun p => (load p).trans (by omega)⟩, ?_, load, fun x => ?_⟩
  · rw [Fintype.card_eq_nat_card]
    refine (LocalRule.card_states hr).trans (Nat.pow_le_pow_right (by decide) ?_)
    rw [mul_comm K]
    exact Nat.mul_le_mul_left _ hK
  · intro z
    change |if M z ∧ M₁ z then g z else 0| ≤ _
    split
    · exact (LocalRule.abs_prod_wt hr z.2).trans (one_le_pow₀ (by decide))
    · rw [abs_zero]; positivity
  · change W.cost potential ≤ _
    rw [en,en₁,cost₀,zero_add,← mul_add,mul_comm (cap K)]
    exact Nat.mul_le_mul_left _ cheap
  · change (∑ y : Ω.el, if W.Ok (x,y) then g' (x,y) else 0) = _
    simp only [g',← ite_and,matched]
    exact (G.partition_eq ..).symm

end PrimeOrb.Depth
end
#print axioms PrimeOrb.Depth.initial
