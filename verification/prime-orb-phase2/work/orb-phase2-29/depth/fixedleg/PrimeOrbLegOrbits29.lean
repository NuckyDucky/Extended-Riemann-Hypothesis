import PrimeOrbLegSites29

/-! Keep one orientation of each nontrivial flip orbit. Fixed darts
contribute local equations, so they require no strand. -/
noncomputable section
namespace PrimeOrb.Leg
open OAI.NumberTheory.Transcendence.Tensor.Diagonal
open Patch Finset PrimeOrb.Depth
open scoped Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 6500
variable {K w s : ℕ}
section Orbits
variable {V : Type} [Fintype V]
variable (G : Map V) (leg : Fin s → Dart V)
  (hinj : Function.Injective leg) (stub : ∀ i, G.flip (leg i) = leg i)

def code (d : Dart V) := (Fintype.equivFin (Dart V) d).val
def chosen := univ.filter fun d => code d < code (G.flip d)

omit [Fintype V] in
theorem flipped (d : Dart V) : G.flip (G.flip d) = d := G.involutive d

theorem chosen_ne (d) (h : d ∈ chosen G) : G.flip d ≠ d := by
  have hl := (mem_filter.mp h).2
  intro e
  rw [e] at hl
  exact lt_irrefl _ hl

include hinj stub in
theorem incidence (f : Dart V → ℕ) :
    ((∑ d ∈ chosen G, f (G.flip d)) + ∑ d ∈ chosen G, f d) + (∑ i, f (leg i))
      ≤ ∑ d : Dart V, f d := by
  have sep : Disjoint ((chosen G).image G.flip) (chosen G) := by
    apply disjoint_left.mpr
    intro d hd hd'
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hd
    have h := (mem_filter.mp hd').2
    rw [flipped] at h
    exact lt_asymm h (mem_filter.mp hb).2
  have sep' : Disjoint ((chosen G).image G.flip ∪ chosen G) (univ.image leg) := by
    apply disjoint_left.mpr
    intro d h hd
    obtain ⟨i,_,rfl⟩ := mem_image.mp hd
    rcases mem_union.mp h with he|he
    · obtain ⟨b,hb,e⟩ := mem_image.mp he
      have h' := congrArg G.flip e
      rw [flipped,stub] at h'
      exact chosen_ne G b hb (e.trans h'.symm)
    · exact chosen_ne G _ he (stub i)
  have h : ∑ d ∈ ((chosen G).image G.flip ∪ chosen G) ∪ univ.image leg, f d ≤
      ∑ d, f d := sum_le_sum_of_subset (subset_univ _)
  rw [sum_union sep',sum_union sep,sum_image G.involutive.injective.injOn,
    sum_image hinj.injOn] at h
  exact h

include hinj stub in
theorem count : 2*(chosen G).card + s ≤ 4*Fintype.card V := by
  have h := incidence G leg hinj stub (fun _ => 1)
  simp [Dart,Port] at h
  omega

include stub in
theorem flip_checks (f : Dart V → ℕ × ℕ) :
    ((∀ d ∈ chosen G, f (G.flip d) = (f d).swap) ∧
      ∀ d, d ∉ Set.range leg → G.flip d = d → f d = (f d).swap) ↔
      ∀ d, d ∉ Set.range leg → f (G.flip d) = (f d).swap := by
  constructor
  · rintro ⟨hc,hf⟩ d hd
    rcases lt_trichotomy (code d) (code (G.flip d)) with h|h|h
    · exact hc d (mem_filter.mpr ⟨mem_univ _,h⟩)
    · have e : G.flip d = d := (Fintype.equivFin (Dart V)).injective (Fin.ext h.symm)
      rw [e]
      exact hf d hd e
    · have h' : G.flip d ∈ chosen G := by simp [chosen,h]
      have e := hc _ h'
      rw [flipped] at e
      exact (congrArg Prod.swap e).symm
  · intro h
    constructor
    · intro d hd
      apply h
      rintro ⟨i,rfl⟩
      exact chosen_ne G _ hd (stub i)
    · intro d hd e
      simpa only [e] using h d hd

include hinj stub in
theorem load_bound (pos : V → ℕ) (hp : Function.Injective pos) (p : ℕ) :
    (∑ d ∈ chosen G, (hit p (pos (G.flip d).1) + hit p (pos d.1))) +
      (∑ i, (hit p (pos (leg i).1) + hit p i.val)) ≤ 5 := by
  have place : Function.Injective (onDart pos) :=
    fun x y e => Prod.ext (hp (congrArg Prod.fst e)) (congrArg (fun d : Dart ℕ => d.2) e)
  have h := (incidence G leg hinj stub (fun d => hit p (pos d.1))).trans
    (few_hits place univ p)
  have ht := one_terminal s p
  rw [sum_add_distrib,sum_add_distrib]
  omega

include hinj stub in
theorem energy_bound (hK : Nat.card V ≤ K) (pos : V → ℕ) (hp : ∀ v, pos v < 4*K)
    (cheap : (∑ i, fee (4*K) (pos (leg i).1) i.val) ≤ 2*K^2*(s+Fintype.card V)) :
    (∑ d ∈ chosen G, fee (4*K) (pos (G.flip d).1) (pos d.1)) +
      (∑ i, fee (4*K) (pos (leg i).1) i.val) ≤ 10*K^3 := by
  have hc := count G leg hinj stub
  rw [Nat.card_eq_fintype_card] at hK
  calc
    _ ≤ (∑ _ ∈ chosen G, 4*K^2) + 2*K^2*(s+Fintype.card V) := by
      exact Nat.add_le_add (sum_le_sum fun d _ => chord (hp _) (hp _)) cheap
    _ = 2*K^2*(2*(chosen G).card + s + Fintype.card V) := by
      rw [sum_const,smul_eq_mul]
      ring
    _ ≤ 2*K^2*(5*K) := Nat.mul_le_mul_left _ (by omega)
    _ = _ := by ring


end Orbits

/-- The exact partition with one width-w strand per genuine flip pair and per leg.
The original joint-state construction and partition factorization are adapted
from OpenAI math, Tensor/Diagonal/PatchInitial, revision
0a7d702ba75db81ba09de7600adeefcd637588c1 (Apache-2.0). -/
theorem initial {V : Type} [Finite V] (hK : Nat.card V ≤ K)
    (G : Map V) (r : V → LocalRule) (hr : ∀ v, (r v).Small w)
    (leg : Fin s → Dart V) (hinj : Function.Injective leg)
    (stub : ∀ i, G.flip (leg i) = leg i) :
    ∃ P : Polygon (4*K) w s, P.Small K ∧ P.energy ≤ 10*K^3*w ∧
      (∀ p, P.web.cost (inc p) ≤ 5*w) ∧
      ∀ x, P.eval x = G.partition r leg (encode x) := by
  classical
  let := Fintype.ofFinite V
  let := Fintype.ofFinite (∀ v, (r v).state)
  obtain ⟨pos,inj,posN,_,cheap⟩ := sites hK leg hinj
  have bound := energy_bound G leg hinj stub hK pos posN cheap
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
  obtain ⟨W₁,M₁,hM₁,ok₁,cost₁,en₁⟩ := links W₀ (chosen G)
    (place ∘ G.flip) place (fun _ => posN _) (fun _ => posN _)
    (a := fun d => msg (G.flip d)) (b := fun d z => (msg d z).swap)
    (fun _ => hm _) (fun _ => (hm _).post Prod.swap) (fun _ => few _)
  obtain ⟨W,M,hM,ok,cost,en⟩ := links W₁ univ (place ∘ leg) (fun i => (i.val,0))
    (fun _ => posN _) (fun i => i.isLt.trans_le (leg_bound hK hinj))
    (a := fun i => msg (leg i)) (fun _ => hm _) hterminal (fun _ => few _)
  let FIX (z : Y.el) := ∀ d, d ∉ Set.range leg → G.flip d = d →
    send (msg d z) = (send (msg d z)).swap
  have hfix : Rect FIX := by
    intro S x y hx hy d hd fixed
    rw [hm d]
    split
    · exact hx d hd fixed
    · exact hy d hd fixed
  let A (z : Y.el) := (M z ∧ M₁ z) ∧ FIX z
  have matched (x : Bdy w s) (y : Ω.el) :
      W.Ok (x,y) ∧ A (x,y) ↔ G.Matched leg (encode x) (LocalRule.messages r y) := by
    let z : Y.el := (x,y)
    change W.Ok z ∧ ((M z ∧ M₁ z) ∧ FIX z) ↔ _
    rw [← and_assoc, ← and_assoc, ok z]
    conv => lhs; lhs; rw [and_right_comm,ok₁ z]
    simp only [ok₀ z, true_and,mem_univ,forall_const]
    have chk := flip_checks G leg stub (LocalRule.messages r y)
    constructor
    · rintro ⟨⟨c,l⟩,f⟩
      exact ⟨chk.mp ⟨c,f⟩,l⟩
    · intro h
      obtain ⟨c,f⟩ := chk.mpr h.flip
      exact ⟨⟨c,h.leg⟩,f⟩
  have load (p : ℕ) : W.cost (inc p) ≤ 5*w := by
    rw [cost,cost₁,cost₀,zero_add,← mul_add,mul_comm 5]
    exact Nat.mul_le_mul_left _ (load_bound G leg hinj stub pos inj p)
  let g (z : Y.el) := ∏ v, (r v).wt (z.2 v)
  have sep : Separable g := by
    intro S z u
    unfold g
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun v _ => ((local_state v).post (r v).wt).separable S z u
  let g' (z : Y.el) := if A z then g z else 0
  let P : Polygon (4*K) w s := ⟨Ω, W, g',
    fun S => (sep S).mask _ (((hM.and hM₁).and hfix) S)⟩
  refine ⟨P, ⟨?_, ?_, fun p => (load p).trans (by omega)⟩, ?_, load, fun x => ?_⟩
  · rw [Fintype.card_eq_nat_card]
    refine (LocalRule.card_states hr).trans (Nat.pow_le_pow_right (by decide) ?_)
    rw [mul_comm K]
    exact Nat.mul_le_mul_left _ hK
  · intro z
    change |if A z then g z else 0| ≤ _
    split
    · exact (LocalRule.abs_prod_wt hr z.2).trans (one_le_pow₀ (by decide))
    · rw [abs_zero]; positivity
  · change W.cost potential ≤ _
    rw [en,en₁,cost₀,zero_add,← mul_add,mul_comm (10*K^3)]
    exact Nat.mul_le_mul_left _ bound
  · change (∑ y : Ω.el, if W.Ok (x,y) then g' (x,y) else 0) = _
    simp only [g',← ite_and,matched]
    exact (G.partition_eq ..).symm

end PrimeOrb.Leg
end
#print axioms PrimeOrb.Leg.initial
