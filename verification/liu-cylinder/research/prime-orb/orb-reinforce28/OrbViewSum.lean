module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.View.API
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Soft

/-!
## Shared observations and sums on the Orb

The six compatibility statements in the Price namespace are from OpenAI math,
Price/View/Sum, revision 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
The proofs work on views directly. Neither the view sum module nor the layout
sum module is imported. The block law, price axioms and underlying tensor
realization of a view remain dependencies.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.ExtendedRiemannHypothesis.View

variable {S K X I : Type} [Field K] {W : Finset S → ℝ} {v : AbsoluteValue K ℝ}
    [Finite X] [Fintype I] (p : Price W v) {V : View S X} {s : Finset S}

namespace PrimeOrb.Fold

/-- A block can be recognized from the local equivalences of the original
records, before expanding them into tensors. -/
theorem distinguish (hs : s.Nonempty) (hV : V.supp ⊆ s) {T : I → X → K}
    (h : ∀ a ∈ s, ∀ i j x y, V.rel a x y → T i x ≠ 0 → T j y ≠ 0 → i = j) :
    p.cost V (∑ i, T i) = soft (W s) (fun i => p.cost V (T i)) := by
  rw [Price.cost, expand_sum]
  apply p.direct hs (by rwa [supp_layout])
  intro a ha i j u w hu hi hj
  obtain ⟨x,rfl,hx⟩ := V.expand_apply_ne_zero hi
  obtain ⟨y,rfl,hy⟩ := V.expand_apply_ne_zero hj
  exact h a ha i j x y ((V.rel_layout_encode a x y).mp hu) hx hy

/-- Give the summands separate labels at all charged sites. Pulling back
along one slice restores precisely the original view, even on empty types. -/
theorem tagged (hs : s.Nonempty) (hV : V.supp ⊆ s) (T : I → X → K) :
    p.cost ((copies s (id : I → I)).prod V)
      (∑ i, push (fun x => (i,x)) (T i)) =
      soft (W s) (fun i => p.cost V (T i)) := by
  let U := (copies s (id : I → I)).prod V
  let f (i : I) (x : X) := (i,x)
  have hU : U.supp ⊆ s :=
    (supp_prod _ _).trans (Set.union_subset (supp_copies ..) hV)
  have same (i : I) : U.comap (f i) = V := by
    apply View.ext
    intro a x y
    exact ⟨fun e => e.2,fun e => ⟨fun _ => rfl,e⟩⟩
  have each (i : I) : p.cost U (push (f i) (T i)) = p.cost V (T i) := by
    rw [← p.cost_comap, same]
  change p.cost U (∑ i, push (f i) (T i)) = _
  rw [distinguish p hs hU (T := fun i => push (f i) (T i))]
  · exact congrArg (soft (W s)) (funext each)
  · intro a ha i j u w hu hi hj
    obtain ⟨x,rfl,_⟩ := push_apply_ne_zero hi
    obtain ⟨y,rfl,_⟩ := push_apply_ne_zero hj
    exact hu.1 ha

omit [Finite X] in
/-- A global key at all charged sites refines every view supported there. -/
theorem top_record (hV : V.supp ⊆ s) : V ≤ copies s (id : X → X) := by
  intro a x y e
  by_cases ha : a ∈ s
  · have q : x = y := e ha
    subst y
    exact V.refl _ _
  exact V.rel_of_notMem (fun h => ha (hV h)) x y

end PrimeOrb.Fold

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price

theorem cost_sum_le_soft (hs : s.Nonempty) (hV : V.supp ⊆ s) (T : I → X → K) :
    p.cost V (∑ i, T i) ≤ soft (W s) (fun i => p.cost V (T i)) := by
  rw [← PrimeOrb.Fold.tagged p hs hV T]
  let U := (copies s (id : I → I)).prod V
  have h : V.comap (Prod.snd : I × X → X) ≤ U := le_sup_right
  refine le_trans (le_of_eq ?_) (p.cost_push _ Prod.snd h)
  rw [push_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [push_push]
  exact (push_id (T i)).symm

theorem cost_sum_le (hs : s.Nonempty) (hV : V.supp ⊆ s) {T : I → X → K}
    {b : WithBot ℝ} (h : ∀ i, p.cost V (T i) ≤ b) :
    p.cost V (∑ i, T i) ≤ b + ↑(W s * Real.log (Fintype.card I)) :=
  (p.cost_sum_le_soft hs hV T).trans (soft_le_add_log_card (p.width_nonneg _ hs) h)

theorem cost_exists_term [Nonempty I] (hs : s.Nonempty) (hV : V.supp ⊆ s)
    (T : I → X → K) :
    ∃ i, p.cost V (∑ j, T j) ≤ p.cost V (T i) + ↑(W s * Real.log (Fintype.card I)) := by
  obtain ⟨i,_,best⟩ := Finset.exists_max_image Finset.univ
    (fun j => p.cost V (T j)) Finset.univ_nonempty
  exact ⟨i,p.cost_sum_le hs hV (fun j => best j (Finset.mem_univ _))⟩

theorem cost_delta [DecidableEq X] (V : View S X) (x : X) :
    p.cost V (fun y => if y = x then 1 else 0) = 0 := by
  classical
  let f (_ : Unit) := x
  have e : push f (1 : Unit → K) = fun y => if y = x then 1 else 0 := by
    funext y
    simp [push_apply, f, eq_comm]
  rw [← e, ← p.cost_comap]
  let A := V.comap f
  have a : A.expand (1 : Unit → K) =
      fun z => if z = A.encode () then (1 : K) else 0 := by
    funext z
    change push A.encode (1 : Unit → K) z = _
    rw [push_apply,Fintype.sum_unique]
    simp [eq_comm]
  exact (congrArg (p.val A.layout) a).trans (p.val_delta _ _)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Price

namespace PrimeOrb.Fold

/-- A shared alphabet has an exact price at every coefficient vector.
Zero entries and the empty alphabet use the bottom value. -/
theorem weighted (hs : s.Nonempty) (T : I → K) :
    p.cost (copies s (id : I → I)) T = soft (W s) (fun i => logBot (v (T i))) := by
  classical
  let D (i : I) := T i • (fun j => if j = i then (1 : K) else 0)
  let U := copies s (id : I → I)
  have e : ∑ i, D i = T := by funext i; simp [D]
  have b : ∀ a ∈ s, ∀ i j x y, U.rel a x y → D i x ≠ 0 → D j y ≠ 0 → i = j := by
    intro a ha i j x y h hi hj
    have xi : x = i := by by_contra hn; simp [D,hn] at hi
    have yj : y = j := by by_contra hn; simp [D,hn] at hj
    exact xi.symm.trans ((show x = y from h ha).trans yj)
  have value (i : I) : p.cost U (D i) = logBot (v (T i)) := by
    dsimp only [D]
    rw [p.cost_smul, p.cost_delta, add_zero]
  exact (congrArg (p.cost U) e.symm).trans
    ((distinguish p hs (supp_copies s id) b).trans (congrArg (soft (W s)) (funext value)))

/-- Raw equal labels merge by field addition. In positive characteristic a
whole fibre can vanish. The centered readout has an extra key and pays a
different price. -/
theorem fibres (hs : s.Nonempty) (f : X → I) (T : X → K) :
    p.cost (copies s f) T =
      soft (W s) (fun i => logBot (v (push f T i))) := by
  exact (p.cost_comap (copies s (id : I → I)) f T).trans (weighted p hs _)

/-- Any coding of the informative classes suffices. No injectivity,
surjectivity or noncancellation of coefficients is required. -/
theorem grouped (hs : s.Nonempty) (f : X → I) (hV : V ≤ copies s f)
    (T : X → K) :
    p.cost V T ≤ soft (W s) (fun i => logBot (v (push f T i))) :=
  (p.cost_mono hV T).trans_eq (fibres p hs f T)

/-- A cap on the merged coefficients pays for the size of the coding
alphabet. It can be much smaller than the number of original records. -/
theorem grouped_bound (hs : s.Nonempty) (f : X → I) (hV : V ≤ copies s f)
    {T : X → K} {b : WithBot ℝ} (h : ∀ i, logBot (v (push f T i)) ≤ b) :
    p.cost V T ≤ b + ↑(W s * Real.log (Fintype.card I)) :=
  (grouped p hs f hV T).trans (soft_le_add_log_card (p.width_nonneg _ hs) h)

end PrimeOrb.Fold

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price

theorem cost_copies (hs : s.Nonempty) (X : Type) [Finite X] [Nonempty X] :
    p.cost (copies s (id : X → X)) 1 = ↑(W s * Real.log (Nat.card X)) := by
  let := Fintype.ofFinite X
  rw [PrimeOrb.Fold.weighted p hs, Nat.card_eq_fintype_card]
  simp only [Pi.one_apply, map_one, logBot_one, soft_const, zero_add]

theorem cost_le_of_entry_le (hs : s.Nonempty) (hV : V.supp ⊆ s)
    {T : X → K} {b : WithBot ℝ} (h : ∀ x, logBot (v (T x)) ≤ b) :
    p.cost V T ≤ b + ↑(W s * Real.log (Nat.card X)) := by
  let := Fintype.ofFinite X
  rw [Nat.card_eq_fintype_card]
  apply PrimeOrb.Fold.grouped_bound p hs id (PrimeOrb.Fold.top_record hV)
  rwa [push_id]

end OAI.NumberTheory.ExtendedRiemannHypothesis.Price

#print axioms PrimeOrb.Fold.distinguish
#print axioms PrimeOrb.Fold.tagged
#print axioms PrimeOrb.Fold.weighted
#print axioms PrimeOrb.Fold.fibres
#print axioms PrimeOrb.Fold.grouped_bound
#print axioms Price.cost_sum_le_soft
#print axioms Price.cost_sum_le
#print axioms Price.cost_exists_term
#print axioms Price.cost_copies
#print axioms Price.cost_delta
#print axioms Price.cost_le_of_entry_le
