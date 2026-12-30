module

public import OrbViewSum

/-!
## From Orb observations back to finite layouts

The twelve compatibility statements in Price are those of OpenAI math,
Price/Sum (0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0).
Here the view calculation supplies the layout conclusions. No label count
requires a layout contraction or the old sum library. The stronger
real-valued estimate only pays for nonzero summands.
-/

@[expose] public section
noncomputable section
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
open scoped Classical

variable {S K X Y I : Type} [Field K] {W : Finset S → ℝ} {v : AbsoluteValue K ℝ}
    [Finite X] [Finite Y] [Fintype I] (P : Price W v)
    {L : Layout S X} {s : Finset S}

namespace PrimeOrb.Transfer

omit [Fintype I] in
/-- Distinguishability only has to be checked along the actual encoding. -/
theorem pullback {f : I → X} (hL : L.supp ⊆ s)
    (hf : ∀ a ∈ s, ∀ i j, L.rel a (f i) (f j) → i = j) :
    L.view.comap f = View.copies s (id : I → I) := by
  apply View.ext
  intro a i j
  constructor
  · exact fun e ha => hf a ha i j e
  · intro e
    by_cases ha : a ∈ s
    · have h : i = j := e ha
      subst j
      exact L.refl _ _
    exact L.view.rel_of_notMem (fun mem => ha (hL mem)) _ _

/-- Arbitrary weights, even if the set of labels is empty. -/
theorem labels (hs : s.Nonempty) (hL : L.supp ⊆ s) {f : I → X}
    (hf : ∀ a ∈ s, ∀ i j, L.rel a (f i) (f j) → i = j) (c : I → K) :
    P.val L (View.push f c) = soft (W s) (fun i => logBot (v (c i))) :=
  (P.cost_realize L f (pullback hL hf) c).symm.trans (Fold.weighted P hs c)

/-- A shared tensor is the pushforward of a single label. Repeated sites
in f have no effect on the accounting. -/
theorem shared_cost [DecidableEq S] [Nonempty I] (f : I → S) (X : Type) [Finite X] :
    P.val (Layout.shared f X) (shared I X K) =
      P.cost (View.copies (Finset.univ.image f) (id : X → X)) 1 := by
  let g (x : X) (_ : I) := x
  let e : I := Classical.arbitrary I
  have gr : Function.Injective g := fun _ _ h => congrFun h e
  have pushed : View.push g (1 : X → K) = shared I X K := by
    funext z
    by_cases hz : ∀ i j, z i = z j
    · have he : g (z e) = z := funext (fun j => hz e j)
      rw [show shared I X K z = 1 from ite_eq_left hz,← he,View.push_injective g gr]
      rfl
    · have no : z ∉ Set.range g := by
        rintro ⟨x,rfl⟩
        exact hz (fun _ _ => rfl)
      rw [View.push_of_notMem g _ no]
      exact (ite_eq_right hz).symm
  rw [← pushed]
  apply Eq.symm
  apply P.cost_realize
  apply View.ext
  intro a x y
  constructor
  · intro h ha
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp ha
    exact h i hi.symm
  · intro h i hia
    exact h (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,hia.symm⟩)

/-- The diagonal still works when a and b are the same site. -/
theorem wire_cost [DecidableEq S] (a b : S) (X : Type) [Finite X] :
    P.val (Layout.wire a b X) (wire X K) =
      P.cost (View.copies {a,b} (id : X → X)) 1 := by
  let diag (x : X) := (x,x)
  have inj : Function.Injective diag := fun _ _ h => congrArg Prod.fst h
  have pushed : View.push diag (1 : X → K) = wire X K := by
    funext z
    by_cases e : z.1 = z.2
    · have same : diag z.1 = z := Prod.ext rfl e
      have v1 := View.push_injective diag inj (1 : X → K) z.1
      rw [same] at v1
      simpa [wire,e] using v1
    · have no : z ∉ Set.range diag := by
        rintro ⟨x,rfl⟩
        exact e rfl
      rw [View.push_of_notMem diag _ no]
      simp [wire,e]
  rw [← pushed]
  apply Eq.symm
  apply P.cost_realize
  apply View.ext
  intro c x y
  change ((c = a → x = y) ∧ (c = b → x = y)) ↔ (c ∈ ({a,b} : Finset S) → x = y)
  simp only [Finset.mem_insert,Finset.mem_singleton,or_imp]

end PrimeOrb.Transfer

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price

lemma direct_tags [DecidableEq Y] (hs : s.Nonempty) (hL : L.supp ⊆ s)
    {M : Layout S Y} (hM : M.supp ⊆ s)
    {f : I → Y} (hf : ∀ a ∈ s, ∀ i j, M.rel a (f i) (f j) → i = j)
    (T : I → X → K) :
    P.val (L.prod M) (∑ i, tmul (T i) (fun y => if y = f i then 1 else 0)) =
      soft (W s) (fun i => P.val L (T i)) := by
  let A (i : I) := tmul (T i) (fun y => if y = f i then 1 else 0)
  have covered : (L.prod M).view.supp ⊆ s :=
    (L.supp_prod M).trans (Set.union_subset hL hM)
  have apart : IsBlock s (L.prod M) A := by
    intro a ha i j x y e hx hy
    have px : x.2 = f i := by by_contra h; simp [A,h] at hx
    have py : y.2 = f j := by by_contra h; simp [A,h] at hy
    exact hf a ha i j (by rw [← px,← py]; exact e.2)
  have done := PrimeOrb.Fold.distinguish P hs covered (T := A) apart
  simpa only [A,P.cost_view,P.val_tmul,P.val_delta,add_zero] using done

lemma val_sum_le_soft (hs : s.Nonempty) (hL : L.supp ⊆ s) (T : I → X → K) :
    P.val L (∑ i, T i) ≤ soft (W s) (fun i => P.val L (T i)) := by
  simpa only [P.cost_view] using P.cost_sum_le_soft (V := L.view) hs hL T

lemma val_label_soft [DecidableEq X] (hs : s.Nonempty) (hL : L.supp ⊆ s)
    {f : I → X} (hf : ∀ a ∈ s, ∀ i j, L.rel a (f i) (f j) → i = j) :
    P.val L (∑ i, fun x => if x = f i then 1 else 0) =
      soft (W s) (fun _ : I => 0) := by
  have e : (∑ i, fun x => if x = f i then (1:K) else 0) = View.push f (1 : I → K) := by
    funext x
    rw [View.push_apply,Finset.sum_apply]
    exact Finset.sum_congr rfl (fun i _ => by simp only [Pi.one_apply,eq_comm])
  rw [e, PrimeOrb.Transfer.labels P hs hL hf]
  simp

lemma val_shared_soft [DecidableEq S] [Nonempty I]
    (f : I → S) (X : Type) [Fintype X] :
    P.val (Layout.shared f X) (shared I X K) =
      soft (W (Finset.univ.image f)) (fun _ : X => 0) := by
  rw [PrimeOrb.Transfer.shared_cost, PrimeOrb.Fold.weighted P (Finset.univ_nonempty.image f)]
  simp

lemma val_wire_soft [DecidableEq S] (a b : S) (X : Type) [Fintype X] :
    P.val (Layout.wire a b X) (wire X K) =
      soft (W {a,b}) (fun _ : X => 0) := by
  rw [PrimeOrb.Transfer.wire_cost,PrimeOrb.Fold.weighted P (by simp)]
  simp

lemma val_shared [DecidableEq S] [Nonempty I]
    (f : I → S) (X : Type) [Finite X] [Nonempty X] :
    P.val (Layout.shared f X) (shared I X K) =
      ↑(W (Finset.univ.image f) * Real.log (Nat.card X)) :=
  (PrimeOrb.Transfer.shared_cost P f X).trans (P.cost_copies (Finset.univ_nonempty.image f) X)

lemma val_wire [DecidableEq S] (a b : S) (X : Type) [Finite X] [Nonempty X] :
    P.val (Layout.wire a b X) (wire X K) =
      ↑(W {a,b} * Real.log (Nat.card X)) :=
  (PrimeOrb.Transfer.wire_cost P a b X).trans (P.cost_copies (by simp) X)

lemma val_sum_le (hs : s.Nonempty) (hL : L.supp ⊆ s) {T : I → X → K}
    {b : WithBot ℝ} (h : ∀ i, P.val L (T i) ≤ b) :
    P.val L (∑ i, T i) ≤ b + ↑(W s * Real.log (Fintype.card I)) := by
  rw [← P.cost_view]
  exact P.cost_sum_le (V := L.view) hs hL (T:=T) (fun i => by rw [P.cost_view]; exact h i)

lemma exists_term [Nonempty I] (hs : s.Nonempty) (hL : L.supp ⊆ s)
    (T : I → X → K) :
    ∃ i, P.val L (∑ j, T j) ≤ P.val L (T i) + ↑(W s * Real.log (Fintype.card I)) := by
  simpa only [P.cost_view] using P.cost_exists_term (V := L.view) hs hL T

end OAI.NumberTheory.ExtendedRiemannHypothesis.Price

namespace PrimeOrb.Transfer

/-- Restrict to the contributing terms. The price is charged on their
actual count. The estimate survives arbitrary cancellations as long as
the total tensor is nonzero. -/
theorem active (hs : s.Nonempty) (hL : L.supp ⊆ s)
    {T : I → X → K} (hT : ∑ i, T i ≠ 0) :
    ∃ i, T i ≠ 0 ∧ P.real L (∑ j, T j) ≤ P.real L (T i) +
      W s * Real.log (Finset.univ.filter (fun j => T j ≠ 0)).card := by
  let A := Finset.univ.filter (fun j => T j ≠ 0)
  have sum : (∑ i : A, T i) = ∑ i, T i := by
    change (∑ i ∈ A.attach, T i.val) = _
    rw [Finset.sum_attach]
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i hi no
    exact Classical.byContradiction (fun hn => no (Finset.mem_filter.mpr ⟨hi,hn⟩))
  have : Nonempty A := not_isEmpty_iff.mp fun _ => hT (by rw [←sum];simp)
  obtain ⟨i,hi⟩ := P.cost_exists_term (V := L.view) hs hL (fun i : A => T i)
  have hne : T i ≠ 0 := (Finset.mem_filter.mp i.property).2
  refine ⟨i,hne,?_⟩
  rw [sum,P.cost_view,P.cost_view,P.val_eq_real _ hT,P.val_eq_real _ hne,
    ← WithBot.coe_add, WithBot.coe_le_coe,Fintype.card_coe] at hi
  exact hi

/-- The same argument when several indices report the same answer and are
grouped first. The count is that of nonzero combined tensors. -/
theorem active_grouped {J : Type} [Fintype J] (hs : s.Nonempty) (hL : L.supp ⊆ s)
    (key : I → J) (T : I → X → K) (hT : ∑ i, T i ≠ 0) :
    let A := fun a => ∑ i, if key i = a then T i else 0
    ∃ a, A a ≠ 0 ∧ P.real L (∑ j, T j) ≤ P.real L (A a) +
      W s * Real.log (Finset.univ.filter (fun b => A b ≠ 0)).card := by
  let A := fun a => ∑ i, if key i = a then T i else 0
  have sum : (∑ a, A a) = ∑ j, T j := by
    unfold A
    rw [Finset.sum_comm]
    simp
  have h := active P hs hL (T := A) (by rw [sum];exact hT)
  rw [sum] at h
  exact h

end PrimeOrb.Transfer

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price

lemma exists_term_real (hs : s.Nonempty) (hL : L.supp ⊆ s)
    {T : I → X → K} (hT : ∑ i, T i ≠ 0) :
    ∃ i, T i ≠ 0 ∧ P.real L (∑ j, T j) ≤ P.real L (T i) + W s * Real.log (Fintype.card I) := by
  obtain ⟨i,hi,price⟩ := PrimeOrb.Transfer.active P hs hL hT
  refine ⟨i,hi,price.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (P.width_nonneg _ hs)))⟩
  apply Real.log_le_log
  · exact_mod_cast Finset.card_pos.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
  · exact_mod_cast Finset.card_le_univ _

lemma val_add_le (hs : s.Nonempty) (hL : L.supp ⊆ s) (T U : X → K) :
    P.val L (T + U) ≤ max (P.val L T) (P.val L U) + ↑(W s * Real.log 2) := by
  let A (i : Bool) := if i then T else U
  have bound (i : Bool) : P.cost L.view (A i) ≤ max (P.val L T) (P.val L U) := by
    rw [P.cost_view]
    cases i <;> simp [A]
  have both : (∑ i, A i) = T+U := by simp [A]
  have h := P.cost_sum_le (V := L.view) hs hL bound
  rw [both, P.cost_view] at h
  simpa using h

lemma val_le_of_entry_le (hs : s.Nonempty) (hL : L.supp ⊆ s)
    {T : X → K} {b : WithBot ℝ} (h : ∀ x, logBot (v (T x)) ≤ b) :
    P.val L T ≤ b + ↑(W s * Real.log (Nat.card X)) := by
  rw [← P.cost_view]
  exact P.cost_le_of_entry_le (V := L.view) hs hL h

end OAI.NumberTheory.ExtendedRiemannHypothesis.Price

#print axioms PrimeOrb.Transfer.labels
#print axioms PrimeOrb.Transfer.active
#print axioms PrimeOrb.Transfer.active_grouped
#print axioms Price.direct_tags
#print axioms Price.val_sum_le_soft
#print axioms Price.val_shared_soft
#print axioms Price.val_shared
#print axioms Price.val_label_soft
#print axioms Price.val_wire_soft
#print axioms Price.val_wire
#print axioms Price.val_sum_le
#print axioms Price.exists_term
#print axioms Price.exists_term_real
#print axioms Price.val_add_le
#print axioms Price.val_le_of_entry_le
