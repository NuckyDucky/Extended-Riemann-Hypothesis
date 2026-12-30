module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.View.API
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.View.Sum
public import OrbCharge

/-!
## Centered observations from the underlying cost of views

The interface names, statements and mathematical precedent come from OpenAI math
0a7d702ba75db81ba09de7600adeefcd637588c1, Label/CenteredPrice, Apache-2.0.
These names keep existing theorem applications well typed. The old module
is excluded. Its two lower-level price imports remain explicit.

Products bound arbitrary pairings with equality for jointly surjective pairs.
The site already holds a key. Its fibres determine the exact new alphabet.
-/
@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Tensor

lemma lift_unbotD {x : WithBot ℝ} (hx : x ≠ ⊥) : (↑(x.unbotD 0) : WithBot ℝ) = x := by
  obtain ⟨a,rfl⟩ := WithBot.ne_bot_iff_exists.mp hx
  rw [WithBot.unbotD_coe]

namespace View
variable {S E : Type} [Zero S]

lemma rel_center_zero (V : View S E) (a b : E) :
    V.center.rel 0 a b ↔ a = b := by
  constructor
  · intro e
    exact e.2 rfl
  · rintro rfl
    exact V.center.refl 0 _

lemma center_ext {V W : View S E}
    (h : ∀ s, s ≠ 0 → ∀ a b, V.rel s a b ↔ W.rel s a b) :
    V.center = W.center := by
  apply View.ext
  intro s a b
  by_cases hs : s = 0
  · subst s
    exact (V.rel_center_zero a b).trans (W.rel_center_zero a b).symm
  · exact and_congr (h s hs a b) Iff.rfl

end View

namespace Price
variable {S E F K : Type} [Zero S] [Field K] {w : Finset S → ℝ}
  {v : AbsoluteValue K ℝ} (p : Price w v) [Finite E] [Finite F]

lemma cost_center_ne_bot [Nonempty E] (V : View S E) : p.cost V.center 1 ≠ ⊥ := by
  intro h
  have bad : (1 : E → K) = 0 := (p.cost_eq_bot_of_separates V.separates_center).mp h
  exact one_ne_zero (congrFun bad (Classical.arbitrary E))

lemma coe_center [Nonempty E] (V : View S E) :
    (↑(p.center V) : WithBot ℝ) = p.cost V.center 1 := by
  unfold center
  exact lift_unbotD (p.cost_center_ne_bot V)

@[simp] lemma center_center (V : View S E) : p.center V.center = p.center V := by
  unfold center
  rw [View.center_center]

lemma center_isEmpty [IsEmpty E] (V : View S E) : p.center V = 0 := by
  have hz : (1 : E → K) = 0 := funext fun e => isEmptyElim e
  simp only [center,hz,cost_zero,WithBot.unbotD_bot]

@[simp] lemma center_bot : p.center (⊥ : View S E) = 0 := by
  rcases isEmpty_or_nonempty E with h|h
  · exact p.center_isEmpty _
  · apply WithBot.coe_eq_coe.mp
    rw [p.coe_center,View.center_bot,p.cost_atom_one,WithBot.coe_zero]

lemma orbCompare [Nonempty E] [Nonempty F] (V : View S E) (W : View S F)
    (h : p.cost V.center 1 ≤ p.cost W.center 1) : p.center V ≤ p.center W := by
  apply WithBot.coe_le_coe.mp
  rwa [p.coe_center,p.coe_center]

@[gcongr] lemma center_mono {V W : View S E} (h : V ≤ W) :
    p.center V ≤ p.center W := by
  rcases isEmpty_or_nonempty E with hE|hE
  · rw [p.center_isEmpty,p.center_isEmpty]
  · exact p.orbCompare V W (p.cost_mono (View.center_mono h) 1)

lemma center_nonneg (V : View S E) : 0 ≤ p.center V := by
  simpa only [p.center_bot] using (p.center_mono (bot_le : (⊥ : View S E) ≤ V))

lemma center_comap_le (V : View S E) (f : F → E) :
    p.center (V.comap f) ≤ p.center V := by
  rcases isEmpty_or_nonempty F with h|h
  · rw [p.center_isEmpty]
    exact p.center_nonneg V
  · have : Nonempty E := h.map f
    exact p.orbCompare (V.comap f) V (p.cost_center_comap V f 1)

lemma center_comap (V : View S E) (f : F → E) (hf : Function.Surjective f) :
    p.center (V.comap f) = p.center V := by
  obtain ⟨g,right⟩ := hf.hasRightInverse
  have same : (V.comap f).comap g = V := by
    apply View.ext
    intro s a b
    change V.rel s (f (g a)) (f (g b)) ↔ V.rel s a b
    rw [right a, right b]
  apply le_antisymm (p.center_comap_le V f)
  exact (congrArg p.center same.symm).trans_le (p.center_comap_le (V.comap f) g)

lemma center_comap_equiv (V : View S E) (f : F ≃ E) :
    p.center (V.comap f) = p.center V := by
  apply p.center_comap
  exact fun a => ⟨f.symm a, f.apply_symm_apply a⟩

lemma center_congr {V : View S E} {W : View S F}
    (f : E → F) (hf : Function.Surjective f)
    (h : (W.comap f).center = V.center) : p.center V = p.center W := by
  have hh := congrArg p.center h.symm
  rw [p.center_center,p.center_center] at hh
  exact hh.trans (p.center_comap W f hf)

lemma center_prod [Nonempty E] [Nonempty F] (V : View S E) (W : View S F) :
    p.center (V.prod W) = p.center V + p.center W := by
  apply WithBot.coe_eq_coe.mp
  calc
    _ = p.cost (V.center.prod W.center) 1 := by rw [p.coe_center,View.center_prod]
    _ = p.cost V.center 1 + p.cost W.center 1 := p.cost_prod_one _ _
    _ = _ := by rw [WithBot.coe_add,p.coe_center,p.coe_center]

lemma center_pi {ι : Type} [Fintype ι] {A : ι → Type}
    [∀ i, Finite (A i)] [∀ i, Nonempty (A i)] (V : ∀ i, View S (A i)) :
    p.center (View.pi V) = ∑ i, p.center (V i) := by
  apply WithBot.coe_eq_coe.mp
  rw [p.coe_center,View.center_pi,p.cost_pi_one,WithBot.coe_sum]
  exact Finset.sum_congr rfl fun i _ => (p.coe_center (V i)).symm

lemma center_pow [Nonempty E] (V : View S E) (n : ℕ) :
    p.center (V.pow n) = n * p.center V := by
  have same := p.center_pi (fun _ : Fin n => V)
  simpa only [View.pow,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using same

section Coupling
variable {D : Type} [Finite D] [Nonempty E] [Nonempty F]

/-- Keeping just the pairs that can occur never raises the independent price. -/
lemma orbCoupled (V : View S E) (W : View S F) (a : D → E) (b : D → F) :
    p.center (V.comap a ⊔ W.comap b) ≤ p.center V + p.center W := by
  let pair (d : D) := (a d,b d)
  exact (p.center_comap_le (V.prod W) pair).trans_eq (p.center_prod V W)

/-- The upper bound is exact when the realized input supplies every pair. -/
lemma orbFull (V : View S E) (W : View S F) (a : D → E) (b : D → F)
    (full : Function.Surjective fun d => (a d,b d)) :
    p.center (V.comap a ⊔ W.comap b) = p.center V + p.center W := by
  exact (p.center_comap (V.prod W) _ full).trans (p.center_prod V W)

end Coupling

lemma center_sup_le (V W : View S E) :
    p.center (V ⊔ W) ≤ p.center V + p.center W := by
  rcases isEmpty_or_nonempty E with h|h
  · simp only [p.center_isEmpty,add_zero,le_refl]
  · exact p.orbCoupled V W id id

lemma center_finset_sup_le {ι : Type*} (t : Finset ι) (V : ι → View S E) :
    p.center (t.sup V) ≤ ∑ i ∈ t, p.center (V i) := by
  classical
  induction t using Finset.induction_on with
  | empty => rw [Finset.sup_empty,p.center_bot,Finset.sum_empty]
  | @insert i t hi h =>
    rw [Finset.sup_insert,Finset.sum_insert hi]
    exact (p.center_sup_le _ _).trans (add_le_add le_rfl h)

lemma center_join_le {ι : Type*} [Fintype ι] (V : ι → View S E) :
    p.center (View.join V) ≤ ∑ i, p.center (V i) := by
  simpa only [View.join_eq_sup] using p.center_finset_sup_le Finset.univ V

variable [DecidableEq S]

lemma center_copies (E : Type) [Finite E] (s : Finset S) :
    p.center (View.copies s (id : E → E)) = w (insert 0 s) * Real.log (Nat.card E) := by
  rcases isEmpty_or_nonempty E with h|h
  · simp [p.center_isEmpty]
  · have sites : (View.copies s (id : E → E)).center =
        View.copies (insert 0 s) id := by
      apply View.ext
      intro u x y
      rw [View.rel_center,View.rel_copies,View.rel_copies,Finset.mem_insert]
      exact ⟨fun rel hu => hu.elim rel.2 rel.1,fun rel =>
        ⟨fun hx => rel (.inr hx),fun hx => rel (.inl hx)⟩⟩
    apply WithBot.coe_eq_coe.mp
    rw [p.coe_center,sites]
    exact p.cost_copies (Finset.insert_nonempty _ _) _

/-- First charge the distinct answers, allowing the original codomain to be infinite. -/
lemma center_copies_range (s : Finset S) {A : Type} (x : E → A) :
    p.center (View.copies s x) =
      w (insert 0 s) * Real.log (Nat.card (Set.range x)) := by
  let keys := View.copies s (id : Set.range x → _)
  have eq : View.copies s x = keys.comap (Set.rangeFactorization x) := by
    apply View.ext
    intro u e f
    change (u ∈ s → x e = x f) ↔ (u ∈ s → Set.rangeFactorization x e = Set.rangeFactorization x f)
    exact imp_congr_right fun _ => ⟨fun h => Subtype.ext h,fun h => congrArg Subtype.val h⟩
  rw [eq,p.center_comap keys _ Set.rangeFactorization_surjective]
  exact p.center_copies (Set.range x) s

include p in
lemma orbWidth (s : Finset S) : 0 ≤ w (insert 0 s) := by
  have nonneg := p.center_nonneg (View.copies s (id : Fin 2 → _))
  rw [p.center_copies,Nat.card_fin] at nonneg
  exact nonneg_of_mul_nonneg_left nonneg (Real.log_pos (by norm_num))

lemma center_copies_le (s : Finset S) (x : E → F) :
    p.center (View.copies s x) ≤ w (insert 0 s) * Real.log (Nat.card F) := by
  rcases isEmpty_or_nonempty E with h|h
  · rw [p.center_isEmpty,← p.center_copies F s]
    exact p.center_nonneg _
  · rw [p.center_copies_range]
    have le : Nat.card (Set.range x) ≤ Nat.card F :=
      Nat.card_le_card_of_injective _ Subtype.val_injective
    have pos : 0 < Nat.card (Set.range x) := Nat.card_pos
    exact mul_le_mul_of_nonneg_left
      (Real.log_le_log (by exact_mod_cast pos) (by exact_mod_cast le)) (p.orbWidth s)

lemma center_copy_le (s : S) (x : E → F) :
    p.center (View.copy s x) ≤ w {0, s} * Real.log (Nat.card F) := by
  rw [← View.copies_singleton]
  exact p.center_copies_le {s} x

/-- An exact same-site statement. No finiteness assumption on the two output alphabets. -/
theorem orbPair {Y A : Type} (s : S) (g : E → Y) (x : E → A) :
    p.center (View.copy s g ⊔ View.copy s x) - p.center (View.copy s g) =
      w {0, s} * (Real.log (Nat.card (Set.range fun e => (g e,x e))) -
                  Real.log (Nat.card (Set.range g))) := by
  have join : View.copy s g ⊔ View.copy s x = View.copy s (fun e => (g e,x e)) := by
    apply View.ext
    intro u e f
    simp only [View.rel_sup,View.rel_copy,Prod.mk.injEq,imp_and]
  rw [join, mul_sub]
  have exactPrice {B : Type} (f : E → B) :
      p.center (View.copy s f) = w {0,s} * Real.log (Nat.card (Set.range f)) := by
    simpa only [View.copies_singleton] using p.center_copies_range {s} f
  rw [exactPrice,exactPrice]

end Price
end OAI.NumberTheory.ExtendedRiemannHypothesis

namespace PrimeOrb.Site
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Tensor
open PrimeOrb.Charge

variable {S E X : Type} {k : ℕ}

/-- The old labels at this site partition the input, and can be kept for the next report. -/
def key (V : View S E) (s : S) := Quotient.mk (V.setoid s)

theorem agree (V : View S E) (s : S) (e f : E) :
    key V s e = key V s f ↔ V.rel s e f :=
  ⟨Quotient.exact, @Quotient.sound E (V.setoid s) e f⟩

theorem recode (V : View S E) (s : S) (x : E → X) (c : E → Fin k) :
    V ⊔ View.copy s c = V ⊔ View.copy s x ↔ Faithful (key V s) x c := by
  constructor
  · intro h e f eq
    have same : (V ⊔ View.copy s c).rel s e f ↔ (V ⊔ View.copy s x).rel s e f := by rw [h]
    have old := (agree V s e f).mp eq
    exact ⟨fun t => (same.mp ⟨old,fun _ => t⟩).2 rfl,
      fun t => (same.mpr ⟨old,fun _ => t⟩).2 rfl⟩
  · intro exactCode
    apply View.ext
    intro t e f
    rw [View.rel_sup,View.rel_sup,View.rel_copy,View.rel_copy]
    constructor
    · rintro ⟨old,new⟩
      refine ⟨old,fun h => ?_⟩
      subst t
      exact (exactCode e f ((agree V s e f).mpr old)).mp (new rfl)
    · rintro ⟨old,new⟩
      refine ⟨old,fun h => ?_⟩
      subst t
      exact (exactCode e f ((agree V s e f).mpr old)).mpr (new rfl)

theorem least_iff [Finite E] (V : View S E) (s : S) (x : E → X) :
    (∃ c : E → Fin k, V ⊔ View.copy s c = V ⊔ View.copy s x) ↔
    ∀ b, Nat.card (answers (key V s) x b) ≤ k := by
  simp only [recode,alphabet]


section Away
variable [Zero S]

/-- An input is represented by the classes it occupies at all nonzero sites. -/
def pattern (V : View S E) (e : E) := fun s : {u : S // u ≠ 0} => key V s.val e

abbrev Records (V : View S E) := Set.range (pattern V)

def record (V : View S E) := Set.rangeFactorization (pattern V)

def representative (V : View S E) (a : Records V) : E := Classical.choose a.property

def reduced (V : View S E) := V.comap (representative V)

theorem agrees_away (V : View S E) (e : E) {s : S} (hs : s ≠ 0) :
    V.rel s (representative V (record V e)) e := by
  apply (agree V s _ _).mp
  have eq : pattern V (representative V (record V e)) = pattern V e :=
    Classical.choose_spec (record V e).property
  exact congrFun eq ⟨s,hs⟩

theorem reduced_center (V : View S E) :
    ((reduced V).comap (record V)).center = V.center := by
  apply View.center_ext
  intro s hs e f
  have left := agrees_away V e hs
  have right := agrees_away V f hs
  exact ⟨fun h => V.trans (V.symm left) (V.trans h right),
    fun h => V.trans left (V.trans h (V.symm right))⟩

variable {K : Type} [Field K] {w : Finset S → ℝ}
  {v : AbsoluteValue K ℝ} (p : Price w v)

theorem reduced_price [Finite E] (V : View S E) :
    p.center V = p.center (reduced V) :=
  p.center_congr (record V) Set.rangeFactorization_surjective (reduced_center V)

/-- Every pair of nonzero-site records occurs. This suffices for exact additivity
even if the original labels contain repetitions or private origin data. -/
theorem add_of_full_records [Finite E] (V W : View S E)
    (full : Function.Surjective fun e => (record V e,record W e)) :
    p.center (V ⊔ W) = p.center V + p.center W := by
  rcases isEmpty_or_nonempty E with h|h
  · simp only [p.center_isEmpty,add_zero]
  · have same : ((reduced V).comap (record V) ⊔ (reduced W).comap (record W)).center =
        (V ⊔ W).center := by
      rw [View.center_sup,reduced_center,reduced_center,View.center_sup]
    have eq := congrArg p.center same.symm
    rw [p.center_center,p.center_center] at eq
    rw [eq,p.orbFull _ _ _ _ full,← reduced_price,← reduced_price]
end Away

variable [Zero S] [DecidableEq S] {K : Type} [Field K]
  {w : Finset S → ℝ} {v : AbsoluteValue K ℝ} (p : Price w v)

theorem incremental [Finite E] (V : View S E) (s : S) (x : E → X)
    (cap : ∀ b, Nat.card (answers (key V s) x b) ≤ k) :
    p.center (V ⊔ View.copy s x) ≤ p.center V + w {0,s} * Real.log k := by
  obtain ⟨c,eq⟩ := (least_iff V s x).mpr cap
  rw [← eq]
  have h := p.center_copy_le s c
  rw [Nat.card_fin] at h
  exact (p.center_sup_le _ _).trans (add_le_add le_rfl h)

/-- With the first coordinate already visible, the added cost of labeling
six points is exactly the price of the second coordinate. -/
theorem six (s : S) :
    let V := View.copy s (Prod.fst : Fin 2 × Fin 3 → Fin 2)
    p.center (V ⊔ View.copy s id) = p.center V + w {0,s} * Real.log 3 := by
  let E := Fin 2 × Fin 3
  let g : E → Fin 2 := Prod.fst
  let pair (e : E) := (g e,e)
  have all : Function.Surjective g := fun a => ⟨(a,0),rfl⟩
  have inj : Function.Injective pair := fun _ _ h => congrArg Prod.snd h
  have a : Nat.card (Set.range g) = 2 := by rw [all.range_eq, Nat.card_univ, Nat.card_fin]
  have b : Nat.card (Set.range pair) = 2 * 3 := by
    rw [Nat.card_congr (Equiv.ofInjective pair inj).symm]
    simp [E]
  have eq := p.orbPair s g id
  change p.center (View.copy s g ⊔ View.copy s id) - p.center (View.copy s g) =
    w {0,s} * (Real.log (Nat.card (Set.range pair)) - Real.log (Nat.card (Set.range g))) at eq
  rw [a,b,Nat.cast_mul,Real.log_mul (by norm_num) (by norm_num)] at eq
  rw [add_sub_cancel_left] at eq
  dsimp
  rw [add_comm]
  exact sub_eq_iff_eq_add.mp (by simpa [g,E] using eq)

#print axioms PrimeOrb.Site.add_of_full_records
#print axioms PrimeOrb.Site.reduced_price
#print axioms PrimeOrb.Site.recode
#print axioms PrimeOrb.Site.least_iff
#print axioms PrimeOrb.Site.incremental
#print axioms PrimeOrb.Site.six
#print axioms OAI.NumberTheory.ExtendedRiemannHypothesis.Price.orbPair
#print axioms OAI.NumberTheory.ExtendedRiemannHypothesis.Price.orbFull
#print axioms OAI.NumberTheory.ExtendedRiemannHypothesis.Price.center_copy_le
#print axioms OAI.NumberTheory.ExtendedRiemannHypothesis.Price.center_sup_le
end PrimeOrb.Site
