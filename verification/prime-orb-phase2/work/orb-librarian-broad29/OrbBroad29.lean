import OrbFaces29
import OrbBudgetFlex29

/-!
Two-coordinate boundary version of OrbLocal29 and OrbFaces29.
Only the external label width changes from w to 2*w in the local argument.
All ports, masks, polygon widths and weight bounds refer to the original P.
-/
noncomputable section
namespace PrimeOrb.Broad29
open OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch
open OAI.NumberTheory.Transcendence.Tensor.Diagonal.Crossing
open PrimeOrb.Loops29
set_option maxHeartbeats 2400000

variable {w C : ℕ} (P : Polygon 4 w 4)

/-- One terminal and its three incident labels. Sorted nonloops contribute
    at the source in the first family and at the target in the second. -/
abbrev Site (i : Fin 4) :=
  Label (2*w) × (∀ e : Nonloop 4, e.val.src = i.val → Label (P.web.d e.val)) ×
    (∀ e : Nonloop 4, e.val.tgt = i.val → Label (P.web.d e.val))

abbrev Row := ∀ i : Fin 4, Site P i

def readSite (x : Fin 4 → Label (2*w)) (r t : Ports P) : Row P :=
  fun i => (x i, fun e _ => r e, fun e _ => t e)

def sources (z : Row P) : Ports P := fun e => (z e.val.code.1).2.1 e rfl
def targets (z : Row P) : Ports P := fun e => (z e.val.code.2).2.2 e rfl

def splice (S : Slice) (x y : Row P) : Row P :=
  fun i => if S i.val then x i else y i

variable (enc : Fin 4 → Label (2*w) → Msg w)

def input (z : Row P) : Bdy w 4 := fun i => enc i (z i).1

def value (z : Row P) := W P (input P enc z) (sources P z) (targets P z)

theorem value_splice (S : Slice) (x y : Row P) :
    value P enc (splice P S x y) =
      W P ((terminal w 4).mix S (input P enc x) (input P enc y))
        (mixSrc P S (sources P x) (sources P y))
        (mixTgt P S (targets P x) (targets P y)) := by
  unfold value
  congr 1
  · funext i
    change enc i ((if S i.val then x i else y i)).1 =
      if S i.val then enc i (x i).1 else enc i (y i).1
    split <;> rfl
  · funext e
    let i := e.val.code.1
    let read : Site P i → Label (P.web.d e.val) := fun z => z.2.1 e rfl
    change read (if S e.val.src then x i else y i) =
      if S e.val.src then read (x i) else read (y i)
    exact apply_ite read _ _ _
  · funext e
    let i := e.val.code.2
    let read : Site P i → Label (P.web.d e.val) := fun z => z.2.2 e rfl
    change read (if S e.val.tgt then x i else y i) =
      if S e.val.tgt then read (x i) else read (y i)
    exact apply_ite read _ _ _

theorem rectangle (S : Slice) (x y : Row P) :
    value P enc x * value P enc y =
    value P enc (splice P S x y) * value P enc (splice P S y x) := by
  rw [value_splice, value_splice]
  exact (Loops29.rectangle P S (input P enc x) (input P enc y)
    (sources P x) (targets P x) (sources P y) (targets P y)).symm

def pack (a : Site P 0) (b : Site P 1) (c : Site P 2) (d : Site P 3) : Row P :=
  Fin.cases (motive := Site P) a
    (Fin.cases (motive := fun i : Fin 3 => Site P i.succ) b
      (Fin.cases (motive := fun i : Fin 2 => Site P i.succ.succ) c
        (Fin.cases (motive := fun i : Fin 1 => Site P i.succ.succ.succ) d (fun i => i.elim0))))

theorem pack_eta (z : Row P) : pack P (z 0) (z 1) (z 2) (z 3) = z := by
  funext i
  have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases hi with rfl | rfl | rfl | rfl <;> rfl

theorem factors (hp : P.Small C) :
    ∃ (f : Site P 0 → ℤ) (g : Site P 1 → ℤ) (h : Site P 2 → ℤ) (k : Site P 3 → ℤ),
      (∀ (x : Fin 4 → Label (2*w)) (r t : Ports P),
        W P (fun i => enc i (x i)) r t =
          f (readSite P x r t 0) * g (readSite P x r t 1) *
          h (readSite P x r t 2) * k (readSite P x r t 3)) ∧
      (∀ a, |f a| ≤ 2^(2*C*w)) ∧ (∀ b, |g b| ≤ 2^(2*C*w)) ∧
      (∀ c, |h c| ≤ 2^(2*C*w)) ∧ (∀ d, |k d| ≤ 2^(2*C*w)) := by
  let T := fun a b c d => value P enc (pack P a b c d)
  have hb : ∀ a b c d, |T a b c d| ≤ 2^(2*C*w) :=
    fun _ _ _ _ => Loops29.bound P hp _ _ _
  have expand (x y : Row P) : value P enc x * value P enc y =
      T (x 0) (x 1) (x 2) (x 3) * T (y 0) (y 1) (y 2) (y 3) := by
    unfold T
    rw [pack_eta, pack_eta]
  have swap (S : Slice) (a i : Site P 0) (b j : Site P 1)
      (c l : Site P 2) (d m : Site P 3) :=
    (rectangle P enc S (pack P a b c d) (pack P i j l m)).trans
      (expand (splice P S (pack P a b c d) (pack P i j l m))
        (splice P S (pack P i j l m) (pack P a b c d)))
  have ex := GeneralFactors29.four_sites T
    (pow_nonneg (by decide : (0 : ℤ) ≤ 2) (2*C*w)) hb
    (fun a b c d i j l m => swap (fun n => decide (n ≠ 0)) a i b j c l d m)
    (fun a b c d i j l m => swap (fun n => decide (n ≠ 1)) a i b j c l d m)
    (fun a b c d i j l m => swap (fun n => decide (n ≠ 2)) a i b j c l d m)
  obtain ⟨f,g,h,k,he,hs⟩ := ex
  refine ⟨f,g,h,k,?_,hs⟩
  intro x r t
  let z := readSite P x r t
  have e := he (z 0) (z 1) (z 2) (z 3)
  unfold T at e
  rw [pack_eta] at e
  exact e

#print axioms value_splice
#print axioms rectangle
#print axioms pack_eta
#print axioms factors

open PrimeOrb.Web29
open scoped Classical

abbrev Tables := Six29.Faces (2*w) (P.web.d e01) (P.web.d e12) (P.web.d e23)
  (P.web.d e03) (P.web.d e02) (P.web.d e13)

def view (i : Fin 4) (a : Label (2*w)) (p : Six P.web) : Site P i :=
  readSite P (fun _ => a) (unpackNonloop P.web p) (unpackNonloop P.web p) i

theorem incident (i : Fin 4) (a : Label (2*w)) (p q : Six P.web)
    (h : ∀ e : Edge 4, e.src ≠ e.tgt → e.src = i.val ∨ e.tgt = i.val →
      unpack P.web p e = unpack P.web q e) :
    view P i a p = view P i a q := by
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · funext e he
    exact h e.val e.property (.inl he)
  · funext e he
    exact h e.val e.property (.inr he)

private def fill {n : ℕ} : Label n := ⟨0, Nat.two_pow_pos _⟩

def tables (f : Site P 0 → ℤ) (g : Site P 1 → ℤ)
    (h : Site P 2 → ℤ) (k : Site P 3 → ℤ) : Tables P where
  f₀ a i l r := f (view P 0 a (i,fill,fill,l,r,fill))
  f₁ b i j s := g (view P 1 b (i,j,fill,fill,fill,s))
  f₂ c m j r := h (view P 2 c (fill,j,m,fill,r,fill))
  f₃ d m l s := k (view P 3 d (fill,fill,m,l,fill,s))

theorem table_entry (f : Site P 0 → ℤ) (g : Site P 1 → ℤ)
    (h : Site P 2 → ℤ) (k : Site P 3 → ℤ)
    (a b c d : Label (2*w)) (i : Label (P.web.d e01)) (j : Label (P.web.d e12))
    (m : Label (P.web.d e23)) (l : Label (P.web.d e03))
    (r : Label (P.web.d e02)) (s : Label (P.web.d e13)) :
    let p : Six P.web := (i,j,m,l,r,s)
    let F := tables P f g h k
    f (view P 0 a p) * g (view P 1 b p) * h (view P 2 c p) * k (view P 3 d p) =
      F.f₀ a i l r * F.f₁ b i j s * F.f₂ c m j r * F.f₃ d m l s := by
  dsimp only [tables]
  refine congrArg₂ (· * ·) (congrArg₂ (· * ·)
    (congrArg₂ (· * ·) (congrArg f ?_) (congrArg g ?_)) (congrArg h ?_)) (congrArg k ?_)
  all_goals
    apply incident
    intro e hn hi
    rcases classify e with rfl | rfl | rfl | rfl | rfl | rfl | hl
    all_goals first | rfl | exact absurd hi (by decide) | exact (hn hl).elim

theorem faces (enc : Fin 4 → Label (2*w) → Msg w) (hp : P.Small C) :
    ∃ F : Tables P, F.Bounded (2^(2*C*w)) ∧
      ∀ x : Fin 4 → Label (2*w), P.eval (fun i => enc i (x i)) =
        ∑ r, ∑ s, F.slice r s (x 0) (x 1) (x 2) (x 3) := by
  obtain ⟨f,g,h,k,he,hf,hg,hh,hk⟩ := factors P enc hp
  refine ⟨tables P f g h k, ⟨fun _ _ _ _ => hf _, fun _ _ _ _ => hg _,
    fun _ _ _ _ => hh _, fun _ _ _ _ => hk _⟩, ?_⟩
  intro x
  rw [Trace29.trace, ← Equiv.sum_comp (Faces29.reorder P) (Trace29.entry P (fun i => enc i (x i)))]
  simp only [Faces29.Ordered, Fintype.sum_prod_type, Six29.Faces.slice]
  apply Finset.sum_congr rfl
  intro r _
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro m _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro l _
  unfold Trace29.entry
  rw [he x]
  exact table_entry P f g h k (x 0) (x 1) (x 2) (x 3) i j m l r s

#print axioms incident
#print axioms table_entry
#print axioms faces

/-- No loss of either w-bit message field, even at w = 0. -/
def code (w : ℕ) : Msg w ≃ Label (2*w) :=
  Fintype.equivOfCardEq (by
    simp only [Msg, Label, Fintype.card_prod, Fintype.card_fin, ← pow_add, two_mul])

def injectMsg (w : ℕ) : Msg w ↪ Label (32*w) :=
  (code w).toEmbedding.trans (BudgetFlex29.widen (by omega : 2*w ≤ 32*w))

/-- The enlarged term width comes from the actual Small.load bound.
All four original messages are passed to the same fixed local injection. -/
theorem broad {k : ℕ} (hp : P.Small C) (nc : Noncrossing (P.web.Fat k)) :
    let d := min (P.web.d e02) (P.web.d e13)
    ∃ h : ℕ, h ≤ 1 ∧ d+h ≤ k ∧ Fintype.card (Label d × Label h) ≤ 2^k ∧
      ∃ T : Label d × Label h → Term (32*w),
        (∀ o, Six29.Height (T o) (2^(2*C*w))) ∧
        ∀ x : Bdy w 4, P.eval x =
          ∑ o, (T o).contract (injectMsg w (x 0)) (injectMsg w (x 1))
            (injectMsg w (x 2)) (injectMsg w (x 3)) := by
  obtain ⟨F,hF,heq⟩ := faces P (fun _ => (code w).symm) hp
  obtain ⟨h₀,h₂,h₁,h₃,hs⟩ := Trace29.small_routing_inputs P hp nc
  obtain ⟨h,hh,hk,hcard,T,ht,hout⟩ := BudgetFlex29.increased F
    (by omega : 2*w ≤ 32*w) h₀ h₂ h₁ h₃ hs
    (pow_nonneg (by decide : (0 : ℤ) ≤ 2) _) hF
  refine ⟨h,hh,hk,hcard,T,ht,?_⟩
  intro x
  have hx := heq (fun i => code w (x i))
  simp only [Equiv.symm_apply_apply] at hx
  exact hx.trans (hout (code w (x 0)) (code w (x 1)) (code w (x 2)) (code w (x 3)))

#print axioms broad
end PrimeOrb.Broad29
end
