import OrbPorts29

/-! Only distinct-site strands are exposed. A loop is tested inside the
original sum because its two ends always use the same side of a slice. -/
noncomputable section
namespace PrimeOrb.Loops29
open OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch
open OAI.NumberTheory.Transcendence.Tensor.Diagonal.Crossing
open scoped Classical
set_option maxHeartbeats 1600000

variable {N w s C : ℕ} (P : Polygon N w s)

abbrev Nonloop (n : ℕ) := {e : Edge n // e.src ≠ e.tgt}

abbrev Ports := ∀ e : Nonloop N, Label (P.web.d e.val)

def LoopOK (x : Bdy w s) (ω : P.Ω.el) : Prop :=
  ∀ e : Edge N, e.src = e.tgt →
    (P.web.strand e).a (x,ω) = (P.web.strand e).b (x,ω)

def Matches (x : Bdy w s) (ω : P.Ω.el) (r t : Ports P) : Prop :=
  LoopOK P x ω ∧ ∀ e : Nonloop N,
    (P.web.strand e.val).a (x,ω) = r e ∧ (P.web.strand e.val).b (x,ω) = t e

def W (x : Bdy w s) (r t : Ports P) : ℤ :=
  ∑ ω : P.Ω.el, if Matches P x ω r t then P.g (x,ω) else 0

theorem diagonal (x : Bdy w s) : P.eval x = ∑ r : Ports P, W P x r r := by
  unfold Polygon.eval W
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro ω _
  let a : Ports P := fun e => (P.web.strand e.val).a (x,ω)
  have he : Matches P x ω a a ↔ P.web.Ok (x,ω) := by
    constructor
    · intro h e
      by_cases hl : e.src = e.tgt
      · exact h.1 e hl
      · obtain ⟨l,r⟩ := h.2 ⟨e,hl⟩
        exact l.trans r.symm
    · intro h
      exact ⟨fun e _ => h e,fun e => ⟨rfl,(h e.val).symm⟩⟩
  rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ _)]
  · simp only [he]
  · intro r _ hr
    exact ite_eq_right (fun hm => hr (funext fun e => (hm.2 e).1.symm))

/-- No multiplication by the number of loop assignments. -/
theorem bound (h : P.Small C) (x : Bdy w s) (r t : Ports P) :
    |W P x r t| ≤ 2^(2*C*w) :=
  h.sum_bound (fun ω => Matches P x ω r t) x

def mixSrc (S : Slice) (r r' : Ports P) : Ports P :=
  fun e => if S e.val.src then r e else r' e

def mixTgt (S : Slice) (t t' : Ports P) : Ports P :=
  fun e => if S e.val.tgt then t e else t' e

theorem loop_mix (S : Slice) {x y : Bdy w s} {ω η : P.Ω.el}
    (hx : LoopOK P x ω) (hy : LoopOK P y η) :
    LoopOK P ((terminal w s).mix S x y) (P.Ω.mix S ω η) := by
  intro e hl
  let z := (Joint w s P.Ω).mix S (x,ω) (y,η)
  change (P.web.strand e).a z = (P.web.strand e).b z
  unfold z
  rw [(P.web.strand e).la S (x,ω) (y,η), (P.web.strand e).lb S (x,ω) (y,η),
    hx e hl,hy e hl,hl]

theorem matches_mix (S : Slice) {x y : Bdy w s} {ω η : P.Ω.el}
    {r t r' t' : Ports P} (hx : Matches P x ω r t) (hy : Matches P y η r' t') :
    Matches P ((terminal w s).mix S x y) (P.Ω.mix S ω η)
      (mixSrc P S r r') (mixTgt P S t t') := by
  refine ⟨loop_mix P S hx.1 hy.1,?_⟩
  intro e
  let z := (Joint w s P.Ω).mix S (x,ω) (y,η)
  change (P.web.strand e.val).a z = _ ∧ (P.web.strand e.val).b z = _
  unfold z
  rw [(P.web.strand e.val).la S (x,ω) (y,η), (P.web.strand e.val).lb S (x,ω) (y,η),
    (hx.2 e).1,(hx.2 e).2,(hy.2 e).1,(hy.2 e).2]
  exact ⟨rfl,rfl⟩

def boundary : Space :=
  ((terminal w s).prod (Space.family (fun e : Nonloop N => e.val.src)
    (fun e => Label (P.web.d e.val)))).prod
    (Space.family (fun e : Nonloop N => e.val.tgt) (fun e => Label (P.web.d e.val)))

theorem separable : Separable (X := boundary P)
    (fun z => W P z.1.1 z.1.2 z.2) := by
  intro S
  let f : ((boundary P).prod P.Ω).el → ℤ := fun z => P.g (z.1.1.1,z.2)
  let m : ((boundary P).prod P.Ω).el → Prop :=
    fun z => Matches P z.1.1.1 z.2 z.1.1.2 z.1.2
  have hf : SeparableAt (X := (boundary P).prod P.Ω) S f :=
    fun u v => P.sep S (u.1.1.1,u.2) (v.1.1.1,v.2)
  have hm : ∀ u v, m u → m v → m (((boundary P).prod P.Ω).mix S u v) :=
    fun _ _ hu hv => matches_mix P S hu hv
  exact SeparableAt.trace (X := boundary P) (Y := P.Ω) (hf.mask m hm)

theorem rectangle (S : Slice) (x y : Bdy w s) (r t r' t' : Ports P) :
    W P ((terminal w s).mix S x y) (mixSrc P S r r') (mixTgt P S t t') *
      W P ((terminal w s).mix S y x) (mixSrc P S r' r) (mixTgt P S t' t) =
      W P x r t * W P y r' t' :=
  separable P S ((x,r),t) ((y,r'),t')

#print axioms diagonal
#print axioms bound
#print axioms loop_mix
#print axioms matches_mix
#print axioms separable
#print axioms rectangle

end PrimeOrb.Loops29
end
