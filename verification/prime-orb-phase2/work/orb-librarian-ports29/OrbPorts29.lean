import OAI.NumberTheory.Transcendence.Tensor.Diagonal.PatchPolygon

/-! Expose both strand ends as boundary labels. Closing them along the
diagonal recovers the polygon. No condition on loops or crossings is needed. -/
noncomputable section
namespace PrimeOrb.Port29
open OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch
open OAI.NumberTheory.Transcendence.Tensor.Diagonal.Crossing
open scoped Classical
set_option maxHeartbeats 1400000

variable {N w s C : ℕ} (P : Polygon N w s)

abbrev Ports := ∀ e : Edge N, Label (P.web.d e)

def Matches (x : Bdy w s) (ω : P.Ω.el) (r t : Ports P) : Prop :=
  ∀ e, (P.web.strand e).a (x,ω) = r e ∧ (P.web.strand e).b (x,ω) = t e

def W (x : Bdy w s) (r t : Ports P) : ℤ :=
  ∑ ω : P.Ω.el, if Matches P x ω r t then P.g (x,ω) else 0

theorem diagonal (x : Bdy w s) : P.eval x = ∑ r : Ports P, W P x r r := by
  unfold Polygon.eval W
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro ω _
  let a : Ports P := fun e => (P.web.strand e).a (x,ω)
  have he : Matches P x ω a a ↔ P.web.Ok (x,ω) := by
    constructor
    · exact fun h e => (h e).1.trans (h e).2.symm
    · intro h e
      exact ⟨rfl,(h e).symm⟩
  rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ _)]
  · simp only [he]
  · intro r _ hr
    exact ite_eq_right (fun hm => hr (funext fun e => (hm e).1.symm))

theorem bound (h : P.Small C) (x : Bdy w s) (r t : Ports P) :
    |W P x r t| ≤ 2^(2*C*w) :=
  h.sum_bound (fun ω => Matches P x ω r t) x

def mixSrc (S : Slice) (r r' : Ports P) : Ports P :=
  fun e => if S e.src then r e else r' e

def mixTgt (S : Slice) (t t' : Ports P) : Ports P :=
  fun e => if S e.tgt then t e else t' e

theorem matches_mix (S : Slice) {x y : Bdy w s} {ω η : P.Ω.el}
    {r t r' t' : Ports P} (hx : Matches P x ω r t) (hy : Matches P y η r' t') :
    Matches P ((terminal w s).mix S x y) (P.Ω.mix S ω η)
      (mixSrc P S r r') (mixTgt P S t t') := by
  intro e
  let z := (Joint w s P.Ω).mix S (x,ω) (y,η)
  change (P.web.strand e).a z = _ ∧ (P.web.strand e).b z = _
  unfold z
  rw [(P.web.strand e).la S (x,ω) (y,η), (P.web.strand e).lb S (x,ω) (y,η),
    (hx e).1,(hx e).2,(hy e).1,(hy e).2]
  exact ⟨rfl,rfl⟩

def boundary : Space :=
  ((terminal w s).prod (Space.family (fun e : Edge N => e.src)
    (fun e => Label (P.web.d e)))).prod
    (Space.family (fun e : Edge N => e.tgt) (fun e => Label (P.web.d e)))

/-- Locality of each endpoint makes the simultaneous equality mask
closed under mixing. The original trace theorem then sums out Ω. -/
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
#print axioms matches_mix
#print axioms separable
#print axioms rectangle

end PrimeOrb.Port29
end
