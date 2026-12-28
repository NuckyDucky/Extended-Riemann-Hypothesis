import OrbJet
import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Sector.Law
import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Bose.Split
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.View.Pure

/-!
## A local degree transform and a zero-weight face

The tap that sees the affine mixture creates two degrees at its own site.
One will be paired with the original row, the other marks the requested
answer. No site knows the node when applying the polynomial map.
-/
namespace OrbArithmetic
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.ExtendedRiemannHypothesis.Graded
open OAI.NumberTheory.Transcendence.Tensor
open scoped Classical
noncomputable section
set_option linter.concreteInstances false
variable {F L Y I : Type} [Field F] [Finite L] [Finite Y] [Finite I]
variable {v : AbsoluteValue F ℝ} (p : PlanePrice v) (hp : ∀ x, v x ≤ 1)
variable [Graded.Law]

def extend (B : Graded F L Y I) (V : View Plane L) (s : Plane)
    (c : L → Deg Y I → ℕ → F) : Graded F L Y (I ⊕ Unit) where
  label := V
  row := B.row
  tap := Sum.elim B.tap (fun _ => s)
  score := B.score.comp ((AddMonoidHom.fst _ _).comp splitTap.toAddMonoidHom)
  coeff l d := c l (splitTap d).1 (splitTap d).2

omit [Field F] [Finite L] [Graded.Law] in
lemma rel_old {B : Graded F L Y I} {V : View Plane L} {s : Plane}
    {c : L → Deg Y I → ℕ → F} {u : Plane} {d e}
    (h : (extend B V s c).degreeView.rel u d e) :
    B.degreeView.rel u (splitTap d).1 (splitTap e).1 :=
  ⟨h.1, fun i => h.2 (.inl i)⟩

include hp in
lemma release (B : Graded F L Y I) (V : View Plane L) (s : Plane) (g : L → ℕ)
    (hl : B.label = V ⊔ View.copy s g) :
    B.pressure p ≤ (extend B V s (fun l d j => if g l = j then B.coeff l d else 0)).pressure p := by
  let A := extend B V s (fun l d j => if g l = j then B.coeff l d else 0)
  let U (d : Deg Y (I ⊕ Unit)) (e : Deg Y I) (j : ℕ) : F :=
    if splitTap d = (e,j) then 1 else 0
  have eq (d : Deg Y (I ⊕ Unit)) (e : Deg Y I) (j : ℕ) (h : U d e j ≠ 0) :
      splitTap d = (e,j) := by by_contra hh; simp [U,hh] at h
  suffices B.pressure p ≤ A.pressure p + (↑(0 : ℝ) : EReal) by simpa using this
  refine (Graded.Law.press p).kernel_copy A B (RingHom.id F) hp id V.center
    (fun _ _ _ h => h) s g ?_ (fun _ => U) ?_ ?_ ?_ ?_
  · rw [hl]
    exact fun _ _ _ h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩
  · let W := A.label.center.prod (A.degreeView.prod (B.degreeView.prod (View.atom s ℕ)))
    have he : W.Pure (fun x => if (splitTap x.2.1).1 = x.2.2.1 then (1 : F) else 0) :=
      View.pure_eq B.degreeView_separates (fun _ _ _ h => rel_old h.2.1)
        (fun _ _ _ h => h.2.2.1)
    have hj : W.Has s (fun x => if (splitTap x.2.1).2 = x.2.2.2 then (1 : F) else 0) := by
      intro x y h
      exact congrArg₂ (fun i j : ℕ => if i = j then (1 : F) else 0)
        (h.2.1.2 (.inr ()) rfl) (h.2.2.2 rfl)
    refine (he.mul hj.pure).congr fun x => ?_
    simp only [U, Prod.ext_iff, ite_and, ite_mul, one_mul, zero_mul]
  · intro l e j
    refine (Set.finite_singleton (splitTap.symm (e,j))).subset fun d h => ?_
    exact (splitTap.eq_symm_apply).mpr (eq d e j (right_ne_zero_of_mul h))
  · intro l e j
    symm
    rw [finsum_eq_single _ (⟨l,rfl⟩ : {l' // id l' = l})
      (fun k hk => (hk (Subtype.ext k.property)).elim)]
    rw [finsum_eq_single _ (splitTap.symm (e,j)) (fun d hd => ?_)]
    · simp [A, extend, U, -splitTap_new]
    · simp [U, mt splitTap.eq_symm_apply.mpr hd]
  · intro l d e j h
    have he := congrArg Prod.fst (eq d e j (right_ne_zero_of_mul h))
    change B.score e ≤ B.score (splitTap d).1 + 0
    rw [he,add_zero]

variable (A B : Graded F L Y (I ⊕ Unit)) (z : L → F) (S : Finset F)
    (f : F → ℕ) (C : L → Deg Y I → F) (r : Deg Y I →+ ℕ)

abbrev Mark (Y I : Type) := Deg Y ((I ⊕ Unit) ⊕ Unit)

def changed : Graded F L Y ((I ⊕ Unit) ⊕ Unit) :=
  extend B A.label (A.tap (.inr ())) (fun l e j =>
    C l (splitTap e).1 * ((jet S f j (splitTap e).2).comp
      (Polynomial.C (z l) - Polynomial.X)).coeff (r (splitTap e).1))

private def rest (e : Mark Y I) := (splitTap (splitTap e).1).1
private def order (e : Mark Y I) := (splitTap (splitTap e).1).2
private def pol (e : Mark Y I) := jet S f (splitTap e).2 (order e)

include hp in
lemma change_degree (hr : B.row = A.row) (ht : B.tap = A.tap)
    (hc : ∀ l i k, A.coeff l (splitTap.symm (i,k)) =
      C l i * ((Polynomial.C (z l) - Polynomial.X)^k).coeff (r i))
    {η : ℝ} (hs : ∀ i k d, k ≤ S.card * (d+1) →
      B.score (splitTap.symm (i,d)) ≤ A.score (splitTap.symm (i,k)) + η) :
    (changed A B z S f C r).pressure p ≤ A.pressure p + η := by
  let D := changed A B z S f C r
  let U (d : Deg Y (I ⊕ Unit)) (e : Mark Y I) : F :=
    if (splitTap d).1 = rest e then (pol S f e).coeff (splitTap d).2 else 0
  have hu (d e) (h : U d e ≠ 0) : (splitTap d).1 = rest e ∧
      (splitTap d).2 ≤ (pol S f e).natDegree := by
    unfold U at h
    split at h
    · exact ⟨‹_›, Polynomial.le_natDegree_of_ne_zero h⟩
    · contradiction
  let ix (e : Mark Y I) (k : ℕ) := splitTap.symm (rest e,k)
  have hi (e : Mark Y I) : Function.Injective (ix e) :=
    fun _ _ h => congrArg Prod.snd (splitTap.symm.injective h)
  have hf (l e) : Function.support (fun d => A.coeff l d * U d e) ⊆
      (Finset.range ((pol S f e).natDegree + 1)).image (ix e) := by
    intro d h
    obtain ⟨he,hn⟩ := hu d e (right_ne_zero_of_mul h)
    refine Finset.mem_image.mpr ⟨_,Finset.mem_range.mpr (Nat.lt_succ_of_le hn),?_⟩
    simp [ix, ← he, -splitTap_new]
  refine (Graded.Law.press p).kernel A D (RingHom.id F) hp (fun _ => U)
    le_rfl ?_ (fun l e => (Finset.finite_toSet _).subset (hf l e)) ?_ ?_
  · let W := A.label.center.prod (A.degreeView.prod D.degreeView)
    let R : Graded F L Y I :=
      ⟨A.label,A.row,(fun i => A.tap (.inl i)),0,fun _ _ => 0⟩
    have he : W.Pure (fun x => if (splitTap x.2.1).1 = rest x.2.2 then (1 : F) else 0) := by
      refine View.pure_eq R.degreeView_separates
        (fun _ _ _ h => ⟨h.2.1.1,fun i => h.2.1.2 (.inl i)⟩) ?_
      intro u x y h
      exact ⟨fun i hi => h.2.2.1 i (show u = B.row i by rw [hr]; exact hi),
        fun i hi => h.2.2.2 (.inl (.inl i)) (show u = B.tap (.inl i) by rw [ht]; exact hi)⟩
    have hj : W.Has (A.tap (.inr ())) (fun x =>
        (pol S f x.2.2).coeff (splitTap x.2.1).2) := by
      intro x y h
      have hg := h.2.2.2 (.inl (.inr ())) (show A.tap (.inr ()) = B.tap (.inr ()) by rw [ht])
      exact congrArg₂ (fun (x : _root_.Polynomial F) k => x.coeff k)
        (congrArg₂ (jet S f) (h.2.2.2 (.inr ()) rfl) hg) (h.2.1.2 (.inr ()) rfl)
    refine (he.mul hj.pure).congr fun _ => ?_
    simp only [U,ite_mul,one_mul,zero_mul]
  · intro l e
    change C l (rest e) * ((pol S f e).comp (Polynomial.C (z l) - Polynomial.X)).coeff
      (r (rest e)) = ∑ᶠ d, A.coeff l d * U d e
    rw [finsum_eq_sum_of_support_subset _ (hf l e),Finset.sum_image (hi e).injOn,
      translate_coeff,Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [U,ix,hc,mul_assoc, -splitTap_new]
  · intro l d e h
    obtain ⟨he,hn⟩ := hu d e (right_ne_zero_of_mul h)
    have hh := hs (rest e) (splitTap d).2 (order e)
      (hn.trans (degree_jet S f _ _))
    change B.score (splitTap e).1 ≤ _
    unfold rest order at *
    rw [Prod.mk.eta,AddEquiv.symm_apply_apply,← he,Prod.mk.eta,AddEquiv.symm_apply_apply] at hh
    exact hh

def weight (r : Deg Y I →+ ℕ) : Mark Y I →+ ℝ where
  toFun e := (r (rest e) : ℝ) - order e
  map_zero' := by simp [rest,order]
  map_add' e e' := by simp [rest,order]; ring

include hp in
theorem read_face (hz : ∀ l, z l ∈ S)
    (hl : B.label = A.label ⊔ View.copy (A.tap (.inr ())) (f ∘ z))
    (hr : B.row = A.row) (ht : B.tap = A.tap)
    (hc : ∀ l i k, A.coeff l (splitTap.symm (i,k)) =
      C l i * ((Polynomial.C (z l) - Polynomial.X)^k).coeff (r i))
    (hb : ∀ l i k, B.coeff l (splitTap.symm (i,k)) = if r i = k then C l i else 0)
    {η : ℝ} (hs : ∀ i k d, k ≤ S.card * (d+1) →
      B.score (splitTap.symm (i,d)) ≤ A.score (splitTap.symm (i,k)) + η) :
    B.pressure p ≤ A.pressure p + η := by
  let D := changed A B z S f C r
  have zero (l e) (h : r (rest e) ≤ order e) :
      D.coeff l e = C l (rest e) * (if f (z l) = (splitTap e).2 ∧
        r (rest e) = order e then 1 else 0) :=
    congrArg (C l (rest e) * ·) (jet_read (hz l) f _ _ _ h)
  have hn (l e) (h : D.coeff l e ≠ 0) : 0 ≤ weight r e := by
    change 0 ≤ (r (rest e) : ℝ) - order e
    apply sub_nonneg.mpr
    by_contra! hf
    have hlt : r (rest e) < order e := by exact_mod_cast hf
    simp [zero l e hlt.le, hlt.ne] at h
  have hcut := (Graded.Law.press p).face D (weight r) hn
  refine le_trans (release p hp B A.label _ _ hl) (le_trans ?_
    (change_degree p hp A B z S f C r hr ht hc hs))
  convert hcut using 2
  refine Graded.ext rfl rfl rfl rfl (funext fun l => funext fun e => ?_)
  change (if f (z l) = (splitTap e).2 then B.coeff l (splitTap e).1 else 0) =
    if weight r e = 0 then D.coeff l e else 0
  have hw : weight r e = 0 ↔ r (rest e) = order e := by
    change (↑(r (rest e)) : ℝ) - order e = 0 ↔ _
    rw [sub_eq_zero,Nat.cast_inj]
  have he := hb l (rest e) (order e)
  rw [show splitTap.symm (rest e,order e) = (splitTap e).1 from
    splitTap.symm_apply_apply _] at he
  rw [he]
  by_cases h : r (rest e) = order e
  · simp [hw,h,zero l e h.le]
  · simp [hw,h]

#print axioms read_face
end
end OrbArithmetic

