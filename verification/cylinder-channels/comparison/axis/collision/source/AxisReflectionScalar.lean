import OAI.NumberTheory.ExtendedRiemannHypothesis.Label.MaskConvexity
import OAI.NumberTheory.ExtendedRiemannHypothesis.Label.Reveal
import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Birth.Ops
import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Digit.Width

/-!
# A scalar splitter with one extra symbol

The two-share comparison using a diagonal and a reveal adapts the price
argument in OpenAI math, Reflection/Fan/Binary, revision
0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
Here the split operates only on Boolean symbols. The nominal alphabet has
L letters, the second uses L+1, independent of the field and the height.
-/
namespace FieldTarget.AxisReflection
open Real OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis Birth
noncomputable section
variable {L : ℕ} [NeZero L]

def code (x : Fin 2) (g : ZMod L) : Fin (L+1) :=
  ⟨g.val+1-x.val,by have := g.val_lt; omega⟩

theorem decode (x : Fin 2) (g : ZMod L) :
    (g.val:ℤ) + (1 - ((code x g).val:ℤ)) = x.val := by
  unfold code
  simp only
  omega

private theorem residue (x : Fin 2) (g : ZMod L) :
    (x.val:ZMod L) - g = 1 - ((code x g).val : ZMod L) := by
  have h := congrArg (fun a : ℤ => (a:ZMod L)) (decode x g)
  simp only [Int.cast_add, Int.cast_sub, Int.cast_one, Int.cast_natCast,
    ZMod.natCast_zmod_val] at h
  exact sub_eq_iff_eq_add.mpr (by rw [add_comm]; exact h.symm)

variable {E : Type} (x : E → Fin 2) (A B : Cell)

private def gate (L : ℕ) [NeZero L] : View Plane (E × ZMod L) :=
  View.copies A.vertices Prod.snd ⊔
    View.copies B.vertices (fun z => code (x z.1) z.2)

private def zeroShares (g : ZMod L) : Shares (Fin 2) (fun _ : Unit => (0 : ZMod L)) where
  base := ()
  part := ![g,-g]
  sum_part := by simp [finsum_eq_sum_of_fintype,Fin.sum_univ_two]

private lemma lower {F : Type} [Field F] [Finite E] [Nonempty E]
    (p : ColdPrice F) (V : View Plane E) (L : ℕ) [NeZero L] :
    (A ⊔ B).width * log L ≤
      p.center (V.comap Prod.fst ⊔ gate x A B L) - p.center V := by
  let s := ![A.vertices,B.vertices]
  let r (e : E) := ((x e).val : ZMod L)
  have diag : View.copies (A ⊔ B).vertices (id : ZMod L → ZMod L) ≤
      ((⊥ : View Plane Unit).read (fun _ => (0 : ZMod L)) s).comap zeroShares := by
    intro a g g' he ha
    rcases Finset.mem_union.mp (A.vertices_sup_subset B ha) with h | h
    · exact he.2.2 0 h
    · exact neg_injective (show -g = -g' from he.2.2 1 h)
  have reduce : V.read r s ≤
      ((V.comap Prod.fst ⊔ gate x A B L).comap (fun z => (z.base,z.part 0))).center := by
    have second (z : Shares (Fin 2) r) :
        z.part 1 = 1 - ((code (x z.base) (z.part 0)).val : ZMod L) := by
      rw [← residue,eq_sub_iff_add_eq,add_comm]
      simpa only [finsum_eq_sum_of_fintype,Fin.sum_univ_two] using z.sum_part
    intro a z z' he
    refine ⟨he.1.1,fun h => congrArg Shares.part (he.2 h),?_⟩
    intro i ha
    fin_cases i
    · exact he.1.2.1 ha
    · change z.part 1 = z'.part 1
      rw [second,second]
      exact congrArg (fun t : Fin (L+1) => 1 - (t.val:ZMod L)) (he.1.2.2 ha)
  calc
    _ = p.center (View.copies (A ⊔ B).vertices (id : ZMod L → ZMod L)) := by
      rw [p.center_copies_width,Cell.hull_vertices,Nat.card_zmod]
    _ ≤ p.baseline (ZMod L) s := (p.center_mono diag).trans (p.center_comap_le ..)
    _ ≤ p.center (V.read r s) - p.center V := sub_nonneg.mp (p.maskCost_nonneg V r s)
    _ ≤ _ := by
      refine sub_le_sub ?_ le_rfl
      refine (p.center_mono reduce).trans ?_
      rw [p.center_center]
      exact p.center_comap_le ..

private lemma upper {F : Type} [Field F] [Finite E] [Nonempty E]
    (p : ColdPrice F) (V : View Plane E) (L : ℕ) [NeZero L]
    (U : Cell) (ha : U ≤ A) (hb : U ≤ B) (hx : V.center.HoldsOn U x) :
    p.center (V.comap Prod.fst ⊔ gate x A B L) - p.center V ≤
      A.width * log L + (B.width - U.width) * log ((L:ℝ)+1) := by
  let W := V.prod (View.copies A.vertices (id : ZMod L → ZMod L))
  have hw : p.center W = p.center V + A.width * log L := by
    rw [p.center_prod,p.center_copies_width,Cell.hull_vertices,Nat.card_zmod]
  have hg : W.center.HoldsOn A Prod.snd :=
    View.holdsOn_vertices_iff.mp (fun a ha =>
      View.Holds.actual fun _ _ hz => hz.1.2 ha)
  have hx' : W.center.HoldsOn U (fun z => x z.1) :=
    hx.pull_center (le_sup_left.trans W.le_center)
  let y (z : E × ZMod L) := code (x z.1) z.2
  have hy : W.center.HoldsOn U y := hx'.map₂ (hg.subset ha) code
  have reveal := p.center_reveal_width W y U B.vertices hy
  rw [Cell.hull_vertices,sup_eq_right.mpr hb,hw,Nat.card_fin,Nat.cast_add,Nat.cast_one] at reveal
  rw [gate,← sup_assoc,sub_le_iff_le_add',← add_assoc]
  exact reveal

/-- Scalar gate with a loss term that records the two geometrical prices separately. -/
theorem scalar (L : ℕ) [NeZero L] (S : State) (U : Cell) (x : S.E → Fin 2)
    (ha : U ≤ A) (hb : U ≤ B) (hx : S.center.HoldsOn U x) :
    Can S (((A.width + B.width - U.width - (A ⊔ B).width) * log L) +
      (B.width-U.width) * (log ((L:ℝ)+1)-log L))
      fun T f (y : T.E → ℤ × ℤ) =>
        (∀ e, (y e).1 + (y e).2 = (x (f e)).val) ∧
        T.center.HoldsOn A (fun e => (y e).1) ∧
        T.center.HoldsOn B (fun e => (y e).2) ∧
        (∀ e, |(y e).1| ≤ L) ∧ ∀ e, |(y e).2| ≤ L := by
  let G := gate x A B L
  have nominal : Nominal (.fresh S G) ((A ⊔ B).width * log L)
      (((A.width + B.width - U.width - (A ⊔ B).width) * log L) +
        (B.width-U.width) * (log ((L:ℝ)+1)-log L)) := by
    apply Nominal.fresh
    intro T f F _ p
    refine ⟨lower (x ∘ f) A B p T.view L,?_⟩
    exact (upper (x ∘ f) A B p T.view L U ha hb (hx.pull f.map)).trans_eq (by ring)
  let a (z : S.E × ZMod L) : ℤ := z.2.val
  let b (z : S.E × ZMod L) : ℤ := 1 - ((code (x z.1) z.2).val:ℤ)
  have holdA : (S.fresh G).center.HoldsOn A a :=
    View.holdsOn_vertices_iff.mp fun _ hv =>
      View.Holds.actual fun _ _ hz =>
        congrArg (fun g : ZMod L => (g.val:ℤ)) (hz.1.2.1 hv)
  have holdB : (S.fresh G).center.HoldsOn B b :=
    View.holdsOn_vertices_iff.mp fun _ hv =>
      View.Holds.actual fun _ _ hz =>
        congrArg (fun t : Fin (L+1) => 1 - (t.val:ℤ)) (hz.1.2.2 hv)
  have hA (z : S.E × ZMod L) : |a z| ≤ L := by
    unfold a
    have := z.2.val_lt
    rw [abs_le]
    omega
  have hB (z : S.E × ZMod L) : |b z| ≤ L := by
    unfold b
    have := NeZero.pos L
    have := (code (x z.1) z.2).isLt
    rw [abs_le]
    omega
  refine ⟨S.fresh G,.fresh S G,⟨Hom.surjective_fresh S G,_,nominal⟩,
    (fun z => (a z,b z)),?_⟩
  intro T f
  exact ⟨fun _ => decode _ _,holdA.pull f.map,holdB.pull f.map,
    fun _ => hA _,fun _ => hB _⟩

end
end FieldTarget.AxisReflection

#print axioms FieldTarget.AxisReflection.decode
#print axioms FieldTarget.AxisReflection.scalar
