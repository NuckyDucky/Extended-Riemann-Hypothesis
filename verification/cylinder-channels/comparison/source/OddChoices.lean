import OddScale

/-!
# Selecting one coordinate from every difference

If all differences are independent together with one marked coordinate,
one can retain the mark and select one endpoint of each difference so the
entire resulting family stays independent. This is a special case of an
independent transversal. The proof constructs each successive choice by
keeping all unprocessed differences in the family.
-/
namespace SuperZeta.OddScale
open Set
noncomputable section
variable {F E : Type*} [Field F] [Field E] [Algebra F E]

private theorem change_one {ι : Type*} [DecidableEq ι] {x : ι → E} {i : ι} {v : E}
    (h : AlgebraicIndependent F x)
    (ht : Transcendental (Algebra.adjoin F (x '' {i}ᶜ)) v) :
    AlgebraicIndependent F (Function.update x i v) := by
  rw [AlgebraicIndependent.iff_transcendental_adjoin_image i]
  constructor
  · have heq : (fun j : {j // j ≠ i} => Function.update x i v j) =
        (fun j : {j // j ≠ i} => x j) := by
      funext j
      exact Function.update_of_ne j.prop _ _
    rw [heq]
    exact (AlgebraicIndependent.iff_transcendental_adjoin_image i |>.mp h).1
  · have heq : (Function.update x i v) '' {i}ᶜ = x '' {i}ᶜ :=
      image_congr fun _ hj => Function.update_of_ne hj _ _
    rw [heq,Function.update_self]
    exact ht

/-- The choices are simultaneous over the countably many pairs.
The selected value is allowed to come from either side at each index. -/
theorem choose_from_differences (z : E) (u v : ℕ → E)
    (h : AlgebraicIndependent F (fun
      | (none : Option ℕ) => z
      | some n => u n - v n)) :
    ∃ y : Option ℕ → E, AlgebraicIndependent F y ∧ y none = z ∧
      ∀ n, y (some n) = u n ∨ y (some n) = v n := by
  classical
  let x : Option ℕ → E := fun
    | none => z
    | some n => u n - v n
  let pick (n : ℕ) (w : Option ℕ → E) :=
    if Transcendental (Algebra.adjoin F (w '' {some n}ᶜ)) (u n) then u n else v n
  let a : ℕ → Option ℕ → E :=
    Nat.rec x (fun n w => Function.update w (some n) (pick n w))
  have step (n : ℕ) : a (n+1) = Function.update (a n) (some n) (pick n (a n)) := rfl
  have inv : ∀ n, AlgebraicIndependent F (a n) ∧
      ∀ k ≥ n, a n (some k) = u k - v k := by
    intro n
    induction n with
    | zero => exact ⟨h,fun _ _ => rfl⟩
    | succ n ih =>
      rw [step]
      constructor
      · apply change_one ih.1
        have ht := (AlgebraicIndependent.iff_transcendental_adjoin_image
          (some n) |>.mp ih.1).2
        rw [ih.2 n le_rfl] at ht
        unfold pick
        split
        · assumption
        · rename_i hn
          have hu : IsAlgebraic (Algebra.adjoin F (a n '' {some n}ᶜ)) (u n) :=
            not_not.mp hn
          exact fun hv => ht (hu.sub hv)
      · intro k hk
        rw [Function.update_of_ne (by simp; omega : some k ≠ some n)]
        exact ih.2 k (by omega)
  let time : Option ℕ → ℕ := fun
    | none => 0
    | some n => n+1
  let y (i : Option ℕ) := a (time i) i
  have stable (i : Option ℕ) (N : ℕ) (hN : time i ≤ N) : a N i = y i := by
    induction N, hN using Nat.le_induction with
    | base => rfl
    | succ n hn ih =>
      have hne : i ≠ some n := by
        rintro rfl
        exact Nat.not_succ_le_self n hn
      rw [step,Function.update_of_ne hne,ih]
  refine ⟨y,?_,rfl,?_⟩
  · refine algebraicIndependent_of_finite_type fun s hs => ?_
    obtain ⟨N,hN⟩ := (hs.image time).bddAbove
    have heq : (fun i : s => y i) = fun i : s => a N i := by
      funext i
      exact (stable i N (hN (mem_image_of_mem time i.prop))).symm
    rw [heq]
    exact (inv N).1.comp (fun i : s => i.val) Subtype.val_injective
  · intro n
    change a (n+1) (some n) = u n ∨ a (n+1) (some n) = v n
    rw [step,Function.update_self]
    unfold pick
    split <;> simp

end
end SuperZeta.OddScale
#print axioms SuperZeta.OddScale.choose_from_differences
