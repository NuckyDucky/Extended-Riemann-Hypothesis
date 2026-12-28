import OrbTile

/-!
# Erasing adjacent rows of the four-site cylinder

Partition the first alphabet into k equal parts. One part meets
at most half the second alphabet among the missing rows.
All opposite letters use the same two surviving alphabets.
-/
noncomputable section
namespace PrimeOrb.Rows
open Finset FieldTarget FieldTarget.CylinderTest FieldTarget.AxisTables
open OAI.NumberTheory.Transcendence.Tensor.Diagonal.Crossing
open scoped Classical
set_option maxHeartbeats 1500000
set_option maxRecDepth 6000

variable {C B D w k n r : ℕ}

theorem clean (eq : 2^w = k*n) (S : Finset (Pair w)) (small : 2*S.card ≤ k*2^w) :
    ∃ A F : Finset (Label w), 2^w ≤ k*A.card ∧ 2^w ≤ 2*F.card ∧
      ∀ x ∈ S, ¬ (x.1 ∈ A ∧ x.2 ∈ F) := by
  have hk : 0 < k := Nat.pos_of_mul_pos_right (eq ▸ (show 0 < (2:ℕ)^w by positivity) : 0 < k*n)
  let : NeZero k := ⟨hk.ne'⟩
  let e : Label w ≃ Fin k × Fin n := Fintype.equivOfCardEq (by simpa [Label] using eq)
  let c (x : Pair w) := (e x.1).1
  let rows (i) := S.filter (fun x => c x = i)
  have total : S.card = ∑ i, (rows i).card :=
    Finset.card_eq_sum_card_fiberwise (f := c) (fun _ _ => mem_univ _)
  have good : ∃ i, 2 * (rows i).card ≤ 2^w := by
    by_contra! bad
    have h : ∑ _i : Fin k, (2:ℕ)^w < ∑ i, 2*(rows i).card :=
      sum_lt_sum_of_nonempty univ_nonempty (fun i _ => bad i)
    rw [← mul_sum,← total,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at h
    exact h.not_ge small
  obtain ⟨i,hi⟩ := good
  let g (j : Fin n) := e.symm (i,j)
  let A := univ.image g
  let ban := (rows i).image Prod.snd
  have ca : A.card = n := by
    have ig : Function.Injective g := by
      intro x y h
      exact congrArg Prod.snd (e.symm.injective h)
    rw [show A = univ.image g from rfl,card_image_of_injective _ ig,card_univ,Fintype.card_fin]
  refine ⟨A,banᶜ,by rw [ca,← eq],?_,?_⟩
  · have p : ban.card ≤ (rows i).card := card_image_le
    rw [Finset.card_compl, show Fintype.card (Label w) = 2^w by simp [Label]]
    omega
  · rintro x hx ⟨ha,hb⟩
    obtain ⟨j,_,he⟩ := mem_image.mp ha
    have hr : x ∈ rows i := mem_filter.mpr ⟨hx,by simp [c,← he,g]⟩
    exact (mem_compl.mp hb) (mem_image_of_mem Prod.snd hr)

theorem survive (tests : Tests C D w) (eq : 2^w = k*n)
    (S : Finset (Pair w)) (small : 2*S.card ≤ k*2^w)
    (t : Fin r → Term w) (ht : ∀ j, (t j).Small B)
    (bound : r * (B*w+1)^4 * (k*2) ≤ 2^(w/D)) :
    ∃ f : Quad w → ℤ, (∀ x, |f x| ≤ 2^(C*w)) ∧
      (∀ j, ∑ x, f x * read (t j) x = 0) ∧
      (∀ x : Quad w, x.1 ∈ S ∨ x.2 ∈ S → f x = 0) ∧ ∑ x, f x * target x ≠ 0 := by
  obtain ⟨A,F,ha,hb,away⟩ := clean eq S small
  let I := Fin r × Digits.Indices (B*w+1)
  have cap : Fintype.card I * (k*2) ≤ 2^(w/D) := by
    simpa only [I,Digits.Indices,Fintype.card_prod,Fintype.card_fin,show ∀ s : ℕ,
      s^4 = s*(s*(s*s)) from fun s => by ring] using bound
  obtain ⟨f,box,z,off,ne⟩ := Tile.rectangle tests A F ha hb
    (fun i : I => Digits.piece (t i.1) i.2) (fun _ => Digits.binary _ _) cap
  refine ⟨f,box,fun j => Digits.recover (t j) (ht j) f (fun i => z (j,i)),?_,ne⟩
  intro x hx
  apply off
  rintro ⟨u,v,y,z'⟩
  exact hx.elim (fun e => away _ e ⟨u,v⟩) (fun e => away _ e ⟨y,z'⟩)

/-- The same erasure set may simultaneously remove rows and columns. -/
theorem many (hw : 0 < w) (tests : Tests C D w) (eq : 2^w = k*n)
    (t : Fin r → Term w) (ht : ∀ j, (t j).Small B)
    (bound : r * (B*w+1)^4 * (k*2) ≤ 2^(w/D))
    (b : Fin r → ℝ) (S : Finset (Pair w))
    (cover : ∀ x ∈ Erasure.errors (C+4) t b, x.1 ∈ S ∨ x.2 ∈ S) :
    k*2^w < 2*S.card := by
  by_contra! h
  obtain ⟨f,hf,z,o,ne⟩ := survive tests eq S h t ht bound
  refine Erasure.reject hw t b (Erasure.errors (C+4) t b) f hf z
    (fun x hx => o x (cover x hx)) ne ?_
  simp [Erasure.errors]

theorem first (hw : 0 < w) (tests : Tests C D w) (eq : 2^w = k*n)
    (t : Fin r → Term w) (ht : ∀ j, (t j).Small B)
    (bound : r * (B*w+1)^4 * (k*2) ≤ 2^(w/D)) (b : Fin r → ℝ) :
    k*2^w < 2*((Erasure.errors (C+4) t b).image Prod.fst).card :=
  many hw tests eq t ht bound b _ (fun _ hx => Or.inl (mem_image_of_mem Prod.fst hx))

end PrimeOrb.Rows
end
#print axioms PrimeOrb.Rows.clean
#print axioms PrimeOrb.Rows.survive
#print axioms PrimeOrb.Rows.many
#print axioms PrimeOrb.Rows.first
