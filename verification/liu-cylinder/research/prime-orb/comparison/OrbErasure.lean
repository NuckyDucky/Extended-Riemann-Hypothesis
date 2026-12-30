import OrbEquivalence

/-!
# Sparse errors in an approximate crossing

One legal column per deleted cell forces a short separating test
to vanish there. The same parity argument then sees only good cells.
-/
noncomputable section
namespace PrimeOrb.Erasure
open Finset Filter FieldTarget FieldTarget.CylinderTest FieldTarget.AxisTables
open OAI.NumberTheory.Transcendence.Tensor.Diagonal.Crossing
open scoped Classical
set_option maxHeartbeats 1450000
set_option maxRecDepth 6000

variable {C B D w r : ℕ}

def cell (a : Quad w) : Term w :=
  ⟨0,0,Nat.zero_le _,fun x _ _ => if x=a.1.1 then 1 else 0,
    fun x _ _ => if x=a.1.2 then 1 else 0,fun x _ _ => if x=a.2.1 then 1 else 0,
    fun x _ _ => if x=a.2.2 then 1 else 0,0⟩

theorem signs (a : Quad w) : Binary (cell a) := by
  simp only [Binary,cell]
  refine ⟨?_,?_,?_,?_⟩ <;> intro x i j <;> split <;> norm_num

theorem delta (x a : Quad w) : read (cell a) x = if x = a then 1 else 0 := by
  simp [CylinderTest.read,cell,Term.contract,Prod.ext_iff,mul_ite,ite_and]
  split_ifs <;> rfl

/-- No polynomial cost on erased entries. -/
theorem avoid {ι : Type} [Fintype ι] (tests : Tests C D w) (t : ι → Term w)
    (ht : ∀ i, Binary (t i)) (S : Finset (Quad w))
    (bound : Fintype.card ι + S.card ≤ 2^(w/D)) :
    ∃ f : Quad w → ℤ, (∀ x, |f x| ≤ 2^(C*w)) ∧
      (∀ j, ∑ x, f x * read (t j) x = 0) ∧
      (∀ x ∈ S, f x = 0) ∧ ∑ x, f x * target x ≠ 0 := by
  let I := ι ⊕ ↥S
  let σ := (Fintype.equivFin I).symm
  let u : I → Term w := Sum.elim t (fun a => cell a.val)
  have hu (k : I) : Binary (u k) := by
    cases k with
    | inl j => exact ht j
    | inr a => exact signs _
  have cap : Fintype.card I ≤ 2^(w/D) := by simpa [I] using bound
  obtain ⟨f,box,z,ne⟩ := tests _ (fun j => u (σ j)) cap (fun _ => hu _)
  have kill (a : I) : ∑ x, f x * read (u a) x = 0 := by
    obtain ⟨j,eq⟩ := σ.surjective a
    rw [← eq]
    exact z j
  refine ⟨f,box,fun j => kill (.inl j),?_,ne⟩
  intro x hx
  have h : ∑ y, f y * read (cell x) y = 0 := kill (.inr ⟨x,hx⟩)
  simpa [delta,mul_ite] using h

theorem lift (tests : Tests C D w) (t : Fin r → Term w)
    (ht : ∀ i, (t i).Small B) (S : Finset (Quad w))
    (bound : r * (B*w+1)^4 + S.card ≤ 2^(w/D)) :
    ∃ f : Quad w → ℤ, (∀ x, |f x| ≤ 2^(C*w)) ∧
      (∀ j, ∑ x, f x * read (t j) x = 0) ∧
      (∀ x ∈ S, f x = 0) ∧ ∑ x, f x * target x ≠ 0 := by
  let I := Fin r × Digits.Indices (B*w+1)
  have cap : Fintype.card I + S.card ≤ 2^(w/D) := by
    simpa only [I,Digits.Indices,Fintype.card_prod,Fintype.card_fin,show ∀ s : ℕ,
      s^4 = s*(s*(s*s)) from fun s => by ring] using bound
  obtain ⟨f,box,z,hS,ne⟩ := avoid tests (fun i : I => Digits.piece (t i.1) i.2)
    (fun _ => Digits.binary _ _) S cap
  exact ⟨f,box,fun j => Digits.recover (t j) (ht j) f (fun i => z (j,i)),hS,ne⟩

def good (A : ℕ) (t : Fin r → Term w) (b : Fin r → ℝ) (x : Quad w) : Prop :=
  ∃ z : ℤ, |(target x:ℝ) - ∑ j, b j * (read (t j) x:ℝ) -
    2^(A*w) * (z:ℝ)| ≤ (2^(A*w):ℝ)⁻¹

theorem reject (hw : 0 < w) (t : Fin r → Term w) (b : Fin r → ℝ)
    (S : Finset (Quad w)) (f : Quad w → ℤ) (hf : ∀ x, |f x| ≤ 2^(C*w))
    (hz : ∀ j, ∑ x, f x * read (t j) x = 0) (hS : ∀ x ∈ S, f x = 0)
    (ne : ∑ x, f x * target x ≠ 0) : ¬ ∀ x ∉ S, good (C+4) t b x := by
  intro h
  let W : Option (Fin r) → Quad w → ℤ
    | none => fun x => if x ∈ S then target x else 0
    | some i => fun x => if x ∈ S then 0 else read (t i) x
  let β : Option (Fin r) → ℝ := fun o => Option.elim o 1 b
  apply ne
  apply Parity.sharp hw f hf W β
  · intro j
    cases j with
    | none =>
      apply sum_eq_zero
      intro x _
      by_cases hx : x ∈ S
      · rw [hS x hx,zero_mul]
      · simp [W,hx]
    | some j =>
      rw [← hz j]
      apply sum_congr rfl
      intro x _
      by_cases hx : x ∈ S
      · rw [hS x hx,zero_mul,zero_mul]
      · simp [W,hx]
  · intro x
    rw [Fintype.sum_option]
    by_cases hx : x ∈ S
    · refine ⟨0,?_⟩
      simp [W,β,hx]
    · simpa [W,β,hx,good] using h x hx

theorem no_offer (hw : 0 < w) (tests : Tests C D w)
    (t : Fin r → Term w) (ht : ∀ i, (t i).Small B)
    (S : Finset (Quad w)) (bound : r * (B*w+1)^4 + S.card ≤ 2^(w/D))
    (b : Fin r → ℝ) : ¬ ∀ x ∉ S, good (C+4) t b x := by
  intro h
  obtain ⟨f,hf,hz,hS,ne⟩ := lift tests t ht S bound
  exact reject hw t b S f hf hz hS ne h

def errors (A : ℕ) (t : Fin r → Term w) (b : Fin r → ℝ) : Finset (Quad w) :=
  univ.filter fun x => ¬ good A t b x

theorem hamming (hw : 0 < w) (tests : Tests C D w)
    (t : Fin r → Term w) (ht : ∀ i, (t i).Small B) (b : Fin r → ℝ) :
    2^(w/D) < r * (B*w+1)^4 + (errors (C+4) t b).card := by
  by_contra! h
  apply no_offer hw tests t ht _ h b
  simp [errors]

/-- At each selected width the same exponential cap can be allowed
both for the number of columns and for the number of erasures. -/
theorem robust (sep : Separation) :
    ∃ A E : ℕ, 0 < E ∧ ∀ B : ℕ, ∃ᶠ w : ℕ in atTop,
      ∀ r : ℕ, r ≤ 2^(w/E) → ∀ t : Fin r → Term w, (∀ i, (t i).Small B) →
        ∀ b : Fin r → ℝ, 2^(w/E) < (errors A t b).card := by
  obtain ⟨C,D,hD,h⟩ := sep
  refine ⟨C+4,D+1,by omega,fun B => ?_⟩
  apply (h.and_eventually ((eventually_gt_atTop 0).and (Digits.count hD (B+1)))).mono
  rintro w ⟨ok,hw,cost⟩ r hr t ht b
  have gap : (B*w+1)^4 + 1 ≤ ((B+1)*w+1)^4 :=
    Nat.pow_lt_pow_left (by nlinarith) (by decide)
  by_contra! small
  apply (hamming hw ok t ht b).not_ge
  calc
    _ ≤ 2^(w/(D+1)) * (B*w+1)^4 + 2^(w/(D+1)) :=
      Nat.add_le_add (Nat.mul_le_mul_right _ hr) small
    _ = 2^(w/(D+1)) * ((B*w+1)^4 + 1) := by ring
    _ ≤ _ := (Nat.mul_le_mul_left _ gap).trans cost

end PrimeOrb.Erasure
end
#print axioms PrimeOrb.Erasure.delta
#print axioms PrimeOrb.Erasure.avoid
#print axioms PrimeOrb.Erasure.lift
#print axioms PrimeOrb.Erasure.reject
#print axioms PrimeOrb.Erasure.no_offer
#print axioms PrimeOrb.Erasure.hamming
#print axioms PrimeOrb.Erasure.robust
