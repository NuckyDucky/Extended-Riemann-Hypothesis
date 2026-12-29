import LibrarianHelixShort29
import Mathlib.Tactic.Ring

/-! A lower bound on the largest exponent using a small multiset of genuine trace pairs. -/
namespace FieldTarget.CylinderThesis.Ellipse.Corners.Census.Faults29
open Finset

def productFast : (n : ℕ) → (Fin n → ℕ) → ℕ
  | 0, _ => 1
  | n+1, f => f 0 * productFast n (fun i => f i.succ)

theorem productFast_eq (n : ℕ) (f : Fin n → ℕ) : productFast n f = weight f := by
  unfold weight
  induction n with
  | zero => simp [productFast]
  | succ n ih => rw [productFast,Fin.prod_univ_succ,ih]

structure Sample (d : ℕ) where
  x : Fin d → ℕ
  b : ℕ
  c : ℕ
  first : Bool

variable {d t q K b : ℕ} {ps : List ℕ}

def valid (r : Sample d) := productFast d r.x * r.b * r.c = 6
instance (r : Sample d) : Decidable (valid r) := by unfold valid; infer_instance

def reading (r : Sample d) (j : Fin d → ℕ) : ℤ :=
  let w := productFast d (r.x + j)
  2 * (r.b:ℤ) * r.c * w + (if r.first then (2:ℤ) else -1) * (chi w * (2 * (r.b:ℤ) * chi r.c))

noncomputable def traceOf (r : Sample d) : Trace d := fun j =>
  let z := draw 6 (r.x,2*(r.b:ℤ)*chi r.c) j
  if r.first then z.1 else z.2

theorem actual_trace (hi : independent ps) (r : Sample ps.length) (hv : valid r) :
    traceOf r ∈ allTraces ps 6 ∧ ∀ j, 3*traceOf r j = reading r j := by
  unfold valid at hv
  rw [productFast_eq] at hv
  let m : Mark ps.length := (r.x,2*(r.b:ℤ)*chi r.c)
  have hm : m ∈ marks ps.length 6 := ⟨r.b,r.c,hv,rfl⟩
  have hg : draw 6 m ∈ grids ps 6 := by
    rw [grids_image hi (by decide)]
    exact ⟨m,hm,rfl⟩
  obtain ⟨a,_,he⟩ := height_scale hi (by decide) hm
  have hw : 0 < weight r.x := by
    exact Nat.pos_of_mul_pos_right (Nat.pos_of_mul_pos_right
      (show 0 < weight r.x * r.b * r.c by rw [hv]; decide))
  have ha : a = 2*(r.b:ℤ)*r.c := by
    apply mul_right_cancel₀ (show (weight r.x : ℤ) ≠ 0 by exact_mod_cast hw.ne')
    have h₀ := (he 0).symm.trans (start_mass hi (by decide) hm)
    rw [add_zero] at h₀
    have hc : (weight r.x : ℤ)*r.b*r.c = 6 := by exact_mod_cast hv
    calc
      _ = 2*(6:ℤ) := h₀
      _ = _ := by rw [← hc]; ring
  subst a
  let f : Trace ps.length := fun j => if r.first then (draw 6 m j).1 else (draw 6 m j).2
  change f ∈ allTraces ps 6 ∧ ∀ j, 3*f j = reading r j
  refine ⟨?_,?_⟩
  · by_cases ht : r.first = true
    · exact Or.inl ⟨_,hg,by funext j; simp [f,ht]⟩
    · exact Or.inr ⟨_,hg,by funext j; simp [f,ht]⟩
  intro j
  have hd := (read_shift hi (by decide) hm j).2
  calc
    _ = pairMass (draw 6 m j) + (if r.first then 2 else -1)*pairDiff (draw 6 m j) := by
      unfold f pairMass pairDiff
      split <;> ring
    _ = _ := by rw [he,hd]; simp only [reading,productFast_eq,m]

theorem actual (hi : independent ps) (r : Sample ps.length) (hv : valid r) :
    ∃ f ∈ allTraces ps 6, ∀ j, 3*f j = reading r j :=
  ⟨traceOf r,actual_trace hi r hv⟩

theorem complete_trace (hi : independent ps) {f : Trace ps.length} (hf : f ∈ allTraces ps 6) :
    ∃ r : Sample ps.length, valid r ∧ ∀ j, 3*f j = reading r j := by
  have rep : ∃ g ∈ grids ps 6, ∃ a : Bool, f = fun j => if a then (g j).1 else (g j).2 := by
    rcases hf with ⟨g,hg,rfl⟩|⟨g,hg,rfl⟩
    · exact ⟨g,hg,true,rfl⟩
    · exact ⟨g,hg,false,rfl⟩
  obtain ⟨g,hg,a,rfl⟩ := rep
  rw [grids_image hi (by decide)] at hg
  obtain ⟨⟨x,u⟩,hm,rfl⟩ := hg
  obtain ⟨b,c,hbc,hu⟩ := hm
  change u = 2*(b:ℤ)*chi c at hu
  subst u
  let r : Sample ps.length := ⟨x,b,c,a⟩
  have hv : valid r := by unfold valid; rw [productFast_eq]; exact hbc
  exact ⟨r,hv,(actual_trace hi r hv).2⟩

structure TestPair (d : ℕ) where
  left : Sample d
  right : Sample d
  witness : Fin d → ℕ

def validPair (u : TestPair d) := valid u.left ∧ valid u.right ∧
  reading u.left u.witness ≠ reading u.right u.witness
instance (u : TestPair d) : Decidable (validPair u) := by unfold validPair; infer_instance

def charge (U : Fin t → TestPair d) (j : Fin d → ℕ) :=
  tally t fun i => if reading (U i).left j ≠ reading (U i).right j then 1 else 0

def Budget (d t K b : ℕ) : Prop := ∃ U : Fin t → TestPair d,
  (∀ i, validPair (U i)) ∧ (∀ j : Fin d → ℕ, (∀ i, j i ≤ K) → charge U j ≤ b)

theorem cost_bound (hi : independent ps) {p : Fin 12 → Fin ps.length → ℕ}
    (h : Distance ps 6 q p) (hp : ∀ l i, p l i ≤ K)
    (budget : Budget ps.length t K b) : t*q ≤ 12*b := by
  obtain ⟨U,hv,hc⟩ := budget
  have hl (i : Fin t) :
      q ≤ ∑ l, if reading (U i).left (p l) ≠ reading (U i).right (p l) then 1 else 0 := by
    obtain ⟨f,hf,ef⟩ := actual hi _ (hv i).1
    obtain ⟨g,hg,eg⟩ := actual hi _ (hv i).2.1
    have hn : f ≠ g := by
      intro he
      apply (hv i).2.2
      rw [← ef,← eg,he]
    rw [← card_filter]
    refine ((distance_card.mp h) f hf g hg hn).trans (card_le_card ?_)
    intro l hm
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rw [← ef,← eg]
    exact fun he => (mem_filter.mp hm).2 (mul_left_cancel₀ (by decide : (3:ℤ) ≠ 0) he)
  have hh := sum_le_sum (s:=univ) (fun i _ => hl i)
  rw [sum_comm] at hh
  have hu : ∑ l, charge U (p l) ≤ ∑ _l : Fin 12, b :=
    sum_le_sum fun l _ => hc _ (hp l)
  simp only [charge,tally_eq] at hu
  simpa using hh.trans hu

#print axioms productFast_eq
#print axioms actual
#print axioms complete_trace
#print axioms cost_bound
end FieldTarget.CylinderThesis.Ellipse.Corners.Census.Faults29
