import LibrarianHelixForward29

/-! Histories are newest first. The policy reads only earlier reported answers.
A shared history cannot fit two traces once its length exceeds 2e+s+1. -/
noncomputable section
namespace FieldTarget.CylinderThesis.Ellipse.Corners.Census.Forward

abbrev History := List (Option ℤ)
abbrev Policy (d : ℕ) := History → Point d
variable {d N m e s : ℕ} {ps : List ℕ}

def lost : History → ℕ
  | [] => 0
  | none :: h => lost h + 1
  | some _ :: h => lost h

def errors (π : Policy d) (f : Trace d) : History → ℕ
  | [] => 0
  | none :: h => errors π f h
  | some r :: h => errors π f h + if f (π h) = r then 0 else 1

def ForwardOnly (π : Policy d) : Prop :=
  ∀ (h : History) (r : Option ℤ) i,
    π h i ≤ π (r::h) i ∧ π (r::h) i ≤ π h i + 1

def Recovers (S : Set (Trace d)) (π : Policy d) (m e s : ℕ) : Prop :=
  ∃ decode : History → Trace d, ∀ h : History, h.length = m → lost h ≤ s →
    ∀ f ∈ S, errors π f h ≤ e → decode h = f

def walk (o : Point d) (step : Point d → ℤ → Point d) : Policy d
  | [] => o
  | none :: h => walk o step h
  | some r :: h => walk o step h + step (walk o step h) r

theorem in_box {π : Policy d} (hf : ForwardOnly π) (h : History) :
    Within (π []) (π h) h.length := by
  induction h with
  | nil => intro i; simp
  | cons r h ih =>
    intro i
    have hstep := hf h r i
    have := ih i
    rw [List.length_cons]
    omega

/-- The extra unit is available only when the next visit separates the traces. -/
theorem history_cost {S : Set (Trace d)} {π : Policy d}
    (stay : ∀ h, π (none::h) = π h)
    (after : ∀ h : History, h.length < m → ∀ f ∈ S,
      Ready S (π (some (f (π h))::h)) f)
    {f g : Trace d} (hf : f ∈ S) (hg : g ∈ S) (ne : f ≠ g)
    (h : History) (hlen : h.length ≤ m) :
    h.length ≤ errors π f h + errors π g h + lost h +
      if f (π h) = g (π h) then 0 else 1 := by
  induction h with
  | nil => exact Nat.zero_le _
  | cons r h ih =>
    rw [List.length_cons] at hlen ⊢
    have short : h.length < m := by omega
    specialize ih short.le
    cases r with
    | none =>
      rw [errors,errors,lost,stay]
      omega
    | some r =>
      rw [errors,errors,lost]
      by_cases a : f (π h) = r
      · have next : f (π (some r::h)) ≠ g (π (some r::h)) := by
          rw [← a]
          exact fun eq => ne (after h short f hf g hg eq)
        rw [if_pos a, if_neg next]
        by_cases b : g (π h) = r
        · rw [if_pos b]
          rw [if_pos (a.trans b.symm)] at ih
          omega
        · rw [if_neg b]
          rw [if_neg (show f (π h) ≠ g (π h) from fun eq => b (eq.symm.trans a))] at ih
          omega
      · rw [if_neg a]
        by_cases b : g (π h) = r
        · have next : f (π (some r::h)) ≠ g (π (some r::h)) := by
            rw [← b]
            exact fun eq => ne (after h short g hg f hf eq.symm).symm
          rw [if_pos b, if_neg next]
          rw [if_neg (show f (π h) ≠ g (π h) from fun eq => a (eq.trans b))] at ih
          omega
        · rw [if_neg b]
          split at ih <;> omega

theorem recover_from_box (hi : independent ps) (hn : 0 < N)
    {o : Point ps.length} (hr : Robust ps N m o) (hm : 2*e+s+2 ≤ m) :
    ∃ π : Policy ps.length, π [] = o ∧ ForwardOnly π ∧
      Recovers (allTraces ps N) π m e s := by
  classical
  choose step small good using next_step hi hn hr
  let π := walk o step
  have forward : ForwardOnly π := by
    intro h r i
    cases r with
    | none => simp [π,walk]
    | some r =>
      change π h i ≤ (π h + step (π h) r) i ∧ (π h + step (π h) r) i ≤ π h i+1
      simp only [Pi.add_apply]
      exact ⟨Nat.le_add_right _ _, Nat.add_le_add_left (small _ _ _) _⟩
  have box (h : History) (hh : h.length ≤ m) : Within o (π h) m := by
    intro i
    have ht : o i ≤ π h i ∧ π h i ≤ o i + h.length := in_box forward h i
    exact ⟨ht.1, ht.2.trans (Nat.add_le_add_left hh _)⟩
  have after (h : History) (hh : h.length < m) (f : Trace ps.length)
      (hf : f ∈ allTraces ps N) :
      Ready (allTraces ps N) (π (some (f (π h))::h)) f := by
    exact good (π h) (f (π h)) (box h hh.le)
      (box (some (f (π h))::h) (by rw [List.length_cons]; omega)) f hf rfl
  let candidates (h : History) := ∃ f ∈ allTraces ps N, errors π f h ≤ e
  let decode : History → Trace ps.length := fun h =>
    if k : candidates h then Classical.choose k else 0
  refine ⟨π,rfl,forward,decode,?_⟩
  intro h len er f hf fe
  have k : candidates h := ⟨f,hf,fe⟩
  dsimp only [decode]
  rw [dif_pos k]
  obtain ⟨hg,ge⟩ := Classical.choose_spec k
  by_contra ne
  have hh := history_cost (π := π) (fun _ => rfl) after hg hf ne h len.le
  split at hh <;> omega

theorem recover (hi : independent ps) (hn : 0 < N) (e s : ℕ) :
    ∃ π : Policy ps.length, ForwardOnly π ∧
      Recovers (allTraces ps N) π (2*e+s+2) e s := by
  obtain ⟨o,ho⟩ := common hi hn (2*e+s+2)
  obtain ⟨π,_,hf,hr⟩ := recover_from_box hi hn ho (e := e) (s := s) le_rfl
  exact ⟨π,hf,hr⟩

#print axioms in_box
#print axioms history_cost
#print axioms recover_from_box
#print axioms recover
end FieldTarget.CylinderThesis.Ellipse.Corners.Census.Forward
end
