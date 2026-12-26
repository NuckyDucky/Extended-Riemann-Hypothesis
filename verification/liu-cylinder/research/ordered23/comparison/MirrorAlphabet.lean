import MirrorLimit
/- Finite consequence of the exact threshold in OpenAI math
Resonance/Secant/Spec. Missing one hidden digit already costs too much. -/
noncomputable section
namespace Mirror23
set_option maxRecDepth 8192
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
open OAI.NumberTheory.Transcendence.Tensor
open Real MeasureTheory
open scoped Classical RealInnerProductSpace

variable {q n : ℕ} [Fact q.Prime] {p : Params q} {E : Type} [Finite E] [Nonempty E]
    {V : View Plane E} (s : Setup p V n (ZMod q)) (J : ColdPrice (ZMod q))

omit [Fact q.Prime] in
lemma strict_gap (p : Params q) {m : ℕ} (hm : 0 < m) (h : m < q) :
    10 / p.B^110 < log q - log m := by
  have a : (0:ℝ) < m := by exact_mod_cast hm
  have b : (m:ℝ) + 1 ≤ q := by exact_mod_cast h
  have d : (0:ℝ) < q := by linarith
  have z := log_le_sub_one_of_pos (div_pos a d)
  rw [log_div a.ne' d.ne'] at z
  have f : (m:ℝ) / q + 1/q ≤ 1 := by
    rw [← add_div,div_le_one d]; exact b
  have u : 1 ≤ p.B := by linarith [p.B_ge]
  have v : 10 / p.B^110 < 1/(q:ℝ) := by
    rw [div_lt_div_iff₀ (pow_pos p.B_pos 110) d,one_mul]
    exact lt_of_lt_of_le (by linarith only [p.q_bound,d] : 10 * (q:ℝ) < p.B)
      (le_self_pow₀ u (by decide))
  linarith only [v,z,f]

omit [Fact q.Prime] in
theorem enough_symbols {m r : ℕ} (hm : 0 < m) (hn : 0 < n)
    (room : r ≤ m^n)
    (rich : n * log q - log r ≤ n * (10 / p.B^110)) : q ≤ m := by
  by_contra! lt
  have g := mul_lt_mul_of_pos_left (strict_gap p hm lt)
    (by exact_mod_cast hn : (0:ℝ) < n)
  have l : log r ≤ n * log m := by
    by_cases h : r = 0
    · rw [h,Nat.cast_zero,log_zero]
      exact mul_nonneg (Nat.cast_nonneg _) (log_nonneg (by exact_mod_cast hm : (1:ℝ) ≤ m))
    have t := log_le_log (by exact_mod_cast Nat.pos_of_ne_zero h : (0:ℝ) < r)
      (by exact_mod_cast room : (r:ℝ) ≤ ↑(m^n))
    rwa [Nat.cast_pow,log_pow] at t
  linarith only [g,l,rich]

theorem all_digits (hn : 0 < n) (h : s.MirrorBudget J) :
    ∃ e : E, Function.Surjective (input s e) ∧
      n*log q - log (Nat.card (HiddenRange.fiber (input s) (output s) (input s e))) ≤
        n*(10 / p.B^110) := by
  obtain ⟨a,ha⟩ := rich_fiber s J h
  let R := Set.range a
  let F := HiddenRange.fiber (input s) (output s) a
  have fpos : F.Nonempty := by
    by_contra bad
    have z : Nat.card F = 0 := by rw [Set.not_nonempty_iff_eq_empty.mp bad]; simp
    have u := enough_symbols (p := p) (m := 1) (by decide) hn
      (by rw [z]; exact Nat.zero_le _ : Nat.card F ≤ 1^n) ha
    exact (Nat.not_succ_le_self 1) (p.q_ge.trans u)
  obtain ⟨_,e,he,_⟩ := fpos
  refine ⟨e,?_,by rw [he]; exact ha⟩
  rw [he]
  have values (b : F) (j : Fin n) : b.val j ∈ R := by
    obtain ⟨e',hy,hb⟩ := b.property
    exact ⟨(s.ctrl e').symm j,by rw [← hy,← hb]; rfl⟩
  let enc : F → Fin n → R := fun b j => ⟨b.val j,values b j⟩
  have inj : Function.Injective enc := fun _ _ eq =>
    Subtype.ext (funext fun j => congrArg Subtype.val (congrFun eq j))
  have bound : Nat.card F ≤ Nat.card R ^ n := by
    simpa [Nat.card_eq_fintype_card] using Nat.card_le_card_of_injective enc inj
  have ne : Nonempty R := ⟨⟨a ⟨0,hn⟩,Set.mem_range_self _⟩⟩
  have k := enough_symbols (p := p) (Nat.card_pos (α := R)) hn bound ha
  by_contra notall
  have lt := Fintype.card_lt_of_injective_not_surjective (Subtype.val : R → ZMod q)
    Subtype.val_injective (by
      intro u
      apply notall
      intro y
      obtain ⟨z,rfl⟩ := u y
      exact z.property)
  rw [ZMod.card] at lt
  rw [Nat.card_eq_fintype_card] at k
  exact lt.not_ge k

theorem binary_excluded (hn : 0 < n) (hq : 2 < q)
    (sign : E → Fin n → Bool) (f : E → Bool → ZMod q)
    (enc : ∀ e j, input s e j = f e (sign e j)) : ¬ s.MirrorBudget J := by
  intro h
  obtain ⟨e,full,_⟩ := all_digits s J hn h
  have surj : Function.Surjective (f e) := by
    intro x
    obtain ⟨j,rfl⟩ := full x
    exact ⟨sign e j,(enc e j).symm⟩
  have k := Fintype.card_le_of_surjective _ surj
  simp only [ZMod.card,Fintype.card_bool] at k
  exact hq.not_ge k

#print axioms all_digits
#print axioms binary_excluded
end Mirror23
