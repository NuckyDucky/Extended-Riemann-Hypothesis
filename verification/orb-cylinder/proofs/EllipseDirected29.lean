import HelixCorners
import EllipseCurvature
import EllipseInert
import Mathlib.Tactic

/-! The directed starts p_i p_j². Predecessors of the unsigned mass
give tests for both the unoriented and outgoing totals. -/
noncomputable section
namespace FieldTarget.CylinderThesis.Ellipse.Directed29

structure Axes {ι : Type*} (p : ι → ℤ) : Prop where
  pos : ∀ i, 0 < p i
  prime : ∀ i, Prime (p i)
  turn : ∀ i, Balance (p i)
  apart : ∀ i j, i ≠ j → ¬ p i ∣ p j

variable {ι : Type*} {p : ι → ℤ}

def edge (p : ι → ℤ) (i j : ι) := p i * (p j * p j)

def back (q : ℤ) (F : ℤ → ℤ) (n : ℤ) := 2*F n - F (q*n)

theorem back_in (s : Axes p) (i : ι) (n : ℤ) :
    back (p i) mass (p i*n) = mass n := by
  have h := mass_step (s.prime i).ne_zero (s.turn i) n
  unfold rise at h
  unfold back
  omega

theorem back_out (s : Axes p) (i : ι) {n : ℤ} (h : ¬p i ∣ n) :
    back (p i) mass n = 0 := by
  have hh := mass_away (s.prime i).ne_zero (s.turn i) h
  unfold rise at hh
  unfold back
  omega

theorem back_swap (u v : ℤ) (n : ℤ) :
    back u (back v mass) n = back v (back u mass) n := by
  unfold back
  rw [mul_left_comm v u n]
  ring

theorem back_free (s : Axes p) {i j k : ι} (hi : k ≠ i) (hj : k ≠ j) :
    back (p k) mass (edge p i j) = 0 := by
  apply back_out s
  intro h
  rcases (s.prime k).dvd_or_dvd h with e|e
  · exact s.apart k i hi e
  · exact (s.apart k j hj) (by rcases (s.prime k).dvd_or_dvd e with a|a <;> exact a)

theorem back_left (s : Axes p) (i j : ι) :
    back (p i) mass (edge p i j) = mass (p j*p j) := back_in s i _

theorem back_right (s : Axes p) (i j : ι) :
    back (p j) mass (edge p i j) = mass (p i*p j) := by
  rw [edge,mul_left_comm (p i) (p j) (p j),back_in s]

theorem seed (s : Axes p) (i : ι) : mass (p i) = 4 := by
  have h := mass_away (s.prime i).ne_zero (s.turn i) (s.prime i).not_dvd_one
  norm_num [rise,mass,shell_one.1,shell_one.2] at h ⊢
  omega

theorem single (s : Axes p) [DecidableEq ι] {i j : ι} (h : i ≠ j) (k : ι) :
    back (p k) mass (edge p i j) =
      (if i = k then 6 else 0) + (if j = k then 8 else 0) := by
  by_cases hi : i = k
  · subst k
    rw [back_left s, ite_eq_left rfl, ite_eq_right h.symm]
    have a := back_in s j 1
    have b := back_in s j (p j)
    unfold back at a b
    have c := seed s j
    have d : mass 1 = 2 := by simp [mass,shell_one.1,shell_one.2]
    rw [mul_one] at a
    omega
  by_cases hj : j = k
  · subst k
    rw [back_right s,ite_eq_right h,ite_eq_left rfl]
    have a := back_out s i (s.apart i j h)
    unfold back at a
    have c := seed s j
    omega
  rw [back_free s (Ne.symm hi) (Ne.symm hj),ite_eq_right hi,ite_eq_right hj,add_zero]

theorem missed (s : Axes p) {a b i j : ι} (hab : a ≠ b) (hi : a ≠ i) (hj : a ≠ j) :
    back (p b) (back (p a) mass) (edge p i j) = 0 := by
  have h : ¬ p a ∣ p b * edge p i j := by
    intro e
    rcases (s.prime a).dvd_or_dvd e with e|e
    · exact s.apart a b hab e
    rcases (s.prime a).dvd_or_dvd e with e|e
    · exact s.apart a i hi e
    exact (s.apart a j hj) (by rcases (s.prime a).dvd_or_dvd e with w|w <;> exact w)
  rw [back, back_free s hi hj, back_out s a h]
  decide

theorem hit (s : Axes p) (i j : ι) :
    back (p j) (back (p i) mass) (edge p i j) = 4 := by
  rw [back,back_left s,edge,mul_left_comm (p j) (p i) (p j*p j),back_in s]
  exact (back_in s j (p j)).trans (seed s j)

theorem double (s : Axes p) [DecidableEq ι] {a b : ι} (h : a ≠ b) (i j : ι) :
    back (p b) (back (p a) mass) (edge p i j) =
      (if i = a ∧ j = b then 4 else 0) + (if i = b ∧ j = a then 4 else 0) := by
  by_cases hi : i = a
  · subst i
    by_cases hj : j = b
    · subst j
      simp [hit s,h]
    · rw [back_swap,missed s h.symm h.symm (Ne.symm hj)]
      simp [h,hj]
  by_cases hj : j = a
  · subst j
    by_cases hk : i = b
    · subst i
      rw [back_swap,hit s]
      simp [h,h.symm]
    · rw [back_swap,missed s h.symm (Ne.symm hk) h.symm]
      simp [hi,hk]
  rw [missed s h (Ne.symm hi) (Ne.symm hj)]
  simp [hi,hj]

variable [Fintype ι]

def read (p : ι → ℤ) (w : ι → ι → ℝ) (F : ℤ → ℤ) (n : ℤ) : ℝ :=
  ∑ i, ∑ j, w i j * (F (edge p i j*n) : ℝ)

def silent (p : ι → ℤ) (w : ι → ι → ℝ) (F : ℤ → ℤ) : Prop :=
  ∀ n : ℤ, 0 < n → read p w F n = 0

variable {w : ι → ι → ℝ} {F : ℤ → ℤ}

theorem silent_back (s : Axes p) (h : silent p w F) (i : ι) :
    silent p w (back (p i) F) := by
  intro n hn
  have eq : read p w (back (p i) F) n =
      2*read p w F n - read p w F (p i*n) := by
    unfold read
    simp only [Finset.mul_sum,← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [back,mul_left_comm (p i) (edge p a b) n]
    push_cast
    ring
  rw [eq,h n hn,h _ (mul_pos (s.pos i) hn)]
  ring

omit [Fintype ι] in
theorem recover_mass (s : Axes p) (k : ι) (hf : F = reps A ∨ F = reps B) (n : ℤ) :
    mass n = 2*F n + F (p k*n) + F ((p k)^2*n) - F ((p k)^3*n) := by
  have hp := (s.prime k).ne_zero
  obtain ⟨a,b⟩ := s.turn k (p k*n)
  rw [(overlap_count _ hp A (A_scale _) n).1] at a
  rw [(overlap_count _ hp B (B_scale _) n).1] at b
  obtain ⟨c,d⟩ := lifting hp (s.turn k) n
  unfold rise mass at c d
  unfold mass
  rcases hf with rfl|rfl <;> rw [pow_two,mul_assoc] <;> omega

theorem silent_mass (s : Axes p) (k : ι) (hf : F = reps A ∨ F = reps B)
    (h : silent p w F) : silent p w mass := by
  intro n hn
  have eq : read p w mass n =
      2*read p w F n + read p w F (p k*n) + read p w F ((p k)^2*n) -
        read p w F ((p k)^3*n) := by
    unfold read
    simp only [Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [recover_mass s k hf, mul_left_comm (p k) (edge p a b) n,
      mul_left_comm ((p k)^2) (edge p a b) n,mul_left_comm ((p k)^3) (edge p a b) n]
    push_cast
    ring
  have hp := s.pos k
  rw [eq,h n hn,h _ (mul_pos hp hn),h _ (mul_pos (pow_pos hp 2) hn),
    h _ (mul_pos (pow_pos hp 3) hn)]
  ring

theorem unoriented (s : Axes p) (hf : F = reps A ∨ F = reps B)
    (h : silent p w F) {a b : ι} (hab : a ≠ b) :
    w a b + w b a = 0 := by
  classical
  have z := silent_back s (silent_back s (silent_mass s a hf h) a) b 1 (by decide)
  simp only [read,mul_one,double s hab] at z
  simp [ite_and,mul_add,mul_ite,Finset.sum_add_distrib,Finset.sum_ite_irrel] at z
  linarith

theorem outgoing (s : Axes p) (hf : F = reps A ∨ F = reps B)
    (h : silent p w F) (diag : ∀ a, w a a = 0) (a : ι) :
    ∑ b, w a b = 0 := by
  classical
  have z := silent_back s (silent_mass s a hf h) a 1 (by decide)
  have hz : ∀ i j, w i j * (back (p a) mass (edge p i j) : ℝ) =
      (if i = a then w i j * 6 else 0) + (if j = a then w i j * 8 else 0) := by
    intro i j
    by_cases hij : i = j
    · subst j
      simp [diag]
    rw [single s hij]
    simp [mul_add,mul_ite]
  have flip (i : ι) : w i a = -w a i := by
    by_cases hi : i = a
    · subst i
      simp [diag]
    linarith [unoriented s hf h hi]
  simp only [read,mul_one,hz,Finset.sum_add_distrib] at z
  simp [Finset.sum_ite_irrel, ← Finset.sum_mul] at z
  simp only [flip,Finset.sum_neg_distrib] at z
  linarith

omit [Fintype ι] in
theorem edge_swap (s : Axes p) (hf : F = reps A ∨ F = reps B)
    (i j : ι) (n : ℤ) :
    (F (edge p i j*n) : ℝ) - F (edge p j i*n) = (F (p j*n) : ℝ) - F (p i*n) := by
  have step (u : ι) (t : ℤ) :
      reps A (p u*(p u*t))+reps A t = reps B (p u*t)+reps B (p u*t) ∧
      reps B (p u*(p u*t))+reps B t = reps A (p u*t)+reps B (p u*t) := by
    obtain ⟨a,b⟩ := s.turn u (p u*t)
    rw [(overlap_count _ (s.prime u).ne_zero A (A_scale _) t).1] at a
    rw [(overlap_count _ (s.prime u).ne_zero B (B_scale _) t).1] at b
    exact ⟨a,b⟩
  obtain ⟨a,b⟩ := step i (p j*n)
  obtain ⟨c,d⟩ := step j (p i*n)
  rw [show p i*(p i*(p j*n)) = edge p j i*n by unfold edge; ring] at a b
  rw [show p j*(p j*(p i*n)) = edge p i j*n by unfold edge; ring,
      mul_left_comm (p j) (p i) n] at c d
  have e : F (edge p i j*n) - F (edge p j i*n) = F (p j*n) - F (p i*n) := by
    rcases hf with rfl|rfl <;> omega
  exact_mod_cast e

theorem circulation (s : Axes p) (hf : F = reps A ∨ F = reps B)
    (skew : ∀ i j, w i j + w j i = 0) (row : ∀ i, ∑ j, w i j = 0) :
    silent p w F := by
  intro n _
  have col (j : ι) : ∑ i, w i j = 0 := by
    have h : (∑ i, w i j) + (∑ i, w j i) = 0 := by
      rw [← Finset.sum_add_distrib]
      simp only [skew,Finset.sum_const_zero]
    rw [row,add_zero] at h
    exact h
  have sym : (∑ i, ∑ j, w i j * (F (edge p j i*n) : ℝ)) =
      -read p w F n := by
    rw [Finset.sum_comm]
    unfold read
    simp only [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [show w j i = -w i j by linarith [skew i j],neg_mul]
  have orig : (∑ i, ∑ j, w i j * (F (p i*n) : ℝ)) = 0 := by
    simp [← Finset.sum_mul,row]
  have dest : (∑ i, ∑ j, w i j * (F (p j*n) : ℝ)) = 0 := by
    rw [Finset.sum_comm]
    simp [← Finset.sum_mul,col]
  have h := congrArg (fun g : ι → ι → ℝ => ∑ i, ∑ j, w i j * g i j)
    (funext fun i => funext fun j => edge_swap s hf i j n)
  simp only [mul_sub,Finset.sum_sub_distrib] at h
  rw [sym,orig,dest] at h
  unfold read at h ⊢
  linarith

theorem classification (s : Axes p) (hf : F = reps A ∨ F = reps B)
    (diag : ∀ i, w i i = 0) :
    silent p w F ↔ (∀ i j, w i j + w j i = 0) ∧ (∀ i, ∑ j, w i j = 0) := by
  constructor
  · intro h
    refine ⟨?_, outgoing s hf h diag⟩
    intro i j
    by_cases hij : i = j
    · subst j
      simp [diag]
    exact unoriented s hf h hij
  · exact fun h => circulation s hf h.1 h.2

#print axioms unoriented
#print axioms outgoing
#print axioms classification
end FieldTarget.CylinderThesis.Ellipse.Directed29
