import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic
noncomputable section
open Finset Real
namespace PrimeOrb.SineFilter
variable {ι : Type*} [DecidableEq ι]

def wave (S : Finset ι) (c θ : ι → ℝ) (l : ℤ) :=
  ∑ i ∈ S, c i * sin ((l:ℝ)*θ i)

/-- A symmetric shift kills the designated term, also when some nodes coincide. -/
lemma remove (S : Finset ι) (c θ : ι → ℝ) (j : ι) (hj : j ∉ S) (l : ℤ) :
    wave S (fun i => c i*(cos (θ i)-cos (θ j))) θ l =
      (wave (insert j S) c θ (l+1)+wave (insert j S) c θ (l-1))/2 -
        cos (θ j)*wave (insert j S) c θ l := by
  have he : wave S (fun i => c i*(cos (θ i)-cos (θ j))) θ l =
      wave (insert j S) (fun i => c i*(cos (θ i)-cos (θ j))) θ l := by
    simp [wave,sum_insert hj]
  rw [he]
  unfold wave
  rw [← sum_add_distrib,sum_div,mul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  push_cast
  rw [add_mul,sub_mul,one_mul,sin_add,sin_sub]
  ring

/-- Only the radius |T| about a prescribed integer frequency is needed. -/
theorem centered (T : Finset ι) (c θ : ι → ℝ) (M : ℝ) (h : ι) (q : ℤ)
    (hh : h ∉ T)
    (hb : ∀ l : ℤ, |l-q| ≤ (T.card:ℤ) → |wave (insert h T) c θ l| ≤ M) :
    |c h*sin ((q:ℝ)*θ h)| * ∏ i ∈ T, |cos (θ h)-cos (θ i)| ≤
      M * ∏ i ∈ T, (1+|cos (θ i)|) := by
  induction T using Finset.induction_on generalizing c M with
  | empty => simpa [wave] using hb q (by simp)
  | @insert j T hj ih =>
    have hne : h≠j := fun he => hh (he ▸ mem_insert_self _ _)
    have ht : h ∉ T := fun e => hh (mem_insert_of_mem e)
    have hj' : j ∉ insert h T := by simp [hne.symm,hj]
    rw [card_insert_of_notMem hj,insert_comm h j T] at hb
    push_cast at hb
    let d := fun i => c i*(cos (θ i)-cos (θ j))
    have bd (l : ℤ) (hl : |l-q| ≤ (T.card:ℤ)) :
        |wave (insert h T) d θ l| ≤ M*(1+|cos (θ j)|) := by
      have e := abs_le.mp hl
      have h1 := hb (l+1) (abs_le.mpr (by omega))
      have h2 := hb (l-1) (abs_le.mpr (by omega))
      have h0 := hb l (by omega)
      unfold d
      rw [remove _ _ _ _ hj']
      refine (abs_sub _ _).trans ?_
      rw [abs_div,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
      have ha := abs_add_le (wave (insert j (insert h T)) c θ (l+1))
        (wave (insert j (insert h T)) c θ (l-1))
      linarith [mul_le_mul_of_nonneg_left h0 (abs_nonneg (cos (θ j)))]
    have e := ih d (M*(1+|cos (θ j)|)) ht bd
    rw [prod_insert hj,prod_insert hj]
    unfold d at e
    rw [show c h*(cos (θ h)-cos (θ j))*sin ((q:ℝ)*θ h) =
      c h*sin ((q:ℝ)*θ h)*(cos (θ h)-cos (θ j)) by ring,abs_mul (c h*sin _)] at e
    simpa only [mul_assoc] using e

theorem signed (S : Finset ι) (c θ : ι → ℝ) (M : ℝ) (h : ι) (hh : h ∈ S)
    (hb : ∀ l : ℤ, |l| ≤ (S.card:ℤ) → |wave S c θ l| ≤ M) :
    |c h*sin (θ h)| * ∏ i ∈ S.erase h, |cos (θ h)-cos (θ i)| ≤
      M * ∏ i ∈ S.erase h, (1+|cos (θ i)|) := by
  have e := centered (S.erase h) c θ M h 1 (notMem_erase _ _)
  rw [insert_erase hh] at e
  have hc := card_erase_add_one hh
  have ht (l : ℤ) (hl : |l-1| ≤ ((S.erase h).card:ℤ)) : |wave S c θ l| ≤ M := by
    have he := abs_le.mp hl
    exact hb l (abs_le.mpr (by omega))
  simpa using e ht

theorem positive (S : Finset ι) (c θ : ι → ℝ) (M : ℝ) (h : ι) (hh : h ∈ S)
    (hb : ∀ l : ℕ, 1 ≤ l → l ≤ S.card → |∑ i ∈ S, c i*sin ((l:ℝ)*θ i)| ≤ M) :
    |c h*sin (θ h)| * ∏ i ∈ S.erase h, |cos (θ h)-cos (θ i)| ≤
      M * ∏ i ∈ S.erase h, (1+|cos (θ i)|) := by
  have hc := card_pos.mpr ⟨h,hh⟩
  apply signed S c θ M h hh
  intro l hl
  have he := abs_le.mp hl
  by_cases hz : l=0
  · have hm := (abs_nonneg _).trans (hb 1 (by omega) (by omega))
    simpa [hz,wave] using hm
  cases l with
  | ofNat n =>
    have hn : n ≠ 0 := by simpa using hz
    have hle : n ≤ S.card := by simpa using hl
    simpa [wave] using hb n (Nat.pos_of_ne_zero hn) hle
  | negSucc n =>
    have hn := hb (n+1) (by omega) (by omega)
    have e : (Int.negSucc n:ℝ) = -((n+1:ℕ):ℝ) := by simp
    unfold wave
    rw [show (fun i => c i * sin ((Int.negSucc n:ℝ)*θ i)) =
      (fun i => -(c i * sin (((n+1:ℕ):ℝ)*θ i))) by
        funext i; rw [e,neg_mul,sin_neg,mul_neg], sum_neg_distrib,abs_neg]
    exact hn
#print axioms remove
#print axioms centered
#print axioms signed
#print axioms positive

end PrimeOrb.SineFilter
