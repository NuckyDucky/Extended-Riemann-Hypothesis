import SharpShellMoments

/-! Finite multiscale transfer for the short-interval corollary.
The analytic estimates on the center and successive differences are inputs.
The cutoff has been shifted by 1/4 at the left and 1/2 at the right. -/
namespace FieldTarget.PrimePairs.SmoothToSharp
open Finset Filter DyadicPrimeWindow SharpShell TertiaryBridge
open scoped Asymptotics
noncomputable section

def z (m p : ℕ) : ℝ := (4*(p:ℝ)-2*m-1)/(2*(m:ℝ)+1)
def cut (θ : ℝ → ℝ) (m j p : ℕ) : ℝ :=
  θ (2^j * z m p) + θ (2^j * (1-z m p)) - 1
def smooth (θ : ℝ → ℝ) (a : ℕ → ℝ) (m j : ℕ) :=
  ∑ p ∈ shell m, cut θ m j p * a p

theorem exact_shell (θ : ℝ → ℝ) (hθ : ∀ x ≥ (1:ℝ), θ x = 1)
    (a : ℕ → ℝ) {m n : ℕ} (hn : 2*(m:ℝ)+1 ≤ (2:ℝ)^n) :
    smooth θ a m n = score a m := by
  refine sum_congr rfl fun p hp => ?_
  have h : m < 2*p := (mem_filter.mp (mem_filter.mp hp).1).2
  have hi := mem_range.mp (mem_filter.mp (mem_filter.mp hp).1).1
  have h1 : 2*m+1+1 ≤ 4*p := by omega
  have h2 : 4*p ≤ 4*m := by omega
  have l : 2*(m:ℝ)+1+1 ≤ 4*(p:ℝ) := by exact_mod_cast h1
  have r : 4*(p:ℝ) ≤ 4*(m:ℝ) := by exact_mod_cast h2
  have hm : 0 < 2*(m:ℝ)+1 := by positivity
  have hl : 1 ≤ (2:ℝ)^n * z m p := by
    rw [z, ← mul_div_assoc,le_div_iff₀ hm]
    nlinarith only [hn,mul_le_mul_of_nonneg_left
      (show (1:ℝ) ≤ 4*(p:ℝ)-2*m-1 by linarith) (show (0:ℝ) ≤ 2^n by positivity)]
  have hr : 1 ≤ (2:ℝ)^n * (1-z m p) := by
    rw [z, one_sub_div hm.ne', ← mul_div_assoc,le_div_iff₀ hm]
    nlinarith only [hn,mul_le_mul_of_nonneg_left
      (show (1:ℝ) ≤ 2*m+1-(4*(p:ℝ)-2*m-1) by linarith) (show (0:ℝ) ≤ 2^n by positivity)]
  rw [cut,hθ _ hl,hθ _ hr]
  ring

/-- The left and right strips may be bounded together, with their signs. -/
def Strips (θ : ℝ → ℝ) (a : ℕ → ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ m : ℕ in atTop, ∃ n : ℕ,
    2*(m:ℝ)+1 ≤ (2:ℝ)^n ∧ (n:ℝ)+1 ≤ C * Real.log m ∧
    let B := C * Real.log m * Real.exp ((1/2)*Real.log m)
    smooth θ a m 0 ≤ B ∧
    ∀ j < n, smooth θ a m (j+1) - smooth θ a m j ≤ B

theorem sharp (θ : ℝ → ℝ) (hθ : ∀ x ≥ (1:ℝ), θ x = 1)
    (a : ℕ → ℝ) (hs : Strips θ a) : Upper (score a) := by
  obtain ⟨C,_,hc⟩ := hs
  intro ε hε
  have lil : (fun u : ℝ => C^2 * u^2) =o[atTop] fun u => Real.exp (ε*u) := by
    simpa only [Real.rpow_natCast] using
      (isLittleO_rpow_exp_pos_mul_atTop (↑(2:ℕ)) hε).const_mul_left (C^2)
  have ht := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (lil.bound (by norm_num : (0:ℝ)<1))
  apply eventually_atTop.mp
  filter_upwards [hc,ht] with m h hsmall
  obtain ⟨n,hn,hsize,h0,hstep⟩ := h
  let L := Real.log m
  let B := C*L*Real.exp (1/2*L)
  have aux : ∀ j ≤ n, smooth θ a m j ≤ ((j:ℝ)+1)*B := by
    intro j
    induction j with
    | zero => intro _; simpa [B,L] using h0
    | succ j ih =>
      intro hj
      rw [Nat.cast_succ]
      have he : smooth θ a m (j+1) - smooth θ a m j ≤ B := hstep j hj
      linarith only [he,ih (Nat.le_of_succ_le hj)]
  have hb : C^2 * L^2 ≤ Real.exp (ε*L) :=
    (le_abs_self _).trans (by simpa [L,Function.comp_def,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)] using hsmall)
  have hp : 0 ≤ C*L := (by positivity : (0:ℝ) ≤ n+1).trans hsize
  calc
    score a m = smooth θ a m n := (exact_shell θ hθ a hn).symm
    _ ≤ _ := aux n le_rfl
    _ ≤ C*L*B := mul_le_mul_of_nonneg_right hsize (mul_nonneg hp (Real.exp_pos _).le)
    _ = C^2*L^2*Real.exp (1/2*L) := by unfold B; ring
    _ ≤ Real.exp (ε*L)*Real.exp (1/2*L) := mul_le_mul_of_nonneg_right hb (Real.exp_pos _).le
    _ = Real.exp ((1/2+ε)*Real.log m) := by rw [← Real.exp_add]; unfold L; congr 1; ring

theorem lifts (θ : ℝ → ℝ) (hθ : ∀ x ≥ (1:ℝ), θ x = 1) (tag : ℕ → Bool)
    (a : ℕ → ℝ) (hs : Strips θ a) : LiftBudget tag a :=
  upper_to_lift tag a (sharp θ hθ a hs)

theorem all_fields (θ : ℝ → ℝ) (hθ : ∀ x ≥ (1:ℝ), θ x = 1)
    (hs : ∀ (M : Type) [Field M] [NumberField M] [IsGalois ℚ M],
      (∃ ζ : M, IsPrimitiveRoot ζ 12) → (Discriminant23GaloisField →ₐ[ℚ] M) →
      Strips θ (weight (base M) M)) : ExtendedRiemannHypothesis.Statement := by
  apply supplied_erh_of_lift
  intro M _ _ _ hζ hi
  exact ⟨fun _ => true, lifts θ hθ _ _ (hs M hζ hi)⟩

end
end FieldTarget.PrimePairs.SmoothToSharp

#print axioms FieldTarget.PrimePairs.SmoothToSharp.exact_shell
#print axioms FieldTarget.PrimePairs.SmoothToSharp.sharp
#print axioms FieldTarget.PrimePairs.SmoothToSharp.lifts
#print axioms FieldTarget.PrimePairs.SmoothToSharp.all_fields
