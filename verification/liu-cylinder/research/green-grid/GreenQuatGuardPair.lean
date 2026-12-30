import GreenQuatGuardTree

/-! Fix the mesh and recursion depth from arithmetic parameters alone.
This is a sufficient test for each guard. The price still needs an upper
bound, even for the identity at the rational field. -/
noncomputable section
namespace GreenQuatGuard
open Real Filter NumberField GreenGrid
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
open scoped Classical

def mesh (P : ScaleParams) (q b m : ℕ) :=
  min (P.c/4) ((P.c^3/64)*((b:ℝ)/m)/log q)

def depth (P : ScaleParams) (q b m : ℕ) :=
  Nat.clog 2 ⌈4*log b / mesh P q b m⌉₊

variable {K : Type} [Field K] [NumberField K] {q : ℕ} {P : ScaleParams}

def bill (g : Gal(K/ℚ)) (P : ScaleParams) (q b m : ℕ) :=
  log q * price (sample g b m (P.c/2)) (depth P q b m) (-2*log b) (2*log b)

theorem mesh_bound (s : Scale q P) (g : Gal(K/ℚ)) (hq : 1 < q) (hex : s.Excess g) :
    (P.c^3/16) * log s.m * (s.b/s.m) ≤ bill g P q s.b s.m := by
  have hq' : 0 < log q := log_pos (by exact_mod_cast hq)
  have hb : 0 < (s.b:ℝ) := by exact_mod_cast s.b_pos
  have hm : 0 < (s.m:ℝ) := by exact_mod_cast s.m_pos
  have hc := P.c_pos
  have hh : 0 < mesh P q s.b s.m := by unfold mesh; positivity
  apply detect s g hq hex (depth P q s.b s.m) hh.le (min_le_left _ _)
  · apply (div_le_iff₀ hh).mp
    exact (Nat.le_ceil _).trans (by
      unfold depth
      exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) ⌈4*log s.b / mesh P q s.b s.m⌉₊)
  · have hd : 1 ≤ (Module.finrank ℚ K : ℝ) := by
      exact_mod_cast (show 1 ≤ Module.finrank ℚ K from Module.finrank_pos)
    have bl : 0 ≤ log s.b := (log_pos (by exact_mod_cast (show 1 < s.b from s.b_ge))).le
    have bm := log_le_log hb (by exact_mod_cast s.b_le_m : (s.b:ℝ) ≤ s.m)
    have he := (div_le_self hh.le hd).trans (min_le_right _ _)
    have he' := (le_div_iff₀ hq').mp he
    have hleft := mul_le_mul_of_nonneg_left he' (show 0 ≤ 4*log s.b by positivity)
    have hright := mul_le_mul_of_nonneg_right bm
      (show 0 ≤ 4*(P.c^3/64)*((s.b:ℝ)/s.m) by positivity)
    linarith only [hleft,hright]

def Small (K : Type) [Field K] [NumberField K] (J : ℕ) (use : Gal(K/ℚ) → Prop) : Prop :=
  ∀ P : ScaleParams, P.J = J → ∃ q : ℕ, 1 < q ∧
    ∃ᶠ k : ℕ in atTop, ∀ g : Gal(K/ℚ), use g →
      let b := q^k
      let m := b^P.J
      bill g P q b m < (P.c^3/16) * log m * ((b:ℝ)/m)

theorem guard {J : ℕ} {use : Gal(K/ℚ) → Prop} (h : Small K J use) :
    Guard K J use := by
  intro P hP
  obtain ⟨q,hq,good⟩ := h P hP
  refine ⟨q,hq,good.mono ?_⟩
  intro k hk s hb g hg hex
  have he := mesh_bound s g hq hex
  rw [s.m_eq,hb] at he
  exact (hk g hg).not_ge he

theorem pair {J : ℕ} (hr : Small ℚ J (fun g => g = 1)) (hf : Small K J (fun g => g ≠ 1)) :
    Pair K J := ⟨guard hr,guard hf⟩

#print axioms mesh_bound
#print axioms guard
#print axioms pair
end GreenQuatGuard
