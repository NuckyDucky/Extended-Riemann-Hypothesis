import XiGreen
import XiNeighbours
import XiOverlap

/-! The degree-one version of the signed Green progression works over
arbitrary fields. In a Galois field we also have the split-prime version. -/
noncomputable section
namespace XiTent
open FieldTarget NumberField Finset Real Filter

variable (K : Type) [Field K] [NumberField K]

def row (n k : ℕ) : ℝ :=
  stencil n k (fun j => XiDyadic.Δ (XiReduced.a K 0) ((n:ℝ)*j))
def rowNorm (n k : ℕ) : ℝ := max (row K n k) 0 / √((n:ℝ)*k)

theorem row_quadrature {n k : ℕ} (hn : 2 ≤ n) (hk : k ∈ Ico n (n^2)) :
    |deficit K 0 ((n:ℝ)*k) - row K n k| ≤ n*tolerance K n/2 := by
  obtain ⟨hl,hu⟩ := mem_Ico.mp hk
  apply quadrature (XiReduced.a K 0) (by omega : 0 < n) (by omega : 0 < k)
  intro j hj y hy
  obtain ⟨hj1,hj2⟩ := mem_Ico.mp hj
  exact oscillation K hn (by omega : n ≤ j) (by omega) hy

theorem row_error {n k : ℕ} (hn : 2 ≤ n)
    (hk : k ∈ Ico n (n^2)) :
    |normDef (deficit K 0) n k - rowNorm K n k| ≤ tolerance K n / 2 := by
  have hp : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hkn : (n:ℝ) ≤ k := by exact_mod_cast (mem_Ico.mp hk).1
  have hr : (n:ℝ) ≤ √((n:ℝ)*k) := Real.le_sqrt_of_sq_le (by nlinarith)
  have hl := log_nonneg (by exact_mod_cast (show 1 ≤ n by omega) : (1:ℝ) ≤ n)
  have ht : 0 ≤ tolerance K n := by unfold tolerance; positivity
  rw [normDef,rowNorm,← sub_div,abs_div,abs_of_nonneg (sqrt_nonneg _),
    div_le_iff₀ (hp.trans_le hr)]
  refine (abs_max_sub_max_le_abs _ _ _).trans ((row_quadrature K hn hk).trans ?_)
  nlinarith [mul_le_mul_of_nonneg_right hr ht]


theorem row_eq_green [IsGalois ℚ K] {n k : ℕ} (hd : 2*(discr K).natAbs ≤ n^2)
    (hk : k ∈ Ico n (n^2)) : row K n k = green K n k := by
  unfold row green stencil
  congr 1
  refine sum_congr rfl fun j hj => ?_
  have hm : 2*(discr K).natAbs ≤ n*j := hd.trans (by
    rw [sq]; exact Nat.mul_le_mul_left _ ((mem_Ico.mp hk).1.trans (mem_Ico.mp hj).1))
  have e := cell_score K (n*j) hm
  rw [Nat.cast_mul] at e
  simp only [e,greenCell]

def Tracks (D : ℕ → ℕ → ℝ) : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ k ∈ Ico n (n^2),
    |normDef (deficit K 0) n k - D n k| ≤ tolerance K n / 2

theorem row_tracks : Tracks K (rowNorm K) := by
  filter_upwards [eventually_ge_atTop (2:ℕ)] with n hn k hk
  exact row_error K hn hk

theorem green_tracks [IsGalois ℚ K] : Tracks K (greenNorm K) := by
  filter_upwards [eventually_ge_atTop (2:ℕ),eventually_ge_atTop (2*(discr K).natAbs)]
    with n hn hd k hk
  exact green_norm_error K hn (hd.trans (by nlinarith)) hk

#print axioms row_quadrature
#print axioms row_eq_green
#print axioms row_tracks
#print axioms green_tracks
end XiTent
end
