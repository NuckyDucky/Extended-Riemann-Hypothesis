import GreenGridRoute
import GreenMixLiu
import GreenFourSupply

/-! Condition directly on the observed mass of primes splitting in F.
All comparisons use the very same grid selection. -/
noncomputable section
namespace GreenGrid
open GreenMix GreenMix.Liu GreenFixedCoverage GreenFixedCharge Finset FieldTarget
open GreenTower Filter Real DyadicPrimeWindow
open scoped Classical

variable {F : Type} [Field F] [NumberField F]

def observed (F : Type) [Field F] [NumberField F] (M : ℕ) (w : ℕ → ℝ) :=
  mass M w (hit F)

def missedIn (E : Over F) (M : ℕ) (w : ℕ → ℝ) :=
  mass M w (fun n => hit F n * (1-hit E.M n))

def balance (E : Over F) (M : ℕ) (w : ℕ → ℝ) :=
  (deg E.M - deg F) * observed F M w - deg E.M * missedIn E M w

def charge (E : Over F) (M : ℕ) (w v : ℕ → ℝ) :=
  deg F * observed F M (fun n => max (w n - v n) 0) +
    (deg E.M - deg F) * observed F M (fun n => max (v n - w n) 0)

theorem clean (L : Type) [Field L] [NumberField L] {δ u : ℝ} {T : Finset ℕ}
    (hu : ((2 * (NumberField.discr L).natAbs : ℕ) : ℝ) ≤ u)
    (hf : Full (u+1) (stop δ u) T) {n : ℕ} (hn : n < top δ u)
    (hw : W δ u T n ≠ 0) : ¬ (n : ℤ) ∣ NumberField.discr L := by
  have hp : (NumberField.discr L).natAbs < n := by
    by_contra! h
    apply hw
    rw [W_eq δ u T hn]
    refine mul_eq_zero_of_right _ (sum_eq_zero fun i hi => ?_)
    suffices n ∉ cellIndices i by simp [this]
    intro hn'
    have hlow : 2 * (NumberField.discr L).natAbs ≤ i :=
      le_trans (Nat.le_floor (by linarith only [hu,add_one_le_exp (u+1)]))
        (mem_Ico.mp (hf.1 hi)).1
    have hh : i < 2*n := (mem_filter.mp hn').2
    omega
  exact fun h => hp.not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr (NumberField.discr_ne_zero L))
    (Int.natCast_dvd.mp h))

theorem balance_eq [IsGalois ℚ F] (E : Over F) :
    ∀ᶠ u : ℝ in atTop, ∀ δ : ℝ, ∀ T, Full (u+1) (stop δ u) T →
      balance E (top δ u) (W δ u T) = extra E δ u T := by
  let : Algebra F E.M := E.emb.toRingHom.toAlgebra
  filter_upwards [eventually_ge_atTop ((2 * (NumberField.discr F).natAbs : ℕ) : ℝ),
    eventually_ge_atTop ((2 * (NumberField.discr E.M).natAbs : ℕ) : ℝ)] with u hf he
  intro δ T ht
  simp only [balance,observed,missedIn,mass,extra,splitMass,deg,mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun n hn => ?_
  by_cases hw : W δ u T n = 0
  · simp [hw]
  by_cases hp : n.Prime
  · by_cases hx : rationalPrimeSplitsCompletely E.M n
    · have hb := rationalPrimeSplitsCompletely_of_tower F E.M hp
        (clean F hf ht (mem_range.mp hn) hw) (clean E.M he ht (mem_range.mp hn) hw) hx
      simp [hit,hp,hx,hb]
      ring
    simp [hit,hp,hx]
    split <;> ring
  simp [hit,hp]

theorem smooth (E : Over F) (M : ℕ) (w v : ℕ → ℝ) :
    balance E M v - charge E M w v ≤ balance E M w := by
  have hd : 0 ≤ deg F := Nat.cast_nonneg _
  have he : 0 ≤ deg E.M - deg F := sub_nonneg.mpr (Nat.cast_le.mpr
    (LinearMap.finrank_le_finrank_of_injective (f := E.emb.toLinearMap) E.emb.injective))
  simp only [balance,charge,observed,missedIn,mass,mul_sum,← sum_sub_distrib,← sum_add_distrib]
  refine sum_le_sum fun n _ => ?_
  have hz := mul_nonneg hd (le_max_right (w n-v n) 0)
  have hz' := mul_nonneg he (le_max_right (v n-w n) 0)
  have hw := mul_le_mul_of_nonneg_left (le_max_left (w n-v n) 0) hd
  have hv := mul_le_mul_of_nonneg_left (le_max_left (v n-w n) 0) he
  have dich (L : Type) [Field L] [NumberField L] : hit L n = 0 ∨ hit L n = 1 := by
    unfold hit
    split_ifs <;> simp
  rcases dich F with hf|hf
  · simp [hf]
  rcases dich E.M with h|h <;> rw [hf,h] <;> linarith only [hz,hz',hw,hv]

theorem relative_test [IsGalois ℚ F] (S : Finset (Over F)) :
    ∀ᶠ u : ℝ in atTop, ∀ δ ε Y : ℝ, ∀ r,
      Band S ε δ u Y r ↔
        ∀ T, Full (u+1) (stop δ u) T → (∀ i ∈ T, r (i+1) ≠ r i) →
          |deficit F δ u T - Y| ≤ toll F u →
          ∃ E ∈ S, let M := top δ u
                   let w := W δ u T
                   deg E.M * missedIn E M w + ε*Y ≤ (deg E.M - deg F)*observed F M w := by
  have ha := (eventually_all_finset S).mpr fun E _ => balance_eq E
  filter_upwards [ha] with u hu
  intro δ ε Y r
  unfold Band
  refine forall_congr' fun T => forall_congr' fun ht => forall_congr' fun _ =>
    forall_congr' fun _ => exists_congr fun E => and_congr_right fun hE => ?_
  rw [← hu E hE δ T ht,balance]
  exact le_sub_iff_add_le'.trans Iff.rfl

theorem class_band {X Y Z : Over F} {δ u ε y : ℝ} {r : ℕ → ℕ} {a b c e : ℕ → ℝ}
    (hc : ∀ T, Full (u+1) (stop δ u) T → (∀ i ∈ T, r (i+1) ≠ r i) →
        |deficit F δ u T - y| ≤ toll F u →
        Classes X Y Z (top δ u) (W δ u T) a b c e) :
    Band {X,Y,Z} ε δ u y r ↔
      ∀ T, Full (u+1) (stop δ u) T → (∀ i ∈ T, r (i+1) ≠ r i) →
        |deficit F δ u T - y| ≤ toll F u →
        let m := classMass (top δ u) (W δ u T)
        supply (Module.finrank ℚ F) (m a) (m b) (m c) (m e) (ε*y) := by
  unfold Band
  refine forall_congr' fun T => forall_congr' fun ht => forall_congr' fun hg =>
    forall_congr' fun hb => ?_
  exact ((four_supply_iff (Nat.cast_nonneg _) _ _ _ _ _).trans
    (class_test (hc T ht hg hb) _)).symm

#print axioms clean
#print axioms balance_eq
#print axioms smooth
#print axioms relative_test
#print axioms class_band
end GreenGrid
