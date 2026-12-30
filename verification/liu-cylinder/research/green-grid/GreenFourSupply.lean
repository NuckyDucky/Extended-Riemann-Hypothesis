import GreenMixClasses

/-! A symmetric criterion using the joint-split bias and dispersion among
the three remaining classes. Only the intermediate region needs a cubic. -/
noncomputable section
namespace GreenMix
open GreenTower GreenFixedCoverage GreenFixedCharge GreenTowerMask Finset Real
open scoped Classical
variable {F : Type} [Field F] [NumberField F]

def dispersion (d b c e : ℝ) :=
  2*d^2*((b-c)^2+(b-e)^2+(c-e)^2)

def supply (d a b c e r : ℝ) : Prop :=
  let s := 3*r - d*(3*a-b-c-e)
  s ≤ 0 ∨ s^2 ≤ dispersion d b c e ∨
    (r-d*(a+b-c-e))*(r-d*(a+c-b-e))*(r-d*(a+e-b-c)) ≤ 0

private theorem positive_root (x y z : ℝ) (hs : 0 < x+y+z)
    (hp : 0 < x*y+x*z+y*z) (hq : 0 < x*y*z) : 0 < x := by
  by_contra! hx
  have h := neg_nonneg.mpr hx
  have he : 0 < (-x)^3+(x+y+z)*(-x)^2+(x*y+x*z+y*z)*(-x)+x*y*z := by
    exact add_pos_of_nonneg_of_pos (by positivity) hq
  ring_nf at he
  exact lt_irrefl _ he

theorem four_supply_iff {d : ℝ} (hd : 0 ≤ d) (a b c e r : ℝ) :
    supply d a b c e r ↔ r ≤ gain4 d a b c e := by
  let x := r-d*(a+b-c-e)
  let y := r-d*(a+c-b-e)
  let z := r-d*(a+e-b-c)
  have hs : 3*r-d*(3*a-b-c-e) = x+y+z := by unfold x y z; ring
  have hp : (x+y+z)^2-dispersion d b c e = 3*(x*y+x*z+y*z) := by
    unfold x y z dispersion
    ring
  rw [gain4_test hd]
  unfold supply
  dsimp only
  rw [hs]
  constructor
  · intro h
    by_contra! bad
    obtain ⟨hx,hy,hz⟩ := bad
    have h1 : 0 < x := by unfold x; linarith only [hx]
    have h2 : 0 < y := by unfold y; linarith only [hy]
    have h3 : 0 < z := by unfold z; linarith only [hz]
    have h4 : 0 < x*y+x*z+y*z := by positivity
    rcases h with h|h|h
    · linarith only [h,h1,h2,h3]
    · linarith only [hp,h,h4]
    · exact (not_le_of_gt (show 0 < x*y*z by positivity)) h
  · intro h
    by_contra! bad
    obtain ⟨h1,h2,h3⟩ := bad
    have h4 : 0 < x*y+x*z+y*z := by linarith only [hp,h2]
    change 0 < x*y*z at h3
    rcases h with h|h|h
    · have hx := positive_root x y z h1 h4 h3
      unfold x at hx
      linarith only [hx,h]
    · have hy := positive_root y x z (by linarith only [h1])
        (by linarith only [h4]) (by linarith only [h3])
      unfold y at hy
      linarith only [hy,h]
    · have hz := positive_root z x y (by linarith only [h1])
        (by linarith only [h4]) (by linarith only [h3])
      unfold z at hz
      linarith only [hz,h]

theorem fraction_supply {X Y Z : Over F} {η δ u : ℝ} {a b c e : ℕ → ℝ}
    (hc : ∀ T, Full (u+1) (stop δ u) T →
      Classes X Y Z (top δ u) (W δ u T) a b c e) :
    Fraction {X,Y,Z} η δ u ↔ ∀ T, Full (u+1) (stop δ u) T →
      exp (u/2) < η*deficit F δ u T →
      let m := classMass (top δ u) (W δ u T)
      supply (Module.finrank ℚ F) (m a) (m b) (m c) (m e)
        (η*deficit F δ u T - exp (u/2)) := by
  unfold Fraction
  refine forall_congr' fun T => forall_congr' fun ht => forall_congr' fun _ => ?_
  exact ((four_supply_iff (Nat.cast_nonneg _) _ _ _ _ _).trans (class_test (hc T ht) _)).symm

#print axioms fraction_supply
end GreenMix


