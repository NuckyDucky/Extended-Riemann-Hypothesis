import EllipseJet
import EllipseOccupancy
import EllipseCorrection

/-!
Two observations on the old paint. Positivity of the third term selects
the identity. Equality after the opposite strokes detects an empty pair
of shells. Together these recover the complete conjugacy histogram.
-/
noncomputable section
namespace FieldTarget.CylinderThesis.Ellipse
open FieldTarget.Spire.Second S3Windows

def quiet (n : ℤ) := countJet n * stroke I * stroke (-I) = countJet n
def direction (n : ℤ) := (picture (multiplier n) n 0 3).imJ
open Classical in
def byPaint (n : ℤ) : G :=
  if 0 < direction n then e else if quiet n then (true,0) else (false,1)

theorem quiet_iff (n : ℕ) (hn : 0 < n) : quiet n ↔ mass n = 0 := by
  rw [quiet,←sub_eq_zero,two_mark_value,(mark_order_three _).2,(mixed_good n hn).2]

theorem direction_iff {n : ℤ} (h : ¬ multiplier n ∣ n) :
    0 < direction n ↔ 0 < diff n := by
  obtain ⟨h₁,h₂⟩ := multiplier_ok n
  rw [direction,(measure h₁ h₂ h).2,d]
  have ht : 0 < ((diff n:ℝ))^3 ↔ 0 < (diff n:ℝ) := by
    simpa using (Odd.strictMono_pow (by decide : Odd 3)).lt_iff_lt
      (a := (0:ℝ)) (b := (diff n:ℝ))
  rw [ht]
  norm_cast

theorem paint_level {n : ℕ} (hn : 0 < n) (h : ¬ multiplier n ∣ (n:ℤ)) :
    byPaint n = byCylinder n := by
  rw [every_level hn]
  simp only [byPaint,byCounts,decode,direction_iff h,quiet_iff n hn]

theorem paint_histogram {p : ℕ} (hp : Nat.Prime p) (h : p ≠ 23) (k : ℕ) (c : G) :
    hits (byPaint ((p:ℤ)^k)) c = hits (power (byCylinder p) k) c := by
  have hr := paint_level (pow_pos hp.pos k) (by rw [Nat.cast_pow]; exact multiplier_away hp k)
  rw [Nat.cast_pow] at hr
  rw [hr,full_histogram hp h]

theorem paint_corrected {p : ℕ} (hp : Nat.Prime p) (h : p ≠ 23) (k : ℕ) (c : G) :
    twiceHistogram (corrected A p k) (corrected B p k) c =
      2 * hits (byPaint ((p:ℤ)^(k+1))) c := by
  rw [paint_histogram hp h,corrected_histogram hp h]

#print axioms quiet_iff
#print axioms direction_iff
#print axioms paint_level
#print axioms paint_histogram
#print axioms paint_corrected
end FieldTarget.CylinderThesis.Ellipse
