import DedekindDiscriminant23DottieReading
import OAI.NumberTheory.ExtendedRiemannHypothesis.DedekindZeta

namespace PrimeOrb.Continuous
open FieldTarget ArtinPrimitiveRootsConjecture
open DedekindZetaZeroFree.AbelianQuotient
open OAI.NumberTheory.ExtendedRiemannHypothesis

local notation "Kquad" => (FieldTarget.discriminant23QuadraticSubfield : Type)

/-- A quadratic zero would force the completed signed base reading to
vanish. Its real part is at most −3/13 on the entire low strip. -/
theorem quadratic_band {g : ℂ → ℂ} (hg : IsContinuation Kquad g)
    {z : ℂ} (hl : 0 < z.re) (hu : z.re < 1) (hi : |z.im| ≤ 7 / 6) :
    g z ≠ 0 := by
  have hone : z ≠ 1 := by rintro rfl; norm_num at hu
  have hG : IsDedekindZeta Kquad (meromorphicZeta g) :=
    ⟨fun _ hs => (hg.analyticAt hs).differentiableAt.differentiableWithinAt,
      fun _ hs => hg.meromorphicZeta_eq hs⟩
  intro hz
  have hzero : mixedThetaContinuation Kquad z = 0 := by
    rw [continuation_eq_off_one (mixedThetaContinuation_isDedekind Kquad) hG hone,
      meromorphicZeta, hz, zero_div]
  have bound := re_discriminant23_signed_base_le_on_wide_strip hl hu hi
  rw [(mixedThetaSignedReading_zero_iff Kquad z hl hu).mpr hzero] at bound
  norm_num at bound

/-- WindowChoice.tex:224–234. The low-strip certificate in fact covers
every real point of the open strip. -/
theorem quadratic_nonzero {g : ℂ → ℂ}
    (hg : OAI.NumberTheory.ExtendedRiemannHypothesis.IsContinuation
      (FieldTarget.discriminant23QuadraticSubfield : Type) g)
    {x : ℝ} (hx : 1/2 < x) (hu : x < 1) : g x ≠ 0 :=
  quadratic_band hg (by simpa using (show 0 < x by linarith)) (by simpa using hu) (by norm_num)

#print axioms quadratic_band
#print axioms quadratic_nonzero
#check @quadratic_nonzero
end PrimeOrb.Continuous
