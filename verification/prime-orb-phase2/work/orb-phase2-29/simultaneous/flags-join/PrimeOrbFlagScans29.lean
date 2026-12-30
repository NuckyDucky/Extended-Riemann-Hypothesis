import PrimeOrbShort29
import PrimeOrbQuaternionTest29

/-! One integer mark for every listed reading and the crossed target,
    in both the fixed-calibration and moving-calibration scans. -/
noncomputable section
namespace PrimeOrb.FlagScans
open FieldTarget FieldTarget.AxisTables FieldTarget.CylinderTest
open OAI.NumberTheory.Transcendence.Tensor.Diagonal.Crossing
open PrimeOrb.QuaternionScan
variable {r w C : ℕ}

def Shared (C : ℕ) (t : Fin r → Term w) : Prop :=
  ∃ f : Quad w → ℤ, (∀ x, |f x| ≤ 2^(C*w)) ∧
    (∀ j, Through (scan f (read (t j))) calibration 4 ∧
      Through (scan f (read (t j))) (balanced f (read (t j))) 4) ∧
    (scan f target * calibration).coeff 4 ≠ (calibration * scan f target).coeff 4 ∧
    ¬ Through (scan f target) (balanced f target) 4

theorem joined {t : Fin r → Term w} (h : Separates C t) :
    Marked C t ∧ Doubled C t ∧ Shared C t := by
  refine ⟨(marked_iff C t).mp h,(doubled_iff C t).mp h,?_⟩
  obtain ⟨f,hf,z,e⟩ := h
  exact ⟨f,hf,fun j => ⟨(scan_iff f _).mpr (z j),(diagonal_iff f _).mpr (z j)⟩,
    fun h0 => e ((scan_four f _).mp h0),fun h0 => e ((diagonal_iff f _).mp h0)⟩

theorem height86 (t : Fin r → Term w) (ht : ∀ j, Binary (t j))
    (hr : 2*r+25 ≤ 3*w) :
    Marked 86 t ∧ Doubled 86 t ∧ Shared 86 t :=
  joined (Flags.height86 t ht hr)

theorem height58 (t : Fin r → Term w) (ht : ∀ j, Binary (t j))
    (hr : 2*r+52 ≤ 3*w) :
    Marked 58 t ∧ Doubled 58 t ∧ Shared 58 t :=
  joined (Flags.height58 t ht hr)

theorem height25060 (t : Fin r → Term w) (ht : ∀ j, Binary (t j))
    (hr : 5*r+97 ≤ 8*w) :
    Marked 25060 t ∧ Doubled 25060 t ∧ Shared 25060 t :=
  joined (Flags.height25060 t ht hr)

theorem height2246 (t : Fin r → Term w) (ht : ∀ j, Binary (t j))
    (hr : 5*r+161 ≤ 8*w) :
    Marked 2246 t ∧ Doubled 2246 t ∧ Shared 2246 t :=
  joined (Flags.height2246 t ht hr)

theorem height241705 (t : Fin r → Term w) (ht : ∀ j, Binary (t j))
    (hr : 11*r+361 ≤ 18*w) :
    Marked 241705 t ∧ Doubled 241705 t ∧ Shared 241705 t :=
  joined (Flags.height241705 t ht hr)

theorem height81866 (t : Fin r → Term w) (ht : ∀ j, Binary (t j))
    (hr : 11*r+451 ≤ 18*w) :
    Marked 81866 t ∧ Doubled 81866 t ∧ Shared 81866 t :=
  joined (Flags.height81866 t ht hr)

end PrimeOrb.FlagScans
end
#print axioms PrimeOrb.FlagScans.height86
#print axioms PrimeOrb.FlagScans.height58
#print axioms PrimeOrb.FlagScans.height25060
#print axioms PrimeOrb.FlagScans.height2246
#print axioms PrimeOrb.FlagScans.height241705
#print axioms PrimeOrb.FlagScans.height81866
