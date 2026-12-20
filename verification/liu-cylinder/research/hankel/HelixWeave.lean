import HelixOrbit

/-!
The two starts whose separate counts agree fill complementary halves
of the crossings. Normalization removes only their different radii.
-/
noncomputable section
namespace FieldTarget.CylinderThesis.Ellipse.Spin.Weave
open ComplexConjugate
def phase (i j : ℕ) := clockwise^(i+2*j)
def band (k : ℕ) := -clockwise^(2*k)
def node (i j : ℕ) := (phase i j,-clockwise^(i+j))
def sample (n : ℤ) (b : ℂ) (i j : ℕ) :=
  let a := read (2^i*(3^j*n))
  (u a/b,v a/b)

theorem unit (k : ℕ) : Complex.normSq (clockwise^k) = 1 := by
  have he : Complex.normSq clockwise = 1 := by
    rw [Complex.normSq_apply]
    simp only [clockwise]
    linarith only [Triad.ss]
  rw [map_pow,he,one_pow]

theorem phase_unit (i j : ℕ) : Complex.normSq (phase i j) = 1 := unit _
theorem band_unit (k : ℕ) : Complex.normSq (band k) = 1 := by
  rw [band,Complex.normSq_neg,unit]

theorem band_eq (a b : ℕ) : band a = band b ↔ a%3 = b%3 := by
  rw [band,band,neg_inj,phase_eq]
  omega

theorem pass (i j : ℕ) :
    band j * phase i j = -clockwise^(i+j) ∧
    band j * phase i j ^ 2 = band i := by
  have e (k : ℕ) : clockwise^(k+3*j) = clockwise^k := by
    rw [pow_add,pow_mul,clockwise_cube,one_pow,mul_one]
  constructor
  · rw [band,phase,neg_mul,←pow_add,show 2*j+(i+2*j) = i+j+3*j by omega,e]
  · rw [band,band,phase,neg_mul,←pow_mul,←pow_add,
      show 2*j+(i+2*j)*2 = 2*i+3*j+3*j by omega,e,e]

theorem through {z : ℂ} (hz : Complex.normSq z = 1) (i j : ℕ) :
    band j*z = band i*conj z ↔ z = phase i j ∨ z = -phase i j := by
  have hn : z ≠ 0 := by intro h; simp [h] at hz
  have hb : band j ≠ 0 := by
    intro h
    have := band_unit j
    simp [h] at this
  have he : conj z*z = 1 := by rw [mul_comm,Complex.mul_conj,hz,Complex.ofReal_one]
  rw [← mul_left_inj' hn,mul_assoc,mul_assoc,he,mul_one,← pow_two,
    ← (pass i j).2,mul_right_inj' hb,sq_eq_sq_iff_eq_or_eq_neg]

theorem samples (i j : ℕ) :
    sample 2124 16 i j = node i j ∧ sample 468 8 i j = -node i j := by
  obtain ⟨a,b,c,d'⟩ := Crossing.seeds
  have h₁ := invisible_frame (n:=13) (by decide) (by decide)
  have h₂ := invisible_frame (n:=59) (by decide) (by decide)
  norm_num [d,diff,a,b,c,d'] at h₁ h₂
  simp only [sample,(phase_grid _ _ _).1,(phase_grid _ _ _).2,node,phase,h₁,h₂,
    Prod.neg_mk,Prod.mk.injEq]
  have hh (a : ℝ) :
      u ⟨0,0,0,a⟩ = (a:ℂ) ∧ v ⟨0,0,0,a⟩ = -(a:ℂ) := by
    constructor <;> apply Complex.ext <;> simp [u,v]
  norm_num [(hh _).1,(hh _).2]
  constructor <;> ring

theorem all_crossings {z w : ℂ} (hz : Complex.normSq z = 1) (i j : ℕ) :
    w = band j*z ∧ w = band i*conj z ↔
      (z,w) = sample 2124 16 i j ∨ (z,w) = sample 468 8 i j := by
  rw [(samples i j).1,(samples i j).2]
  simp only [node,Prod.neg_mk,Prod.mk.injEq,neg_neg]
  constructor
  · rintro ⟨hw,h⟩
    rcases (through hz i j).mp (hw.symm.trans h) with h'|h'
    · left
      rw [hw,h',(pass i j).1]
      exact ⟨rfl,rfl⟩
    · right
      rw [hw,h',mul_neg,(pass i j).1,neg_neg]
      exact ⟨rfl,rfl⟩
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · have e := (through hz i j).mpr (Or.inl rfl)
      exact ⟨(pass i j).1.symm,(pass i j).1.symm.trans e⟩
    · have e := (through hz i j).mpr (Or.inr rfl)
      rw [mul_neg,(pass i j).1,neg_neg] at e ⊢
      exact ⟨rfl,e⟩

theorem no_shared_node (i j k l : ℕ) : node i j ≠ -node k l := by
  intro he
  have hf : phase i j = -phase k l := congrArg Prod.fst he
  have hc (a b : ℕ) : phase a b ^ 3 = 1 := by
    rw [phase,←pow_mul,mul_comm,pow_mul,clockwise_cube,one_pow]
  have hh := hc i j
  rw [hf,Odd.neg_pow (by norm_num : Odd 3),hc] at hh
  norm_num at hh

theorem distinct (i j k l : ℕ) :
    node i j = node k l ↔ i%3 = k%3 ∧ j%3 = l%3 := by
  simp only [node,Prod.mk.injEq,neg_inj,phase,phase_eq]
  omega

#print axioms through
#print axioms samples
#print axioms all_crossings
#print axioms no_shared_node
#print axioms distinct
end FieldTarget.CylinderThesis.Ellipse.Spin.Weave
