import MemeFrame

/-!
Recover an integer point from one scaled projection on the positive
quadrant of the ellipse. The fixed scaling works on the whole box,
before imposing primality. The decoder is ordinary integer arithmetic.
-/
noncomputable section
namespace FieldTarget.CylinderThesis.MemeFrame
open SuperZeta.Meme

def slope (z : ℝ) := (2*z+3)*Real.sqrt 23

def reading (z : ℝ) (a b : ℕ) : ℝ := 18963 * (a + slope z*b)
def label (a b : ℕ) : ℕ := 18963*a + 844244*b
def rounded (z : ℝ) (a b : ℕ) : ℕ := ⌊reading z a b + 1/2⌋₊

def decodeB (j : ℕ) := 4589*j % 18963
def decodeA (j : ℕ) := (j-844244*decodeB j)/18963
def decode (j : ℕ) := (decodeA j, decodeB j)
def decodeNorm (j : ℕ) := (decodeA j ^ 2 + 23 * decodeB j ^ 2) / 4

theorem sqrt_bounds :
    4.79583152331271954 ≤ Real.sqrt 23 ∧
    Real.sqrt 23 ≤ 4.79583152331271955 := by
  have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 23)
  have h0 := Real.sqrt_nonneg 23
  constructor <;> nlinarith

theorem slope_slack {z : ℝ} (hz : piHat ≤ z ∧ z ≤ Real.pi) :
    -(56/10000000) < 18963*slope z - 844244 ∧
    18963*slope z - 844244 < 0 := by
  have hl := piHat_bounds.1.trans_le hz.1
  have hu := hz.2.trans_lt pi_bounds.2
  have h₁ := mul_le_mul
    (show 2*3.141592653589793238375823310552252+3 ≤ 2*z+3 by linarith only [hl])
    sqrt_bounds.1 (by norm_num) (by linarith only [hl])
  have h₂ := mul_le_mul
    (show 2*z+3 ≤ 2*3.14159265358979323846264338327950289+3 by linarith only [hu])
    sqrt_bounds.2 (Real.sqrt_nonneg _) (by norm_num)
  unfold slope
  constructor <;> linarith only [h₁,h₂]

theorem b_bound {a b : ℕ} (h : a^2 + 23*b^2 ≤ 64000^2) : b ≤ 13344 := by
  by_contra! hc
  have hb : 13345 ≤ b := by omega
  have hs := Nat.pow_le_pow_left hb 2
  nlinarith

theorem margin {z : ℝ} {a b : ℕ} (hz : piHat ≤ z ∧ z ≤ Real.pi) (hb : b ≤ 13344) :
    (label a b : ℝ) - 3/40 < reading z a b ∧ reading z a b ≤ label a b := by
  obtain ⟨hl,hu⟩ := slope_slack hz
  have h₁ := mul_le_mul_of_nonneg_right hl.le (Nat.cast_nonneg (α:=ℝ) b)
  have h₂ := mul_le_mul_of_nonneg_right hu.le (Nat.cast_nonneg (α:=ℝ) b)
  have hm : (b:ℝ) ≤ 13344 := by exact_mod_cast hb
  unfold reading label
  push_cast
  constructor <;> linarith only [h₁,h₂,hm]

theorem rounded_eq {z : ℝ} {a b : ℕ} (hz : piHat ≤ z ∧ z ≤ Real.pi)
    (hb : b ≤ 13344) : rounded z a b = label a b := by
  have h := margin (a:=a) hz hb
  exact (Nat.floor_eq_iff (by linarith [Nat.cast_nonneg (α:=ℝ) (label a b)] :
    0 ≤ reading z a b + 1/2)).mpr ⟨by linarith, by linarith⟩

theorem decode_label {a b : ℕ} (hb : b < 18963) : decode (label a b) = (a,b) := by
  have he : 4589 * label a b = b + (4589*a + 204305*b)*18963 := by unfold label; ring
  have h : decodeB (label a b) = b := by
    rw [decodeB, he, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb]
  rw [decode, decodeA, h, label, Nat.add_sub_cancel]
  simp

theorem recover {a b : ℕ} (h : a^2 + 23*b^2 ≤ 64000^2) {z : ℝ}
    (hz : piHat ≤ z ∧ z ≤ Real.pi) :
    decode (rounded z a b) = (a,b) := by
  have hb := b_bound h
  rw [rounded_eq hz hb]
  exact decode_label (by omega)

theorem both_anchors {a b : ℕ} (h : a^2 + 23*b^2 ≤ 64000^2) :
    rounded piHat a b = rounded Real.pi a b ∧ decode (rounded piHat a b) = (a,b) := by
  have hle : piHat ≤ Real.pi := by linarith only [anchor.1]
  have hb := b_bound h
  exact ⟨(rounded_eq ⟨le_rfl,hle⟩ hb).trans (rounded_eq ⟨hle,le_rfl⟩ hb).symm,
    recover h ⟨le_rfl,hle⟩⟩

theorem recover_prime {p a b : ℕ} (hp : p ≤ 1024000000) (he : 4*p = a^2+23*b^2) :
    decodeNorm (rounded piHat a b) = p := by
  have h : a^2 + 23*b^2 ≤ 64000^2 := by omega
  have ha := congrArg Prod.fst (both_anchors h).2
  have hb := congrArg Prod.snd (both_anchors h).2
  change decodeA _ = a at ha
  change decodeB _ = b at hb
  rw [decodeNorm, ha, hb, ← he]
  omega

#print axioms both_anchors
#print axioms recover_prime
end FieldTarget.CylinderThesis.MemeFrame
