import ArcUniform

/-! ## Put a growing scale immediately below a requested log location T -/
noncomputable section
namespace OrbArithmetic.Varying
open FieldTarget Filter NumberField Real
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Primes DigitSum Resonance Birth
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open OrbArithmetic.Thin
set_option maxHeartbeats 950000
set_option maxRecDepth 5000
set_option linter.concreteInstances false
variable {K : Type} [Field K] [NumberField K] {sa : ScaleParams} {q : ℕ}
variable {Q : DigitPrime K} {s : Scale Q.q sa} {H : ColdPrice K} {J : ColdPrice (ZMod Q.q)}
variable {D B : ℕ} {T : ℝ}

structure Grid (q D : ℕ) (T : ℝ) where
  b : ℕ
  m : ℕ
  J : ℕ
  J_large : 100000 ≤ J
  b_ge : 8 ≤ b
  m_eq : m = b ^ J
  power : ∃ u : ℕ, m = q^u
  large : T^D ≤ b
  small : (b:ℝ) ≤ q*T^D
  left : 2*log m + 99*log b ≤ T
  right : T < 2*log m + 101*log b

lemma choose_base (hq : 1 < q) (ht : 1 ≤ T) (D : ℕ) :
    ∃ v : ℕ, T^D ≤ (↑(q^v:ℕ):ℝ) ∧ (↑(q^v:ℕ):ℝ) ≤ q*T^D := by
  have hq' : 1 < (q:ℝ) := by exact_mod_cast hq
  have hl := log_pos hq'
  have hq0 := zero_lt_one.trans hq'
  let y := log (T^D)/log q
  let k := ⌈y⌉₊
  have hk : y ≤ (k:ℝ) := Nat.le_ceil _
  have hj : (k:ℝ) < y + 1 :=
    Nat.ceil_lt_add_one (div_nonneg (log_nonneg (one_le_pow₀ ht)) hl.le)
  have ht0 := zero_lt_one.trans_le ht
  refine ⟨k,?_⟩
  rw [Nat.cast_pow, ← log_le_log_iff (by positivity : 0 < T^D) (by positivity),
    ← log_le_log_iff (by positivity : 0 < (q:ℝ)^k) (by positivity),
    log_pow (q:ℝ) k,log_mul hq0.ne' (by positivity)]
  constructor
  · exact (div_le_iff₀ hl).mp hk
  · have h := (lt_div_iff₀ hl).mp (show (k:ℝ)-1 < log (T^D)/log q from
      sub_lt_iff_lt_add.mpr hj)
    linarith only [h]

lemma choose_index {b : ℕ} (hb : 1 < (b:ℝ)) (ht : 200099*log b ≤ T) :
    ∃ J : ℕ, 100000 ≤ J ∧
      2*log (↑(b^J:ℕ):ℝ) + 99*log b ≤ T ∧ T < 2*log (↑(b^J:ℕ):ℝ) + 101*log b := by
  have hl := log_pos hb
  let x := (T - 99*log b)/(2*log b)
  let j := ⌊x⌋₊
  have h2 : 0 < 2*log b := by positivity
  have hx : 100000 ≤ x := (le_div_iff₀ h2).mpr (by linarith only [ht])
  have hj : 100000 ≤ j := Nat.le_floor (by norm_num; exact hx)
  have h := (le_div_iff₀ h2).mp (Nat.floor_le (by linarith : 0 ≤ x))
  have h' := (div_lt_iff₀ h2).mp (Nat.lt_floor_add_one x)
  refine ⟨j,hj,?_⟩
  rw [Nat.cast_pow,log_pow]
  change (j:ℝ)*(2*log b) ≤ T-99*log b at h
  change T-99*log b < ((j:ℝ)+1)*(2*log b) at h'
  constructor <;> linarith only [h,h']

theorem grids (hq : 1 < q) (hd : 0 < D) (B : ℕ) :
    ∀ᶠ T : ℝ in atTop, ∃ G : Grid q D T, B ≤ G.b := by
  filter_upwards [eventually_ge_atTop 8,eventually_ge_atTop (B:ℝ),
    eventually_ge_atTop (400198*log q),
    OrbitFits.polylog (200099*(D:ℝ)) 1 (show (0:ℝ)<1/2 by norm_num)]
    with T h8 hB hq' poly
  have ht : 1 ≤ T := by linarith
  obtain ⟨v,l,r⟩ := choose_base hq ht D
  let b := q^v
  have hbt : T ≤ (b:ℝ) := (le_self_pow₀ ht hd.ne').trans l
  have hb8 : 8 ≤ b := by exact_mod_cast (h8.trans hbt)
  have hbl : 1 < (b:ℝ) := by linarith
  have hp : 0 < (q:ℝ) := by exact_mod_cast (by omega : 0 < q)
  have htop := log_le_log (zero_lt_one.trans hbl) r
  rw [log_mul hp.ne' (by positivity),log_pow] at htop
  rw [pow_one] at poly
  obtain ⟨J,hJ,lower,upper⟩ :=
    choose_index hbl (T := T) (by linarith only [htop,poly,hq'])
  refine ⟨⟨b,b^J,J,hJ,hb8,rfl,⟨v*J,(pow_mul ..).symm⟩,l,r,lower,upper⟩,?_⟩
  exact_mod_cast hB.trans hbt

#print axioms grids
end OrbArithmetic.Varying
