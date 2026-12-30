import ArcGrid
import ArcRegular
import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.BandOps

/-! ## Realizing the chosen parameters at the given fundamental band -/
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
variable {D : ℕ} {T : ℝ}
namespace Grid
variable (G : Grid q D T)

lemma b_le : G.b ≤ G.m := by
  rw [G.m_eq]
  have := G.b_ge
  have := G.J_large
  simpa using Nat.pow_le_pow_right (show 0 < G.b by omega) (show 1 ≤ G.J by omega)

lemma hb8 : (8:ℝ) ≤ G.b := by exact_mod_cast G.b_ge
lemma hm8 : (8:ℝ) ≤ G.m := by exact_mod_cast G.b_ge.trans G.b_le
lemma hb : (1:ℝ) ≤ log G.b :=
  (le_log_iff_exp_le (by linarith [G.hb8])).mpr (by linarith [G.hb8,exp_one_lt_three])
lemma lb_lm : log G.b ≤ log G.m :=
  log_le_log (by linarith [G.hb8]) (by exact_mod_cast G.b_le)
lemma hm : (1:ℝ) ≤ log G.m := G.hb.trans G.lb_lm
lemma lm : log G.m ≤ T := by linarith only [G.left,G.hb,G.hm]
lemma lower_log : T ≤ 3*log G.m := by
  have h : log G.m = G.J * log G.b := by rw [G.m_eq,Nat.cast_pow,log_pow]
  have hj : (101:ℝ) ≤ G.J := by exact_mod_cast (show 101 ≤ G.J by have := G.J_large; omega)
  have ht : 101*log G.b ≤ log G.m := by rw [h]; gcongr
  linarith only [G.right,ht]

theorem setup (L : Band) (fund : L.Fundamental q)
    (inside : L.carrier ⊆ Set.Icc (1/(G.b:ℝ)) G.b) (count : L.card ≤ G.m^95) :
    ∃ (sa : ScaleParams) (s : Scale q sa), s.b = G.b ∧ s.m = G.m ∧ s.L = L := by
  have h8 := G.b_ge
  obtain ⟨core,reg⟩ := regular (by omega : 2 ≤ G.b) (G.b_ge.trans G.b_le) G.b_le
    L fund inside count
  have hl : 0 < log G.m := zero_lt_one.trans_le G.hm
  let sa : ScaleParams := ⟨G.J,G.J_large,1/log G.m,by positivity⟩
  have h1 : 1 < (G.b:ℝ) := by linarith [G.hb8]
  let H := Band.single zero_lt_one h1
  have regH : RegularH G.b G.m sa.c H := by
    change RegularH G.b G.m (1/log G.m) (Band.single zero_lt_one h1)
    constructor
    · rw [Band.carrier_single]
      exact Set.Icc_subset_Icc (by simpa using one_div_le_one_div_of_le zero_lt_one h1.le) le_rfl
    · rw [Band.card_single,Nat.cast_one,div_mul_cancel₀ _ hl.ne']
    · rw [Band.card_single,Nat.cast_one,one_div,inv_inv]
      exact one_le_mul_of_one_le_of_one_le G.hm G.hm
    · intro i hi
      have he : i = (1,(G.b:ℝ)) := by simpa [Band.single] using hi
      rw [he]
      simp only [log_one,sub_zero]
      exact (one_div_le_one_div_of_le zero_lt_one G.hm).trans (by rw [div_one]; exact G.hb)
  obtain ⟨u,hu⟩ := G.power
  exact ⟨sa,⟨G.b,G.m,u,by omega,G.m_eq,hu,L,core,H,reg,regH⟩,rfl,rfl,rfl⟩

end Grid
#print axioms Grid.setup
end OrbArithmetic.Varying
