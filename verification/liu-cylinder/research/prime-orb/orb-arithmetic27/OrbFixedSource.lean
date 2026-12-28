import OrbUniformWord
import OrbThinSource

/-!
## One finite signed instrument of arbitrarily large prescribed gain

Choose the carry budget before the number of 81-bit blocks. The word,
including its length, then stays fixed on every sufficiently late scale.
-/
noncomputable section
namespace OrbArithmetic.Thin
open FieldTarget Filter NumberField Real
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Primes DigitSum Resonance Birth
open OAI.NumberTheory.Transcendence.Tensor (Plane)
set_option maxHeartbeats 900000
set_option maxRecDepth 5000
set_option linter.concreteInstances false
variable {K : Type} [Field K] [NumberField K] {sa : ScaleParams}
variable {Q : DigitPrime K} {s : Scale Q.q sa} {H : ColdPrice K} {J : ColdPrice (ZMod Q.q)}

open FieldTarget.WordTrial (rate rate_lower)
attribute [local instance] readKnowledge

lemma reserve_fixed (Q : DigitPrime K) (I : ℕ) {M : ℝ} (hm : 0 ≤ M) (B : ℝ) :
    ∃ b : ℕ, 0 < b ∧ ∀ r : ReadFrame, r.Good →
      B ≤ rate r * (54 * ↑((fixed (81*b) M hm).bits / 81 : ℕ)) * log 2 -
        err (fixed (81*b) M hm) Q I := by
  let c := apertureMass / 100 * 54 * log 2
  have l2 := log_pos (show (1:ℝ) < 2 by norm_num)
  have hc : 0 < c := by unfold c; have := apertureMass_pos; positivity
  obtain ⟨j,hj⟩ := exists_nat_gt ((B + err (fixed 0 M hm) Q I) / c)
  refine ⟨j+1,Nat.succ_pos _,fun r hr => ?_⟩
  rw [le_sub_iff_add_le]
  have lt := (div_lt_iff₀ hc).mp hj
  change B + err (fixed 0 M hm) Q I ≤ rate r * (54 * ↑((81*(j+1))/81 : ℕ)) * log 2
  rw [Nat.mul_div_cancel_left _ (by decide : 0 < 81)]
  refine lt.le.trans ?_
  unfold c
  push_cast
  have hl : 0 ≤ apertureMass / 100 * 54 * log 2 := hc.le
  linear_combination 54 * (j+1:ℝ) * log 2 * rate_lower hr + hl

lemma eventual_cover (Q : DigitPrime K) (I b : ℕ) {M : ℝ} (hm : 0 ≤ M) :
    ∀ᶠ s in Scale.large Q.q sa,
    outWidth (fixed b M hm) Q s.m ≤ s.m * Q.c + (↑(I+3:ℕ):ℝ) * √(log s.m) := by
  filter_upwards [(tendsto_sqrt_atTop.comp
    (tendsto_log_atTop.comp Scale.tendsto_m_real)).eventually
    (eventually_ge_atTop (overhead Q b))] with s hs
  rw [out_fixed]
  exact add_le_add le_rfl (hs.trans (le_mul_of_one_le_left (sqrt_nonneg _)
    (by exact_mod_cast (show 1 ≤ I+3 by omega))))

theorem fixed_expensive (Q : DigitPrime K) (hq : 1000000 ≤ Q.q) (sa : ScaleParams)
    (H : ColdPrice K) (J : ColdPrice (ZMod Q.q)) :
    ∃ I : ℕ, ∀ B : ℝ, ∃ (M : ℝ) (hm : 0 ≤ M) (b : ℕ), 0 < b ∧
      ∀ᶠ s in Scale.large Q.q sa,
      let p := fixed (81*b) M hm
      ∃ (E : Type) (_ : Finite E) (_ : Nonempty E) (ι : Type) (_ : Fintype ι)
        (n : ℕ) (_ : NeZero n) (V : View Plane E) (a : ι → Low Q E) (y : Fin n → E → 𝓞 K),
        Admissible Q s (I+3) V a y ∧
        (∀ j l, WidthLE (y j l) (s.m * Q.c + overhead Q (81*b))) ∧
        allWords p Q s.m y ∧
        ∀ e : Signed.Packing 3 p.bits,
          B ≤ jointGain H J V a n (Signed.report e ∘ words p Q s.m y) := by
  obtain ⟨I,M,hm,h⟩ := uniform_word Q hq sa H J
  refine ⟨I,fun B => ?_⟩
  obtain ⟨b,hb,big⟩ := reserve_fixed Q I hm B
  refine ⟨M,hm,b,hb,?_⟩
  filter_upwards [h (81*b),eventual_cover Q I (81*b) hm] with s hs hy
  let p := fixed (81*b) M hm
  obtain ⟨r,hr,hquota⟩ := placement p Q I s
  obtain ⟨n,_,E,_,_,ι,_,V,a,y,w,prog⟩ := hs r hr
  have block := of_progress p prog hr (C := I+3) le_rfl hy hquota
  obtain ⟨W,adm,narrow,rich,hx,hg⟩ := Block.realize p block (r := r) prog.has
  refine ⟨_,inferInstance,inferInstance,ι,inferInstance,n,inferInstance,W,_,_,adm,?_,rich,?_⟩
  · rw [← out_fixed Q (81*b) hm]
    exact narrow
  · exact fun e => (big r hr).trans (signed p hx hg e)

#print axioms reserve_fixed
#print axioms fixed_expensive
end OrbArithmetic.Thin
