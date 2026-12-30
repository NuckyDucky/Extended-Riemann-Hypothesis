import ArcTrigger

/-!
## A single varying-scale filter, with no positive lower bound on c

Eventual estimates consume a finite number of powers of log m.
The exponent is chosen before the scale parameters J and c.
-/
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

abbrev Scales (q : ℕ) := Σ P : ScaleParams, Scale q P

def room (D : ℕ) (z : Scales q) := ∀ i : ℕ, i ≤ D → (log z.2.m)^i ≤ z.2.b

def horizon (q : ℕ) : Filter (Scales q) where
  sets := {U | ∃ B D : ℕ, ∀ z : Scales q, B ≤ z.2.b → room D z → z ∈ U}
  univ_sets := ⟨0,0,fun _ _ _ => Set.mem_univ _⟩
  sets_of_superset := by
    rintro S T ⟨B,D,h⟩ sub
    exact ⟨B,D,fun z hb hd => sub (h z hb hd)⟩
  inter_sets := by
    rintro S T ⟨B,D,h⟩ ⟨B',D',h'⟩
    refine ⟨max B B',max D D',fun z hb hd => ?_⟩
    obtain ⟨h₁,h₂⟩ := max_le_iff.mp hb
    exact ⟨h z h₁ (fun i hi => hd i (hi.trans (le_max_left ..))),
      h' z h₂ (fun i hi => hd i (hi.trans (le_max_right ..)))⟩

lemma large_b : Tendsto (fun z => z.2.b) (horizon q) atTop :=
  tendsto_atTop.2 fun B => ⟨B,0,fun _ h _ => h⟩

lemma large_m : Tendsto (fun z => z.2.m) (horizon q) atTop :=
  tendsto_atTop_mono (fun z => z.2.b_le_m) large_b

lemma tb : Tendsto (fun z => (z.2.b:ℝ)) (horizon q) atTop :=
  tendsto_natCast_atTop_atTop.comp large_b

lemma tm : Tendsto (fun z => (z.2.m:ℝ)) (horizon q) atTop :=
  tendsto_natCast_atTop_atTop.comp large_m

lemma tl : Tendsto (fun z => log z.2.m) (horizon q) atTop :=
  tendsto_log_atTop.comp tm

lemma power_room (D : ℕ) (a : ℝ) :
    ∀ᶠ z in horizon q, a * (log z.2.m)^D ≤ z.2.b := by
  have h : ∀ᶠ z in horizon q, room (D+1) z := ⟨0,D+1,fun _ _ hr => hr⟩
  filter_upwards [h,tl.eventually (eventually_ge_atTop a)] with z hz ha
  have hm : 1 ≤ (z.2.m:ℝ) := by exact_mod_cast z.2.m_pos
  have he := hz (D+1) le_rfl
  rw [pow_succ'] at he
  exact (mul_le_mul_of_nonneg_right ha (pow_nonneg (log_nonneg hm) _)).trans he

lemma ready (Q : DigitPrime K) (C : ℕ) :
    ∀ᶠ z in horizon Q.q, Points.Ready Q C z.2 := by
  filter_upwards [tm.eventually (eventually_ge_atTop 100),
    tm.eventually (eventually_ge_atTop (16*log Q.q+100)),
    tb.eventually (eventually_ge_atTop (12*(log Q.q+8))),
    power_room 1 (3*(C:ℝ)+1)] with z h₁ h₂ h₃ h₄
  rw [pow_one] at h₄
  exact ⟨h₁,h₂,h₃,h₄⟩

lemma cutoff {P : Scales q → Prop} (h : ∀ᶠ z in horizon q, P z) :
    ∃ B D : ℕ, ∀ {sa : ScaleParams} (s : Scale q sa), B ≤ s.b →
      (log s.m)^D ≤ s.b → P ⟨sa,s⟩ := by
  obtain ⟨B',D',t⟩ : ∃ B D : ℕ, ∀ z : Scales q, B ≤ z.2.b → room D z → P z := h
  refine ⟨max B' 3,D',fun s hb hd => ?_⟩
  have h3 : (3:ℝ) ≤ s.m := by exact_mod_cast ((max_le_iff.mp hb).2.trans s.b_le_m)
  have hl : 1 ≤ log s.m := (le_log_iff_exp_le (by linarith)).mpr (exp_one_lt_three.le.trans h3)
  exact t ⟨_,s⟩ (max_le_iff.mp hb).1
    (fun i hi => (pow_le_pow_right₀ hl hi).trans hd)

#print axioms power_room
#print axioms cutoff
end OrbArithmetic.Varying
