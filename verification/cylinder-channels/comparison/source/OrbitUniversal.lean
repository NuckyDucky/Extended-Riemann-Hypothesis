import OrbitUniformField
import OrbitAllLabels

/-!
# One cutoff for all physical labels

The input is a fixed family of prime readings with a separate eventual
upper bound at each positive exponent. The conclusion moves all natural
exponents, all multipliers, and even a range of regularity constants
inside a single eventual statement. Both the rounding and field tests
are included. Regularity of the fundamental band in the calibrated test
is assessed at the common auxiliary scale.
-/
namespace FieldTarget.OrbitUniversal
open Filter Real Topology OrbitRescale
open OrbitHorizon (Raw)
open OrbitUniformField (Digit)
open OrbitCenters (Reading)
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes

variable {ι : Type*} {q t d : ℕ} {w : ι → Nat.Primes → ℝ} {c : ℝ}

/-- Exact powers, including the center with physical exponent zero. -/
def Powers (q d : ℕ) (w : ι → Nat.Primes → ℝ) (t : ℕ) (c : ℝ) : Prop :=
  ∀ A J : ℕ, 2 ≤ A → ∀ u : ℕ, t ^ exponent A J = q^u →
    ∀ L C H : Band, RegularL t (t ^ exponent A J) q L C →
      RegularH t (t ^ exponent A J) c H → ∀ i, ¬ Reading q A J t d H C (w i)

structure Tests (q d : ℕ) (w : ι → Nat.Primes → ℝ) (b : ℕ) (c : ℝ) : Prop where
  raw : ∀ J : ℕ, Raw q d w b J c ↔ 0 < J
  powers : Powers q d w b c
  digits : Digit q d w b c
  sample : ∀ J : ℕ, ∀ H : Band, RegularH b (b^J) c H → OrbitAny.AtScale q b (b^J)

theorem powers (ht : 1 ≤ t) (h : ∀ J : ℕ, Raw q d w t J c ↔ 0 < J) :
    Powers q d w t c := by
  intro A J ha u hu L C H hL hH i hr
  exact ((h (exponent A J)).mpr (pos ha)) u hu L C H hL hH i
    ((excess ha J ht q H C d (w i)).mpr hr)

private theorem room {b : ℝ} (hb : 0 < b) (hc : 0 < c) (h : √(4000/√b) ≤ c) :
    (4000/c^2)^2 ≤ b := by
  have h' : 4000/√b ≤ c^2 := by
    exact (Real.sqrt_le_iff.mp h).2
  have h'' : 4000/c^2 ≤ √b :=
    (div_le_iff₀ (by positivity)).mpr ((div_le_iff₀ (by positivity)).mp h' |>.trans_eq (mul_comm ..))
  exact (pow_le_pow_left₀ (by positivity) h'' 2).trans_eq (Real.sq_sqrt hb.le)

variable [Nonempty ι]

theorem all (hq : 2 ≤ q)
    (h : ∀ J : ℕ, 0 < J → ∀ c : ℝ, 0 < c → OrbitRange.Bound q J d c w) :
    ∃ f : ℕ → ℝ, (∀ b, 0 < f b) ∧ Tendsto f atTop (𝓝 0) ∧
      ∀ᶠ b : ℕ in atTop, ∀ c : ℝ, f b ≤ c → Tests q d w b c := by
  obtain ⟨g,hg,hgt,hcap⟩ := OrbitUniformField.joint hq h
  have ht : Tendsto (fun b : ℕ => 4000 / √(b:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  refine ⟨fun b => max (g b) (√(4000 / √(b:ℝ))),
    fun b => (hg b).trans_le (le_max_left ..),?_,?_⟩
  · simpa only [Real.sqrt_zero,max_self] using hgt.max ht.sqrt
  filter_upwards [hcap,OrbitCapacity.variable_c hq,eventually_ge_atTop 2] with b cap hr hb c hc
  obtain ⟨hc₁,hc₂⟩ := max_le_iff.mp hc
  obtain ⟨raw,digit⟩ := cap c hc₁
  have hc' := (hg b).trans_le hc₁
  have hsize := room (by exact_mod_cast (show 0 < b by omega) : (0:ℝ)<b) hc' hc₂
  exact ⟨raw,powers (by omega) raw,digit,fun J => hr J c hc' hsize⟩

theorem fixed (hq : 2 ≤ q)
    (h : ∀ J : ℕ, 0 < J → ∀ c : ℝ, 0 < c → OrbitRange.Bound q J d c w) (hc : 0 < c) :
    ∀ᶠ b : ℕ in atTop, Tests q d w b c := by
  obtain ⟨f,_,ht,hu⟩ := all hq h
  filter_upwards [ht.eventually (gt_mem_nhds hc),hu] with b hb hh
  exact hh c hb.le

omit [Nonempty ι] in
/-- A joint observation contradicts the bound already along the digit powers. -/
theorem excludes {E : ℕ} (hq : 2 ≤ q) (he : 0 < E)
    (ht : ∀ᶠ b : ℕ in atTop, Tests q d w b c) (i : ι) :
    ¬ OrbitJoint.Joint q E d c (w i) := by
  intro h
  have hp := tendsto_pow_atTop_atTop_of_one_lt (show 1 < q from hq)
  obtain ⟨n, h₁, H,L,C,hH,_,hL,hx,_⟩ := (hp.eventually (ht.and h)).exists
  exact ((h₁.raw E).mpr he) (n*E) (pow_mul _ _ _).symm L C H hL hH i hx

end FieldTarget.OrbitUniversal

#print axioms FieldTarget.OrbitUniversal.powers
#print axioms FieldTarget.OrbitUniversal.all
#print axioms FieldTarget.OrbitUniversal.fixed
#print axioms FieldTarget.OrbitUniversal.excludes
