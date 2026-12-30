import WidthPeaks

/-!
## A moving short band with prime excess

For every fixed positive lower bound on the dilation parameter the
no-excess result is uniform at fixed J. A moving parameter has a
different quantifier order. Here a single narrow interval witnesses
excess simultaneously in every direction.

This implication uses the existing Peak.peaks theorem and its analytic
inputs. It is kept separate from the construction of the receiver.
-/
noncomputable section
namespace OrbArithmetic.Moving
open Filter Real NumberField
open OAI.NumberTheory.ExtendedRiemannHypothesis Primes
open OrbArithmetic.Sampling
open scoped Classical Topology
set_option maxHeartbeats 1000000
set_option maxRecDepth 6000
set_option linter.concreteInstances false

variable {K : Type} [Field K] [NumberField K] {q j : ℕ} {P : ScaleParams}

def Strong (K : Type) [Field K] [NumberField K] (s : Scale q P) (R : ℝ) : Prop :=
  ∀ u ∈ s.H.carrier, ∀ g : Gal(K/ℚ),
    log q / Module.finrank ℚ K + s.b / (s.m:ℝ) + R <
      s.core.weight (u/s.X) (primeWeight g⁻¹)

theorem shrink {s : Scale q P} {R δ : ℝ} (signal : Peak.High K s R) (hδ : 0 < δ) :
    ∃ (U : ScaleParams) (z : Scale q U), U.J = P.J ∧ U.c < δ ∧
      z.b = s.b ∧ z.m = s.m ∧ z.L = s.L ∧ z.core = s.core ∧ z.H.card = 1 ∧
      z.H.carrier = Set.Icc 1 (1+1/(4*((s.b:ℝ)*s.X))) ∧ Strong K z R := by
  let d := 1/(4*((s.b:ℝ)*s.X))
  have x := s.X_pos
  have b : 0 < (s.b:ℝ) := by exact_mod_cast s.b_pos
  have dp : 0 < d := by unfold d;positivity
  have t : 1 < 1+d := lt_add_of_pos_right _ dp
  let D := Band.single zero_lt_one t
  have carrier : D.carrier = Set.Icc 1 (1+d) := Band.carrier_single _ _
  have phase (r) (hr : r ∈ D.carrier) : Phase s r := by
    rw [carrier] at hr
    change |r-1| ≤ d
    rw [abs_of_nonneg (sub_nonneg.mpr hr.1)]
    linarith only [hr.2]
  have m := log_pos (show 1 < (s.m:ℝ) by exact_mod_cast s.m_ge)
  let c := min (δ/2) (min (log s.m) (min (1/log s.m) (log (1+d))))
  have p : 0 < c := by
    unfold c
    exact lt_min (half_pos hδ) (lt_min m (lt_min (one_div_pos.mpr m) (log_pos t)))
  have cap : c ≤ δ/2 ∧ c ≤ log s.m ∧ c ≤ 1/log s.m ∧ c ≤ log (1+d) := by
    rw [← le_min_iff,← le_min_iff,← le_min_iff]
  have card : D.card = 1 := Band.card_single _ _
  have ok : RegularH s.b s.m c D := by
    refine ⟨fun _ hr => s.regH.subset (signal.2.2 _ (phase _ hr)).1,?_,?_,?_⟩
    · rw [card,Nat.cast_one]
      exact (le_div_iff₀ m).mp cap.2.2.1
    · rw [card,Nat.cast_one,le_inv_mul_iff₀ p,mul_one]
      exact cap.2.1
    · intro i hi
      have eq : i = (1,1+d) := Finset.mem_singleton.mp hi
      rw [eq]
      simpa using cap.2.2.2
  let U : ScaleParams := ⟨P.J,P.J_large,c,p⟩
  let z : Scale q U := ⟨s.b,s.m,s.u,s.b_ge,s.m_eq,s.m_pow,s.L,s.core,D,s.regL,ok⟩
  refine ⟨U,z,rfl,cap.1.trans_lt (half_lt_self hδ),rfl,rfl,rfl,rfl,card,carrier,?_⟩
  intro r hr g
  exact (signal.2.2 r (phase _ hr)).2 g

theorem Strong.excess {s : Scale q P} {R : ℝ} (h : Strong K s R) (hr : 0 ≤ R)
    (g : Gal(K/ℚ)) : s.Excess g := by
  intro r hmem
  exact (le_add_of_nonneg_right hr).trans (h _ hmem g).le

theorem large (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]
    (hp : q.Prime) (hq : 1 ≤ log q) (hj : 100000 ≤ j)
    (B : ℕ) (R : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (P : ScaleParams) (s : Scale q P), P.J = j ∧ P.c < δ ∧
      B ≤ s.b ∧ s.H.card = 1 ∧ Strong K s R ∧ ∀ g : Gal(K/ℚ), s.Excess g := by
  obtain ⟨s,h,big⟩ := ((Peak.peaks K hp hq hj (max 0 R)).and_eventually
    (Scale.tendsto_b.eventually (eventually_ge_atTop B))).exists
  obtain ⟨U,z,e,le,same,_,_,_,card,_,hi⟩ := shrink h hδ
  refine ⟨U,z,e,le,big.trans_eq same.symm,card,?_,hi.excess (le_max_left _ _)⟩
  exact fun u hu g => lt_of_le_of_lt (add_le_add le_rfl (le_max_right (0:ℝ) R)) (hi u hu g)

theorem no_uniform_cutoff (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]
    (hp : q.Prime) (hq : 1 ≤ log q) (hj : 100000 ≤ j) :
    ¬ ∃ B : ℕ, ∀ P : ScaleParams, P.J = j →
      ∀ s : Scale q P, B ≤ s.b → ∀ g : Gal(K/ℚ), ¬ s.Excess g := by
  rintro ⟨B,h⟩
  obtain ⟨P,s,e,_,b,_,_,all⟩ := large K hp hq hj B 0 zero_lt_one
  exact h P e s b 1 (all 1)

#print axioms shrink
#print axioms Strong.excess
#print axioms large
#print axioms no_uniform_cutoff
end OrbArithmetic.Moving
