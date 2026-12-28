import OrbFibre
import PulseSample
import ChannelBinary

/-! ## One base measurement, all depths

The high digits form a nested sequence of observations. This file keeps
one measurement and controls every step, including larger depths for
which surjectivity of the high tuple is not part of the conclusion.

Uses the Orb arithmetic library and OpenAI math at
0a7d702ba75db81ba09de7600adeefcd637588c1 (Apache-2.0).
-/
noncomputable section
namespace OrbArithmetic.Channel
open Filter Real NumberField FieldTarget
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Primes Activation Activation.Extraction
open scoped Classical Topology
open OrbArithmetic.Sectors (tops high)
open PrimeOrb.Fibre
set_option linter.concreteInstances false
set_option maxRecDepth 5000
set_option maxHeartbeats 950000

variable {K : Type} [Field K] [NumberField K] {Q : DigitPrime K}
  {sa : ScaleParams} {s : Scale Q.q sa} {E ι X : Type} {n C k i j m : ℕ}
  {V : View Plane E} {a : ι → Low Q E} {y : Fin n → E → 𝓞 K}
  {G : ColdPrice K} {J : ColdPrice (ZMod Q.q)} {L : ℝ}

abbrev Word (Q : DigitPrime K) (n k : ℕ) := Fin n → ZMod (Q.q^k)

def truncateWord (Q : DigitPrime K) (n : ℕ) (le : i ≤ j) : Word Q n j →+ Word Q n i where
  toFun x t := Q.trunc le (x t)
  map_zero' := funext fun _ => map_zero _
  map_add' _ _ := funext fun _ => map_add _ _ _

lemma prefix_onto (Q : DigitPrime K) (n : ℕ) (le : i ≤ j) :
    Function.Surjective (truncateWord Q n le) := (Q.trunc_surjective le).comp_left

lemma prefix_tops (le : i ≤ j) :
    truncateWord Q n le ∘ tops Q m j y = tops Q m i y :=
  funext fun _ => funext fun _ => Half.high_trunc le _

theorem prefix_space (Q : DigitPrime K) (n : ℕ) (le : i ≤ j) :
    Nat.card (truncateWord Q n le).ker = (Q.q^(j-i))^n := by
  have : NeZero Q.q := ⟨Q.prime_q.ne_zero⟩
  have c (u : ℕ) : Nat.card (Word Q n u) = (Q.q^u)^n := by
    unfold Word
    rw [Nat.card_eq_fintype_card,Fintype.card_fun,Fintype.card_fin,ZMod.card]
  have h := exact_size (residual (truncateWord Q n le) (prefix_onto Q n le))
  rw [c,c] at h
  apply Nat.eq_of_mul_eq_mul_left (show 0 < (Q.q^i)^n from pow_pos (pow_pos Q.q_pos _) _)
  rw [← h,← mul_pow,← pow_add,Nat.add_sub_of_le le]

theorem prefix_minimum {W : Type} [Finite W] (le : i ≤ j)
    (onto : Function.Surjective (tops Q m j y)) (msg : E → W)
    (ok : ∀ x z, tops Q m i y x = tops Q m i y z →
      msg x = msg z → tops Q m j y x = tops Q m j y z) :
    (Q.q^(j-i))^n ≤ Nat.card W := by
  rw [← prefix_space Q n le]
  apply necessary (residual (truncateWord Q n le) (prefix_onto Q n le)) onto msg
  intro x z h
  change (truncateWord Q n le ∘ tops Q m j y) x = (truncateWord Q n le ∘ tops Q m j y) z at h
  rw [prefix_tops le] at h
  exact ok x z h

variable [Finite E] [Fintype ι]

/-- What remains after a balanced readout can be charged on the residual alphabet. -/
theorem extension {A B D : Type} [Finite A] [Finite B] [Finite D]
    [Nonempty B] [Nonempty D] (e : A ≃ B × D) (z : E → A) :
    jointGain G J V a n z - jointGain G J V a n (fun x => (e (z x)).1) ≤
      price (id : A → A) n - price (id : B → B) n := by
  let b := fun x => (e (z x)).1
  let d := fun x => (e (z x)).2
  have eq : View.copy finalSite z = View.copy finalSite b ⊔ View.copy finalSite d := by
    ext u x x'
    rw [View.rel_sup,View.rel_copy,View.rel_copy,View.rel_copy]
    constructor
    · intro h
      exact ⟨fun hu => congrArg (fun w => (e w).1) (h hu),
        fun hu => congrArg (fun w => (e w).2) (h hu)⟩
    · exact fun h hu => e.injective (Prod.ext (h.1 hu) (h.2 hu))
  have c := copy_bound (J:=J) (V:=V.withLows a ⊔ View.copy finalSite b) id d
  rw [Set.range_id,Nat.card_univ,Function.id_comp] at c
  change jointGain G J V a n z - jointGain G J V a n b ≤ _
  unfold jointGain price
  rw [eq,← sup_assoc,Set.range_id,Set.range_id,Nat.card_univ,Nat.card_univ,log_size e,
    div_right_comm (log (Nat.card B) + _),div_right_comm (log (Nat.card B)),
    ← sub_div,← sub_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  linarith only [c]

theorem step_bound [NeZero n] (le : i ≤ j) :
    jointGain G J V a n (tops Q m j y) - jointGain G J V a n (tops Q m i y)
      ∈ Set.Icc 0 ((j-i:ℕ) * log Q.q / 100) := by
  have : NeZero Q.q := ⟨Q.prime_q.ne_zero⟩
  refine ⟨sub_nonneg.mpr (Half.more le),?_⟩
  have h := extension (G:=G) (J:=J) (V:=V) (a:=a) (n:=n)
    (residual (truncateWord Q n le) (prefix_onto Q n le)) (tops Q m j y)
  change jointGain G J V a n (tops Q m j y) -
    jointGain G J V a n (truncateWord Q n le ∘ tops Q m j y) ≤ _ at h
  rw [prefix_tops le,ByBudget.value,ByBudget.value] at h
  rw [Nat.cast_sub le,sub_mul,sub_div]
  exact h

theorem Universal.prefix_all (u : Universal Q s G J C k L V a y) (hi : i ≤ k) :
    Function.Surjective (tops Q s.m i y) ∧
    ∀ (X : Type) (f : Word Q n i → X),
      price f n - L ≤ jointGain G J V a n (f ∘ tops Q s.m i y) := by
  have onto := prefix_onto Q n hi
  have eq := prefix_tops (Q:=Q) (m:=s.m) (y:=y) hi
  refine ⟨eq ▸ onto.comp u.onto,fun X f => ?_⟩
  have lo := u.all X (f ∘ truncateWord Q n hi)
  rw [price_comp f onto,Function.comp_assoc,eq] at lo
  exact lo

theorem Universal.every [NeZero n] (u : Universal Q s G J C k L V a y) (i : ℕ) :
    (min i k:ℕ) * log Q.q / 100 - L ≤ jointGain G J V a n (tops Q s.m i y) := by
  have h := (u.prefix_all (min_le_right i k)).2 _ id
  rw [ByBudget.value,Function.id_comp] at h
  exact h.trans (Half.more (min_le_left i k))

section
variable {A : Type} [Field A] {H : ColdPrice A} {σ : K →+* A} [Nonempty E]

theorem Universal.prefix_range (u : Universal Q s (H.restrict σ) J C k L V a y)
    (red : IsReduction (H.global σ) Q.res J) (hi : i ≤ k) (f : Word Q n i → X) :
    jointGain (H.restrict σ) J V a n (f ∘ tops Q s.m i y) ∈
      Set.Icc (price f n - L) (price f n) := by
  have : NeZero Q.q := ⟨Q.prime_q.ne_zero⟩
  exact ⟨(u.prefix_all hi).2 _ _,ceiling red u.adm.low f _⟩

theorem Universal.interval [NeZero n] (u : Universal Q s (H.restrict σ) J C k L V a y)
    (red : IsReduction (H.global σ) Q.res J) (i : ℕ) :
    jointGain (H.restrict σ) J V a n (tops Q s.m i y) ∈
      Set.Icc ((min i k:ℕ) * log Q.q / 100 - L) (i * log Q.q / 100) := by
  have : NeZero Q.q := ⟨Q.prime_q.ne_zero⟩
  refine ⟨u.every i,?_⟩
  have h := ceiling red u.adm.low id (tops Q s.m i y)
  rwa [ByBudget.value,Function.id_comp] at h
end

def deficitAt (G : ColdPrice K) (J : ColdPrice (ZMod Q.q)) (V : View Plane E)
    (a : ι → Low Q E) (y : Fin n → E → 𝓞 K) (m i : ℕ) : ℝ :=
  i * log Q.q / 100 - jointGain G J V a n (tops Q m i y)

theorem growing [NeZero n] : Monotone (deficitAt G J V a y m) := by
  intro i j le
  have h := (step_bound (G:=G) (J:=J) (V:=V) (a:=a) (m:=m) (y:=y) le).2
  rw [Nat.cast_sub le] at h
  unfold deficitAt
  linarith only [h]

theorem Universal.total [Nonempty E] [NeZero n] {A : Type} [Field A]
    {H : ColdPrice A} {σ : K →+* A} (u : Universal Q s (H.restrict σ) J C k L V a y)
    (red : IsReduction (H.global σ) Q.res J)
    {t : ℕ → ℕ} (ht : Monotone t) (r : ℕ) (fit : t r ≤ k) :
    let D := deficitAt (H.restrict σ) J V a y s.m
    (∑ b ∈ Finset.range r, (D (t (b+1)) - D (t b))) ∈ Set.Icc 0 L := by
  let D := deficitAt (H.restrict σ) J V a y s.m
  change (∑ b ∈ Finset.range r, (D (t (b+1)) - D (t b))) ∈ _
  rw [Finset.sum_range_sub (fun b => D (t b))]
  refine ⟨sub_nonneg.mpr (growing (ht (Nat.zero_le r))),?_⟩
  have a₀ := (u.interval red (t 0)).2
  have b₀ := (u.interval red (t r)).1
  rw [min_eq_left fit] at b₀
  unfold D deficitAt
  linarith only [a₀,b₀]

#print axioms prefix_space
#print axioms prefix_minimum
#print axioms extension
#print axioms step_bound
#print axioms Universal.prefix_all
#print axioms Universal.every
#print axioms Universal.prefix_range
#print axioms Universal.interval
#print axioms growing
#print axioms Universal.total
end OrbArithmetic.Channel
