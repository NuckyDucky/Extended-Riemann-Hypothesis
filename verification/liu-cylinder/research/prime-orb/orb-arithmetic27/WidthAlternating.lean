import WidthUnique

/-! ## One component per sample in a descending alternating sequence -/
noncomputable section
namespace OrbArithmetic.Peak
open Filter Real Finset NumberField
open OAI.NumberTheory.ExtendedRiemannHypothesis Primes
open OrbArithmetic.Points OrbArithmetic.Sharp OrbArithmetic.Varying
open scoped Classical Topology
set_option maxHeartbeats 1000000
set_option maxRecDepth 6000
set_option linter.concreteInstances false

variable {K : Type} [Field K] [NumberField K] {q : ℕ} {sa : ScaleParams} {s : Scale q sa}


variable {n : ℕ} {T : Band} {Q b : ℝ} {x : Fin n → ℝ}

/-- Starting at the largest sample, take every other point.
Selected points are required in the interior, missed ones outside the closed band. -/
structure Alternating (T : Band) (Q b : ℝ) (x : Fin n → ℝ) : Prop where
  hq : 1 < Q
  fund : T.Fundamental Q
  bound : ∀ z ∈ T.carrier, z ≤ b
  dec : StrictAnti x
  pos : ∀ i, 0 < x i
  low : ∀ i, b < x i * Q
  high : ∀ i, x i < b
  take : ∀ i, i.val % 2 = 0 → x i ∈ interior T.carrier
  drop : ∀ i, i.val % 2 ≠ 0 → x i ∉ T.carrier

namespace Alternating
variable (a : Alternating T Q b x)
include a

lemma representative (i : Fin n) :
    ∃ k : ℤ, k ≤ 0 ∧ (k = 0 ↔ i.val % 2 = 0) ∧
      ∃ c : T.intervals, x i * Q^k ∈ Set.Icc c.val.1 c.val.2 := by
  by_cases e : i.val % 2 = 0
  · obtain ⟨c,hc,h⟩ := T.mem_carrier.mp (interior_subset (a.take i e))
    exact ⟨0,le_rfl,iff_of_true rfl e,⟨c,hc⟩,by simpa using h⟩
  obtain ⟨k,hk⟩ := a.fund.covers (x i) (a.pos i)
  have neg : k < 0 := by
    by_contra! h
    rcases h.eq_or_lt with z|p
    · exact a.drop i e (by simpa [← z] using hk)
    · have v := mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ a.hq.le
        (show (1 : ℤ) ≤ k by omega)) (a.pos i).le
      rw [zpow_one] at v
      exact (a.low i).not_ge (v.trans (a.bound _ hk))
  obtain ⟨c,hc,h⟩ := T.mem_carrier.mp hk
  exact ⟨k,neg.le,iff_of_false neg.ne e,⟨c,hc⟩,h⟩

omit a in
lemma inside (c : T.intervals) {v w y : ℝ}
    (hv : v ∈ Set.Icc c.val.1 c.val.2) (hw : w ∈ Set.Icc c.val.1 c.val.2)
    (lo : v < y) (hi : y < w) : y ∈ interior T.carrier :=
  interior_maximal (Set.Ioo_subset_Icc_self.trans (T.interval_subset c.property)) isOpen_Ioo
    ⟨hv.1.trans_lt lo,hi.trans_le hw.2⟩

lemma separate_levels {i j : Fin n} {k l : ℤ}
    (ek : k = 0 ↔ i.val % 2 = 0) (le : l ≤ 0) (lt : k < l)
    (c : T.intervals) (hi : x i * Q^k ∈ Set.Icc c.val.1 c.val.2)
    (hj : x j * Q^l ∈ Set.Icc c.val.1 c.val.2) : False := by
  have kn := (lt.trans_le le).ne
  have odd := mt ek.mpr kn
  let z : Fin n := ⟨0,by omega⟩
  have first : z < i := by change 0 < i.val;omega
  have qp := zero_lt_one.trans a.hq
  have v : x z * Q^k < x j * Q^l := by
    calc
      _ < (x j * Q) * Q^k :=
        mul_lt_mul_of_pos_right ((a.high z).trans (a.low j)) (zpow_pos qp _)
      _ = x j * Q^(k+1) := by rw [zpow_add₀ qp.ne',zpow_one];ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ a.hq.le
        (show k+1 ≤ l by omega)) (a.pos j).le
  exact kn (interior_unique a.hq a.fund (a.take z rfl)
    (inside c hi hj (mul_lt_mul_of_pos_right (a.dec first) (zpow_pos qp _)) v))


lemma separate_same {i j : Fin n} {k : ℤ} (ij : i < j)
    (ei : k = 0 ↔ i.val % 2 = 0) (ej : k = 0 ↔ j.val % 2 = 0)
    (c : T.intervals) (hi : x i * Q^k ∈ Set.Icc c.val.1 c.val.2)
    (hj : x j * Q^k ∈ Set.Icc c.val.1 c.val.2) : False := by
  let z : Fin n := ⟨i.val+1,by omega⟩
  have iz : i < z := by change i.val < i.val+1;omega
  have zj : z < j := by change i.val+1 < j.val;omega
  have qp := zpow_pos (zero_lt_one.trans a.hq) k
  have mem := inside c hj hi (mul_lt_mul_of_pos_right (a.dec zj) qp)
    (mul_lt_mul_of_pos_right (a.dec iz) qp)
  by_cases ne : k = 0
  · have even := ei.mp ne
    have odd : z.val % 2 ≠ 0 := by change (i.val+1)%2 ≠ 0;omega
    exact a.drop z odd (interior_subset (by simpa [ne] using mem))
  · have odd := mt ei.mpr ne
    have even : z.val % 2 = 0 := by change (i.val+1)%2 = 0;omega
    exact ne (interior_unique a.hq a.fund (a.take z even) mem)

theorem count : n ≤ T.card := by
  choose k neg ek c hc using a.representative
  have inj : Function.Injective c := by
    intro i j eq
    have hi := hc i
    rw [eq] at hi
    rcases lt_trichotomy (k i) (k j) with l|e|l
    · exact (a.separate_levels (ek i) (neg j) l _ hi (hc j)).elim
    · have ei := ek i
      rw [e] at hi ei
      rcases lt_trichotomy i j with h|h|h
      · exact (a.separate_same h ei (ek j) _ hi (hc j)).elim
      · exact h
      · exact (a.separate_same h (ek j) ei _ (hc j) hi).elim
    · exact (a.separate_levels (ek j) (neg i) l _ (hc j) hi).elim
  simpa only [Fintype.card_fin,Fintype.card_coe,Band.card] using
    Fintype.card_le_of_injective c inj
end Alternating

#print axioms Alternating.representative
#print axioms Alternating.count
end OrbArithmetic.Peak
