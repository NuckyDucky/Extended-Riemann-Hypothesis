import OrbitAny
import OrbitPacking

/-!
# Dilation capacity and simultaneous sampling

Disjoint intervals of log length at least c occupy at most 2 log b.
The count bounds therefore force a finite range of admissible exponents
for each fixed c. The sampler retains its full conclusion for any exponent
admitting a regular dilation band at that base.
-/
namespace FieldTarget.OrbitCapacity
open Filter Real
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes

variable {b J q : ℕ} {c : ℝ} {H : Band}

/-- Remove the leftmost interval, charging c against the remaining span. -/
private theorem fit (h : RegularH b (b^J) c H) (S : Finset (ℝ × ℝ))
    (hS : S ⊆ H.intervals) (l u : ℝ) (hlu : l ≤ u)
    (bounds : ∀ i ∈ S, l ≤ log i.1 ∧ log i.2 ≤ u) : (S.card:ℝ)*c ≤ u-l := by
  induction S using Finset.strongInductionOn generalizing l with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl | hn
    · simpa using sub_nonneg.mpr hlu
    obtain ⟨i,hi,hmin⟩ := S.exists_min_image Prod.fst hn
    have hrest : ((S.erase i).card:ℝ)*c ≤ u-log i.2 := by
      apply ih _ (Finset.erase_ssubset hi) ((Finset.erase_subset _ _).trans hS)
        (log i.2) (bounds i hi).2
      intro j hj
      obtain ⟨hne,hj'⟩ := Finset.mem_erase.mp hj
      have hlt := (hmin j hj').trans_lt (H.lt j (hS hj'))
      have hsep := (H.separated i (hS hi) j (hS hj') hne.symm).resolve_right hlt.not_ge
      exact ⟨log_le_log ((H.pos i (hS hi)).trans (H.lt i (hS hi))) hsep,(bounds j hj').2⟩
    rw [← Finset.card_erase_add_one hi,Nat.cast_add,Nat.cast_one]
    linarith only [hrest,h.length i (hS hi),(bounds i hi).1]

theorem span (hb : 2 ≤ b) (h : RegularH b (b^J) c H) :
    (H.card:ℝ)*c ≤ 2*log b := by
  have hb1 : 1 < (b:ℝ) := by exact_mod_cast hb
  have hb0 := zero_lt_one.trans hb1
  rw [show 2*log b = log b - -log b by ring]
  apply fit h H.intervals (Finset.Subset.refl _) (-log b) (log b) (by linarith [log_pos hb1])
  intro i hi
  have hlt := H.lt i hi
  have h₁ := (h.subset (H.interval_subset hi ⟨le_rfl,hlt.le⟩)).1
  have h₂ := (h.subset (H.interval_subset hi ⟨hlt.le,le_rfl⟩)).2
  exact ⟨by simpa only [one_div,log_inv] using log_le_log (by positivity) h₁,
    log_le_log ((H.pos i hi).trans hlt) h₂⟩

theorem packing (hb : 2 ≤ b) (hc : 0 < c) (h : RegularH b (b^J) c H) :
    c^2 * (J:ℝ) ≤ 2 := by
  have hlo := h.le_card
  rw [Nat.cast_pow,log_pow] at hlo
  apply le_of_mul_le_mul_right _ (log_pos (show 1 < (b:ℝ) by exact_mod_cast hb))
  linarith only [span hb h,mul_le_mul_of_nonneg_right hlo hc.le]

theorem unit (hb : 2 ≤ b) (hJ : 0 < J) (hc : 0 < c) (h : RegularH b (b^J) c H) :
    c ≤ 1 := by
  have hm : 1 < ((b^J:ℕ):ℝ) := by
    exact_mod_cast one_lt_pow₀ (show 1 < b from hb) hJ.ne'
  have hh := le_of_mul_le_mul_right (h.le_card.trans h.card_le) (log_pos hm)
  nlinarith only [mul_le_mul_of_nonneg_right hh hc.le,inv_mul_cancel₀ hc.ne']

theorem variable_c (hq : 2 ≤ q) :
    ∀ᶠ b : ℕ in atTop, ∀ J : ℕ, ∀ c : ℝ, 0 < c → (4000/c^2)^2 ≤ b →
      ∀ H : Band, RegularH b (b^J) c H → OrbitAny.AtScale q b (b^J) := by
  filter_upwards [OrbitAny.simultaneous hq,eventually_ge_atTop 2] with b hs hb J c hc hsize H hH
  apply hs
  have hle : 2*(1000*(J:ℝ)) ≤ 4000/c^2 := by
    rw [le_div_iff₀ (by positivity)]
    linarith only [packing hb hc hH]
  exact (pow_le_pow_left₀ (by positivity) hle 2).trans hsize

theorem fixed (hq : 2 ≤ q) (hc : 0 < c) :
    ∀ᶠ b : ℕ in atTop, ∀ J : ℕ, ∀ H : Band, RegularH b (b^J) c H →
      OrbitAny.AtScale q b (b^J) := by
  filter_upwards [variable_c hq,tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop ((4000/c^2)^2))] with b h hb J
  exact h J c hc hb

/-- The integer count criterion includes the endpoints of the available span. -/
theorem count_iff (hb : 2 ≤ b) (hc : 0 < c) (n : ℕ) :
    (∃ H : Band, RegularH b (b^J) c H ∧ H.card = n) ↔
      c * log ((b^J:ℕ):ℝ) ≤ n ∧ (n:ℝ) ≤ c⁻¹ * log ((b^J:ℕ):ℝ) ∧
      (n:ℝ)*c ≤ 2*log b := by
  constructor
  · rintro ⟨H,h,rfl⟩
    exact ⟨h.le_card,h.card_le,span hb h⟩
  rintro ⟨hlo,hhi,hfit⟩
  have hfit' : (n:ℝ)*c ≤ log b - -log b := by linarith only [hfit]
  obtain ⟨H,hcard,_,hlen,hwin⟩ := OrbitPacking.fill (P := fun _ => True)
    hc hc n hfit' (fun t _ _ => ⟨t,le_rfl,le_rfl,fun _ _ => trivial⟩)
  refine ⟨H,⟨?_,by rwa [hcard],by rwa [hcard],fun i hi => (hlen i hi).ge⟩,hcard⟩
  intro s hs
  have hb0 : 0 < (b:ℝ) := by exact_mod_cast (show 0 < b by omega)
  have hs0 := H.pos_of_mem hs
  obtain ⟨hl,hr⟩ := (hwin s hs).1
  constructor
  · rw [one_div,← log_le_log_iff (by positivity) hs0,log_inv]
    linarith only [hl,hfit']
  · apply (log_le_log_iff hs0 hb0).mp
    linarith only [hr,hfit']

/-- The two strict capacity inequalities suffice at every sufficiently large base. -/
theorem eventual (hc : 0 < c) (hu : c < 1) (hp : c^2*(J:ℝ) < 2) (hj : 0 < J) :
    ∀ᶠ b : ℕ in atTop, ∃ H : Band, RegularH b (b^J) c H := by
  have hci : c < c⁻¹ := by
    rw [← one_div,lt_div_iff₀ hc]
    nlinarith only [hc,hu]
  have hdiff : 0 < (c⁻¹-c)*(J:ℝ) := mul_pos (sub_pos.mpr hci) (Nat.cast_pos.mpr hj)
  have ht : Tendsto (fun b : ℕ => log b) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 2,
    (ht.const_mul_atTop hdiff).eventually (eventually_ge_atTop 1),
    (ht.const_mul_atTop (sub_pos.mpr hp)).eventually (eventually_ge_atTop c)]
    with b hb h1 h2
  let n := ⌈c * log ((b^J:ℕ):ℝ)⌉₊
  suffices h : ∃ H : Band, RegularH b (b^J) c H ∧ H.card = n from
    h.imp (fun _ hh => hh.1)
  apply (count_iff hb hc n).mpr
  refine ⟨Nat.le_ceil _,?_⟩
  have hm : 1 < ((b^J:ℕ):ℝ) := by
    exact_mod_cast one_lt_pow₀ (show 1 < b from hb) hj.ne'
  have hn : (n:ℝ) < c * log ((b^J:ℕ):ℝ) + 1 :=
    Nat.ceil_lt_add_one (mul_nonneg hc.le (log_pos hm).le)
  rw [Nat.cast_pow,log_pow] at hn ⊢
  constructor
  · linarith only [h1,hn]
  · linarith only [h2,mul_lt_mul_of_pos_right hn hc]

end FieldTarget.OrbitCapacity

#print axioms FieldTarget.OrbitCapacity.span
#print axioms FieldTarget.OrbitCapacity.packing
#print axioms FieldTarget.OrbitCapacity.unit
#print axioms FieldTarget.OrbitCapacity.variable_c
#print axioms FieldTarget.OrbitCapacity.fixed
#print axioms FieldTarget.OrbitCapacity.count_iff
#print axioms FieldTarget.OrbitCapacity.eventual
