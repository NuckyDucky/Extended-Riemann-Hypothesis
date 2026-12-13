import OrbitObstruction

/-!
# A growing range of simultaneous prime tests

One base cutoff controls each finite rectangle of indices. Inverting
these cutoffs gives a monotone range tending to infinity. There is no
assertion of an effective growth rate. All recentered tests retain their
own auxiliary exponent, including at physical J = 0.
-/
namespace FieldTarget.OrbitHorizon
open Filter OrbitRecenter
open OrbitRescale (exponent)
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes

variable {ι : Type*} {q d A J b : ℕ} {w : ι → Nat.Primes → ℝ} {c c' k : ℝ}

def Raw (q d : ℕ) (w : ι → Nat.Primes → ℝ) (b J : ℕ) (c : ℝ) : Prop :=
  let m := b^J
  ∀ u : ℕ, m = q^u → ∀ L core H, RegularL b m q L core → RegularH b m c H →
    ∀ i, ¬ BandExcess b m q H core d (w i)

structure AtBase (q d : ℕ) (w : ι → Nat.Primes → ℝ) (b A J : ℕ) (c k : ℝ) : Prop where
  raw : Raw q d w b J c ↔ 0 < J
  inhabited : let m := b^J
    ∀ u : ℕ, m = q^u → ∀ L core H, RegularL b m q L core → RegularH b m c H →
      H.carrier.Nonempty → ∀ i, ¬ BandExcess b m q H core d (w i)
  cap : ImageCap A J q b c d w
  realized : ImageCap A J q b k d w
  frame : ∃ n : ℕ, let t := q^n
    Frame A J q b t ∧ ∃ L core H, RegularL t (t ^ exponent A J) q L core ∧
      RegularH t (t ^ exponent A J) k H ∧ H.carrier.Nonempty

theorem regular_mono {m : ℕ} {H : Band} (hc : 0 < c) (hle : c ≤ c')
    (h : RegularH b m c' H) : RegularH b m c H := by
  have hm : 0 ≤ Real.log m := by
    rcases Nat.eq_zero_or_pos m with rfl | hp
    · simp
    · exact Real.log_nonneg (by exact_mod_cast hp)
  have hi : c'⁻¹ ≤ c⁻¹ := by simpa only [one_div] using one_div_le_one_div_of_le hc hle
  exact ⟨h.subset,(mul_le_mul_of_nonneg_right hle hm).trans h.le_card,
    h.card_le.trans (mul_le_mul_of_nonneg_right hi hm),
    fun i hi => hle.trans (h.length i hi)⟩

theorem raw_mono (hc : 0 < c) (hle : c ≤ c') (h : Raw q d w b J c) : Raw q d w b J c' :=
  fun u hu L core H hL hH => h u hu L core H hL (regular_mono hc hle hH)

theorem image_mono (hc : 0 < c) (hle : c ≤ c') (h : ImageCap A J q b c d w) :
    ImageCap A J q b c' d w := by
  obtain ⟨n,f,hcap⟩ := h
  exact ⟨n,f,fun L core H hL hH => hcap L core H hL (regular_mono hc hle hH)⟩

/-- A monotone diagonal respecting both coordinates, even at small bases. -/
theorem diagonal {P : ℕ → ℕ → ℕ → ℕ → Prop}
    (h : ∀ n A J, 2 ≤ A → ∀ᶠ b : ℕ in atTop, P n A J b) :
    ∃ R : ℕ → ℕ, Monotone R ∧ Tendsto R atTop atTop ∧
      ∀ b A J, 2 ≤ A → A ≤ R b → J ≤ R b → P (R b) A J b := by
  classical
  have boxes (n : ℕ) : ∀ᶠ b : ℕ in atTop,
      ∀ A ∈ Finset.Iic n, ∀ J ∈ Finset.Iic n, 2 ≤ A → P n A J b := by
    apply (eventually_all_finset _).mpr
    intro A _
    apply (eventually_all_finset _).mpr
    intro J _
    by_cases ha : 2 ≤ A
    · filter_upwards [h n A J ha] with b hb _
      exact hb
    · filter_upwards with b hab
      exact (ha hab).elim
  choose T hT using fun n => eventually_atTop.mp (boxes n)
  let good (b n : ℕ) := n = 0 ∨ T n ≤ b
  let R (b : ℕ) := Nat.findGreatest (good b) b
  refine ⟨R,fun x y hxy => Nat.findGreatest_mono (P := good x) (Q := good y)
    (fun _ hx => Or.imp_right (fun hle => hle.trans hxy) hx) hxy,?_,?_⟩
  · apply tendsto_atTop.2
    intro n
    filter_upwards [eventually_ge_atTop n,eventually_ge_atTop (T n)] with b hn hb
    exact Nat.le_findGreatest (P := good b) hn (Or.inr hb)
  · intro b A J ha hA hJ
    have hr : good b (R b) := Nat.findGreatest_spec (P := good b)
      (Nat.zero_le b) (Or.inl rfl)
    exact hT (R b) b (hr.resolve_left (by omega)) A (Finset.mem_Iic.mpr hA)
      J (Finset.mem_Iic.mpr hJ) ha

variable [Nonempty ι]

private theorem zero (hq : 2 ≤ q) : ∀ᶠ b : ℕ in atTop, ∀ c : ℝ, 0 < c →
    ¬ Raw q d w b 0 c := by
  filter_upwards [OrbitZero.degenerate hq 1 one_pos] with b hb c hc h
  obtain ⟨L,core,H,hL,hH,_,he⟩ := hb
  have hh : RegularH b 1 c H := by
    have hem : H.intervals = ∅ :=
      Finset.card_eq_zero.mp (by simpa [Band.card] using hH.card_le)
    exact ⟨hH.subset,by simp [Band.card,hem],by simp [Band.card,hem],
      fun i hi => False.elim (by simp [hem] at hi)⟩
  unfold Raw at h
  simp only [pow_zero] at h
  obtain ⟨i⟩ := ‹Nonempty ι›
  exact h 0 (pow_zero q).symm L core H hL hh i (he d (w i))

private theorem fixed (hq : 2 ≤ q)
    (h : ∀ J : ℕ, 0 < J → ∀ c : ℝ, 0 < c → OrbitRange.Bound q J d c w)
    (A J : ℕ) :
    ∃ k : ℝ, 0 < k ∧ (2 ≤ A → ∀ c : ℝ, 0 < c → ∀ᶠ b : ℕ in atTop,
      ∀ c' : ℝ, c ≤ c' → AtBase q d w b A J c' k) := by
  by_cases ha : 2 ≤ A
  swap
  · exact ⟨1,one_pos,fun hA => (ha hA).elim⟩
  have hj := OrbitRescale.pos (J := J) ha
  obtain ⟨k,hk,ht⟩ := OrbitRegular.regular hq hj
  refine ⟨k,hk,fun _ c hc => ?_⟩
  have hr : ∀ᶠ b : ℕ in atTop, 0 < J → Raw q d w b J c := by
    by_cases hJ : 0 < J
    · filter_upwards [show ∀ᶠ b : ℕ in atTop, Raw q d w b J c from h J hJ c hc] with b hb _
      exact hb
    · filter_upwards with b hJ'
      exact (hJ hJ').elim
  have hi := OrbitRange.inhabited (J := J) (fun hJ => h J hJ c hc)
  unfold OrbitRange.InhabitedBound at hi
  filter_upwards [hr,hi,zero (d := d) (w := w) hq,
    digit_cap ha J hq (h _ hj c hc),digit_cap ha J hq (h _ hj k hk),
    digit ha J hq ht] with b hb hb' hz hcap hcap' hf c' hle
  refine ⟨⟨?_,fun hJ => raw_mono hc hle (hb hJ)⟩,?_,image_mono hc hle hcap,hcap',hf⟩
  · intro hraw
    by_contra! hJ
    exact hz c' (hc.trans_le hle) (by simpa only [Nat.eq_zero_of_le_zero hJ] using hraw)
  · exact fun u hu L core H hL hH => hb' u hu L core H hL (regular_mono hc hle hH)

/-- Both indices grow simultaneously. The prescribed floor may vary by pair,
and all larger regularity constants are covered at the same base. -/
theorem floors (hq : 2 ≤ q)
    (h : ∀ J : ℕ, 0 < J → ∀ c : ℝ, 0 < c → OrbitRange.Bound q J d c w)
    (p : ℕ → ℕ → ℕ → ℝ) (hp : ∀ n A J, 0 < p n A J) :
    ∃ (k : ℕ → ℕ → ℝ) (R : ℕ → ℕ), Monotone R ∧ Tendsto R atTop atTop ∧
      (∀ A J, 0 < k A J) ∧ ∀ b A J, 2 ≤ A → A ≤ R b → J ≤ R b →
        ∀ c : ℝ, p (R b) A J ≤ c → AtBase q d w b A J c (k A J) := by
  choose k hk hfix using fixed hq h
  obtain ⟨R,hm,ht,hr⟩ := diagonal
    (P := fun n A J b => ∀ c : ℝ, p n A J ≤ c → AtBase q d w b A J c (k A J))
    (fun n A J ha => hfix A J ha _ (hp n A J))
  exact ⟨k,R,hm,ht,hk,hr⟩

theorem growing (hq : 2 ≤ q)
    (h : ∀ J : ℕ, 0 < J → ∀ c : ℝ, 0 < c → OrbitRange.Bound q J d c w)
    (p : ℕ → ℕ → ℝ) (hp : ∀ A J, 0 < p A J) :
    ∃ (k : ℕ → ℕ → ℝ) (R : ℕ → ℕ), Monotone R ∧ Tendsto R atTop atTop ∧
      (∀ A J, 0 < k A J) ∧ ∀ b A J, 2 ≤ A → A ≤ R b → J ≤ R b →
        AtBase q d w b A J (p A J) (k A J) := by
  obtain ⟨k,R,hm,ht,hk,hr⟩ := floors hq h (fun _ => p) (fun _ => hp)
  exact ⟨k,R,hm,ht,hk,fun b A J ha hA hJ => hr b A J ha hA hJ _ le_rfl⟩

theorem shrinking (hq : 2 ≤ q)
    (h : ∀ J : ℕ, 0 < J → ∀ c : ℝ, 0 < c → OrbitRange.Bound q J d c w) :
    ∃ (k : ℕ → ℕ → ℝ) (R : ℕ → ℕ), Monotone R ∧ Tendsto R atTop atTop ∧
      (∀ A J, 0 < k A J) ∧ ∀ b A J, 2 ≤ A → A ≤ R b → J ≤ R b →
        ∀ c : ℝ, 1 / ((R b : ℝ) + 1) ≤ c → AtBase q d w b A J c (k A J) :=
  floors hq h (fun n _ _ => 1 / ((n : ℝ) + 1)) (by intros; positivity)

end FieldTarget.OrbitHorizon

#print axioms FieldTarget.OrbitHorizon.regular_mono
#print axioms FieldTarget.OrbitHorizon.raw_mono
#print axioms FieldTarget.OrbitHorizon.image_mono
#print axioms FieldTarget.OrbitHorizon.diagonal
#print axioms FieldTarget.OrbitHorizon.floors
#print axioms FieldTarget.OrbitHorizon.growing
#print axioms FieldTarget.OrbitHorizon.shrinking
