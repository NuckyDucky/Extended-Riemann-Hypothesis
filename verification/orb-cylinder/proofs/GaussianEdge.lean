import LiuAverageField
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp

/-! Exact right-limit recovery at the original closed Gaussian cutoff. -/
noncomputable section
namespace FieldTarget.GaussianLabels
open Filter Real Topology Finset LiuAverage LiuDifference LiuPrime
open scoped Classical

def L (δ : ℝ) (i : ℕ) (T : ℝ) := T - (i:ℝ)/T - δ*T/20000
def U (δ : ℝ) (i : ℕ) (T : ℝ) := T - (i:ℝ)/T + δ*T/20000
def window (δ : ℝ) (i : ℕ) (T : ℝ) := (support_exists δ T i).choose
def reading (f : Nat.Primes → ℝ) (δ : ℝ) (i : ℕ) (T : ℝ) :=
  ∑ p ∈ window δ i T, f p * term δ T i p

theorem in_window (δ : ℝ) (i : ℕ) (T : ℝ) (p : Nat.Primes) :
    p ∈ window δ i T ↔ L δ i T ≤ log p.val ∧ log p.val ≤ U δ i T := by
  rw [window, (support_exists δ T i).choose_spec p, abs_le]
  unfold L U
  constructor <;> intro h <;> constructor <;> linarith

variable {δ T : ℝ} {i : ℕ} {p : Nat.Primes}

theorem after (hd : 0 < δ) (hd' : δ ≤ 1/16) (ht : 0 < T)
    (hp : log p.val = L δ i T) :
    ∀ᶠ t in 𝓝[>] T, window δ i t = (window δ i T).erase p := by
  have cl : ContinuousAt (L δ i) T := by unfold L; fun_prop (disch := positivity)
  have cu : ContinuousAt (U δ i) T := by unfold U; fun_prop (disch := positivity)
  let B := {q : Nat.Primes | log q.val ≤ U δ i T + 1}
  have hb : B.Finite := by
    apply ((Set.finite_le_nat ⌊exp (U δ i T + 1)⌋₊).preimage
      Nat.Primes.coe_nat_injective.injOn).subset
    intro q hq
    apply Nat.le_floor
    exact (log_le_iff_le_exp (by exact_mod_cast q.property.pos)).mp hq
  have hs : ∀ᶠ t in 𝓝 T, ∀ q ∈ B,
      (L δ i T < log q.val → L δ i t < log q.val) ∧
      (U δ i T < log q.val → U δ i t < log q.val) := by
    refine (eventually_all_finite hb).mpr fun q _ => ?_
    apply Eventually.and
    · by_cases h : L δ i T < log q.val
      · exact (cl.eventually (gt_mem_nhds h)).mono fun _ hh _ => hh
      · exact Eventually.of_forall fun _ hh => False.elim (h hh)
    · by_cases h : U δ i T < log q.val
      · exact (cu.eventually (gt_mem_nhds h)).mono fun _ hh _ => hh
      · exact Eventually.of_forall fun _ hh => False.elim (h hh)
  have hcap : ∀ᶠ t in 𝓝 T, U δ i t < U δ i T + 1 :=
    cu.eventually (gt_mem_nhds (by linarith))
  filter_upwards [hs.filter_mono nhdsWithin_le_nhds, hcap.filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with t hs' hu (htt : T < t)
  have hdiv := div_le_div_of_nonneg_left (show 0 ≤ (i:ℝ) by positivity) ht htt.le
  have hl : L δ i T < L δ i t := by
    unfold L
    nlinarith [mul_nonneg (sub_nonneg.mpr hd') (sub_nonneg.mpr htt.le)]
  have hh : U δ i T < U δ i t := by
    unfold U
    linarith [mul_pos hd (sub_pos.mpr htt)]
  ext q
  rw [mem_erase,in_window,in_window]
  constructor
  · rintro ⟨hx,hy⟩
    have hq : q ∈ B := hy.trans hu.le
    exact ⟨fun h => by subst q; linarith, hl.le.trans hx,
      le_of_not_gt fun hn => (hs' q hq).2 hn |>.not_ge hy⟩
  · rintro ⟨hne,hx,hy⟩
    have hq : q ∈ B := by change log q.val ≤ U δ i T + 1; linarith
    have hlt : L δ i T < log q.val := hx.lt_of_ne fun he => by
      apply hne
      apply Nat.Primes.coe_nat_injective
      exact_mod_cast log_injOn_pos (by rw [Set.mem_Ioi]; exact_mod_cast q.property.pos)
        (by rw [Set.mem_Ioi]; exact_mod_cast p.property.pos) (he.symm.trans hp.symm)
    exact ⟨((hs' q hq).1 hlt).le,hy.trans hh.le⟩

theorem edge_value (hd : 0 < δ) (ht : 0 < T) (hp : log p.val = L δ i T) :
    term δ T i p =
      (((p.val:ℝ)-1) / p.val^2 * log p.val) * exp (-1250*T) /
        sqrt (2*π*(δ^2/10^12*T)) := by
  have he : -(log p.val - (T - (i:ℝ)/T))^2 / (2*(δ^2/10^12*T)) = -1250*T := by
    rw [hp,L,sub_right_comm,sub_self,zero_sub]
    field_simp
    ring
  rw [term,gaussian,he,mul_div_assoc]

theorem jump (f : Nat.Primes → ℝ) (hd : 0 < δ) (hd' : δ ≤ 1/16) (ht : 0 < T)
    (hp : log p.val = L δ i T) :
    Tendsto (fun t => reading f δ i T - reading f δ i t) (𝓝[>] T)
      (𝓝 (f p * term δ T i p)) := by
  have hmem : p ∈ window δ i T := by
    rw [in_window,hp]
    exact ⟨le_rfl, by unfold L U; linarith [mul_pos hd ht]⟩
  let W := (window δ i T).erase p
  let g (t : ℝ) := ∑ q ∈ W, f q * term δ t i q
  have hcont : ContinuousAt g T := by
    unfold g term gaussian
    fun_prop (disch := positivity)
  have he : reading f δ i T - g T = f p * term δ T i p := by
    unfold g W reading
    exact sub_eq_of_eq_add' (sum_erase_add _ _ hmem).symm
  rw [← he]
  refine (tendsto_const_nhds.sub (hcont.continuousWithinAt (s := Set.Ioi T))).congr' ?_
  filter_upwards [after hd hd' ht hp] with t h
  simp only [reading,h,g,W]


def alpha (δ : ℝ) := 1 - δ - δ/20000

/-- A legal mesh index can exit at a prescribed log prime, within 1/T of
the extreme log point. The same index remains legal immediately to the right. -/
theorem hit (p : Nat.Primes) (hd : 0 < δ) (hd' : δ ≤ 1/16) :
    ∃ (T : ℝ) (i : ℕ), 0 < T ∧ log p.val = L δ i T ∧ (i:ℝ)/T ≤ δ*T ∧
      0 ≤ log p.val - alpha δ*T ∧ (log p.val - alpha δ*T)*T < 1 := by
  let b := 1 - δ/20000
  let a := alpha δ
  let x := log p.val
  have ha : 0 < a := by unfold a alpha; linarith
  have hx : 0 < x := log_pos (by exact_mod_cast p.property.one_lt)
  have hb : 0 < b := by unfold b; linarith
  have hab : b = a + δ := by unfold b a alpha; ring
  let X := x/a
  have hxX : x = a*X := by unfold X; field_simp
  have hX : 0 < X := by unfold X; positivity
  let i := ⌊δ*X^2⌋₊
  have hlo : (i:ℝ) ≤ δ*X^2 := Nat.floor_le (by positivity)
  have hhi : δ*X^2 < (i:ℝ)+1 := Nat.lt_floor_add_one _
  let y := sqrt (x^2+4*b*i)
  have hy : y^2 = x^2 + 4*b*i := Real.sq_sqrt (by positivity)
  have hy0 : 0 ≤ y := Real.sqrt_nonneg _
  let T := (x+y)/(2*b)
  have ht : 0 < T := by unfold T; positivity
  have hpoly : (i:ℝ) = b*T^2-x*T := by
    unfold T
    field_simp
    linarith
  have hf : δ*X^2-i = (X-T)*(b*T+δ*X) := by
    rw [hpoly,hxX,hab]
    ring
  have hden : 0 < b*T+δ*X := by positivity
  have hs : T ≤ X := by
    apply sub_nonneg.mp
    exact nonneg_of_mul_nonneg_left (by rw [← hf]; linarith) hden
  have he : 0 ≤ x-a*T := by rw [hxX]; nlinarith
  refine ⟨T,i,ht,?_,?_,he,?_⟩
  · change x = T - (i:ℝ)/T - δ*T/20000
    rw [hpoly]
    unfold b
    field_simp
    ring
  · rw [div_le_iff₀ ht,hpoly,hab]
    nlinarith [mul_nonneg he ht.le]
  · change (x-a*T)*T < 1
    have hl := mul_le_mul_of_nonneg_left
      (show a*T ≤ b*T+δ*X by rw [hab]; nlinarith) (sub_nonneg.mpr hs)
    rw [hxX]
    linarith


/-- A uniform error envelope on the permitted scale/shift region controls
the exiting coefficient. No restriction on the sign of f is needed. -/
theorem visible (f : Nat.Primes → ℝ) (hd : 0 < δ) (hd' : δ ≤ 1/16) (ht : 0 < T)
    (hp : log p.val = L δ i T) (hi : (i:ℝ)/T ≤ δ*T)
    (e : ℝ → ℝ) (he : ContinuousAt e T)
    (h : ∀ t, T ≤ t → (i:ℝ)/t ≤ δ*t → |reading f δ i t| ≤ e t) :
    |f p * term δ T i p| ≤ 2 * e T := by
  rw [two_mul]
  have he' : Tendsto e (𝓝[>] T) (𝓝 (e T)) := he.continuousWithinAt
  refine le_of_tendsto_of_tendsto (jump f hd hd' ht hp).abs (tendsto_const_nhds.add he') ?_
  filter_upwards [self_mem_nhdsWithin] with t (htt : T < t)
  have hdiv := div_le_div_of_nonneg_left (show 0 ≤ (i:ℝ) by positivity) ht htt.le
  have hi' : (i:ℝ)/t ≤ δ*t := hdiv.trans (hi.trans (mul_le_mul_of_nonneg_left htt.le hd.le))
  exact (abs_sub _ _).trans (add_le_add (h T le_rfl hi) (h t htt.le hi'))

theorem inverse (f : Nat.Primes → ℝ) (hd : 0 < δ) (hd' : δ ≤ 1/16)
    (h : ∀ (T : ℝ) (i : ℕ), 0 < T → (i:ℝ)/T ≤ δ*T → reading f δ i T = 0) :
    ∀ p, f p = 0 := by
  intro p
  obtain ⟨T,i,ht,hp,hi,_⟩ := hit p hd hd'
  have hm := visible f hd hd' ht hp hi (fun _ => 0) continuousAt_const
    (fun t htt hit' => by rw [h t i (ht.trans_le htt) hit',abs_zero])
  have hp1 : 1 < (p.val : ℝ) := by exact_mod_cast p.property.one_lt
  have hp0 : 0 < (p.val : ℝ) := by linarith
  have hlog := log_pos hp1
  have hpos : 0 < term δ T i p := by
    rw [edge_value hd ht hp]
    have hsub : 0 < (p.val : ℝ)-1 := by linarith
    positivity
  have hh : |f p * term δ T i p| ≤ 0 := by simpa using hm
  exact (mul_eq_zero.mp (abs_nonpos_iff.mp hh)).resolve_right hpos.ne'

end FieldTarget.GaussianLabels
#print axioms FieldTarget.GaussianLabels.jump
#print axioms FieldTarget.GaussianLabels.edge_value
#print axioms FieldTarget.GaussianLabels.hit
#print axioms FieldTarget.GaussianLabels.visible
#print axioms FieldTarget.GaussianLabels.inverse
