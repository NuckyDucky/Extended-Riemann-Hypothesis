import GreenQuatGuardPair

/-!
# Exchange form of the paint's signed net

`PaintVolumes` showed price = max(net,0) + 𝒜 with net = P − N. Here the net
is moved off the dyadic tree and onto one interval of primes, the discrete
twin of `GreenQuatGuardExchange.exchange`:

* `net_grid`: the net of the paint on `[a,b]` at depth n is the right-endpoint
  grid sum Σ_{i<2^n} δ·f(a+(i+1)δ), with δ = (b−a)/2^n.
* `net_exchange`: for a painted sample `back I w z 0 h u − c`, the net is
  exactly Σ_p w_p·(δ·#grid points in [z_p, z_p+h]) − (b−a)·c.
  Each prime is transposed onto its own moving window, the same move as `exchange`.
* `count_le`: one window of length h holds at most h/δ + 1 grid points.
* `net_le`: net ≤ (h+δ)·Σ_{z_p ∈ [a−h, b]} w_p − (b−a)·c. This is one ordinary
  interval prime sum minus length times the constant.
* `sample_net_le`: the same for the cap's own `sample`. The primes are those
  with log p − log X ∈ [a−h, b], weighted by mass(g⁻¹)·dLog.

OPENAI MARKS: `primeWeight`, `Xval` (0a7d702b). Tensor geometry: none.
-/
noncomputable section
namespace ClassChebotarev.PaintExchange
open GreenQuatGuard Real Finset
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
open scoped Classical

/-- Right endpoints of the depth-n dyadic leaves of `[a,b]`. -/
def grid (n : ℕ) (a b : ℝ) (i : ℕ) : ℝ := a + ((i:ℝ)+1) * ((b-a)/2^n)

theorem net_grid (f : ℝ → ℝ) (n : ℕ) (a b : ℝ) :
    (GreenQuatGuard.read f n a b).1 =
      ∑ i ∈ range (2^n), (b-a)/2^n * f (grid n a b i) := by
  induction n generalizing a b with
  | zero =>
    show (b-a) * f b = _
    rw [pow_zero, sum_range_one, grid]
    congr 1
    · ring
    · congr 1; push_cast; ring
  | succ n ih =>
    show (GreenQuatGuard.read f n a ((a+b)/2)).1 + (GreenQuatGuard.read f n ((a+b)/2) b).1 = _
    rw [ih, ih, show (2:ℕ)^(n+1) = 2^n + 2^n by ring, sum_range_add]
    congr 1
    · refine sum_congr rfl fun i _ => ?_
      unfold grid
      congr 1
      · field_simp; ring
      · congr 1; field_simp; ring
    · refine sum_congr rfl fun i _ => ?_
      unfold grid
      push_cast
      congr 1
      · field_simp; ring
      · congr 1; field_simp; ring

variable (I : Finset Nat.Primes) (w z : Nat.Primes → ℝ)

/-- Grid points of depth n on `[a,b]` that fall in `[l,u]`. -/
def hits (n : ℕ) (a b l u : ℝ) : Finset ℕ :=
  (range (2^n)).filter (fun i => grid n a b i ∈ Set.Icc l u)

theorem net_exchange (h c : ℝ) (n : ℕ) (a b : ℝ) :
    (GreenQuatGuard.read (fun u => back I w z 0 h u - c) n a b).1 =
      ∑ p ∈ I, w p * ((b-a)/2^n * (hits n a b (0+z p) (h+z p)).card) - (b-a)*c := by
  rw [net_grid]
  simp only [mul_sub, sum_sub_distrib, back, mul_sum]
  congr 1
  · rw [sum_comm]
    refine sum_congr rfl fun p _ => ?_
    unfold GreenQuatGuard.box
    simp only [Set.indicator_apply, mul_ite, mul_zero]
    rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul, hits]
    ring
  · rw [sum_const, card_range, nsmul_eq_mul]
    push_cast
    field_simp

theorem count_le (n : ℕ) {a b l u : ℝ} (hab : a < b) (hlu : 0 ≤ u - l) :
    (b-a)/2^n * (hits n a b l u).card ≤ u - l + (b-a)/2^n := by
  have hδ : 0 < (b-a)/2^n := by positivity
  by_cases hS : (hits n a b l u).Nonempty
  · set S := hits n a b l u
    let i0 := S.min' hS
    let i1 := S.max' hS
    have h01 : i0 ≤ i1 := S.min'_le_max' hS
    have hsub : S ⊆ Icc i0 i1 := fun i hi =>
      mem_Icc.mpr ⟨S.min'_le i hi, S.le_max' i hi⟩
    have hc : (S.card:ℝ) ≤ (i1:ℝ) + 1 - i0 := by
      have := card_le_card hsub
      rw [Nat.card_Icc] at this
      have h' : ((i1 + 1 - i0 : ℕ):ℝ) = (i1:ℝ) + 1 - i0 := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      rw [← h']; exact_mod_cast this
    have m0 := (mem_filter.mp (S.min'_mem hS)).2
    have m1 := (mem_filter.mp (S.max'_mem hS)).2
    have hspan : ((i1:ℝ) - i0) * ((b-a)/2^n) ≤ u - l := by
      have e : grid n a b i1 - grid n a b i0 = ((i1:ℝ) - i0) * ((b-a)/2^n) := by
        unfold grid; ring
      rw [← e]; linarith [m0.1, m1.2]
    calc (b-a)/2^n * (S.card:ℝ) ≤ (b-a)/2^n * ((i1:ℝ) + 1 - i0) :=
          mul_le_mul_of_nonneg_left hc hδ.le
      _ = ((i1:ℝ) - i0) * ((b-a)/2^n) + (b-a)/2^n := by ring
      _ ≤ u - l + (b-a)/2^n := by linarith
  · rw [not_nonempty_iff_eq_empty.mp hS, card_empty]
    simp only [Nat.cast_zero, mul_zero]
    linarith

theorem grid_mem (n : ℕ) {a b : ℝ} (hab : a < b) {i : ℕ} (hi : i ∈ range (2^n)) :
    a < grid n a b i ∧ grid n a b i ≤ b := by
  have hδ : 0 < (b-a)/2^n := by positivity
  have hi' : (i:ℝ) + 1 ≤ 2^n := by
    have := mem_range.mp hi; exact_mod_cast this
  unfold grid
  constructor
  · nlinarith
  · have : ((i:ℝ)+1) * ((b-a)/2^n) ≤ 2^n * ((b-a)/2^n) :=
      mul_le_mul_of_nonneg_right hi' hδ.le
    rw [mul_div_cancel₀ _ (by positivity)] at this
    linarith

theorem net_le (h c : ℝ) (n : ℕ) {a b : ℝ} (hab : a < b) (hh : 0 ≤ h)
    (hw : ∀ p, 0 ≤ w p) :
    (GreenQuatGuard.read (fun u => back I w z 0 h u - c) n a b).1 ≤
      (h + (b-a)/2^n) * ∑ p ∈ I.filter (fun p => z p ∈ Set.Icc (a-h) b), w p
        - (b-a)*c := by
  rw [net_exchange, mul_sum]
  gcongr ?_ - _
  rw [← sum_filter_add_sum_filter_not I (fun p => z p ∈ Set.Icc (a-h) b)]
  have hout : ∑ p ∈ I.filter (fun p => ¬ z p ∈ Set.Icc (a-h) b),
      w p * ((b-a)/2^n * (hits n a b (0+z p) (h+z p)).card) = 0 := by
    refine sum_eq_zero fun p hp => ?_
    have hp' := (mem_filter.mp hp).2
    have he : hits n a b (0+z p) (h+z p) = ∅ := by
      refine filter_eq_empty_iff.mpr fun i hi hm => hp' ?_
      have g := grid_mem n hab hi
      exact ⟨by linarith [hm.2, g.1], by linarith [hm.1, g.2]⟩
    rw [he, card_empty]; simp
  rw [hout, add_zero]
  refine sum_le_sum fun p _ => ?_
  have hc := count_le n (l := 0 + z p) (u := h + z p) hab (by linarith)
  rw [show h + z p - (0 + z p) = h by ring] at hc
  rw [mul_comm (h + (b-a)/2^n)]
  exact mul_le_mul_of_nonneg_left hc (hw p)

/-- Sharper count: grid points in `[l,u]` are worth at most the overlap of
`[l,u]` with `[a,b]`, plus one mesh step. -/
theorem count_overlap (n : ℕ) {a b l u : ℝ} (hab : a < b) :
    (b-a)/2^n * (hits n a b l u).card ≤ max (min b u - max a l) 0 + (b-a)/2^n := by
  have hδ : 0 < (b-a)/2^n := by positivity
  by_cases hS : (hits n a b l u).Nonempty
  · set S := hits n a b l u
    let i0 := S.min' hS
    let i1 := S.max' hS
    have h01 : i0 ≤ i1 := S.min'_le_max' hS
    have hsub : S ⊆ Icc i0 i1 := fun i hi =>
      mem_Icc.mpr ⟨S.min'_le i hi, S.le_max' i hi⟩
    have hc : (S.card:ℝ) ≤ (i1:ℝ) + 1 - i0 := by
      have := card_le_card hsub
      rw [Nat.card_Icc] at this
      have h' : ((i1 + 1 - i0 : ℕ):ℝ) = (i1:ℝ) + 1 - i0 := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      rw [← h']; exact_mod_cast this
    have r0 := mem_filter.mp (S.min'_mem hS)
    have r1 := mem_filter.mp (S.max'_mem hS)
    have g0 := grid_mem n hab r0.1
    have g1 := grid_mem n hab r1.1
    have hspan : ((i1:ℝ) - i0) * ((b-a)/2^n) ≤ min b u - max a l := by
      have e : grid n a b i1 - grid n a b i0 = ((i1:ℝ) - i0) * ((b-a)/2^n) := by
        unfold grid; ring
      rw [← e]
      have hm : grid n a b i1 ≤ min b u := le_min g1.2 r1.2.2
      have hM : max a l ≤ grid n a b i0 := max_le g0.1.le r0.2.1
      linarith
    calc (b-a)/2^n * (S.card:ℝ) ≤ (b-a)/2^n * ((i1:ℝ) + 1 - i0) :=
          mul_le_mul_of_nonneg_left hc hδ.le
      _ = ((i1:ℝ) - i0) * ((b-a)/2^n) + (b-a)/2^n := by ring
      _ ≤ max (min b u - max a l) 0 + (b-a)/2^n := by linarith [le_max_left (min b u - max a l) 0]
  · rw [not_nonempty_iff_eq_empty.mp hS, card_empty]
    simp only [Nat.cast_zero, mul_zero]
    linarith [le_max_right (min b u - max a l) 0]

/-- The integral of the painted sample over `[a,b]`, in exchanged form:
each prime contributes its weight times the overlap of its window with `[a,b]`. -/
theorem integral_exchange (h c : ℝ) {a b : ℝ} (hab : a ≤ b) :
    (∫ u in Set.Icc a b, (back I w z 0 h u - c)) =
      ∑ p ∈ I, max (min b (h + z p) - max a (0 + z p)) 0 * w p - (b-a)*c := by
  rw [MeasureTheory.integral_sub, MeasureTheory.setIntegral_const, Real.volume_real_Icc_of_le hab,
    smul_eq_mul]
  · unfold back
    rw [MeasureTheory.integral_finsetSum _ (fun p _ => box_int _ _ _ _ _)]
    simp_rw [box_value]
  · unfold back
    exact MeasureTheory.integrable_finsetSum _ fun p _ => box_int _ _ _ _ _
  · exact MeasureTheory.integrableOn_const (by simp)

/-- **Exchange form of the net.** The paint's signed net is at most the integral
of the sample over the paint window, plus one mesh step times the weight of
the primes whose windows meet it. -/
theorem net_le_integral (h c : ℝ) (n : ℕ) {a b : ℝ} (hab : a < b) (hh : 0 ≤ h)
    (hw : ∀ p, 0 ≤ w p) :
    (GreenQuatGuard.read (fun u => back I w z 0 h u - c) n a b).1 ≤
      (∫ u in Set.Icc a b, (back I w z 0 h u - c)) +
        (b-a)/2^n * ∑ p ∈ I.filter (fun p => z p ∈ Set.Icc (a-h) b), w p := by
  rw [integral_exchange I w z h c hab.le, net_exchange]
  rw [← sum_filter_add_sum_filter_not I (fun p => z p ∈ Set.Icc (a-h) b),
    ← sum_filter_add_sum_filter_not I (fun p => z p ∈ Set.Icc (a-h) b)
      (fun p => max (min b (h + z p) - max a (0 + z p)) 0 * w p)]
  have hout : ∑ p ∈ I.filter (fun p => ¬ z p ∈ Set.Icc (a-h) b),
      w p * ((b-a)/2^n * (hits n a b (0+z p) (h+z p)).card) = 0 := by
    refine sum_eq_zero fun p hp => ?_
    have hp' := (mem_filter.mp hp).2
    have he : hits n a b (0+z p) (h+z p) = ∅ := by
      refine filter_eq_empty_iff.mpr fun i hi hm => hp' ?_
      have g := grid_mem n hab hi
      exact ⟨by linarith [hm.2, g.1], by linarith [hm.1, g.2]⟩
    rw [he, card_empty]; simp
  have hout' : 0 ≤ ∑ p ∈ I.filter (fun p => ¬ z p ∈ Set.Icc (a-h) b),
      max (min b (h + z p) - max a (0 + z p)) 0 * w p :=
    sum_nonneg fun p _ => mul_nonneg (le_max_right _ _) (hw p)
  have hin : ∑ p ∈ I.filter (fun p => z p ∈ Set.Icc (a-h) b),
      w p * ((b-a)/2^n * (hits n a b (0+z p) (h+z p)).card) ≤
      ∑ p ∈ I.filter (fun p => z p ∈ Set.Icc (a-h) b),
        max (min b (h + z p) - max a (0 + z p)) 0 * w p +
      (b-a)/2^n * ∑ p ∈ I.filter (fun p => z p ∈ Set.Icc (a-h) b), w p := by
    rw [mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun p _ => ?_
    have hc := count_overlap n (l := 0 + z p) (u := h + z p) hab
    nlinarith [hw p]
  rw [hout, add_zero]
  linarith

/-- The finite prime set used by `GreenQuatGuard.sample`. -/
def samplePool (b m : ℕ) : Finset Nat.Primes :=
  ((Set.finite_Iic ⌊Xval b m * (b:ℝ)^2⌋₊).preimage
    Nat.Primes.coe_nat_injective.injOn).toFinset

variable {K : Type} [Field K] [NumberField K]

theorem sample_eq (g : Gal(K/ℚ)) (b m : ℕ) (h : ℝ) :
    sample g b m h = fun u =>
      back (samplePool b m) (primeWeight g⁻¹) (fun p => log p.val - log (Xval b m)) 0 h u
        - h / Module.finrank ℚ K := rfl

/-- The cap's sample, exchange form: net ≤ ∫ sample + mesh·(prime weight meeting the window). -/
theorem sample_net_le_integral (g : Gal(K/ℚ)) (b m : ℕ) (h : ℝ) (n : ℕ) {l r : ℝ}
    (hlr : l < r) (hh : 0 ≤ h) :
    (GreenQuatGuard.read (sample g b m h) n l r).1 ≤
      (∫ u in Set.Icc l r, sample g b m h u) +
        (r-l)/2^n * ∑ p ∈ (samplePool b m).filter
          (fun p => log p.val - log (Xval b m) ∈ Set.Icc (l-h) r), primeWeight g⁻¹ p := by
  rw [sample_eq]
  exact net_le_integral _ _ _ h _ n hlr hh (fun p => primeWeight_nonneg _ _)

/-- The cap's sample: its paint net is one interval prime sum minus length·h/[K:ℚ]. -/
theorem sample_net_le (g : Gal(K/ℚ)) (b m : ℕ) (h : ℝ) (n : ℕ) {l r : ℝ}
    (hlr : l < r) (hh : 0 ≤ h) :
    (GreenQuatGuard.read (sample g b m h) n l r).1 ≤
      (h + (r-l)/2^n) * ∑ p ∈ (samplePool b m).filter
          (fun p => log p.val - log (Xval b m) ∈ Set.Icc (l-h) r), primeWeight g⁻¹ p
        - (r-l) * (h / Module.finrank ℚ K) := by
  rw [sample_eq]
  exact net_le _ _ _ h _ n hlr hh (fun p => primeWeight_nonneg _ _)

end ClassChebotarev.PaintExchange
end

/-!
# Liu's kernel in the paint (Liu, Hexagon 2612.04369, §1.3 p. 21 and Lemma 115.A)

Liu's prime weight is K_X(p) = X⁻¹W(X/p), W(y) = ∫_0^y (1 − (1−u)₊⁴)/u du. With
F(y) = 4 − W(y)/y and b = yF′, the measure dμ = b(r)dr/(4r) has mass one, and the window weight
D_v(y) = (F(vy) − F(y))/4 is the μ-mass of a window [1, v] at dilation y. In the log variable
t = log y:

* `G t = F(eᵗ)/4`, explicitly (3eᵗ − (4/3)e²ᵗ + (1/4)e³ᵗ)/4 for t ≤ 0 and (4 − (t + 25/12)e⁻ᵗ)/4 for t > 0;
* `kappa = G′ = b(eᵗ)/4`, the density of μ in log coordinates, with 0 ≤ κ ≤ 1 and |κ′| ≤ 3.

So G(z + h) − G(z) = D_{eʰ}(e^z) is Liu's window weight. Here the box average of the paint is
replaced by κ:

* `net_weighted`: the paint of κ·sample has net exactly
  Σ_p w_p·(δ·Σ_{grid points in p's window} κ) − c·δ·Σ_{grid} κ (exchange form, with weights);
* `wcount_le`: δ·Σ_{grid points in [l,u]} κ ≤ G u − G l + mesh error;
* `net_liu_le`: **net ≤ Σ_p w_p (G(h + z_p) − G(z_p)) − c (G b − G a) + E**, with E of size mesh.
  The main term is Liu's Input 1.1 left side, written as a cylinder sum of window weights.

OPENAI MARKS: `primeWeight`, `Xval` via `sample`. Tensor geometry: none.
-/
noncomputable section
namespace ClassChebotarev.PaintLiu
open GreenQuatGuard Real Finset ClassChebotarev.PaintExchange
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
open scoped Classical

/-- Gluing two everywhere-differentiable pieces at 0 with matching value and slope. -/
theorem glue {f g f' g' : ℝ → ℝ} (hf : ∀ t, HasDerivAt f (f' t) t)
    (hg : ∀ t, HasDerivAt g (g' t) t) (h0 : f 0 = g 0) (h0' : f' 0 = g' 0) (t : ℝ) :
    HasDerivAt (fun s => if s ≤ 0 then f s else g s) (if t ≤ 0 then f' t else g' t) t := by
  rcases lt_trichotomy t 0 with h | rfl | h
  · rw [if_pos h.le]
    refine (hf t).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds h] with s hs
    rw [if_pos (le_of_lt hs)]
  · rw [if_pos le_rfl]
    have h1 : HasDerivWithinAt (fun s => if s ≤ 0 then f s else g s) (f' 0) (Set.Iic 0) 0 :=
      (hf 0).hasDerivWithinAt.congr (fun s hs => if_pos (Set.mem_Iic.mp hs)) (if_pos le_rfl)
    have h2 : HasDerivWithinAt (fun s => if s ≤ 0 then f s else g s) (f' 0) (Set.Ici 0) 0 := by
      rw [h0']
      refine (hg 0).hasDerivWithinAt.congr (fun s hs => ?_) (by rw [if_pos le_rfl, h0])
      by_cases hs0 : s ≤ 0
      · have : s = 0 := le_antisymm hs0 (Set.mem_Ici.mp hs)
        subst this; rw [if_pos le_rfl, h0]
      · rw [if_neg hs0]
    have := h1.union h2
    rwa [Set.Iic_union_Ici, hasDerivWithinAt_univ] at this
  · rw [if_neg (not_le.mpr h)]
    refine (hg t).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds h] with s hs
    rw [if_neg (not_le.mpr hs)]

def Glo (t : ℝ) : ℝ := (3*exp t - 4/3*exp t^2 + 1/4*exp t^3)/4
def Ghi (t : ℝ) : ℝ := (4 - (t + 25/12)*exp (-t))/4
def klo (t : ℝ) : ℝ := (3*exp t - 8/3*exp t^2 + 3/4*exp t^3)/4
def khi (t : ℝ) : ℝ := (t + 13/12)*exp (-t)/4
def dlo (t : ℝ) : ℝ := (3*exp t - 16/3*exp t^2 + 9/4*exp t^3)/4
def dhi (t : ℝ) : ℝ := (-(t + 1/12))*exp (-t)/4

/-- Liu's kernel antiderivative in the log variable: `G t = F(eᵗ)/4`. -/
def G (t : ℝ) : ℝ := if t ≤ 0 then Glo t else Ghi t
/-- The density of Liu's averaging measure μ in the log variable: `κ t = b(eᵗ)/4`. -/
def kappa (t : ℝ) : ℝ := if t ≤ 0 then klo t else khi t
def dkappa (t : ℝ) : ℝ := if t ≤ 0 then dlo t else dhi t

theorem hasDerivAt_Glo (t : ℝ) : HasDerivAt Glo (klo t) t := by
  have h := hasDerivAt_exp t
  have := (((h.const_mul 3).sub ((h.pow 2).const_mul (4/3))).add ((h.pow 3).const_mul (1/4))).div_const 4
  convert this using 1
  · rfl
  · simp only [klo]; push_cast; ring

theorem hasDerivAt_Ghi (t : ℝ) : HasDerivAt Ghi (khi t) t := by
  have h := (hasDerivAt_neg t).exp
  have := ((hasDerivAt_const t (4:ℝ)).sub (((hasDerivAt_id t).add_const (25/12)).mul h)).div_const 4
  convert this using 1
  · rfl
  · simp only [khi, id]; ring

theorem hasDerivAt_klo (t : ℝ) : HasDerivAt klo (dlo t) t := by
  have h := hasDerivAt_exp t
  have := (((h.const_mul 3).sub ((h.pow 2).const_mul (8/3))).add ((h.pow 3).const_mul (3/4))).div_const 4
  convert this using 1
  · rfl
  · simp only [dlo]; push_cast; ring

theorem hasDerivAt_khi (t : ℝ) : HasDerivAt khi (dhi t) t := by
  have h := (hasDerivAt_neg t).exp
  have := ((((hasDerivAt_id t).add_const (13/12)).mul h)).div_const 4
  convert this using 1
  · rfl
  · simp only [dhi, id]; ring

theorem hasDerivAt_G (t : ℝ) : HasDerivAt G (kappa t) t :=
  glue hasDerivAt_Glo hasDerivAt_Ghi (by simp [Glo, Ghi]; norm_num) (by simp [klo, khi]; norm_num) t

theorem hasDerivAt_kappa (t : ℝ) : HasDerivAt kappa (dkappa t) t :=
  glue hasDerivAt_klo hasDerivAt_khi (by simp [klo, khi]; norm_num) (by simp [dlo, dhi]; norm_num) t

theorem exp_neg_mul_le (t : ℝ) (ht : 0 ≤ t) : (t + 1) * exp (-t) ≤ 1 := by
  have h1 := add_one_le_exp t
  have h2 : 0 < exp (-t) := exp_pos _
  have h3 : exp t * exp (-t) = 1 := by rw [← exp_add]; simp
  nlinarith

theorem kappa_nonneg (t : ℝ) : 0 ≤ kappa t := by
  unfold kappa
  split_ifs with h
  · have hy := exp_pos t
    have hy1 : exp t ≤ 1 := exp_le_one_iff.mpr h
    unfold klo
    nlinarith [mul_pos hy hy, mul_pos (mul_pos hy hy) hy]
  · have := exp_pos (-t)
    unfold khi
    have : 0 < t + 13/12 := by linarith [not_le.mp h]
    positivity

theorem kappa_le_one (t : ℝ) : kappa t ≤ 1 := by
  unfold kappa
  split_ifs with h
  · have hy := exp_pos t
    have hy1 : exp t ≤ 1 := exp_le_one_iff.mpr h
    unfold klo
    nlinarith [mul_pos hy hy, mul_pos (mul_pos hy hy) hy, mul_le_mul hy1 hy1 hy.le zero_le_one]
  · have ht : 0 ≤ t := (not_le.mp h).le
    have h1 := exp_neg_mul_le t ht
    have h2 := exp_pos (-t)
    unfold khi
    nlinarith

theorem abs_dkappa_le (t : ℝ) : |dkappa t| ≤ 3 := by
  unfold dkappa
  split_ifs with h
  · have hy := exp_pos t
    have hy1 : exp t ≤ 1 := exp_le_one_iff.mpr h
    have hy2 : exp t ^ 2 ≤ 1 := pow_le_one₀ hy.le hy1
    have hy3 : exp t ^ 3 ≤ 1 := pow_le_one₀ hy.le hy1
    have h2 : 0 ≤ exp t ^ 2 := by positivity
    have h3 : 0 ≤ exp t ^ 3 := by positivity
    unfold dlo
    rw [abs_le]; constructor <;> nlinarith
  · have ht : 0 ≤ t := (not_le.mp h).le
    have h1 := exp_neg_mul_le t ht
    have h2 := exp_pos (-t)
    unfold dhi
    rw [abs_le]; constructor <;> nlinarith

theorem kappa_lip (x u : ℝ) : |kappa x - kappa u| ≤ 3 * |x - u| := by
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := kappa) (f' := dkappa)
    (s := Set.univ) (fun t _ => (hasDerivAt_kappa t).hasDerivWithinAt)
    (fun t _ => by rw [Real.norm_eq_abs]; exact abs_dkappa_le t) convex_univ
    (Set.mem_univ u) (Set.mem_univ x)
  simpa [Real.norm_eq_abs] using this

theorem G_mono : Monotone G :=
  monotone_of_deriv_nonneg (fun t => (hasDerivAt_G t).differentiableAt)
    (fun t => by rw [(hasDerivAt_G t).deriv]; exact kappa_nonneg t)

/-- One leaf: `δ κ(x)` and the kernel mass of `[x − δ, x]` differ by at most `3δ²`. -/
theorem leaf (x δ : ℝ) (hδ : 0 ≤ δ) : |G x - G (x - δ) - δ * kappa x| ≤ 3 * δ^2 := by
  rcases hδ.eq_or_lt with h0 | hpos
  · subst h0; simp
  obtain ⟨c, hc, hcd⟩ := exists_hasDerivAt_eq_slope G kappa (show x - δ < x by linarith)
    (fun t _ => (hasDerivAt_G t).continuousAt.continuousWithinAt) (fun t _ => hasDerivAt_G t)
  rw [show x - (x - δ) = δ by ring] at hcd
  have hG : G x - G (x - δ) = δ * kappa c := by rw [hcd]; field_simp
  rw [hG, ← mul_sub]
  have hl := kappa_lip c x
  have hcx : |c - x| ≤ δ := by rw [abs_le]; constructor <;> linarith [hc.1, hc.2]
  rw [abs_mul, abs_of_nonneg hpos.le]
  nlinarith [abs_nonneg (kappa c - kappa x)]

variable (I : Finset Nat.Primes) (w z : Nat.Primes → ℝ)

/-- **Weighted exchange (exact).** The paint of `k · sample` has net equal to one prime sum of
grid-weighted windows minus the constant times the grid mass of `k`. -/
theorem net_weighted (k : ℝ → ℝ) (h c : ℝ) (n : ℕ) (a b : ℝ) :
    (GreenQuatGuard.read (fun u => k u * (back I w z 0 h u - c)) n a b).1 =
      ∑ p ∈ I, w p * ((b-a)/2^n * ∑ i ∈ hits n a b (0+z p) (h+z p), k (grid n a b i))
        - c * ((b-a)/2^n * ∑ i ∈ range (2^n), k (grid n a b i)) := by
  rw [net_grid]
  have hp : ∀ p ∈ I, ∑ i ∈ range (2^n),
      (b-a)/2^n * (k (grid n a b i) * box (0+z p) (h+z p) (w p) (grid n a b i)) =
      w p * ((b-a)/2^n * ∑ i ∈ hits n a b (0+z p) (h+z p), k (grid n a b i)) := by
    intro p _
    rw [hits, sum_filter, mul_sum, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    unfold GreenQuatGuard.box
    rw [Set.indicator_apply]
    split_ifs <;> ring
  have hsplit : ∀ i ∈ range (2^n), (b-a)/2^n * (k (grid n a b i) * (back I w z 0 h (grid n a b i) - c)) =
      ∑ p ∈ I, (b-a)/2^n * (k (grid n a b i) * box (0+z p) (h+z p) (w p) (grid n a b i)) -
        c * ((b-a)/2^n * k (grid n a b i)) := by
    intro i _
    simp only [GreenQuatGuard.back, mul_sub, mul_sum]
    ring
  rw [sum_congr rfl hsplit, sum_sub_distrib, sum_comm, sum_congr rfl hp, ← mul_sum, ← mul_sum]

/-- Telescoping the kernel over consecutive grid points. -/
theorem telescope (n : ℕ) (a b : ℝ) (i0 i1 : ℕ) (h01 : i0 ≤ i1) :
    ∑ i ∈ Icc i0 i1, (G (grid n a b i) - G (grid n a b i - (b-a)/2^n)) =
      G (grid n a b i1) - G (grid n a b i0 - (b-a)/2^n) := by
  set g : ℕ → ℝ := fun j => G (a + (j:ℝ) * ((b-a)/2^n))
  have hg1 : ∀ i, G (grid n a b i) = g (i+1) := by
    intro i; simp only [g, grid]; push_cast; ring_nf
  have hg0 : ∀ i, G (grid n a b i - (b-a)/2^n) = g i := by
    intro i; simp only [g, grid]; ring_nf
  simp only [hg1, hg0]
  induction i1, h01 using Nat.le_induction with
  | base => simp
  | succ k hk ih => rw [Finset.sum_Icc_succ_top (by omega), ih]; ring

/-- **Weighted count.** The grid mass of κ on `[l, u]` is the kernel mass `G u − G l` up to mesh. -/
theorem wcount_le (n : ℕ) {a b l u : ℝ} (hab : a < b) (hlu : l ≤ u) :
    (b-a)/2^n * ∑ i ∈ hits n a b l u, kappa (grid n a b i) ≤
      G u - G l + (b-a)/2^n + 3*((b-a)/2^n)*(u - l + 2*((b-a)/2^n)) := by
  set δ := (b-a)/2^n with hδdef
  have hδ : 0 < δ := by positivity
  set S := hits n a b l u
  have hleaf : ∀ i, δ * kappa (grid n a b i) ≤ G (grid n a b i) - G (grid n a b i - δ) + 3*δ^2 := by
    intro i; have := leaf (grid n a b i) δ hδ.le; rw [abs_le] at this; linarith [this.1]
  have hcnt := count_le n hab (l := l) (u := u) (by linarith)
  rw [← hδdef] at hcnt
  have hGl : G l - G (l - δ) ≤ δ + 3*δ^2 := by
    have := leaf l δ hδ.le; rw [abs_le] at this
    have := kappa_le_one l; nlinarith
  have hmono : G l ≤ G u := G_mono hlu
  have hδS : δ * (S.card:ℝ) ≥ 0 := by positivity
  by_cases hS : S.Nonempty
  · let i0 := S.min' hS
    let i1 := S.max' hS
    have h01 : i0 ≤ i1 := S.min'_le_max' hS
    have hsub : S ⊆ Icc i0 i1 := fun i hi => mem_Icc.mpr ⟨S.min'_le i hi, S.le_max' i hi⟩
    have r0 := (mem_filter.mp (S.min'_mem hS)).2
    have r1 := (mem_filter.mp (S.max'_mem hS)).2
    have hinc : ∀ i, 0 ≤ G (grid n a b i) - G (grid n a b i - δ) := fun i =>
      sub_nonneg.mpr (G_mono (by linarith))
    have hsum : ∑ i ∈ S, (G (grid n a b i) - G (grid n a b i - δ)) ≤ G u - G (l - δ) := by
      calc ∑ i ∈ S, (G (grid n a b i) - G (grid n a b i - δ))
          ≤ ∑ i ∈ Icc i0 i1, (G (grid n a b i) - G (grid n a b i - δ)) :=
            sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => hinc i)
        _ = G (grid n a b i1) - G (grid n a b i0 - δ) := telescope n a b i0 i1 h01
        _ ≤ G u - G (l - δ) := by
            have := G_mono r1.2
            have := G_mono (show l - δ ≤ grid n a b i0 - δ by linarith [r0.1])
            linarith
    calc δ * ∑ i ∈ S, kappa (grid n a b i) = ∑ i ∈ S, δ * kappa (grid n a b i) := mul_sum _ _ _
      _ ≤ ∑ i ∈ S, (G (grid n a b i) - G (grid n a b i - δ) + 3*δ^2) := sum_le_sum fun i _ => hleaf i
      _ = ∑ i ∈ S, (G (grid n a b i) - G (grid n a b i - δ)) + 3*δ*(δ * (S.card:ℝ)) := by
          rw [sum_add_distrib, sum_const, nsmul_eq_mul]; ring
      _ ≤ G u - G (l - δ) + 3*δ*(u - l + δ) := by
          have := mul_le_mul_of_nonneg_left hcnt (show 0 ≤ 3*δ by positivity)
          linarith
      _ ≤ G u - G l + δ + 3*δ*(u - l + 2*δ) := by nlinarith
  · rw [not_nonempty_iff_eq_empty.mp hS, sum_empty, mul_zero]
    have : 0 ≤ u - l := by linarith
    nlinarith

/-- The grid mass of κ over the whole window is at least the kernel mass `G b − G a` minus mesh. -/
theorem wtotal_ge (n : ℕ) {a b : ℝ} (hab : a < b) :
    G b - G a - 3*((b-a)/2^n)*(b-a) ≤ (b-a)/2^n * ∑ i ∈ range (2^n), kappa (grid n a b i) := by
  set δ := (b-a)/2^n with hδdef
  have hδ : 0 < δ := by positivity
  have hleaf : ∀ i, G (grid n a b i) - G (grid n a b i - δ) - 3*δ^2 ≤ δ * kappa (grid n a b i) := by
    intro i; have := leaf (grid n a b i) δ hδ.le; rw [abs_le] at this; linarith [this.2]
  have hN : (1:ℕ) ≤ 2^n := Nat.one_le_two_pow
  have htel := telescope n a b 0 (2^n - 1) (Nat.zero_le _)
  have hIcc : Icc 0 (2^n - 1) = range (2^n) := by
    ext i; simp only [mem_Icc, mem_range]; omega
  rw [hIcc] at htel
  have hend : grid n a b (2^n - 1) = b := by
    unfold grid; rw [Nat.cast_sub hN]; push_cast; field_simp; ring
  have hstart : grid n a b 0 - δ = a := by unfold grid; simp [hδdef]
  rw [hend, hstart] at htel
  have hcard : δ * ((2:ℝ)^n) = b - a := by rw [hδdef]; field_simp
  calc G b - G a - 3*δ*(b-a)
      = ∑ i ∈ range (2^n), (G (grid n a b i) - G (grid n a b i - δ) - 3*δ^2) := by
        rw [sum_sub_distrib, htel, sum_const, card_range, nsmul_eq_mul]; push_cast
        rw [← hcard]; ring
    _ ≤ ∑ i ∈ range (2^n), δ * kappa (grid n a b i) := sum_le_sum fun i _ => hleaf i
    _ = δ * ∑ i ∈ range (2^n), kappa (grid n a b i) := (mul_sum _ _ _).symm

/-- **The paint under Liu's kernel.** For a nonnegative constant `c` and nonnegative weights, the
net of the paint of `κ · sample` on `[a, b]` is at most Liu's window sum
`Σ_p w_p (G(h + z_p) − G(z_p))` over the primes whose windows meet `[a, b]`, minus `c` times the
kernel mass of `[a, b]`, plus an error of mesh size. -/
theorem net_liu_le (h c : ℝ) (n : ℕ) {a b : ℝ} (hab : a < b) (hh : 0 ≤ h) (hc : 0 ≤ c)
    (hw : ∀ p, 0 ≤ w p) :
    (GreenQuatGuard.read (fun u => kappa u * (back I w z 0 h u - c)) n a b).1 ≤
      ∑ p ∈ I.filter (fun p => z p ∈ Set.Icc (a-h) b), w p * (G (h + z p) - G (0 + z p))
        - c * (G b - G a)
        + ((b-a)/2^n + 3*((b-a)/2^n)*(h + 2*((b-a)/2^n))) *
            ∑ p ∈ I.filter (fun p => z p ∈ Set.Icc (a-h) b), w p
        + 3*c*((b-a)/2^n)*(b-a) := by
  rw [net_weighted]
  set δ := (b-a)/2^n with hδdef
  set E := δ + 3*δ*(h + 2*δ)
  rw [← sum_filter_add_sum_filter_not I (fun p => z p ∈ Set.Icc (a-h) b)]
  have hout : ∑ p ∈ I.filter (fun p => ¬ z p ∈ Set.Icc (a-h) b),
      w p * (δ * ∑ i ∈ hits n a b (0+z p) (h+z p), kappa (grid n a b i)) = 0 := by
    refine sum_eq_zero fun p hp => ?_
    have hp' := (mem_filter.mp hp).2
    have he : hits n a b (0+z p) (h+z p) = ∅ := by
      refine filter_eq_empty_iff.mpr fun i hi hm => hp' ?_
      have g := grid_mem n hab hi
      exact ⟨by linarith [hm.2, g.1], by linarith [hm.1, g.2]⟩
    rw [he, sum_empty]; simp
  have hin : ∑ p ∈ I.filter (fun p => z p ∈ Set.Icc (a-h) b),
      w p * (δ * ∑ i ∈ hits n a b (0+z p) (h+z p), kappa (grid n a b i)) ≤
      ∑ p ∈ I.filter (fun p => z p ∈ Set.Icc (a-h) b), w p * (G (h + z p) - G (0 + z p))
        + E * ∑ p ∈ I.filter (fun p => z p ∈ Set.Icc (a-h) b), w p := by
    rw [mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun p _ => ?_
    have hc' := wcount_le n hab (l := 0 + z p) (u := h + z p) (by linarith)
    rw [← hδdef, show h + z p - (0 + z p) = h by ring] at hc'
    have := mul_le_mul_of_nonneg_left hc' (hw p)
    nlinarith [hw p]
  have htot := wtotal_ge n hab
  rw [← hδdef] at htot
  have hct := mul_le_mul_of_nonneg_left htot hc
  rw [hout, add_zero]
  nlinarith

variable {K : Type} [Field K] [NumberField K]

/-- The cap's own sample under Liu's kernel. -/
theorem sample_liu_le (g : Gal(K/ℚ)) (b m : ℕ) (h : ℝ) (n : ℕ) {l r : ℝ}
    (hlr : l < r) (hh : 0 ≤ h) :
    (GreenQuatGuard.read (fun u => kappa u * sample g b m h u) n l r).1 ≤
      ∑ p ∈ (samplePool b m).filter (fun p => log p.val - log (Xval b m) ∈ Set.Icc (l-h) r),
          primeWeight g⁻¹ p * (G (h + (log p.val - log (Xval b m))) - G (0 + (log p.val - log (Xval b m))))
        - h / Module.finrank ℚ K * (G r - G l)
        + ((r-l)/2^n + 3*((r-l)/2^n)*(h + 2*((r-l)/2^n))) *
            ∑ p ∈ (samplePool b m).filter (fun p => log p.val - log (Xval b m) ∈ Set.Icc (l-h) r),
              primeWeight g⁻¹ p
        + 3*(h / Module.finrank ℚ K)*((r-l)/2^n)*(r-l) := by
  rw [sample_eq]
  exact net_liu_le _ _ _ h _ n hlr hh (by positivity) (fun p => primeWeight_nonneg _ _)

end ClassChebotarev.PaintLiu
end

#print axioms ClassChebotarev.PaintExchange.net_grid
#print axioms ClassChebotarev.PaintExchange.net_exchange
#print axioms ClassChebotarev.PaintExchange.count_le
#print axioms ClassChebotarev.PaintExchange.net_le
#print axioms ClassChebotarev.PaintExchange.sample_net_le
#print axioms ClassChebotarev.PaintExchange.count_overlap
#print axioms ClassChebotarev.PaintExchange.integral_exchange
#print axioms ClassChebotarev.PaintExchange.net_le_integral
#print axioms ClassChebotarev.PaintExchange.sample_net_le_integral
#print axioms ClassChebotarev.PaintLiu.hasDerivAt_G
#print axioms ClassChebotarev.PaintLiu.kappa_lip
#print axioms ClassChebotarev.PaintLiu.leaf
#print axioms ClassChebotarev.PaintLiu.net_weighted
#print axioms ClassChebotarev.PaintLiu.wcount_le
#print axioms ClassChebotarev.PaintLiu.wtotal_ge
#print axioms ClassChebotarev.PaintLiu.net_liu_le
#print axioms ClassChebotarev.PaintLiu.sample_liu_le
