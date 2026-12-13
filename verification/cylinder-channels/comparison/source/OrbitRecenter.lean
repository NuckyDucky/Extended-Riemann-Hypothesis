import OrbitRescaleRound
import Mathlib.Data.Nat.Find
import Mathlib.Algebra.Order.Archimedean.Basic

/-!
# Moving the observation to an arbitrary physical prime center

The ratio of centers acts on all real dilations by multiplication. It preserves the
normalized reading exactly. Only the parameter window changes, while regularity
continues to refer to the original bands at the auxiliary scale. We use the band
interfaces of OpenAI math, Primes/Scale.
-/
namespace FieldTarget.OrbitRecenter
open Real Filter
open scoped ComplexConjugate
open OrbitRescale (exponent)
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes

noncomputable def factor (A J b t : ℕ) : ℝ :=
  Xval b (b^J) / Xval t (t ^ exponent A J)

structure Frame (A J q b t : ℕ) : Prop where
  large : 2 ≤ A
  pos : 1 ≤ t
  lower : t^A ≤ b
  upper : b < (q*t)^A
  one : 1 ≤ factor A J b t
  bounded : factor A J b t ≤ (q:ℝ)^(A*(2*J+100))
  room : factor A J b t * t ≤ b

variable {A J q b t : ℕ}

theorem power (b J : ℕ) : Xval b (b^J) = (b:ℝ)^(2*J+100) := by
  unfold Xval
  rw [Nat.cast_pow,← pow_mul,← pow_add,mul_comm J 2]

theorem frame (ha : 2 ≤ A) (ht : 1 ≤ t) (hlo : t^A ≤ b) (hhi : b < (q*t)^A)
    (hbig : q^(A*(2*J+100)) ≤ t) : Frame A J q b t := by
  have ht0 : (0:ℝ) < t := by exact_mod_cast ht
  have haux : 0 < ((t^A:ℕ):ℝ)^(2*J+100) := by positivity
  have hlo' : ((t^A:ℕ):ℝ) ≤ b := by exact_mod_cast hlo
  have hhi' : (b:ℝ) ≤ (q:ℝ)^A*((t^A:ℕ):ℝ) := by
    exact_mod_cast (show b ≤ q^A*t^A by rw [← mul_pow]; exact hhi.le)
  have hf : factor A J b t =
      (b:ℝ)^(2*J+100) / ((t^A:ℕ):ℝ)^(2*J+100) := by
    rw [factor, OrbitRescale.scale ha, power, power]
  have hub : factor A J b t ≤ (q:ℝ)^(A*(2*J+100)) := by
    rw [hf, div_le_iff₀ haux, pow_mul, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hhi' _
  refine ⟨ha,ht,hlo,hhi,?_,hub,?_⟩
  · rw [hf,one_le_div haux]
    exact pow_le_pow_left₀ (by positivity) hlo' _
  · have hsq := (Nat.pow_le_pow_right (show 0 < t from ht) ha).trans hlo
    have ht' : factor A J b t ≤ t := hub.trans (by exact_mod_cast hbig)
    exact (mul_le_mul_of_nonneg_right ht' ht0.le).trans
      (by rw [← sq]; exact_mod_cast hsq)

theorem Frame.center (f : Frame A J q b t) :
    Xval b (b^J) = factor A J b t * Xval t (t ^ exponent A J) := by
  have ht : (0:ℝ) < t := by exact_mod_cast f.pos
  unfold factor
  rw [div_mul_cancel₀]
  rw [power]
  positivity

theorem Frame.dilation (f : Frame A J q b t) {s : ℝ} (hs : s ∈ Set.Icc (1/(t:ℝ)) t) :
    factor A J b t * s ∈ Set.Icc (1/(b:ℝ)) b := by
  have ht0 : (0:ℝ) < t := by exact_mod_cast f.pos
  have hb : (t:ℝ) ≤ b := by
    exact_mod_cast (Nat.le_self_pow (by have := f.large; omega : A ≠ 0) t).trans f.lower
  have hs0 := (one_div_pos.mpr ht0).le.trans hs.1
  exact ⟨((one_div_le_one_div_of_le ht0 hb).trans hs.1).trans
      (le_mul_of_one_le_left hs0 f.one),
    (mul_le_mul_of_nonneg_left hs.2 (zero_le_one.trans f.one)).trans f.room⟩

theorem Frame.normalized (f : Frame A J q b t) (s : ℝ) :
    factor A J b t * s / Xval b (b^J) = s / Xval t (t ^ exponent A J) := by
  rw [f.center, mul_div_mul_left _ _ (zero_lt_one.trans_le f.one).ne']

theorem Frame.continuous (f : Frame A J q b t) :
    Continuous (fun s : ℝ => factor A J b t * s) ∧
      StrictMono (fun s : ℝ => factor A J b t * s) :=
  ⟨continuous_const.mul continuous_id, fun _ _ h => mul_lt_mul_of_pos_left h
    (zero_lt_one.trans_le f.one)⟩

theorem Frame.excess_iff (f : Frame A J q b t) (H core : Band) (d : ℕ)
    (w : Nat.Primes → ℝ) :
    BandExcess t (t ^ exponent A J) q H core d w ↔
      ∀ y ∈ (fun s : ℝ => factor A J b t * s) '' H.carrier,
        log q/d + (t:ℝ)/(t ^ exponent A J : ℕ) ≤ core.weight (y / Xval b (b^J)) w := by
  unfold BandExcess
  simp only [Set.forall_mem_image, f.normalized]

/-- Digit-compatible observations at every sufficiently large physical b. -/
theorem digit (ha : 2 ≤ A) (J : ℕ) (hq : 1 < q) {P : ℕ → Prop}
    (hP : ∀ᶠ t in atTop, P t) :
    ∀ᶠ b : ℕ in atTop, ∃ n : ℕ, Frame A J q b (q^n) ∧ P (q^n) := by
  obtain ⟨u,hu⟩ := eventually_atTop.1 hP
  let D := max u (q^(A*(2*J+100)))
  have hqa : 1 < q^A := one_lt_pow₀ hq (by omega)
  filter_upwards [eventually_ge_atTop 1,eventually_ge_atTop ((q*D)^A)] with b hb hD
  obtain ⟨n,hl,hr⟩ := exists_nat_pow_near hb hqa
  have he : (q^A)^n = (q^n)^A := by rw [← pow_mul,mul_comm, pow_mul]
  rw [pow_succ',he,← mul_pow] at hr
  have hlarge : D ≤ q^n := by
    by_contra! hh
    exact hr.not_ge ((Nat.pow_le_pow_left (Nat.mul_le_mul_left q hh.le) A).trans hD)
  exact ⟨n,frame ha (Nat.pow_pos (by omega)) (he.symm.trans_le hl) hr
    ((le_max_right ..).trans hlarge),hu _ ((le_max_left ..).trans hlarge)⟩

/-- Use the exact integer root when no digit constraint is needed. -/
theorem root (ha : 2 ≤ A) (J : ℕ) {P : ℕ → Prop} (hP : ∀ᶠ t in atTop, P t) :
    ∀ᶠ b : ℕ in atTop, ∃ t : ℕ, Frame A J 2 b t ∧ b < (t+1)^A ∧ P t := by
  obtain ⟨u,hu⟩ := eventually_atTop.1 hP
  let D := max u (2^(A*(2*J+100)))
  have hd : 1 ≤ D := le_trans (Nat.pow_pos (by decide)) (le_max_right ..)
  filter_upwards [eventually_ge_atTop (D^A)] with b hb
  let t := Nat.findGreatest (fun t => t^A ≤ b) b
  have hle (x : ℕ) (hx : x^A ≤ b) : x ≤ b := (Nat.le_self_pow (by omega : A ≠ 0) x).trans hx
  have hlo : t^A ≤ b := Nat.findGreatest_spec (P := fun x => x^A ≤ b) (hle D hb) hb
  have ht : D ≤ t := Nat.le_findGreatest (P := fun x => x^A ≤ b) (hle D hb) hb
  have hhi : b < (t+1)^A := by
    by_contra! h
    have : t+1 ≤ t := Nat.le_findGreatest (P := fun x => x^A ≤ b) (hle _ h) h
    omega
  have ht' := hd.trans ht
  exact ⟨t,frame ha ht' hlo (hhi.trans_le (Nat.pow_le_pow_left (by omega) A))
    ((le_max_right ..).trans ht),hhi,hu _ ((le_max_left ..).trans ht)⟩


theorem Frame.read_iff (f : Frame A J q b t) (r : ℕ) (H core : Band) (d : ℕ)
    (w : Nat.Primes → ℝ) :
    BandExcess t (t ^ exponent A J) r H core d w ↔
      ∀ y ∈ (fun s : ℝ => factor A J b t * s) '' H.carrier,
        log r/d + (t:ℝ)/(t ^ exponent A J : ℕ) ≤ core.weight (y / Xval b (b^J)) w := by
  unfold BandExcess
  simp only [Set.forall_mem_image, f.normalized]

theorem Frame.image (f : Frame A J q b t) {H : Band} {c : ℝ}
    (hH : RegularH t (t ^ exponent A J) c H) :
    (fun s : ℝ => factor A J b t * s) '' H.carrier ⊆ Set.Icc (1/(b:ℝ)) b := by
  rintro _ ⟨s,hs,rfl⟩
  exact f.dilation (hH.subset hs)

/-- The exact excess is independent of the recentering factor. -/
theorem Frame.error (f : Frame A J q b t) :
    (t:ℝ)/(t ^ exponent A J : ℕ) =
      (((t^A:ℕ):ℝ) / ((t^A)^J:ℕ)) / (t:ℝ)^(51*(A-1)) ∧
    (t:ℝ)/(t ^ exponent A J : ℕ) ≤ 1/(t:ℝ)^49 := by
  refine ⟨OrbitRescale.ratio f.large J f.pos,?_⟩
  have ht : (1:ℝ) ≤ t := by exact_mod_cast f.pos
  have ht0 := zero_lt_one.trans_le ht
  rw [Nat.cast_pow, div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_succ']
  apply pow_le_pow_right₀ ht
  rw [OrbitRescale.split f.large]
  have := f.large
  omega

/-- Equality of the entire set of observed normalized dilations. -/
theorem Frame.full_image (f : Frame A J q b t) (H : Band) :
    (fun y : ℝ => y / Xval b (b^J)) '' ((fun s : ℝ => factor A J b t * s) '' H.carrier) =
    (fun s : ℝ => s / Xval t (t ^ exponent A J)) '' H.carrier := by
  rw [Set.image_image]
  simp only [f.normalized]

/-- Both the auxiliary certificate and the full physical observation image are retained. -/
def Observation (A J b t r d : ℕ) (c : ℝ) (w : Nat.Primes → ℝ) : Prop :=
  let m := t ^ exponent A J
  ∃ H L core, RegularH t m c H ∧ RegularL t m r L core ∧ BandExcess t m r H core d w ∧
    (fun s : ℝ => factor A J b t * s) '' H.carrier ⊆ Set.Icc (1/(b:ℝ)) b ∧
    ∀ y ∈ (fun s : ℝ => factor A J b t * s) '' H.carrier,
      log r/d + (t:ℝ)/m ≤ core.weight (y / Xval b (b^J)) w

theorem Frame.observe (f : Frame A J q b t) {r d : ℕ} {c : ℝ} {w : Nat.Primes → ℝ}
    {H L core : Band} (hH : RegularH t (t ^ exponent A J) c H)
    (hL : RegularL t (t ^ exponent A J) r L core)
    (he : BandExcess t (t ^ exponent A J) r H core d w) :
    Observation A J b t r d c w :=
  ⟨H,L,core,hH,hL,he,f.image hH,(f.read_iff r H core d w).mp he⟩

/-- Transfer a digit-scale upper obstruction at the same error to every large center. -/
theorem digit_cap (ha : 2 ≤ A) (J : ℕ) (hq : 1 < q)
    {ι : Type*} {w : ι → Nat.Primes → ℝ} {d : ℕ} {c : ℝ}
    (h : ∀ᶠ t : ℕ in atTop, let m := t ^ exponent A J
         ∀ u : ℕ, m = q^u → ∀ L core H, RegularL t m q L core → RegularH t m c H →
          ∀ g : ι, ¬ BandExcess t m q H core d (w g)) :
    ∀ᶠ b : ℕ in atTop, ∃ n : ℕ, let t := q^n
      Frame A J q b t ∧
      ∀ L core H, RegularL t (t ^ exponent A J) q L core →
        RegularH t (t ^ exponent A J) c H →
        ∀ g : ι, ∃ y ∈ (fun s : ℝ => factor A J b t * s) '' H.carrier,
          y ∈ Set.Icc (1/(b:ℝ)) b ∧
          core.weight (y / Xval b (b^J)) (w g) < log q/d + (t:ℝ)/(t ^ exponent A J : ℕ) := by
  filter_upwards [digit ha J hq h] with b hb
  obtain ⟨n,f,ht⟩ := hb
  refine ⟨n,f,fun L core H hL hH g => ?_⟩
  have hn := ht (n * exponent A J) (pow_mul q n (exponent A J)).symm L core H hL hH g
  rw [f.excess_iff] at hn
  push Not at hn
  obtain ⟨y,hy,hlt⟩ := hn
  exact ⟨y,hy,f.image hH hy,hlt⟩

variable {G : Type} [Fintype G] {w : G → Nat.Primes → ℝ} {r : G → ℂ → ℂ}
  {d : ℕ} {ρ : ℂ}

theorem rounded
    (hexp : Gaussian.Explicit w r)
    (hmain : ∀ g, r g 1 = 1 / (d : ℂ))
    (hconj : ∀ g (z : ℂ), 1 / 2 < z.re → r g (conj z) = conj (r g z))
    (hreal : ∀ x : ℝ, 1 / 2 < x → x < 1 → 0 ≤ (∑ g, r g x).re)
    (hρ₁ : ρ.re < 1) (hpole : ∃ g, r g ρ ≠ 0)
    (ha : 2 ≤ A) (hcut : ∀ J : ℕ, 1/2 + 51/(2*(exponent A J : ℝ)+100) < ρ.re)
    (hw : ∀ g p, 0 ≤ w g p) (hw' : ∀ g p, w g p ≤ log p.val / p.val)
    (J q : ℕ) (hq : 1 < q) :
    ∃ g c, 0 < c ∧ ∀ᶠ b : ℕ in atTop,
      (∃ n : ℕ, Frame A J q b (q^n) ∧ Observation A J b (q^n) q d c (w g)) ∧
      (∃ t : ℕ, Frame A J 2 b t ∧ b < (t+1)^A ∧ Observation A J b t q d c (w g)) := by
  obtain ⟨g,c,hc,h⟩ := OrbitRescale.rounded hexp hmain hconj hreal hρ₁ hpole ha hcut hw hw' J q hq
  refine ⟨g,c,hc,?_⟩
  filter_upwards [digit ha J hq h, root ha J h] with b hd hr
  obtain ⟨n,f,H,L,core,hH,hL,he,_⟩ := hd
  obtain ⟨t,f',hu,H',L',core',hH',hL',he',_⟩ := hr
  exact ⟨⟨n,f,f.observe hH hL he⟩,⟨t,f',hu,f'.observe hH' hL' he'⟩⟩

end FieldTarget.OrbitRecenter

#print axioms FieldTarget.OrbitRecenter.power
#print axioms FieldTarget.OrbitRecenter.frame
#print axioms FieldTarget.OrbitRecenter.Frame.center
#print axioms FieldTarget.OrbitRecenter.Frame.dilation
#print axioms FieldTarget.OrbitRecenter.Frame.normalized
#print axioms FieldTarget.OrbitRecenter.Frame.continuous
#print axioms FieldTarget.OrbitRecenter.Frame.excess_iff
#print axioms FieldTarget.OrbitRecenter.digit
#print axioms FieldTarget.OrbitRecenter.root
#print axioms FieldTarget.OrbitRecenter.Frame.read_iff
#print axioms FieldTarget.OrbitRecenter.Frame.image
#print axioms FieldTarget.OrbitRecenter.Frame.error
#print axioms FieldTarget.OrbitRecenter.Frame.full_image
#print axioms FieldTarget.OrbitRecenter.Frame.observe
#print axioms FieldTarget.OrbitRecenter.digit_cap
#print axioms FieldTarget.OrbitRecenter.rounded
