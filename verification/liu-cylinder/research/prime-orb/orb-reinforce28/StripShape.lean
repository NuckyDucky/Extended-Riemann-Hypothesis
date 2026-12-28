import RateStrip
import OrbStripLaw

/-!
## Changing the sequence of slopes with the field degree

We keep the original endpoints of the slope range and every old
sensor. The new logarithmic width and the fall of the slope use the
same parameter. Backing and terminal conversion are explicit.

The tent and tag arguments follow the local OrbStrip and OrbBack.
The underlying price and virtual tag interfaces come from OpenAI
math, revision 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
-/
noncomputable section
namespace OrbArithmetic.Rungs
open Filter Real Topology NumberField FieldTarget
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Primes Activation Activation.High
open OrbArithmetic.Windows
open PrimeOrb.Strips
open scoped Classical
set_option linter.concreteInstances false
set_option maxRecDepth 6000
set_option maxHeartbeats 950000

variable {K L A : Type} [Field K] [NumberField K] [Field A] [IsAlgClosed A]
  {n q d : ℕ} {P : ScaleParams} {s : Scale q P}
  {H : ColdPrice A} {i : K →+* A} {V : View Plane L} {S T : Sensors (𝓞 K) L}
  {z : Fin n → L → 𝓞 K} {B : Band} {a b h x R U : ℝ} {j : ℕ}


def Shape (x : ℝ) (j : ℕ) (ha : 0 < a) (hb : 0 < b) : Tent :=
  Tent.straight ⟨tilt x j,-a⟩ ⟨-tilt x j,b⟩
    (by change 0 < tilt x j; linarith only [tilt_low j x])
    (by change -tilt x j < 0; linarith only [tilt_low j x])
    (neg_lt_zero.mpr ha) (by change -a < b; linarith)

lemma value (x : ℝ) (j : ℕ) (ha : 0 < a) (hb : 0 < b) (y : ℝ) :
    (Shape x j ha hb).W y = min (tilt x j*y-a) (-tilt x j*y+b) := by
  simp [Shape,Tent.W,sub_eq_add_neg]

lemma window (j : ℕ) (hx : 0 < x) (ha : 0 < a) (hb : 0 < b) (hab : a ≤ b) :
    (Shape x j ha hb).Window a (9*b) b := by
  have h1 := mul_le_mul_of_nonneg_right (tilt_high j hx) ha.le
  have h2 := mul_le_mul_of_nonneg_right (tilt_low j x) hb.le
  refine ⟨ha,by linarith,?_,?_,?_,?_⟩
  · simp only [Shape,Tent.f_straight,Line.mk_apply]
    linarith
  · simp only [Shape,Tent.f_straight,Tent.g_straight,Line.mk_apply]
    linarith
  · simp only [Shape,Tent.g_straight,Line.mk_apply]
    linarith
  · intro y
    rw [value,min_lt_iff]
    rcases le_or_gt (tilt x j*y) 0 with hv|hv
    · exact .inl (by linarith)
    · exact .inr (by linarith)

lemma upper (x : ℝ) (j : ℕ) (ha : 0 < a) (hb : 0 < b) (y : ℝ) :
    (Shape x j ha hb).W y + a ≤ tilt x j * y := by
  rw [value]
  linarith only [min_le_left (tilt x j*y-a) (-tilt x j*y+b)]

lemma lower (w : ℝ) (j : ℕ) (hx : 0 < x) (hb : 0 < b) {u y : ℝ}
    (hu : u ∈ Set.Icc (PrimeOrb.Strips.ratio w x*b) b)
    (hy : 0 < y) (hnear : |log y - log u| ≤ log 2) :
    tilt x (j+1) * y ≤ (Shape x j (left_pos w j hx hb) hb).W y := by
  have hu0 := (mul_pos (pos_ratio w x) hb).trans_le hu.1
  have small : u ≤ 2*y := by
    rw [← log_le_log_iff hu0 (by positivity : 0 < 2*y),log_mul (by norm_num) hy.ne']
    linarith only [(abs_le.mp hnear).1]
  have big : y ≤ 2*u := by
    rw [← log_le_log_iff hy (by positivity : 0 < 2*u),log_mul (by norm_num) hu0.ne']
    linarith only [(abs_le.mp hnear).2]
  rw [value,le_min_iff]
  constructor
  · have gap := congrArg (fun v => v*y) (slope_gap j x)
    have cut := mul_le_mul_of_nonneg_left (hu.1.trans small) (pos_drop j hx).le
    unfold left
    linarith only [gap,cut]
  · linarith only [big,hu.2,mul_le_mul_of_nonneg_right (tilt_high j hx) hy.le,
      mul_le_mul_of_nonneg_right (tilt_high (j+1) hx) hy.le]

def Held (T : Sensors (𝓞 K) L) (z : Fin n → L → 𝓞 K) (B : Band) (x : ℝ) (j : ℕ) : Prop :=
  ∃ η : ℝ, 0 < η ∧ ∀ u ∈ B.carrier, ∀ l, ∃ t, T.Has (z l) t ∧
    ∀ y : ℝ, 0 < y → |log y - log u| ≤ η → tilt x j * y ≤ t.W y

def pack (z : Fin n → L → 𝓞 K) (x : ℝ) (j : ℕ) (ha : 0 < a) (hb : 0 < b) :
    Sensors (𝓞 K) L := { I := Fin n, z := z, tent := fun _ => Shape x j ha hb }

omit [NumberField K] in
lemma lift (x : ℝ) (h : Backs T z B 0) : Held T z B x 0 := by
  simpa only [Backs, Held, tilt, Windows.slope, decay, start, Nat.cast_zero,neg_zero,exp_zero,
    show (1+(1:ℝ))/8 = 1/8+1/8 by norm_num] using h

omit [NumberField K] in
lemma lower_to_backs (h : Held T z B x j) : ∃ k, Backs T z B k := by
  obtain ⟨k,hk⟩ := exists_nat_ge (j*x)
  have small : Windows.slope k ≤ tilt x j := by
    have cmp : decay k ≤ PrimeOrb.Strips.tail x j := by
      rw [decay,PrimeOrb.Strips.tail,neg_mul]
      exact exp_le_exp.mpr (neg_le_neg hk)
    unfold Windows.slope tilt
    linarith only [cmp]
  obtain ⟨η,pos,old⟩ := h
  refine ⟨k,η,pos,?_⟩
  intro u hu l
  obtain ⟨t,ht,w⟩ := old u hu l
  exact ⟨t,ht,fun y hy near => (mul_le_mul_of_nonneg_right small hy.le).trans (w _ hy near)⟩

omit [NumberField K] in
lemma Held.extend (hx : 0 < x) (back : Held T z B x j)
    (d : ℕ) (hb : 0 < b) {C : Band} (hc : C.carrier = Set.Icc (PrimeOrb.Strips.ratio d x*b) b ∪ B.carrier) :
    Held (T ++ pack z x j (left_pos d j hx hb) hb) z C x (j+1) := by
  obtain ⟨η,hη,old⟩ := back
  let U := pack z x j (left_pos d j hx hb) hb
  refine ⟨min η (log 2),lt_min hη (log_pos (by norm_num)),?_⟩
  intro v hv l
  rw [hc] at hv
  rcases hv with hv|hv
  · refine ⟨_,(U.has l).inr T,fun y hy near => ?_⟩
    exact lower d j hx hb hv hy (le_min_iff.mp near).2
  · obtain ⟨t,ht,hold⟩ := old v hv l
    exact ⟨_,ht.inl U,fun y hy near =>
      (mul_le_mul_of_nonneg_right (tilt_fall j hx) hy.le).trans
        (hold y hy (le_min_iff.mp near).1)⟩

/-- The rescaling step at the identity Frobenius preserves a linear lower bound. -/
lemma pull {f : ℝ} {t : Tent} {x p y η : ℝ} {j : ℕ}
    (cert : ∀ u : ℝ, 0 < u → |log u - log (x*p)| ≤ η → tilt f j * u ≤ t.W u)
    (hx : 0 < x) (hp : 0 < p) (hy : 0 < y) (near : |log y - log x| ≤ η) :
    tilt f j * y ≤ t.W (p*y) / p := by
  have h : |log (p*y) - log (x*p)| ≤ η := by
    rwa [mul_comm p y,log_mul hy.ne' hp.ne',log_mul hx.ne' hp.ne',add_sub_add_right_eq_sub]
  rw [le_div_iff₀ hp,mul_assoc,mul_comm y]
  exact cert _ (mul_pos hp hy) h

lemma earn (pos : 0 < x) {j : ℕ} {g : Gal(K/ℚ)} {gain : ℝ}
    (ha : 0 < a) (hb : 0 < b)
    (back : Held T z B x j) (keep : Preserves S T)
    (dis : Disjoint s.core.carrier B.carrier)
    (enough : ∀ x ∈ Set.Icc a (9*b),
      h + gain ≤ s.m * s.core.weight x (primeWeight g) + B.weight x (primeWeight (1 : Gal(K/ℚ))) ∧
      ∀ p ∈ s.core.primes x, s.m < p.val)
    {l : Fin n} (he : Eligible s g V S (z l)) :
    Gain.Gains T V (z l) (Shape x j ha hb) a (9*b) (h+gain) := by
  obtain ⟨η,hη,old⟩ := back
  obtain ⟨ρ,hρ,cert⟩ := he T keep
  refine ⟨min ρ η,lt_min hρ hη,a,ha,?_⟩
  intro w hx
  have hx₀ := ha.trans_le hx.1
  obtain ⟨D,tag,weight,places⟩ := select_places s.core B dis g s.m w
  refine ⟨D,tag,(enough w hx).1.trans_eq weight.symm,?_⟩
  intro v hv
  rcases places v hv with ⟨htag,hp,hf⟩ | ⟨htag,hp,hf⟩
  · have cut := (enough w hx).2 v.resPrime hp
    rw [htag]
    refine ⟨cut.le,?_⟩
    apply Bose.VTag.mono (@cert v hf cut w hx₀ (s.core.mem_primes.mp hp))
    intro f hcert y hy hnear
    have hy₀ := ha.trans_le hy.1
    exact (upper x j ha hb _).trans ((mul_le_mul_of_nonneg_right
      (by linarith only [tilt_high j pos] : tilt x j ≤ 3/4) hy₀.le).trans
      (hcert y hy₀ (le_min_iff.mp hnear).1))
  · rw [htag]
    refine ⟨v.resPrime.property.one_lt.le,?_⟩
    obtain ⟨u,hu,hs⟩ := old _ (B.mem_primes.mp hp) l
    have held : T.Has ((1 : Gal(K/ℚ)) • z l) u := by
      rw [show (1 : Gal(K/ℚ)) • z l = z l by ext i; simp [Pi.smul_apply]]
      exact hu
    apply Bose.VTag.of_tag (held.frobTag V hf)
    intro y hy hnear
    rw [PL.rescale_apply,Tent.mask_profile]
    exact (upper x j ha hb _).trans (pull hs hx₀
      (by exact_mod_cast v.resPrime.property.pos) (ha.trans_le hy.1) (le_min_iff.mp hnear).2)

#print axioms lower
#print axioms lift
#print axioms lower_to_backs
#print axioms Held.extend
#print axioms earn
end OrbArithmetic.Rungs
