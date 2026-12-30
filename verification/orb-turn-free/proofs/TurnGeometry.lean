import Mathlib
import WidthAny
import WidthPhases
import AxisTrim

/-!
The selected definitions and proofs follow ArcRegular, RayCut, RayCount, WidthRealize,
WidthImage, WidthCofinal and OrbGapSlope.
The source ledger identifies the original modules and the retained declarations.
The arithmetic scale, band and prime APIs come from OpenAI math, Apache-2.0,
revision 0a7d702ba75db81ba09de7600adeefcd637588c1.
-/

noncomputable section
open Filter Real Finset NumberField FieldTarget
open OAI.NumberTheory.ExtendedRiemannHypothesis Primes
open scoped Classical Topology
set_option maxHeartbeats 1400000
set_option maxRecDepth 6000
set_option linter.concreteInstances false

namespace OrbArithmetic.Varying
open AxisInterior
open private shift from AxisTrim
open scoped Classical

private lemma discard (L : Band) {δ b : ℝ} (hd : 0 < δ) (hb : 0 < b)
    (hl : ∀ i ∈ L.intervals, 1/b ≤ i.1) :
    ∃ C : Band, C.carrier ⊆ L.carrier ∧
      (∀ x ∈ C.carrier, Deep L (δ/2) x) ∧
      L.logLength - L.card * (4*b*δ) ≤ C.logLength := by
  let I := L.intervals.filter (fun i => 2*δ < i.2-i.1)
  have sub : I ⊆ L.intervals := Finset.filter_subset ..
  let T : Band := ⟨I,fun i hi => L.pos _ (sub hi),fun i hi => L.lt _ (sub hi),
    fun i hi j hj => L.separated _ (sub hi) _ (sub hj)⟩
  have holds : T.carrier ⊆ L.carrier := by
    intro x hx
    obtain ⟨i,hi,h⟩ := T.mem_carrier.mp hx
    exact L.mem_carrier.mpr ⟨i,sub hi,h⟩
  obtain ⟨C,hc,deep,len,_⟩ := trim T hd hb (fun i hi => hl _ (sub hi))
    (fun _ hi => (Finset.mem_filter.mp hi).2)
  refine ⟨C,hc.trans holds,fun x hx y hy => interior_mono holds (deep x hx y hy),?_⟩
  have loss : L.logLength - L.card * (2*b*δ) ≤ T.logLength := by
    change (∑ i ∈ L.intervals, (log i.2 - log i.1)) -
      (L.intervals.card:ℝ) * _ ≤ ∑ i ∈ I, (log i.2 - log i.1)
    rw [← nsmul_eq_mul,← Finset.sum_const,← Finset.sum_sub_distrib]
    unfold I
    rw [Finset.sum_filter]
    refine Finset.sum_le_sum ?_
    intro i hi
    split
    · exact sub_le_self _ (by positivity)
    next low =>
      have h := shift hb (by positivity : 0 ≤ 2*δ) (hl i hi) (L.lt _ hi).le
        (by linarith only [low])
      linarith only [h]
  have sz : (T.card:ℝ) ≤ L.card := by exact_mod_cast Finset.card_le_card sub
  linarith only [loss,len,mul_le_mul_of_nonneg_right sz (show 0 ≤ 2*b*δ by positivity)]

theorem regular {b m q : ℕ} (hb : 2 ≤ b) (hm : 8 ≤ m) (hle : b ≤ m)
    (L : Band) (fund : L.Fundamental q)
    (dom : L.carrier ⊆ Set.Icc (1/(b:ℝ)) b) (count : L.card ≤ m^95) :
    ∃ C : Band, RegularL b m q L C := by
  have hm8 : 8 ≤ (m:ℝ) := by exact_mod_cast hm
  have hb0 : 0 < (b:ℝ) := by exact_mod_cast (by omega : 0 < b)
  have hm1 : 1 ≤ (m:ℝ) := by linarith
  have hm0 := zero_lt_one.trans_le hm1
  have hl (i) (hi : i ∈ L.intervals) : 1/(b:ℝ) ≤ i.1 :=
    (dom (L.interval_subset hi ⟨le_rfl,(L.lt i hi).le⟩)).1
  obtain ⟨C,sub,deep,len⟩ := discard L (by positivity : 0 < 2 / (m:ℝ)^100) hb0 hl
  refine ⟨C,dom,count.trans (Nat.pow_le_pow_right (by omega) (by decide)),fund,sub,?_,?_⟩
  · intro x hx y hy
    exact deep _ hx _ (hy.trans_eq (by ring))
  have hcost : (L.card:ℝ) * (4*b*(2/(m:ℝ)^100)) ≤ 1/(m:ℝ)^3 := by
    have hcard : (L.card:ℝ) ≤ (m:ℝ)^95 := by exact_mod_cast count
    have hb' : (b:ℝ) ≤ m := by exact_mod_cast hle
    calc
      _ ≤ (m:ℝ)^95 * (4*m*(2/(m:ℝ)^100)) := by gcongr
      _ = 8 / (m:ℝ)^4 := by field_simp; norm_num
      _ ≤ (m:ℝ) / (m:ℝ)^4 := by gcongr
      _ = _ := by field_simp
  rw [fund.length] at len
  exact (sub_le_sub_left hcost _).trans len

end OrbArithmetic.Varying

namespace OrbArithmetic.Sharp
abbrev Prime := Nat.Primes
abbrev Weight := Prime → ℝ

def upTo (x : ℝ) : Finset Prime := (range (⌊exp x⌋₊+1)).subtype Nat.Prime
def loc (p : Prime) : ℝ := log p.val
def lower (t : ℝ) := (upTo t).filter fun p => loc p < t
lemma ppos (p : Prime) : (0:ℝ) < p.val := by exact_mod_cast p.property.pos
lemma mem_upTo {p : Prime} {x : ℝ} : p ∈ upTo x ↔ loc p ≤ x := by
  unfold loc
  rw [log_le_iff_le_exp (ppos p)]
  exact Finset.mem_subtype.trans (Finset.mem_range.trans
    (Nat.lt_succ_iff.trans (Nat.le_floor_iff (exp_pos _).le)))
lemma mem_lower {p : Prime} {x : ℝ} : p ∈ lower x ↔ loc p < x := by
  rw [lower,mem_filter,mem_upTo,and_iff_right_of_imp (fun h => h.le)]
def betweenPrimes (X Y : ℝ) := lower (log Y) \ lower (log X)

variable {X Y : ℝ}

lemma between_iff {p : Prime} (x : 0 < X) (y : 0 < Y) :
    p ∈ betweenPrimes X Y ↔ X ≤ p.val ∧ (p.val:ℝ) < Y := by
  rw [betweenPrimes,Finset.mem_sdiff,mem_lower,mem_lower,loc,not_lt,
      log_le_log_iff x (ppos p),log_lt_log_iff (ppos p) y,and_comm]

end OrbArithmetic.Sharp

namespace OrbArithmetic.Peak
open OrbArithmetic.Sharp OrbArithmetic.Varying
variable {q : ℕ} {sa : ScaleParams} {s : Scale q sa}

open OrbArithmetic.Sampling
open scoped Classical

def span (s : Scale q sa) := betweenPrimes (s.X/s.b) (s.b*s.X)

lemma mem_span (s : Scale q sa) {p : Nat.Primes} : p ∈ span s ↔ InRange s p := by
  have b : 0 < (s.b:ℝ) := by exact_mod_cast s.b_pos
  exact between_iff (div_pos s.X_pos b) (mul_pos b s.X_pos)

lemma phase_at (s : Scale q sa) : Phase s 1 := by
  have b := s.b_pos
  have x := s.X_pos
  rw [Phase,sub_self,abs_zero]
  positivity

lemma phase_inside (s : Scale q sa) {u : ℝ} (hu : Phase s u) :
    1/(s.b:ℝ) ≤ u ∧ u ≤ s.b := by
  have b : (2:ℝ) ≤ s.b := by exact_mod_cast s.b_ge
  have m : (2:ℝ) ≤ s.m := by exact_mod_cast s.m_ge
  have b1 : (1:ℝ) ≤ s.b := by linarith
  have m1 : (1:ℝ) ≤ s.m := by linarith
  have x : 1 ≤ s.X := one_le_mul_of_one_le_of_one_le (one_le_pow₀ m1) (one_le_pow₀ b1)
  have e := abs_le.mp (hu.trans (one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 4)
    (show (4:ℝ) ≤ 4*(s.b*s.X) by linarith only [one_le_mul_of_one_le_of_one_le b1 x])))
  have l := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<2) b
  constructor <;> linarith only [l,e,b]

lemma contained (s : Scale q sa) (hq : q.Prime) {u : ℝ} (hu : Phase s u)
    (T : Band) (sub : T.carrier ⊆ Set.Icc (1 / (s.b:ℝ)) (s.b:ℝ)) :
    T.primes (u/s.X) ⊆ span s := by
  obtain ⟨F,_,hb,hz,hd⟩ := parameters s hq
  have d' : (F.q:ℝ)*F.D = s.b*s.X := by
    rw [← high_eq]; exact_mod_cast hd
  have n : F.Near u := by unfold Frame.Near;rw [d'];exact hu
  intro p hp
  have mem : F.atPrime u p ∈ Set.Icc (1/(F.b:ℝ)) (F.b:ℝ) := by
    rw [Frame.atPrime,hb,hz,low_eq]
    exact sub (T.mem_primes.mp hp)
  have target := n.target mem
  rw [Frame.Target,hz,hd] at target
  have b : 0 < (s.b:ℝ) := by exact_mod_cast s.b_pos
  rw [mem_span,InRange,show s.X / s.b = (low s:ℝ) by rw [← low_eq];field_simp,← high_eq]
  exact_mod_cast target

def Reads (s : Scale q sa) (S : Finset Nat.Primes) : Prop :=
  ∀ u, Phase s u → s.L.primes (u/s.X) = S ∧ s.core.primes (u/s.X) = S

/-- Keep every scale parameter and the entire dilation band H unchanged. -/
theorem realize (s : Scale q sa) (hq : q.Prime) (S : Finset Nat.Primes) (sub : S ⊆ span s) :
    ∃ t : Scale q sa, t.b = s.b ∧ t.m = s.m ∧ t.H = s.H ∧
      t.L.card ≤ t.m^3 ∧ Reads t S := by
  obtain ⟨L,C,reg,cap,read⟩ := choose_primes s hq (fun p => p ∈ S)
  refine ⟨{s with L := L,core := C,regL := reg},rfl,rfl,rfl,cap,?_⟩
  intro u hu
  change L.primes (u/s.X) = S ∧ C.primes (u/s.X) = S
  have exactS (p : Nat.Primes) : InRange s p ∧ p ∈ S ↔ p ∈ S :=
    and_iff_right_of_imp (fun hp => (mem_span s).mp (sub hp))
  exact ⟨Finset.ext (fun p => (read _ hu p).1.trans (exactS _)),
    Finset.ext (fun p => (read _ hu p).2.trans (exactS _))⟩

lemma same_span {t : Scale q sa} (b : t.b = s.b) (m : t.m = s.m) : span t = span s := by
  rw [span,span,t.X_eq,s.X_eq,b,m]

def Saturated (s : Scale q sa) : Prop := Reads s (span s)

theorem attain (s : Scale q sa) (hq : q.Prime) :
    ∃ t : Scale q sa, t.b = s.b ∧ t.m = s.m ∧ t.H = s.H ∧
      t.L.card ≤ t.m^3 ∧ Saturated t := by
  obtain ⟨t,b,m,H,card,h⟩ := realize s hq _ (Finset.Subset.refl (span s))
  exact ⟨t,b,m,H,card,by rw [Saturated,same_span b m];exact h⟩

theorem Saturated.maximal (h : Saturated s) (hq : q.Prime)
    (T : Band) (sub : T.carrier ⊆ Set.Icc (1/(s.b:ℝ)) (s.b:ℝ))
    {u v : ℝ} (hu : Phase s u) (hv : Phase s v)
    {w : Nat.Primes → ℝ} (hw : ∀ p, 0 ≤ w p) :
    T.weight (u/s.X) w ≤ s.core.weight (v/s.X) w := by
  rw [Band.weight,Band.weight,(h v hv).2]
  exact sum_le_sum_of_subset_of_nonneg (contained _ hq hu _ sub) (fun p _ _ => hw p)

variable {q J : ℕ} {sa : ScaleParams}

def Testable (s : Scale q sa) : Prop :=
  s.H.carrier = Set.Icc (1/(s.b:ℝ)) (s.b:ℝ) ∧ s.L.card ≤ s.m^3 ∧ Saturated s

theorem example_scale (hp : q.Prime) (hq : 1 ≤ log q) (hj : 100000 ≤ J)
    (n : ℕ) (hn : 0 < n) :
    ∃ t : Scale q (params q J hq hj), t.b = q^n ∧ Testable t := by
  let b := q^n
  have qb : q ≤ b := by simpa using Nat.pow_le_pow_right hp.pos hn
  have two : 2 ≤ b := hp.two_le.trans qb
  have bp := hp.pos.trans_le qb
  have m8 : 8 ≤ b^J := by
    have e := (Nat.pow_le_pow_left two 3).trans (Nat.pow_le_pow_right bp
      (by omega : 3 ≤ J))
    exact e
  have bm : b ≤ b^J := by
    simpa using Nat.pow_le_pow_right bp (by omega : 1 ≤ J)
  have q1 : 1 < (q:ℝ) := by exact_mod_cast hp.one_lt
  let L := Band.single zero_lt_one q1
  have fund : L.Fundamental q := Band.fundamental_single _ _ q1 (by simp)
  have dom : L.carrier ⊆ Set.Icc (1/(b:ℝ)) b := by
    rw [show L = Band.single zero_lt_one q1 from rfl,Band.carrier_single]
    exact Set.Icc_subset_Icc (by
      have t : (1:ℝ) ≤ b := by exact_mod_cast bp
      simpa using one_div_le_one_div_of_le zero_lt_one t) (by exact_mod_cast qb)
  obtain ⟨C,reg⟩ := Varying.regular two m8 bm L fund dom
    (by rw [show L = Band.single zero_lt_one q1 from rfl,Band.card_single]
        exact pow_pos (pow_pos bp _) _)
  obtain ⟨H,hr,full⟩ := all_phases hq hj hn
  let s : Scale q (params q J hq hj) :=
    ⟨b,b^J,n*J,two,rfl,(pow_mul q n J).symm,L,C,H,reg,hr⟩
  obtain ⟨t,hb,_,hH,card,sat⟩ := attain s hp
  exact ⟨t,hb,by rw [hH,hb];exact full,card,sat⟩

end OrbArithmetic.Peak

namespace PrimeOrb.Separation
variable {q : ℕ} {P : ScaleParams}

def Whole (s : Scale q P) : Prop :=
  s.H.card = 1 ∧ s.H.carrier = Set.Icc 1 (1+1/(4*((s.b:ℝ)*s.X))) ∧
  ∀ (T : Band), T.carrier ⊆ Set.Icc (1/(s.b:ℝ)) (s.b:ℝ) →
    ∀ u ∈ s.H.carrier, ∀ v ∈ s.H.carrier, ∀ w : Nat.Primes → ℝ, (∀ p, 0 ≤ w p) →
      T.weight (u/s.X) w ≤ s.core.weight (v/s.X) w

end PrimeOrb.Separation
end
#print axioms OrbArithmetic.Varying.regular
#print axioms OrbArithmetic.Peak.realize
#print axioms OrbArithmetic.Peak.Saturated.maximal
#print axioms OrbArithmetic.Peak.example_scale
