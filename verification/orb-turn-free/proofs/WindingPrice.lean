import WindingPlanes
import EllipseReduction

/-!
# The two integral tests for a turn at discriminant −23

The descent is FieldTarget.CylinderThesis.Ellipse.isotropic_rep.
The principal case uses the integral roots, reciprocity and reduction
from WindingBase. The converse uses its signed Artin congruence and the
calculation of the square in WindingMin.split. The change of variables
is the one in hex29-torus/Torus29.lean (substB and windB).
-/
noncomputable section
open scoped NumberField
open FieldTarget NumberField IsDedekindDomain
open OrbCarry Plane23.Patch23
namespace OrbWinding.Price

set_option maxHeartbeats 1800000
set_option maxRecDepth 4000
local notation "L" => Discriminant23GaloisField
local notation "F" => (discriminant23QuadraticSubfield : Type)
local notation "ω" => discriminant23Omega
local notation "V" => HeightOneSpectrum (𝓞 F)
local notation "G" => (L ≃ₐ[F] L)

/-- A principal prime has trivial Artin element. Applying reciprocity to
its square suffices since the relative Galois group has order three. -/
theorem principal_art (v : V) (z : 𝓞 F) (h : v.asIdeal = Ideal.span {z}) :
    art v = 1 := by
  have h₂ := reciprocity v v (z*z) (by rw [h, Ideal.span_singleton_mul_span_singleton])
  have h₃ : art v ^ Nat.card G = 1 := pow_card_eq_one'
  have card : Nat.card G = 3 := by
    rw [IsGalois.card_aut_eq_finrank, discriminant23_relative_finrank]
  rw [card, show 3 = 2+1 from rfl, pow_succ, pow_two, h₂, one_mul] at h₃
  exact h₃

theorem principal_root (p : ℕ) (hp : p.Prime) (a b : ℤ)
    (ha : (p:ℤ) = a^2+a*b+6*b^2) : ¬ Missing p := by
  let : Fact p.Prime := ⟨hp⟩
  let z : 𝓞 F := (a : 𝓞 F) + b * ω
  let J : Ideal (𝓞 F) := Ideal.span {z}
  have nJ : J.absNorm = p := by
    rw [Ideal.absNorm_span_singleton, discriminant23_quadratic_norm, ← ha, Int.natAbs_natCast]
  have hprime : J.absNorm.Prime := by rwa [nJ]
  let v : V := ⟨J,Ideal.isPrime_of_irreducible_absNorm
    ((Nat.irreducible_iff_prime).mpr (Nat.prime_iff.mp hprime)),by
      intro e
      rw [e,Ideal.absNorm_bot] at nJ
      exact hp.ne_zero nJ.symm⟩
  have pJ : (p : 𝓞 F) ∈ J := by simpa only [nJ] using Ideal.absNorm_mem J
  obtain ⟨k,fk,ck,i,_,fi⟩ := reduction v hp nJ pJ
  obtain ⟨x,y,u,ht,_⟩ := integralRoots
  have fixed := fi x
  rw [principal_art v z rfl, one_smul] at fixed
  exact fun hm => ((fixed_test (reduceRoots i ht)).mp hm).1 fixed.symm

theorem missing_form (p : ℕ) (hp : p.Prime) (hn : 23 < p) (hm : Missing p) :
    ∃ a b : ℤ, (p:ℤ) = 2*a^2+a*b+3*b^2 := by
  let : Fact p.Prime := ⟨hp⟩
  have e := constant p hp hn
  rw [ite_eq_left hm, residue] at e
  have eq := congrArg (fun n : ℕ => (n : ZMod p)) e
  simp only [ZMod.natCast_zmod_val, Nat.cast_ofNat] at eq
  have dvd : (p:ℤ) ∣ delta p ^ 2 + 23 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    linear_combination -eq
  have nd : ¬ (p:ℤ) ∣ 2 := by
    intro h
    have := Int.le_of_dvd (by decide : (0:ℤ)<2) h
    omega
  rcases CylinderThesis.Ellipse.isotropic_rep (Nat.prime_iff_prime_int.mp hp)
    (by exact_mod_cast hp.pos) nd dvd with ⟨⟨a,b⟩,ha⟩|⟨⟨a,b⟩,hb⟩
  · exact (principal_root p hp a b ha.symm hm).elim
  · exact ⟨a,b,hb.symm⟩

theorem form_missing (p : ℕ) (hp : p.Prime) (hn : 23 < p) (a b : ℤ)
    (hb : (p:ℤ) = 2*a^2+a*b+3*b^2) : Missing p := by
  let : Fact p.Prime := ⟨hp⟩
  have ho : Odd p := hp.odd_of_ne_two (by omega)
  have hd := signed p hp ho a b hb
  have h0 : (0:ZMod p) = 2*a^2+a*b+3*b^2 := by
    simpa using congrArg (fun z : ℤ => (z : ZMod p)) hb
  have sq : -(delta p:ZMod p)^2 = 23 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 (normWitness ho a b hb))
    linear_combination -((delta p:ZMod p)*b+(4*(a:ZMod p)+b))*hd + 8*h0
  have e := constant p hp hn
  rw [residue, sq, show (23:ZMod p) = ((23:ℕ) : ZMod p) by norm_num,
    ZMod.val_natCast, Nat.mod_eq_of_lt hn] at e
  by_contra h
  rw [ite_eq_right h] at e
  omega

theorem missing_iff_form (p : ℕ) (hp : p.Prime) (hn : 23 < p) :
    Missing p ↔ ∃ a b : ℤ, (p:ℤ) = 2*a^2+a*b+3*b^2 :=
  ⟨missing_form p hp hn, fun ⟨a,b,h⟩ => form_missing p hp hn a b h⟩

theorem form_iff_shell (p : ℤ) :
    (∃ a b : ℤ, p = 2*a^2+a*b+3*b^2) ↔ ∃ u v : ℤ, Q u v = 2*p ∧ Even u := by
  constructor
  · rintro ⟨a,b,rfl⟩
    exact ⟨-2*b,a+b,by unfold Q; ring, -b, by ring⟩
  · rintro ⟨u,v,h,⟨t,rfl⟩⟩
    refine ⟨v+t,-t,?_⟩
    unfold Q at h
    have e : 2*p = 2*(2*(v+t)^2+(v+t)*(-t)+3*(-t)^2) := by linear_combination -h
    omega

theorem missing_iff_shell (p : ℕ) (hp : p.Prime) (hn : 23 < p) :
    Missing p ↔ ∃ u v : ℤ, Q u v = 2*(p:ℤ) ∧ Even u :=
  (missing_iff_form p hp hn).trans (form_iff_shell p)

open scoped Classical
open AggregateReceiver PrimeOrb Filter
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes

/-- Count a represented prime once, regardless of its number of witnesses. -/
def shellWeight (p : Nat.Primes) : ℝ :=
  if ∃ u v : ℤ, Q u v = 2*(p.val:ℤ) ∧ Even u then dLog p / 2 else 0

theorem scalar_shell (p : Nat.Primes) (hp : 23 < p.val) :
    scalar p = shellWeight p := by
  rw [scalar, constant p.val p.property hp, shellWeight]
  by_cases h : Missing p.val
  · rw [ite_eq_left h, ite_eq_left ((missing_iff_shell p.val p.property hp).mp h)]
    push_cast
    ring
  · rw [ite_eq_right h, ite_eq_right (mt (missing_iff_shell p.val p.property hp).mpr h)]
    simp

theorem derived_shell (p : Nat.Primes) (hp : 23 < p.val) :
    derivedAverage L p = shellWeight p :=
  (OrbCarry.prime p hp).trans (scalar_shell p hp)

/-- The comparison is exact on the core. As in OrbCarry.band the lower
bound on the primes comes from Pullback.escape. -/
theorem band_shell {q : ℕ} {P : ScaleParams} {s : Scale q P} (hb : 23 < s.m)
    {u : ℝ} (hu : u ∈ s.H.carrier) :
    s.core.weight (u/s.X) (derivedAverage L) = s.core.weight (u/s.X) shellWeight := by
  rw [Band.weight,Band.weight]
  exact Finset.sum_congr rfl fun p hp => derived_shell p (hb.trans_le (Pullback.escape hu hp))

/-- Transport the criterion of OrbCarry.receiver to the even sector.
This equivalence does not assert either side. -/
theorem receiver_shell : AggregateNoExcess L ↔
    ∃ q : ℕ, 1 < q ∧ ∀ P : ScaleParams, ∀ᶠ s in Scale.large q P,
      ¬ BandExcess s.b s.m q s.H s.core 6 shellWeight := by
  rw [OrbCarry.receiver]
  refine exists_congr fun q => and_congr_right fun _ => forall_congr' fun P => ?_
  apply Filter.eventually_congr
  filter_upwards [Scale.tendsto_m.eventually (eventually_gt_atTop 23)] with s hs
  apply not_congr
  unfold BandExcess
  refine forall_congr' fun u => forall_congr' fun hu => ?_
  rw [show Xval s.b s.m = s.X from rfl, ← OrbCarry.band hs hu, band_shell hs hu]

end OrbWinding.Price

#print axioms OrbWinding.Price.principal_art
#print axioms OrbWinding.Price.principal_root
#print axioms OrbWinding.Price.missing_iff_form
#print axioms OrbWinding.Price.form_iff_shell
#print axioms OrbWinding.Price.missing_iff_shell
#print axioms OrbWinding.Price.scalar_shell
#print axioms OrbWinding.Price.derived_shell
#print axioms OrbWinding.Price.band_shell
#print axioms OrbWinding.Price.receiver_shell
