import TurnCriterion
import OrbSextic
import TurnScaleBounds

/- The field calculation reuses the original ordered23 PF triple, the permutation
argument of Cycle and the discriminant calculation of TurnContent. -/
noncomputable section
namespace OrbCarry
open PF Plane23.Patch23
set_option maxHeartbeats 2200000
set_option maxRecDepth 5500

def back : ℕ → ℤ
  | 0 => 3
  | 1 => -1
  | 2 => 1
  | n+3 => back n - back (n+2)
def delta (n : ℕ) : ℤ := (per (n-1) : ℤ) - back (n-1)
def residue (p : ℕ) : ℕ := (-(delta p : ZMod p)^2).val

variable {K : Type} [Field K] {x y z : K}
lemma back_trace (h : Triple x y z) (n : ℕ) :
    (back n : K) = (x*y)^n+(x*z)^n+(y*z)^n := by
  have step (u v : K) (hh : u^3=u+1) (g : u*v=1) : v^3=1-v^2 := by
    have t : (u*v)^3 = (u+1)*v^3 := by rw [mul_pow,hh]
    rw [g,one_pow,add_mul,one_mul,show u*v^3=u*v*v^2 by ring,g] at t
    linear_combination -t
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => norm_num [back]
    | 1 => simpa [back] using h.pairs.symm
    | 2 =>
      rw [back,Int.cast_one]
      linear_combination -(x*y+x*z+y*z-1)*h.pairs + 2*x*y*z*h.sum
    | n+3 =>
      rw [back,Int.cast_sub,ih n (by omega),ih (n+2) (by omega)]
      obtain ⟨a,b,c⟩ := h.roots
      rw [pow_add (x*y) n 3,pow_add (x*z) n 3,pow_add (y*z) n 3,
        step z _ c (by linear_combination h.prod),
        step y _ b (by linear_combination h.prod),
        step x _ a (by linear_combination h.prod)]
      simp only [pow_add]
      ring

lemma difference (h : Triple x y z) (n : ℕ) (hn : 0 < n) :
    (delta n : K) = (x^n-x)*(y^n-y)*(z^n-z) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have e : x^k*y^k*z^k=1 := by rw [←mul_pow,←mul_pow,h.prod,one_pow]
  rw [delta,Nat.succ_sub_one,Int.cast_sub,Int.cast_natCast,powers h,back_trace h]
  simp only [mul_pow,pow_succ]
  linear_combination -e - ((x^k-1)*(y^k-1)*(z^k-1))*h.prod

lemma disc (h : Triple x y z) :
    ((x-y)*(y-z)*(z-x))^2 = -23 := by
  have m : (x-y)*(x-z) = 3*x^2-1 := by linear_combination h.pairs - 2*x*h.sum
  have t : (y-z)^2 = 4-3*x^2 := by
    linear_combination (3*x+y+z)*h.sum - 4*h.pairs
  rw [show (x-y)*(y-z)*(z-x) = -((x-y)*(x-z))*(y-z) by ring,
    mul_pow,neg_sq,m,t]
  linear_combination -27*(x^3-x+1)*h.roots.1

lemma rotated (h : Triple x y z) (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (n : ℕ) (hn : 0 < n) (f : K →+* K) (hf : ∀ t, f t = t^n)
    (hs : x^n ≠ x ∧ y^n ≠ y ∧ z^n ≠ z) : -(delta n : K)^2 = 23 := by
  rw [difference h n hn]
  have moves (u : K) (hu : u^3=u+1) : u^n=x ∨ u^n=y ∨ u^n=z := by
    have e := congrArg f hu
    rw [map_pow,map_add,map_one,hf] at e
    have eq := h.factor (u^n)
    rw [e,add_sub_cancel_left,sub_self] at eq
    simpa only [mul_eq_zero,sub_eq_zero,or_assoc] using eq
  have inj (a b : K) (ne : a ≠ b) : a^n ≠ b^n := by
    rw [← hf,← hf]
    exact f.injective.ne ne
  have d := inj x y xy
  have e := inj x z xz
  have g := inj y z yz
  obtain ⟨hx,hy,hz⟩ := h.roots
  rcases moves x hx with a|a|a <;> rcases moves y hy with b|b|b <;>
    rcases moves z hz with c|c|c <;> try solve | exfalso; grind only
  all_goals rw [a,b,c]; linear_combination -disc h

open scoped Classical in
theorem constant (p : ℕ) (hp : p.Prime) (hn : 23 < p) :
    residue p = if Missing p then 23 else 0 := by
  let : Fact p.Prime := ⟨hp⟩
  let : Fact (Nat.Prime 23) := ⟨by decide⟩
  let L := AlgebraicClosure (ZMod p)
  let m := ZMod.castHom (dvd_refl p) L
  have h23 : (23 : L) ≠ 0 := by
    rw [← map_ofNat m]
    exact fun e => ZMod.prime_ne_zero p 23 hn.ne' (m.injective (e.trans (map_zero m).symm))
  obtain ⟨x,y,z,h,xy,xz,yz⟩ := distinctTriple h23
  unfold residue
  split
  next hm =>
    have e : -(delta p : ZMod p)^2 = 23 := by
      apply m.injective
      rw [map_neg,map_pow,map_intCast,map_ofNat]
      exact rotated h xy xz yz p hp.pos (frobenius L p) (fun _ => rfl) ((fixed_test h).mp hm)
    rw [e,show (23:ZMod p) = ((23:ℕ) : ZMod p) by norm_num,
      ZMod.val_natCast, Nat.mod_eq_of_lt hn]
  next hm =>
    have e : (delta p : ZMod p) = 0 := by
      apply m.injective
      rw [map_intCast,map_zero,difference h p hp.pos]
      rw [fixed_test h] at hm
      simp only [mul_eq_zero,sub_eq_zero,or_assoc]
      tauto
    simp [e]

open AggregateReceiver FieldTarget PrimeOrb Filter NumberField
open SuperZetaResearch.Discriminant23SplitMass
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
open private cubic cubic_monic from Discriminant23FactorialSplitMask

lemma missing_iff (p : ℕ) (hp : p.Prime) :
    Missing p ↔ discriminant23CubicRootCount p = 0 := by
  let : Fact p.Prime := ⟨hp⟩
  rw [discriminant23CubicRootCount, dite_eq_left hp]
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  simp only [Missing, Multiset.mem_toFinset, Polynomial.mem_roots (cubic_monic _).ne_zero,
    Polynomial.IsRoot]
  simp [cubic]

local notation "W" => Discriminant23GaloisField
local notation "Q23" => (discriminant23QuadraticSubfield : Type)

def scalar (p : Nat.Primes) : ℝ := (residue p.val : ℝ) / 46 * dLog p

theorem prime (p : Nat.Primes) (hp : 23 < p.val) :
    derivedAverage W p = scalar p := by
  classical
  have a0 : ClassRows.turn 0 = 0 := rfl
  have a1 : ClassRows.turn 1 = 0 := rfl
  have a2 : ClassRows.turn 2 = 1/2 := rfl
  have h := discriminant23CubicRootCount_eq_split_indicators p.property hp.ne'
  rw [Sextic.average p hp.ne',scalar,constant _ p.property hp]
  have test : Missing p.val ↔ (discriminant23CubicRootCount p.val : ℤ) = 0 := by
    rw [missing_iff _ p.property]
    simp
  rw [if_congr test rfl rfl,h]
  unfold Sextic.tag23
  by_cases hk : rationalPrimeSplitsCompletely W p.val <;>
    by_cases hf : rationalPrimeSplitsCompletely Q23 p.val <;>
      norm_num [hk,hf,a0,a1,a2]

theorem band {q : ℕ} {P : ScaleParams} {s : Scale q P} (hb : 23 < s.m)
    {u : ℝ} (hu : u ∈ s.H.carrier) :
    s.core.weight (u/s.X) (derivedAverage W) = s.core.weight (u/s.X) scalar := by
  rw [Band.weight,Band.weight]
  exact Finset.sum_congr rfl fun p hp => prime p (hb.trans_le (Pullback.escape hu hp))

theorem receiver : AggregateNoExcess W ↔
    ∃ q : ℕ, 1 < q ∧ ∀ P : ScaleParams, ∀ᶠ s in Scale.large q P,
      ¬ BandExcess s.b s.m q s.H s.core 6 scalar := by
  unfold AggregateNoExcess
  rw [discriminant23_galois_field_finrank]
  refine exists_congr fun q => and_congr_right fun _ => forall_congr' fun P => ?_
  apply Filter.eventually_congr
  filter_upwards [Scale.tendsto_m.eventually (eventually_gt_atTop 23)] with s hs
  apply not_congr
  unfold BandExcess
  refine forall_congr' fun u => forall_congr' fun hu => ?_
  rw [show Xval s.b s.m = s.X from rfl, band hs hu]

#print axioms back_trace
#print axioms difference
#print axioms constant
#print axioms missing_iff
#print axioms prime
#print axioms band
#print axioms receiver
end OrbCarry
