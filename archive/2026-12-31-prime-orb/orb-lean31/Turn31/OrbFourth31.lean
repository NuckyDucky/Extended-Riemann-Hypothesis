import TurnMean
import Discriminant23RamifiedPrime
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Tactic
import TurnCells
import OrbSextic
import Discriminant23CutoffAudit

/- Ramified31/TurnRam31.lean -/
noncomputable section
namespace PrimeOrb.Ramified31
open FieldTarget NumberField OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
open scoped NumberField Classical
local notation "W" => Discriminant23GaloisField
local notation "F23" => (discriminant23QuadraticSubfield : Type)
set_option maxHeartbeats 1200000
set_option maxRecDepth 8000

/-- A square principal ideal forces even absolute ramification indices. -/
theorem even_idx {K : Type} [Field K] [NumberField K] (v : FinPlace K)
    (x : 𝓞 K) (hx : x^2 = -(v.resPrime.val : 𝓞 K)) : 2 ∣ v.e := by
  have he : v.e = multiplicity v.asIdeal (Ideal.span {(v.resPrime.val : 𝓞 K)}) := by
    rw [FinPlace.e, Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity (v.asIdeal.under ℤ),
      v.under_int, Ideal.map_span, Set.image_singleton, map_natCast]
    apply Ideal.map_ne_bot_of_ne_bot
    rw [v.under_int]
    simpa using v.resPrime.property.ne_zero
  have hi : Ideal.span {(v.resPrime.val : 𝓞 K)} = Ideal.span {x} ^ 2 := by
    rw [Ideal.span_singleton_pow,hx,Ideal.span_singleton_neg]
  rw [he,hi,multiplicity_pow (Ideal.prime_of_isPrime v.ne_bot v.isPrime)]
  exact dvd_mul_right _ _

theorem even_23 (v : FinPlace W) (h : v.resPrime.val = 23) : 2 ∣ v.e := by
  apply even_idx v (algebraMap (𝓞 F23) (𝓞 W) discriminant23RamifiedGenerator)
  rw [← map_pow,discriminant23_ramifiedGenerator_sq,map_neg,map_ofNat,h,Nat.cast_ofNat]

theorem empty_23 (g : Gal(W/ℚ)) (p : Nat.Primes) (hp : p.val = 23) :
    frobPlaces g p = ∅ := by
  apply Finset.eq_empty_of_forall_notMem
  intro v hv
  obtain ⟨hv,hg⟩ := mem_frobPlaces.mp hv
  have h := even_23 v (by rw [hv,hp])
  rw [hg.1] at h
  exact (by decide : ¬ (2:ℕ) ∣ 1) h

theorem weight_23 (g : Gal(W/ℚ)) (p : Nat.Primes) (hp : p.val = 23) :
    primeWeight g p = 0 := by
  rw [primeWeight,mass,empty_23 g p hp,Finset.sum_empty,zero_mul]

theorem turn_23 (p : Nat.Primes) (hp : p.val = 23) : TurnMean.turn p = 0 := by
  obtain ⟨x,hx⟩ := Paper.one_turn
  rw [TurnMean.turn,hx,weight_23 _ p hp,mul_zero]

#print axioms even_idx
#print axioms even_23
#print axioms empty_23
#print axioms weight_23
#print axioms turn_23
end PrimeOrb.Ramified31
end

/- RootSquare31/RootSquare31.lean -/
section
attribute [local instance 3000] ZMod.decidableEq
open Polynomial
noncomputable section
namespace PrimeOrb.RootSquare
def count (K : Type*) [Field K] [Fintype K] [DecidableEq K] :=
  (Finset.univ.filter (fun a : K => a^3-a-1=0)).card
def f (K : Type*) [Field K] : K[X] := X^3-X-1
variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

lemma deg : (f K).natDegree=3 := by unfold f; compute_degree!
lemma mon : (f K).Monic := by
  refine monic_of_natDegree_le_of_coeff_eq_one 3 deg.le ?_
  rw [f,coeff_sub,coeff_sub,coeff_X_pow,coeff_X,coeff_one]; norm_num
lemma count_roots : count K = (f K).roots.toFinset.card := by
  unfold count
  congr 1
  ext x
  rw [Multiset.mem_toFinset,mem_roots (mon (K:=K)).ne_zero]
  simp [IsRoot,f]
lemma split_count (hn : (23:K) ≠ 0) (h : (f K).Splits) : count K=3 := by
  have he : (f K).Separable := by
    have e : (18*X-27)*f K + (-6*X^2+9*X+4)*derivative (f K) = C 23 := by
      simp [f,derivative_pow]
      rw [map_ofNat,map_ofNat]
      ring
    refine ⟨C ((23:K)⁻¹)*(18*X-27),C ((23:K)⁻¹)*(-6*X^2+9*X+4),?_⟩
    rw [mul_assoc,mul_assoc,← mul_add,e,← map_mul,inv_mul_cancel₀ hn,map_one]
  rw [count_roots,Multiset.toFinset_card_of_nodup (nodup_roots he),
    splits_iff_card_roots.mp h,deg]

lemma quad {g : K[X]} (hd : g.natDegree=2) (x : K) (hx : g.IsRoot x) : g.Splits := by
  obtain ⟨u,hu⟩ := dvd_iff_isRoot.mpr hx
  have hn : u ≠ 0 := by
    intro he
    simp [hu,he] at hd
  rw [hu,natDegree_mul (X_sub_C_ne_zero _) hn,natDegree_X_sub_C] at hd
  rw [hu]
  exact (Splits.of_natDegree_le_one (by simp)).mul (Splits.of_natDegree_le_one (by omega))

lemma factor (x : K) (hx : x^3-x-1=0) :
    ∃ g : K[X], g.natDegree=2 ∧ f K=(X-C x)*g := by
  have h : (f K).IsRoot x := by simpa [IsRoot,f] using hx
  obtain ⟨g,hg⟩ := dvd_iff_isRoot.mpr h
  have hn : g ≠ 0 := by
    intro he
    exact (mon (K:=K)).ne_zero (by simp [hg,he])
  have e := deg (K:=K)
  rw [hg,natDegree_mul (X_sub_C_ne_zero _) hn,natDegree_X_sub_C] at e
  exact ⟨g,by omega,hg⟩

theorem not_two (hn : (23:K) ≠ 0) : count K ≠ 2 := by
  intro h
  have h1 : 1<count K := by omega
  obtain ⟨a,ha,b,hb,hab⟩ := Finset.one_lt_card.mp h1
  obtain ⟨g,hd,hg⟩ := factor a (Finset.mem_filter.mp ha).2
  have e : (f K).eval b = 0 := by simpa [f] using (Finset.mem_filter.mp hb).2
  rw [hg,eval_mul,eval_sub,eval_X,eval_C] at e
  have hg' := quad hd b ((mul_eq_zero.mp e).resolve_left (sub_ne_zero.mpr hab.symm))
  have s : (f K).Splits := by
    rw [hg]; exact (Splits.of_natDegree_le_one (by simp)).mul hg'
  exact (by decide : (3:ℕ)≠2) ((split_count hn s).symm.trans h)

lemma ramified (hz : (23:K)=0) : count K=2 := by
  have hn : (10:K) ≠ 3 := by
    intro h
    have ho : (1:K)=0 := by linear_combination 33*h - 10*hz
    exact one_ne_zero ho
  have e : (Finset.univ.filter (fun x : K => x^3-x-1=0)) = {10,3} := by
    ext x
    have he : x^3-x-1=(x-10)^2*(x-3) := by linear_combination (x^2-7*x+13)*hz
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    rw [he]
    simp only [mul_eq_zero,pow_eq_zero_iff (by decide : 2≠0),sub_eq_zero,Finset.mem_insert,Finset.mem_singleton]
  rw [count,e,Finset.card_pair hn]
local instance : Fact (Nat.Prime 23) := ⟨by decide⟩
theorem count23 : count (ZMod 23)=2 := ramified (by decide)

variable (p : ℕ) [Fact p.Prime]
lemma char_ne (hp : p ≠ 23) : (23 : ZMod p) ≠ 0 := by
  have hn : p.Prime := Fact.out
  have he : ¬ p ∣ 23 := by
    intro h
    exact hp ((Nat.prime_dvd_prime_iff_eq hn (by decide : Nat.Prime 23)).mp h)
  simpa using (mt (CharP.cast_eq_zero_iff (ZMod p) p 23).mp he)
theorem count_ne_two (hp : p ≠ 23) : count (ZMod p) ≠ 2 := not_two (char_ne p hp)

variable (K : Type*) [Field K] [Fintype K] [DecidableEq K] [Algebra (ZMod p) K]

set_option maxHeartbeats 1200000 in
lemma quadratic_split (hk : Fintype.card K=p^2)
    (g : (ZMod p)[X]) (hd : g.natDegree=2) : (g.map (algebraMap (ZMod p) K)).Splits := by
  by_cases h : ∃ x, g.IsRoot x
  · obtain ⟨x,hx⟩ := h
    exact (quad hd x hx).map _
  have hi := irreducible_of_degree_le_three_of_not_isRoot (p:=g) (by rw [hd]; decide) (not_exists.mp h)
  have he := (hi.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X (n:=2)).mp (by rw [hd])
  rw [Nat.card_eq_fintype_card,ZMod.card,← hk] at he
  exact (FiniteField.splits_X_pow_card_sub_X p (K:=K)).of_dvd
    (map_ne_zero (X_pow_sub_X_ne_zero Fintype.one_lt_card)) (map_dvd _ he)

lemma no_root (hk : Fintype.card K=p^2) (h : ¬ 0<count (ZMod p)) : count K=0 := by
  have hi : Irreducible (f (ZMod p)) := by
    apply irreducible_of_degree_le_three_of_not_isRoot (by rw [deg]; decide)
    intro x hx
    exact h (Finset.card_pos.mpr ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simpa [f,IsRoot] using hx⟩⟩)
  by_contra hn
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hn)
  have he : aeval x (f (ZMod p)) = 0 := by simpa [f] using (Finset.mem_filter.mp hx).2
  have hd : f (ZMod p) ∣ X ^ Nat.card (ZMod p) ^ 2 - X := by
    rw [minpoly.eq_of_irreducible_of_monic hi he mon]
    apply minpoly.dvd
    simp [Nat.card_eq_fintype_card,ZMod.card,← hk,FiniteField.pow_card]
  have e := hi.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mpr hd
  rw [deg] at e
  exact (by decide : ¬ 3 ∣ (2:ℕ)) e

theorem square_count (hk : Fintype.card K=p^2) :
    count K = if p=23 then 2 else if 0<count (ZMod p) then 3 else 0 := by
  let i := algebraMap (ZMod p) K
  split_ifs with hp h
  · apply ramified
    have e : (23:ZMod p)=0 := by
      have e := CharP.cast_eq_zero (ZMod p) p
      rw [show (p : ZMod p)=((23:ℕ):ZMod p) from congrArg Nat.cast hp] at e
      simpa using e
    simpa only [map_ofNat,map_zero] using congrArg i e
  · have hn : (23:K) ≠ 0 := by
      simpa only [map_ofNat] using ((_root_.map_ne_zero i).mpr (char_ne p hp))
    obtain ⟨x,hx⟩ := Finset.card_pos.mp h
    obtain ⟨g,hd,hg⟩ := factor x (Finset.mem_filter.mp hx).2
    apply split_count hn
    have e : f K = (f (ZMod p)).map i := by simp [f]
    rw [e,hg,Polynomial.map_mul]
    exact (Splits.map (Splits.of_natDegree_le_one (by simp)) i).mul (quadratic_split p K hk g hd)
  · exact no_root p K hk h
#print axioms count_roots
#print axioms count23
#print axioms count_ne_two
#print axioms square_count

open scoped Classical in
noncomputable def N (p : ℕ) [Fact p.Prime] : ℕ :=
  letI := Fintype.ofFinite (GaloisField p 2)
  count (GaloisField p 2)

theorem N_eq : N p = if p=23 then 2 else if 0<count (ZMod p) then 3 else 0 := by
  classical
  letI := Fintype.ofFinite (GaloisField p 2)
  exact square_count p (GaloisField p 2) (by rw [← Nat.card_eq_fintype_card,GaloisField.card p 2 (by decide)])

#print axioms ramified
#print axioms quadratic_split
#print axioms no_root
#print axioms N_eq

end PrimeOrb.RootSquare
end
end

/- Turn31/Fourth.lean.in -/
noncomputable section
namespace PrimeOrb.Fourth31
open FieldTarget FieldTarget.PrimePairs FieldTarget.PrimePairs.RelativeSelector
open AggregateReceiver IntermediateField PrimeHorn PrimeHorn.CylinderAudit NumberField
open SuperZetaResearch.Discriminant23SplitMass SuperZetaResearch.LiuComparison
open OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
open Real Finset
open scoped Classical
attribute [local instance 3000] instDecidableEqFin ZMod.decidableEq
open private discriminant23_not_dvd_discr from Discriminant23CubicRootTrace
open private cubicRootCount_eq_filter from Discriminant23CutoffAudit
local notation "F23" => (discriminant23QuadraticSubfield : Type)
local notation "L23" => Discriminant23GaloisField
local notation "R" => discriminant23CubicRootCount
set_option maxHeartbeats 2200000
set_option maxRecDepth 8100

/-- A single signed mark and a turn coefficient, with no exceptional clause. -/
def mark (n : ℕ) : ℝ := 1 - (R n : ℝ)
def poly (m : ℝ) : ℝ := (m+2)*m^2
def turns (n : ℕ) : ℝ := poly (mark n)
def weight (p : Nat.Primes) : ℝ := turns p.val * dLog p
def atom : ℝ := 22 * Real.log 23 / 529
def prime23 : Nat.Primes := ⟨23,by decide⟩

theorem root_count (p : ℕ) [Fact p.Prime] : R p = RootSquare.count (ZMod p) := by
  rw [cubicRootCount_eq_filter (Fact.out : p.Prime),RootSquare.count]

theorem count_23 : R 23 = 2 := by
  let : Fact (Nat.Prime 23) := ⟨by decide⟩
  rw [root_count,RootSquare.count23]

theorem rows (p : ℕ) (hp : p.Prime) (h23 : p ≠ 23) :
    (R p = 3 ∧ Sextic.tag23 p = 0) ∨ (R p = 1 ∧ Sextic.tag23 p = 1) ∨
    (R p = 0 ∧ Sextic.tag23 p = 2) := by
  let : Algebra.IsQuadraticExtension ℚ F23 := ⟨discriminant23QuadraticSubfield_finrank⟩
  have hd := discriminant23_not_dvd_discr hp h23
  have tower := rationalPrimeSplitsCompletely_of_tower F23 L23 hp hd.1 hd.2
  have h := discriminant23CubicRootCount_eq_split_indicators hp h23
  by_cases hk : rationalPrimeSplitsCompletely L23 p
  · have hs := tower hk
    norm_num [hk,hs] at h
    exact Or.inl ⟨by exact_mod_cast h, by simp [Sextic.tag23,hk]⟩
  by_cases hs : rationalPrimeSplitsCompletely F23 p
  · norm_num [hk,hs] at h
    exact Or.inr (Or.inr ⟨by exact_mod_cast h, by simp [Sextic.tag23,hk,hs]⟩)
  · norm_num [hk,hs] at h
    exact Or.inr (Or.inl ⟨by exact_mod_cast h, by simp [Sextic.tag23,hk,hs]⟩)

theorem distinguish (p : ℕ) (hp : p.Prime) :
    (R p = 2 ↔ p = 23) ∧ (mark p = -1 ↔ p = 23) ∧ (turns p = 1 ↔ p = 23) := by
  by_cases h : p = 23
  · norm_num [h,turns,poly,mark,count_23]
  rcases rows p hp h with ⟨a,_⟩|⟨a,_⟩|⟨a,_⟩ <;> norm_num [h,turns,poly,mark,a]

/-- The extension is the deficit of distinct roots in the quadratic extension. -/
theorem square (p : ℕ) [Fact p.Prime] :
    turns p = 3 - (RootSquare.N p : ℝ) := by
  rw [RootSquare.N_eq,← root_count]
  by_cases h : p = 23
  · norm_num [h,turns,poly,mark,count_23]
  rcases rows p Fact.out h with ⟨a,_⟩|⟨a,_⟩|⟨a,_⟩ <;> norm_num [h,turns,poly,mark,a]

theorem exceptional : mark 23 = -1 ∧ turns 23 = 1 ∧ weight prime23 = atom := by
  norm_num [weight,prime23,turns,poly,mark,count_23,dLog,atom]
  ring

theorem increase : 0 < atom := by
  have h := Real.log_pos (show (1:ℝ)<23 by norm_num)
  unfold atom
  positivity

theorem compare (p : Nat.Primes) : weight p = TurnMean.turn p +
    if p = prime23 then atom else 0 := by
  by_cases hp : p.val = 23
  · have ep : p = prime23 := Subtype.ext hp
    rw [Ramified31.turn_23 _ hp,ep,ite_eq_left rfl,zero_add,exceptional.2.2]
  have hne : p ≠ prime23 := fun e => hp (congrArg Subtype.val e)
  rw [ite_eq_right hne,add_zero,TurnMean.turn,Sextic.average _ hp,weight,turns,poly,mark]
  rcases rows p.val p.property hp with ⟨hr,ht⟩|⟨hr,ht⟩|⟨hr,ht⟩ <;>
    norm_num [hr,ht,ClassRows.turn]
  ring

theorem finite_sum (S : Finset Nat.Primes) :
    ∑ p ∈ S, weight p = (∑ p ∈ S, TurnMean.turn p) + if prime23 ∈ S then atom else 0 := by
  simp only [compare,Finset.sum_add_distrib,Finset.sum_ite_eq']

theorem price_core {q : ℕ} {P : ScaleParams} (s : Scale q P) (u : ℝ) (hu : u ∈ s.H.carrier) :
    ∑ p ∈ s.core.primes (u/s.X), weight p = Paper.turnMass s u := by
  have no : prime23 ∉ s.core.primes (u/s.X) := fun hm => Paper.not_ramified hu hm rfl
  rw [finite_sum,ite_eq_right no,add_zero,Paper.turn_band s u hu,Band.weight,Finset.mul_sum]
  rfl

def pulse (k : ℕ) : ℝ := if 23 ≤ k ∧ k < 46 then log 23 else 0
def net (k : ℕ) : ℝ := Paper.cellNet k - pulse k

theorem pulse_jump (p : Nat.Primes) :
    pulse p.val - pulse (p.val-1) = if p.val = 23 then log 23 else 0 := by
  have h46 : p.val ≠ 46 := fun e => (by decide : ¬Nat.Prime 46) (e ▸ p.property)
  unfold pulse
  split_ifs <;> first | omega | ring

theorem cell (p : Nat.Primes) :
    net p.val - net (p.val-1) = mark p.val * log p.val := by
  rw [net,net,sub_sub_sub_comm,Paper.cellJump,pulse_jump,
    ← signedPrimeCoefficient_mul_log (fun _ hp => chooseSexticPlaces hp)]
  by_cases hp : p.val = 23
  · norm_num [signedPrimeCoefficient,hp,mark,count_23]
  rw [ite_eq_right hp,sub_zero,Sextic.signed _ p.property hp]
  rcases rows p.val p.property hp with ⟨hr,ht⟩|⟨hr,ht⟩|⟨hr,ht⟩ <;>
    norm_num [hr,ht,ClassRows.std,mark]

theorem recover (p : Nat.Primes) : weight p =
    poly ((net p.val - net (p.val-1))/log p.val) * dLog p := by
  have hl := Real.log_pos (show 1 < (p.val:ℝ) by exact_mod_cast p.property.one_lt)
  rw [cell,mul_div_cancel_right₀ _ hl.ne']
  rfl

#print axioms root_count
#print axioms rows
#print axioms distinguish
#print axioms square
#print axioms exceptional
#print axioms increase
#print axioms compare
#print axioms finite_sum
#print axioms price_core
#print axioms cell
#print axioms recover
end PrimeOrb.Fourth31
end
