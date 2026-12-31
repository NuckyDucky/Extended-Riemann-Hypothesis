import TiltRead31
import WindingPrice
import FrobeniusConjugacy
import Discriminant23ContourWindow
import Discriminant23FactorialSplitMask
import DedekindDiscriminant23NormForms

/-! At primes the two area reads recover actual Frobenius weights. -/
noncomputable section
namespace E31.AreaMatch
open FieldTarget FieldTarget.CylinderThesis.Ellipse
open FieldTarget.CylinderThesis.Ellipse.Product E31.PairedArea S3Windows
open AggregateReceiver PrimeOrb NumberField
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
open scoped Classical NumberField
local notation "K₀" => Discriminant23GaloisField
set_option maxRecDepth 6000
set_option maxHeartbeats 2000000

theorem first (i : Bool) (p : Nat.Primes) :
    Λ i p.val = coeff i p.val * Real.log p.val := by
  simpa only [Λ,pow_one] using EllipseInverse30.weighted_first i p.property

theorem identity_count (p : Nat.Primes) :
    Real.sqrt (negArea (-2) p.val) / 6 = Real.log p.val * ((reps A p.val : ℝ) / 4) := by
  rw [I_read, I, first, first]
  linear_combination Real.log p.val / 6 * principal p.property.ne_zero

theorem turn_count (p : Nat.Primes) :
    Real.sqrt (negArea 1 p.val) / 6 = Real.log p.val * ((reps B p.val : ℝ) / 4) := by
  rw [T_read, T, first, first]
  linear_combination Real.log p.val / 6 * principal p.property.ne_zero -
    Real.log p.val / 2 * EllipseInverse30.signed_count p.property.ne_zero

theorem away (p : Nat.Primes) (hp : 23 < p.val) :
    (¬ (p.val:ℤ) ∣ 2) ∧ (¬ (p.val:ℤ) ∣ 23) := by
  constructor
  · intro h
    have := Int.le_of_dvd (by decide : (0:ℤ)<2) h
    omega
  · intro h
    have := Int.le_of_dvd (by decide : (0:ℤ)<23) h
    omega

theorem other_count (p : Nat.Primes) (hp : 23 < p.val) :
    (reps B p.val : ℝ) =
      if ∃ a b : ℤ, (p.val:ℤ) = 2*a^2+a*b+3*b^2 then 2 else 0 := by
  split
  next h =>
      obtain ⟨x,y,hxy⟩ := h
      obtain ⟨h2,h23⟩ := away p hp
      have hg := from_other (other_balance (x:=x) (y:=y)
        (Nat.prime_iff_prime_int.mp p.property) h2 h23 hxy.symm)
      obtain ⟨ha,hb⟩ := first_regular p.property hg
      norm_num [parity,paint] at ha hb
      linarith [principal p.property.ne_zero, EllipseInverse30.signed_count p.property.ne_zero]
  next h =>
      have he : shell B p.val = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        rintro ⟨x,y⟩ (hxy : B (x,y) = (p.val:ℤ))
        exact h ⟨x,y,hxy.symm⟩
      simp [reps,he]

theorem turn_weight (p : Nat.Primes) (hp : 23 < p.val) :
    derivedAverage K₀ p = dLog p * ((reps B p.val : ℝ) / 4) := by
  rw [OrbWinding.Price.derived_shell p hp, OrbWinding.Price.shellWeight, other_count p hp,
    ← OrbWinding.Price.form_iff_shell]
  split <;> ring

/- Replay the two relevant proofs from TurnClass.lean (17–67, 194–213).
   Its full import collides with OrbStrip on OrbArithmetic.Windows.ask.
   Use distinct local declaration names to preserve module compatibility. -/
open scoped commutatorElement
theorem turn_pair {G : Type*} [Group G] [Finite G] (hG : Nat.card G = 6)
    (hD : Nat.card (commutator G) = 3) :
    ∃ u x : G, x ∈ commutator G ∧ x ≠ 1 ∧
      ∀ y ∈ commutator G, y ≠ 1 → y = x ∨ y = u*x*u⁻¹ := by
  classical
  have nc : ∃ u x : G, x ∈ commutator G ∧ ¬ Commute u x := by
    by_contra! hc
    have hi : (commutator G).index = 2 := by
      have h := (commutator G).card_mul_index
      rw [hG,hD] at h
      omega
    have hb : commutator G = ⊥ := by
      refine eq_bot_iff.mpr (Subgroup.commutator_le.mpr ?_)
      intro x _ y _
      have hm : ⁅x,y⁆ ∈ commutator G :=
        Subgroup.commutator_mem_commutator (Subgroup.mem_top x) (Subgroup.mem_top y)
      have h₃ := orderOf_dvd_natCard (⟨⁅x,y⁆,hm⟩ : commutator G)
      rw [Subgroup.orderOf_mk,hD] at h₃
      have hx := (commutator G).pow_index_mem x
      rw [hi] at hx
      have h₂ : ⁅x,y⁆ ^ 2 = 1 := by
        rw [(hc x _ hm).commutatorElement_pow_left,(hc y _ hx).symm.commutator_eq]
      have hd : orderOf ⁅x,y⁆ ∣ 1 := Nat.dvd_gcd h₃ (orderOf_dvd_of_pow_eq_one h₂)
      exact Subgroup.mem_bot.mpr (orderOf_eq_one_iff.mp (Nat.dvd_one.mp hd))
    rw [hb] at hD
    simp at hD
  obtain ⟨u,x,hx,hux⟩ := nc
  have hn : x ≠ 1 := fun h => hux (h.symm ▸ Commute.one_right u)
  have hne : u*x*u⁻¹ ≠ 1 := by
    intro he
    exact hn (mul_left_cancel ((mul_inv_eq_iff_eq_mul.mp he).trans (by simp)) : x = 1)
  have hd : u*x*u⁻¹ ≠ x := fun he => hux (mul_inv_eq_iff_eq_mul.mp he)
  let a : commutator G := ⟨x,hx⟩
  let b : commutator G := ⟨u*x*u⁻¹,Subgroup.Normal.conj_mem x hx u⟩
  have h1 : a ≠ 1 := fun h => hn (congrArg Subtype.val h)
  have h2 : b ≠ 1 := fun h => hne (congrArg Subtype.val h)
  have h3 : b ≠ a := fun h => hd (congrArg Subtype.val h)
  let := Fintype.ofFinite (commutator G)
  have full : ({b,a,1} : Finset (commutator G)) = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [← Nat.card_eq_fintype_card,hD]
    simp [h1,h2,h3]
  refine ⟨u,x,hx,hn,fun y hy hn' => ?_⟩
  have h : (⟨y,hy⟩ : commutator G) ∈ ({b,a,1} : Finset (commutator G)) :=
    full.symm ▸ Finset.mem_univ _
  simp only [Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with h|h|h
  · exact Or.inr (congrArg Subtype.val h)
  · exact Or.inl (congrArg Subtype.val h)
  · exact (hn' (congrArg Subtype.val h)).elim
theorem local_one_turn : ∃ x : S K₀, derivedAverage K₀ = primeWeight x.val := by
  have card : Nat.card (commutator Gal(K₀/ℚ)) = 3 := by
    rw [Sextic.comm23, IsGalois.card_fixingSubgroup_eq_finrank]
    have t := Module.finrank_mul_finrank ℚ discriminant23QuadraticSubfield K₀
    rw [discriminant23QuadraticSubfield_finrank, discriminant23_galois_field_finrank] at t
    omega
  obtain ⟨u,x,hx,hn,h⟩ := turn_pair
    ((IsGalois.card_aut_eq_finrank ℚ K₀).trans discriminant23_galois_field_finrank) card
  let a : S K₀ := ⟨x,hx,hn⟩
  have same (b : S K₀) : primeWeight b.val = primeWeight x := by
    rcases h _ b.property.1 b.property.2 with ht|ht
    · rw [ht]
    rw [ht,FieldTarget.PrimePairs.FrobeniusConjugacy.primeWeight_conj]
  refine ⟨a,?_⟩
  let : Fintype (S K₀) := Fintype.ofFinite _
  let : Nonempty (S K₀) := ⟨a⟩
  have hc : (Fintype.card (S K₀) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  funext p
  change (Fintype.card (S K₀) : ℝ)⁻¹ * (∑ b : S K₀, primeWeight b.val p) = primeWeight x p
  simp only [same, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ hc]


theorem fixed_turn : ∃ x : S K₀, ∀ p : Nat.Primes, 23 < p.val →
    primeWeight x.val p = ((p.val:ℝ)-1) / p.val^2 * (Real.sqrt (negArea 1 p.val) / 6) ∧
    primeWeight x.val p = dLog p * ((reps B p.val : ℝ) / 4) := by
  obtain ⟨x,hx⟩ := local_one_turn
  refine ⟨x, fun p hp => ?_⟩
  rw [← hx,turn_weight p hp,turn_count,dLog,mul_assoc]
  exact ⟨rfl,rfl⟩

open SuperZetaResearch.Discriminant23SplitMass IsDedekindDomain
open private split_iff_inertiaDegIn from Discriminant23ContourWindow
open private discriminant23_not_dvd_discr from Discriminant23CubicRootTrace
local notation "F23" => (discriminant23QuadraticSubfield : Type)

/- Local specialization of Discriminant23QuadraticResidue.lean, lines 21–70.
   We use only the norm forms and split mask imported in this pinned build. -/
theorem residue_root {p : ℕ} (hp : p.Prime) :
    (Ideal.span {(p : 𝓞 ℚ)}).inertiaDegIn (𝓞 F23) = 1 ↔
      ∃ r : ZMod p, r ^ 2 - r + 6 = 0 := by
  classical
  let : Algebra.IsQuadraticExtension ℚ F23 := ⟨discriminant23QuadraticSubfield_finrank⟩
  let P := cutoffRationalPrime hp
  let : P.asIdeal.IsMaximal := P.isMaximal
  have hNorm : P.asIdeal.absNorm = p := cutoffRationalSpan_absNorm p
  change P.asIdeal.inertiaDegIn (𝓞 F23) = 1 ↔ _
  constructor
  · intro hd
    obtain ⟨Q⟩ := (inferInstance : Nonempty (P.asIdeal.primesOver (𝓞 F23)))
    let q := Q.val
    let : q.IsPrime := Q.property.1
    let : q.LiesOver P.asIdeal := Q.property.2
    have hdeg : q.inertiaDeg (𝓞 ℚ) = 1 :=
      (Ideal.inertiaDegIn_eq_inertiaDeg P.asIdeal q Gal(F23/ℚ)).symm.trans hd
    have hqNorm : q.absNorm = p := by
      simpa only [hNorm, hdeg, pow_one] using (Ideal.absNorm_pow_inertiaDeg P.asIdeal q).symm
    let R := (𝓞 F23) ⧸ q
    have hcard : Nat.card R = p := by
      simpa only [Ideal.absNorm_apply, Submodule.cardQuot_apply] using hqNorm
    let : Finite R := Nat.finite_of_card_ne_zero (hcard.trans_ne hp.ne_zero)
    let : Fintype R := Fintype.ofFinite R
    let e : ZMod p ≃+* R := ZMod.ringEquivOfPrime R hp (by
      simpa only [Nat.card_eq_fintype_card] using hcard)
    let f := e.symm.toRingHom.comp (Ideal.Quotient.mk q)
    refine ⟨f discriminant23Omega, ?_⟩
    have hpoly : discriminant23Omega ^ 2 - discriminant23Omega + 6 = 0 := by
      linear_combination discriminant23Omega_sq
    calc
      _ = f (discriminant23Omega ^ 2 - discriminant23Omega + 6) := by
        rw [map_add, map_sub, map_pow, map_ofNat]
      _ = f 0 := congrArg (fun x : 𝓞 F23 => f x) hpoly
      _ = 0 := map_zero f
  · rintro ⟨r, hr⟩
    let : Fact p.Prime := ⟨hp⟩
    let : NeZero p := ⟨hp.ne_zero⟩
    let q := discriminant23ResidueIdeal p r hr
    let hPrime : q.IsPrime := discriminant23ResidueIdeal_isPrime r hr
    let : q.IsPrime := hPrime
    have hqNorm : q.absNorm = p := discriminant23ResidueIdeal_absNorm r hr
    let : q.LiesOver P.asIdeal := ⟨P.isMaximal.eq_of_le (Ideal.comap_ne_top _ hPrime.ne_top) (by
      change Ideal.span {(p : 𝓞 ℚ)} ≤ q.comap (algebraMap (𝓞 ℚ) (𝓞 F23))
      rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap, map_natCast]
      simpa only [hqNorm] using Ideal.absNorm_mem q)⟩
    have h := Ideal.absNorm_pow_inertiaDeg P.asIdeal q
    rw [hNorm, hqNorm] at h
    rw [Ideal.inertiaDegIn_eq_inertiaDeg P.asIdeal q Gal(F23/ℚ)]
    exact Nat.pow_right_injective hp.one_lt (h.trans (pow_one p).symm)


theorem quadratic_split (p : Nat.Primes) (hp : 23 < p.val) :
    rationalPrimeSplitsCompletely F23 p.val ↔ ¬ Inert (p.val:ℤ) := by
  let : Algebra.IsQuadraticExtension ℚ F23 := ⟨discriminant23QuadraticSubfield_finrank⟩
  let : Fact p.val.Prime := ⟨p.property⟩
  have hd := discriminant23_not_dvd_discr p.property (by omega)
  rw [← split_iff_inertiaDegIn F23 p.property hd.1,residue_root p.property]
  unfold Inert
  push Not
  constructor
  · rintro ⟨r,hr⟩
    refine ⟨((2*r-1).val : ℤ), ?_⟩
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_add, Int.cast_pow, Int.cast_natCast,
      ZMod.natCast_zmod_val, Int.cast_ofNat]
    linear_combination 4*hr
  · rintro ⟨t,ht⟩
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at ht
    push_cast at ht
    have htwo : (2 : ZMod p.val) ≠ 0 := ZMod.prime_ne_zero p.val 2 (by omega)
    refine ⟨(1 + (t:ZMod p.val))/2,?_⟩
    field_simp [htwo]
    linear_combination ht

theorem quadratic_count (p : Nat.Primes) (hp : 23 < p.val) :
    coeff false p.val =
      if rationalPrimeSplitsCompletely F23 p.val then 2 else 0 := by
  obtain ⟨h2,h23⟩ := away p hp
  have hprime := Nat.prime_iff_prime_int.mp p.property
  rw [quadratic_split p hp]
  by_cases hi : Inert (p.val:ℤ)
  · rw [ite_eq_right (not_not.mpr hi), (first_regular p.property (from_inert hprime h2 hi)).1]
    norm_num [parity]
  rw [ite_eq_left hi]
  unfold Inert at hi
  push Not at hi
  obtain ⟨t,ht⟩ := hi
  rcases isotropic_rep hprime (by exact_mod_cast p.property.pos) h2 ht with
    ⟨⟨x,y⟩,ha⟩ | ⟨⟨x,y⟩,hb⟩
  · rw [(first_regular p.property (from_principal (principal_balance hprime h2 h23 ha))).1]
    norm_num [parity,e]
  · rw [(first_regular p.property (from_other (other_balance hprime h2 h23 hb))).1]
    norm_num [parity]

theorem combined_weight (p : Nat.Primes) (hp : 23 < p.val) :
    primeWeight (1 : Gal(K₀/ℚ)) p + 2 * derivedAverage K₀ p =
      dLog p * (coeff false p.val / 2) := by
  let : Algebra.IsQuadraticExtension ℚ F23 := ⟨discriminant23QuadraticSubfield_finrank⟩
  have hd := discriminant23_not_dvd_discr p.property (by omega)
  have tower := rationalPrimeSplitsCompletely_of_tower F23 K₀ p.property hd.1 hd.2
  have a0 : ClassRows.turn 0 = 0 := rfl
  have a1 : ClassRows.turn 1 = 0 := rfl
  have a2 : ClassRows.turn 2 = 1/2 := rfl
  rw [primeWeight,mass_one,PrimePairs.RelativeSelector.splits_iff,
    Sextic.average p (by omega),quadratic_count p hp]
  by_cases hk : rationalPrimeSplitsCompletely K₀ p.val
  · norm_num [Sextic.tag23,hk,tower hk,a0]
  by_cases hf : rationalPrimeSplitsCompletely F23 p.val
  · norm_num [Sextic.tag23,hk,hf,a2]
    ring
  · norm_num [Sextic.tag23,hk,hf,a1]

theorem identity_weight (p : Nat.Primes) (hp : 23 < p.val) :
    primeWeight (1 : Gal(K₀/ℚ)) p = dLog p * ((reps A p.val : ℝ) / 4) := by
  have h := combined_weight p hp
  rw [turn_weight p hp] at h
  linear_combination h + dLog p / 2 * principal p.property.ne_zero -
    dLog p * EllipseInverse30.signed_count p.property.ne_zero

theorem identity_area (p : Nat.Primes) (hp : 23 < p.val) :
    primeWeight (1 : Gal(K₀/ℚ)) p =
      ((p.val:ℝ)-1) / p.val^2 * (Real.sqrt (negArea (-2) p.val) / 6) := by
  rw [identity_weight p hp,identity_count,dLog,mul_assoc]

/-- The same nontrivial element works at every prime and every real tilt. -/
theorem all_tilts : ∃ x : S K₀, ∀ p : Nat.Primes, 23 < p.val → ∀ θ : ℝ,
    ((p.val:ℝ)-1) / p.val^2 * Real.sqrt (negArea θ p.val) =
      2*|1-θ| * primeWeight (1 : Gal(K₀/ℚ)) p + 2*|2+θ| * primeWeight x.val p := by
  obtain ⟨x,hx⟩ := fixed_turn
  refine ⟨x,fun p hp θ => ?_⟩
  rw [identity_area p hp,(hx p hp).1,I_read,T_read,absolute_read]
  ring

end E31.AreaMatch
end

#print axioms E31.AreaMatch.first
#print axioms E31.AreaMatch.identity_count
#print axioms E31.AreaMatch.turn_count
#print axioms E31.AreaMatch.away
#print axioms E31.AreaMatch.other_count
#print axioms E31.AreaMatch.turn_weight
#print axioms E31.AreaMatch.turn_pair
#print axioms E31.AreaMatch.local_one_turn
#print axioms E31.AreaMatch.fixed_turn
#print axioms E31.AreaMatch.residue_root
#print axioms E31.AreaMatch.quadratic_split
#print axioms E31.AreaMatch.quadratic_count
#print axioms E31.AreaMatch.combined_weight
#print axioms E31.AreaMatch.identity_weight
#print axioms E31.AreaMatch.identity_area
#print axioms E31.AreaMatch.all_tilts
