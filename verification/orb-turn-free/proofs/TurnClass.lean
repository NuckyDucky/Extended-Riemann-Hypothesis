import TurnScaleBounds
import OrbSextic
import FrobeniusConjugacy
import Swap

/-!
The selected definitions and proofs follow OrbLink, OrbStrip, ArcCenter, ArcMass, ArcVolume,
OrbTurnBand and OrbTurnCap. The conjugacy argument follows ordered23/comparison/OneTurn.
The source ledger identifies the original modules and the retained declarations.
The arithmetic scale, band and prime APIs come from OpenAI math, Apache-2.0,
revision 0a7d702ba75db81ba09de7600adeefcd637588c1.
-/

noncomputable section
namespace PrimeOrb.Sextic
set_option maxHeartbeats 1600000
open scoped commutatorElement
theorem pair {G : Type*} [Group G] [Finite G] (hG : Nat.card G = 6)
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

end PrimeOrb.Sextic

namespace OrbArithmetic.Windows
def ask (d j : ℕ) (τ : ℝ) : ℝ := 8*d+20+4*j+2*τ
end OrbArithmetic.Windows

namespace OrbArithmetic.Points
open Real NumberField OrbArithmetic.Windows
open OAI.NumberTheory.ExtendedRiemannHypothesis Primes
variable {q : ℕ} {P sa : ScaleParams}
def HighPoint (s : Scale q P) (d : ℕ) (wa : Nat.Primes → ℝ) (F z : ℝ) : Prop :=
  exp z ≤ s.b / s.X ∧ log q/d + F/s.m ≤ s.core.weight (exp z) wa
def lengthNeeded (d : ℕ) (E τ : ℝ) := (E + ask d 0 τ + 2) * d
def offset (d : ℕ) (E τ : ℝ) := E + 1 + τ + log (8000 * (lengthNeeded d E τ + 1))
def spike (s : Scale q sa) (d : ℕ) (w : Nat.Primes → ℝ) (F : ℝ) :=
  {z | HighPoint s d w F z}
def exceptions (K : Type) [Field K] [NumberField K] {q : ℕ} {P : ScaleParams}
    (s : Scale q P) (F : ℝ) :=
  ⋃ g : Gal(K/ℚ), spike s (Module.finrank ℚ K) (primeWeight g) F

def coefficient (d C : ℕ) (E : ℝ) : ℝ := offset d E 0 + 2*(3*(C:ℝ)+1)
def allowance (d : ℕ) (E : ℝ) : ℝ := 4 * lengthNeeded d E 0 * d

end OrbArithmetic.Points
end

noncomputable section
namespace PrimeOrb.Paper
open FieldTarget CylinderWeilTrace Filter Real NumberField Finset MeasureTheory
open FieldTarget.PrimePairs.RelativeSelector AggregateReceiver IntermediateField
open PrimeHorn PrimeHorn.CylinderAudit
open SuperZetaResearch.Discriminant23SplitMass SuperZetaResearch.LiuComparison
open OAI.NumberTheory.ExtendedRiemannHypothesis Primes
open OrbArithmetic OrbArithmetic.Points OrbArithmetic.Windows
open scoped Topology
set_option maxHeartbeats 2200000
set_option maxRecDepth 8500
set_option linter.concreteInstances false

local notation "K₀" => Discriminant23GaloisField
variable {q : ℕ} {P : ScaleParams}

/- The arithmetic imports also offer classical equality. Use the computable Fin instance here. -/
attribute [local instance 3000] instDecidableEqFin

/-- One class representative. Orientation of a turn is immaterial here. -/
def representative (t : ClassRows.Tag) : RootPerm :=
  if t = 0 then 1 else if t = 1 then Equiv.swap 0 1 else
    Equiv.swap 0 1 * Equiv.swap 1 2

theorem rep_rows : ∀ t : ClassRows.Tag,
    Swap29.N (representative t) = (if t = 0 then 0 else if t = 1 then 2 else 3) := by
  decide +kernel

def label (p : Nat.Primes) := representative (Sextic.tag23 p.val)

def defect (g : RootPerm) : ℝ := ((∑ h ∈ Swap29.swapSet, Swap29.energy g h : ℤ) : ℝ)

theorem defect_eq (g : RootPerm) : defect g = 6 * (Swap29.N g : ℝ) := by
  simp [defect, Swap29.total]

theorem class_mark (t : ClassRows.Tag) :
    defect (representative t) / 6 - 2 = ClassRows.mark t := by
  rw [defect_eq,rep_rows]
  fin_cases t
  · change 6 * ((0 : ℤ) : ℝ) / 6 - 2 = -(2 : ℝ)
    norm_num
  · change 6 * ((2 : ℤ) : ℝ) / 6 - 2 = -(0 : ℝ)
    norm_num
  · change 6 * ((3 : ℤ) : ℝ) / 6 - 2 = -(-1 : ℝ)
    norm_num

theorem class_turn (t : ClassRows.Tag) :
    (Swap29.N ((representative t)^2) : ℝ) = 6 * ClassRows.turn t := by
  rw [(Swap29.squareTurn _).1,rep_rows]
  fin_cases t
  · change ((0 * (0 - 2) : ℤ) : ℝ) = 6 * (0 : ℝ)
    norm_num
  · change ((2 * (2 - 2) : ℤ) : ℝ) = 6 * (0 : ℝ)
    norm_num
  · change ((3 * (3 - 2) : ℤ) : ℝ) = 6 * (1/2 : ℝ)
    norm_num

/-- Only the class is specified. No weight or window is moved to the prime square. -/
theorem turn_prime (p : Nat.Primes) (hp : p.val ≠ 23) (g : RootPerm)
    (same : s3StandardTrace g = s3StandardTrace (label p)) :
    derivedAverage K₀ p = dLog p * defect (g^2) / 36 := by
  have en : Swap29.N g = Swap29.N (label p) := by
    have a := Swap29.s3_swap_commutator_mark g
    have b := Swap29.s3_swap_commutator_mark (label p)
    omega
  have sq : Swap29.N (g^2) = Swap29.N ((label p)^2) := by
    rw [(Swap29.squareTurn _).1, en, (Swap29.squareTurn (label p)).1]
  rw [Sextic.average p hp, defect_eq, sq, label, class_turn]
  ring

theorem signed_prime (z : PlaceChoices) (p : Nat.Primes) (hp : p.val ≠ 23) :
    signedPrimeCoefficient z p.val = defect (label p) / 6 - 2 := by
  rw [Sextic.signed z p.property hp,label,class_mark]
  rfl

theorem not_ramified {s : Scale q P} {u : ℝ} (hu : u ∈ s.H.carrier) {p : Nat.Primes}
    (hp : p ∈ s.core.primes (u/s.X)) : p.val ≠ 23 := by
  have e : s.m^2 * s.b^98 ≤ p.val := by exact_mod_cast Pullback.lower hu hp
  have lb : 2^5 ≤ s.b^98 :=
    (Nat.pow_le_pow_left s.b_ge 5).trans (Nat.pow_le_pow_right s.b_pos (by decide))
  have h : 2^5 ≤ p.val := lb.trans ((Nat.le_mul_of_pos_left _ (pow_pos s.m_pos 2)).trans e)
  omega

/-- Six times the sextic band weight. There is no degree-24 residue filter. -/
def turnMass (s : Scale q P) (u : ℝ) : ℝ :=
  ∑ p ∈ s.core.primes (u / s.X), dLog p * (Swap29.N ((label p)^2) : ℝ)

theorem turn_band (s : Scale q P) (u : ℝ) (hu : u ∈ s.H.carrier) :
    turnMass s u = 6 * s.core.weight (u/s.X) (derivedAverage K₀) := by
  rw [turnMass, Band.weight, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [turn_prime p (not_ramified hu hp) (label p) rfl, defect_eq]
  ring

/-- The variable y is log u. This is the logarithmic measure of bad dilations. -/
def badLogs (s : Scale q P) (F : ℝ) : Set ℝ :=
  {y | exp y ∈ s.H.carrier ∧ log q + 6 * F / s.m ≤ turnMass s (exp y)}

/-- A fixed element, selected before the prime, digit data or scale. -/
theorem one_turn : ∃ x : S K₀, derivedAverage K₀ = primeWeight x.val := by
  have card : Nat.card (commutator Gal(K₀/ℚ)) = 3 := by
    rw [Sextic.comm23, IsGalois.card_fixingSubgroup_eq_finrank]
    have t := Module.finrank_mul_finrank ℚ discriminant23QuadraticSubfield K₀
    rw [discriminant23QuadraticSubfield_finrank, discriminant23_galois_field_finrank] at t
    omega
  obtain ⟨u,x,hx,hn,h⟩ := Sextic.pair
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

theorem turn_le_one (s : Scale q P) (F : ℝ) (x : S K₀)
    (same : derivedAverage K₀ = primeWeight x.val) :
    volume (badLogs s F) ≤ volume (spike s (Module.finrank ℚ K₀) (primeWeight x.val) F) := by
  have sub : (fun z : ℝ => z + log s.X) ⁻¹' badLogs s F ⊆
      spike s (Module.finrank ℚ K₀) (primeWeight x.val) F := by
    intro z hz
    obtain ⟨mem,high⟩ : exp (z + log s.X) ∈ s.H.carrier ∧
        log q + 6 * F / s.m ≤ turnMass s (exp (z + log s.X)) := hz
    have scale : exp (z + log s.X) / s.X = exp z := by
      rw [exp_add,exp_log s.X_pos,mul_div_cancel_right₀ _ s.X_pos.ne']
    rw [turn_band _ _ mem, same, scale, mul_div_assoc] at high
    constructor
    · rw [← scale]
      exact div_le_div_of_nonneg_right (s.regH.subset mem).2 s.X_pos.le
    · rw [discriminant23_galois_field_finrank]
      norm_num
      linarith only [high]
  have a := measure_mono (μ := volume) sub
  rwa [measure_preimage_add_right] at a

/-- The constants printed in the manuscript. -/
def L₀ (E : ℝ) := 6 * (E + 70)
def threshold (C : ℕ) (E : ℝ) : ℝ :=
  E + 1 + log (8000 * (L₀ E + 1)) + 2 * (3 * (C : ℝ) + 1)

theorem constants (C : ℕ) (E : ℝ) :
    lengthNeeded 6 E 0 = L₀ E ∧ coefficient 6 C E = threshold C E ∧
    allowance 6 E = 24 * L₀ E := by
  have h : lengthNeeded 6 E 0 = L₀ E := by
    unfold lengthNeeded ask L₀
    push_cast
    ring
  refine ⟨h,?_,?_⟩
  · rw [coefficient,offset,h,threshold,add_zero]
  · rw [allowance,h]
    push_cast
    ring

theorem bad_volume (s : Scale q P) (F : ℝ) :
    volume (badLogs s F) ≤ volume (exceptions K₀ s F) := by
  obtain ⟨x, hx⟩ := one_turn
  exact (turn_le_one s F x hx).trans (measure_mono (Set.subset_iUnion
    (fun g : Gal(K₀/ℚ) => spike s (Module.finrank ℚ K₀) (primeWeight g) F) x.val))

end PrimeOrb.Paper
end
#print axioms PrimeOrb.Sextic.pair
#print axioms PrimeOrb.Paper.class_mark
#print axioms PrimeOrb.Paper.signed_prime
#print axioms PrimeOrb.Paper.class_turn
#print axioms PrimeOrb.Paper.turn_prime
#print axioms PrimeOrb.Paper.turn_band
#print axioms PrimeOrb.Paper.one_turn
#print axioms PrimeOrb.Paper.turn_le_one
#print axioms PrimeOrb.Paper.bad_volume
#print axioms PrimeOrb.Paper.constants
