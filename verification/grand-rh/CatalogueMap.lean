import EulerWords
import StandardMap

/-! A single price for all supplied standard functions over all number fields.
The inputs to the test are the pole correction and the complex values in
slots (p,r) at address p^(r+1). Everything below the disk coefficient test
uses only finite divisor sums at each integer. -/

noncomputable section
namespace GrandRH
open Finset ArithmeticFunction PrimeSupport
universe u

namespace PrimeSupport
abbrev Cylinder := Nat.Primes × ℕ → ℂ
abbrev Multiplicative := {a : AF // a.IsMultiplicative}

def unpack (x : Cylinder) : AF where
  toFun n := if h : IsPrimePow n then x (Nat.Primes.prodNatEquiv.symm ⟨n,h⟩) else 0
  map_zero' := by simp only [dite_eq_right not_isPrimePow_zero]

theorem unpack_pp (x : Cylinder) (p : Nat.Primes) (r : ℕ) :
    unpack x (p.val^(r+1)) = x (p,r) := by
  let n := Nat.Primes.prodNatEquiv (p,r)
  change (if h : IsPrimePow n.val then x (Nat.Primes.prodNatEquiv.symm ⟨n.val,h⟩) else 0) = _
  rw [dite_eq_left n.property]
  exact congrArg x (Nat.Primes.prodNatEquiv.symm_apply_apply (p,r))

theorem unpack_supported (x : Cylinder) : Supported (unpack x) := by
  intro n hn
  by_contra h
  simp [unpack,h] at hn

def pack (a : AF) : Cylinder :=
  fun i => channel a (Nat.Primes.prodNatEquiv i).val

theorem unpack_pack (a : Multiplicative) : unpack (pack a.val) = channel a.val := by
  ext n
  by_cases h : IsPrimePow n
  · change (if hn : IsPrimePow n then pack a.val (Nat.Primes.prodNatEquiv.symm ⟨n,hn⟩)
      else 0) = _
    rw [dite_eq_left h, pack, Equiv.apply_symm_apply]
  · have hz : channel a.val n = 0 := by
      by_contra he
      exact h (support a.property n he)
    simp [unpack,h,hz]

theorem decode_mult (x : Cylinder) : (decode (unpack x)).IsMultiplicative := by
  apply multiplicative (initial _)
  rw [channel_eq (unpack_supported x).one]
  exact unpack_supported x

def coordinates : Multiplicative ≃ Cylinder where
  toFun a := pack a.val
  invFun x := ⟨decode (unpack x),decode_mult x⟩
  left_inv a := by
    apply Subtype.ext
    change decode (unpack (pack a.val)) = a.val
    rw [unpack_pack a,decode_eq a.property.1]
  right_inv x := by
    funext ⟨p,r⟩
    change channel (decode (unpack x)) (p.val^(r+1)) = x (p,r)
    rw [channel_eq (unpack_supported x).one,unpack_pp]

theorem exact_roundtrip (a : Multiplicative) (x : Cylinder) :
    coordinates.symm (coordinates a) = a ∧ coordinates (coordinates.symm x) = x :=
  ⟨coordinates.symm_apply_apply a,coordinates.apply_symm_apply x⟩

/-- Forward calculation needs only strict divisor readings. -/
theorem forward {a : AF} (ha : a 1 = 1) {n : ℕ} (hn : n ≠ 0) :
    channel a n = Complex.log n * a n -
      ∑ i ∈ n.properDivisors, a (n/i) * channel a i := by
  have he := congrArg (fun f : AF => f n) (equation ha)
  change (a * channel a) n = Complex.log n * a n at he
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal' (fun i j => a i * channel a j),
    ← Nat.cons_self_properDivisors hn, sum_cons, Nat.div_self (Nat.pos_of_ne_zero hn),ha,one_mul] at he
  exact eq_sub_iff_add_eq.mpr he

theorem inverse_prefix (x y : Cylinder) (n : ℕ)
    (h : ∀ p : Nat.Primes, ∀ r : ℕ, p.val^(r+1) ≤ n → x (p,r) = y (p,r)) :
    (coordinates.symm x).val n = (coordinates.symm y).val n := by
  apply no_lookahead
  intro i hi
  by_cases hp : IsPrimePow i
  · obtain ⟨⟨p,r⟩, he⟩ := Nat.Primes.prodNatEquiv.surjective ⟨i,hp⟩
    have he' : p.val^(r+1) = i := congrArg Subtype.val he
    rw [← he'] at hi ⊢
    rw [unpack_pp,unpack_pp,h p r hi]
  · simp [unpack,hp]

theorem forward_prefix (a b : Multiplicative) (n : ℕ)
    (h : ∀ i ≤ n, a.val i = b.val i) :
    channel a.val n = channel b.val n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases eq_or_ne n 0 with h₀|h₀
    · simp [h₀]
    rw [forward a.property.1 h₀,forward b.property.1 h₀,h n le_rfl]
    congr 1
    refine sum_congr rfl fun i hi => ?_
    have hl := (Nat.mem_properDivisors.mp hi).2
    rw [h _ (Nat.div_le_self n i),ih i hl (fun j hj => h j (by omega))]

/-- The complete prefix, with neither future coefficients nor future primes. -/
theorem prefix_iff (a b : Multiplicative) (n : ℕ) :
    (∀ i ≤ n, a.val i = b.val i) ↔
    (∀ p : Nat.Primes, ∀ r : ℕ, p.val^(r+1) ≤ n → coordinates a (p,r) = coordinates b (p,r)) := by
  constructor
  · intro h p r hr
    exact forward_prefix a b _ (fun i hi => h _ (hi.trans hr))
  · intro h i hi
    have he := inverse_prefix (coordinates a) (coordinates b) i
      (fun p r hr => h p r (hr.trans hi))
    simpa using he

end PrimeSupport

namespace Standard
open GrandRH.Disk
variable {d : ℕ} (f : Standard d)

def Euler : Prop := (toArithmeticFunction f.coeff).IsMultiplicative

def input (h : f.Euler) : Multiplicative := ⟨_,h⟩

def slots (h : f.Euler) : Cylinder := coordinates (f.input h)

/-- The denominator and numerator use the ordinary series, even when the
convergence of the ungrouped log-derivative series was not supplied. -/
def fromSlots (P : ℂ → ℂ) (x : Cylinder) (z : ℂ) : ℂ :=
  (logDeriv P (φ z) -
    LSeries (LSeries.logMul (coordinates.symm x).val) (φ z) /
      LSeries (coordinates.symm x).val (φ z)) * deriv φ z

def Priced (P : ℂ → ℂ) (x : Cylinder) := Disk.Bounded (Disk.coeff (fromSlots P x))

theorem recover (h : f.Euler) {n : ℕ} (hn : n ≠ 0) :
    (coordinates.symm (f.slots h)).val n = f.coeff n := by
  rw [slots, Equiv.symm_apply_apply]
  simp [input,toArithmeticFunction,hn]

theorem germ_eq (e : Edge f) (h : f.Euler) : fromSlots e.P (f.slots h) = ratioGerm e := by
  funext z
  have s := LSeries_congr (f:=⇑(coordinates.symm (f.slots h)).val)
    (g:=f.coeff) (fun {_} hn => recover f h hn) (φ z)
  have l := LSeries_congr (f:=LSeries.logMul (coordinates.symm (f.slots h)).val)
    (g:=LSeries.logMul f.coeff) (fun {_} hn => by rw [LSeries.logMul,LSeries.logMul,recover f h hn]) (φ z)
  rw [fromSlots,ratioGerm,l,s]

theorem cylinder_iff (e : Edge f) (h : f.Euler) :
    OnLine f.Λ ↔ Priced e.P (f.slots h) := by
  rw [Priced,germ_eq]
  exact ratio_iff e

theorem catalogue_iff (S : Set (Standard d)) (E : ∀ a : S, Edge a.val)
    (H : ∀ a : S, a.val.Euler) :
    StandardRH S ↔ ∀ a : S, Priced (E a).P (a.val.slots (H a)) :=
  forall_congr' fun a => cylinder_iff a.val (E a) (H a)

theorem all_ranks (C : Catalogue.{u})
    (E : ∀ n : ℕ, 1 ≤ n → ∀ (K : Type u) [Field K] [NumberField K],
      ∀ a : C K n, Edge a.val)
    (H : ∀ n : ℕ, 1 ≤ n → ∀ (K : Type u) [Field K] [NumberField K],
      ∀ a : C K n, a.val.Euler) :
    CuspidalRH C ↔ ∀ n : ℕ, ∀ hn : 1 ≤ n, ∀ (K : Type u) [Field K] [NumberField K],
      ∀ a : C K n, Priced (E n hn K a).P (a.val.slots (H n hn K a)) := by
  constructor
  · intro h n hn K _ _ a
    exact (cylinder_iff _ (E n hn K a) (H n hn K a)).mp (h n hn K a)
  · intro h n hn K _ _ a
    exact (cylinder_iff _ (E n hn K a) (H n hn K a)).mpr (h n hn K a)
end Standard

#print axioms PrimeSupport.unpack_pp
#print axioms PrimeSupport.unpack_supported
#print axioms PrimeSupport.unpack_pack
#print axioms PrimeSupport.decode_mult
#print axioms PrimeSupport.exact_roundtrip
#print axioms PrimeSupport.forward
#print axioms PrimeSupport.inverse_prefix
#print axioms PrimeSupport.forward_prefix
#print axioms PrimeSupport.prefix_iff
#print axioms Standard.recover
#print axioms Standard.germ_eq
#print axioms Standard.cylinder_iff
#print axioms Standard.catalogue_iff
#print axioms Standard.all_ranks
end GrandRH
