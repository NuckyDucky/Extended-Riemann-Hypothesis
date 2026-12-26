import CatalogueMap
import IdealNormCoprime

/-! Integral-ideal weights at rational norm addresses.
The only historical import is the coprime norm-fiber bijection.
The Dedekind specialization is Mathlib's Dirichlet series, with its
default values outside convergence. No continuation is asserted. -/

noncomputable section
namespace GrandRH.FieldInputs
open NumberField ArithmeticFunction GrandRH.PrimeSupport
variable (K : Type*) [Field K] [NumberField K]

abbrev Fiber (n : ℕ) := IdealNormCoprime.fiber (𝓞 K) n

private abbrev fiberType (n : ℕ) : Fintype (Fiber K n) :=
  (Ring.HasFiniteQuotients.finite_absNorm_eq (S := 𝓞 K) n).fintype

variable (χ : Ideal (𝓞 K) →* ℂ)

def weighted : AF := toArithmeticFunction
  (fun n => ∑' I : Fiber K n, χ I.val)

theorem weighted_apply {n : ℕ} (hn : n ≠ 0) :
    weighted K χ n = ∑' I : Fiber K n, χ I.val := by
  simp [weighted, toArithmeticFunction, hn]

theorem weighted_mul : (weighted K χ).IsMultiplicative := by
  classical
  refine IsMultiplicative.iff_ne_zero.mpr ⟨?_, ?_⟩
  · let : Unique (Fiber K 1) :=
      { default := ⟨⊤, by simp⟩
        uniq := fun I => Subtype.ext (Ideal.absNorm_eq_one_iff.mp I.property) }
    rw [weighted_apply K χ one_ne_zero, tsum_fintype, Fintype.sum_unique]
    rw [Ideal.absNorm_eq_one_iff.mp (default : Fiber K 1).property, ← Ideal.one_eq_top, map_one]
  · intro m n hm hn h
    rw [weighted_apply K χ (mul_ne_zero hm hn), weighted_apply K χ hm, weighted_apply K χ hn]
    let := fiberType K m
    let := fiberType K n
    rw [← (IdealNormCoprime.splitEquiv (R := 𝓞 K) h).tsum_eq, tsum_fintype,
      tsum_fintype, tsum_fintype, Fintype.sum_prod_type, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro A _
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun B _ => χ.map_mul A.val B.val

def input : Multiplicative := ⟨weighted K χ, weighted_mul K χ⟩
def slots : Cylinder := coordinates (input K χ)

theorem recover {n : ℕ} (hn : n ≠ 0) :
    (coordinates.symm (slots K χ)).val n = ∑' I : Fiber K n, χ I.val := by
  rw [slots, Equiv.symm_apply_apply]
  exact weighted_apply K χ hn

theorem weighted_series (s : ℂ) :
    LSeries (coordinates.symm (slots K χ)).val s =
      LSeries (fun n => ∑' I : Fiber K n, χ I.val) s :=
  LSeries_congr (fun {_} hn => recover K χ hn) s

theorem prefix_recover (x : Cylinder) (N : ℕ)
    (h : ∀ p : Nat.Primes, ∀ r : ℕ, p.val^(r+1) ≤ N → x (p,r) = slots K χ (p,r)) :
    ∀ n : ℕ, n ≠ 0 → n ≤ N →
      (coordinates.symm x).val n = ∑' I : Fiber K n, χ I.val := by
  intro n hn hN
  rw [inverse_prefix x (slots K χ) n (fun p r hp => h p r (hp.trans hN))]
  exact recover K χ hn

def counts : AF := toArithmeticFunction (fun n => (Nat.card (Fiber K n) : ℂ))

theorem counts_eq : counts K = weighted K 1 := by
  ext n
  let := fiberType K n
  simp [counts, weighted, Nat.card_eq_fintype_card, toArithmeticFunction]

theorem counts_mul : (counts K).IsMultiplicative := by
  rw [counts_eq]
  exact weighted_mul K 1

theorem dedekind_prefix (x : Cylinder) (N : ℕ)
    (h : ∀ p : Nat.Primes, ∀ r : ℕ, p.val^(r+1) ≤ N → x (p,r) = slots K 1 (p,r)) :
    ∀ n : ℕ, n ≠ 0 → n ≤ N →
      (coordinates.symm x).val n = (Nat.card (Fiber K n) : ℂ) := by
  intro n hn hN
  let := fiberType K n
  simpa [tsum_fintype, Nat.card_eq_fintype_card] using prefix_recover K 1 x N h n hn hN

theorem dedekind_series (s : ℂ) :
    LSeries (coordinates.symm (slots K 1)).val s = NumberField.dedekindZeta K s := by
  apply LSeries_congr
  intro n hn
  exact dedekind_prefix K _ n (fun _ _ _ => rfl) n hn le_rfl

theorem counts_prefix_iff (F : Type*) [Field F] [NumberField F] (N : ℕ) :
    (∀ n ≤ N, n ≠ 0 → Nat.card (Fiber K n) = Nat.card (Fiber F n)) ↔
    (∀ p : Nat.Primes, ∀ r : ℕ, p.val^(r+1) ≤ N → slots K 1 (p,r) = slots F 1 (p,r)) := by
  rw [slots, slots, ← PrimeSupport.prefix_iff]
  change _ ↔ ∀ n ≤ N, weighted K 1 n = weighted F 1 n
  simp only [← counts_eq]
  constructor
  · intro h n hn
    by_cases he : n = 0
    · simp [he]
    simp [counts, toArithmeticFunction, he, h n hn he]
  · intro h n hn he
    simpa [counts, toArithmeticFunction, he] using h n hn

#print axioms counts_prefix_iff
#print axioms IdealNormCoprime.splitEquiv
#print axioms weighted_apply
#print axioms weighted_mul
#print axioms recover
#print axioms weighted_series
#print axioms prefix_recover
#print axioms counts_eq
#print axioms counts_mul
#print axioms dedekind_prefix
#print axioms dedekind_series
end GrandRH.FieldInputs
