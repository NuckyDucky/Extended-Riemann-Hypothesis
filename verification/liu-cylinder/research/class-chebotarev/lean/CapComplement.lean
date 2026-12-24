import GreenQuatGuardPair

-- ASSEMBLED by assemble_cap_complement.py from PaintVolumes.lean and FrobMass.lean. Do not edit by hand.

/-!
# The quaternion paint price is the cylinder's positive volume

Bottom-up step toward the one-J cap. `GreenQuatGuard.read` and `price`
(work/lean-night/local/quaternion, GreenQuatGuardTree 4374da68) paint a dyadic
tree of leaf readings `(b-a)·f(b)`. At each join the pure-quaternion square
measures contrast, and the fee is the cancellation. Here:

* `price_eq_pos`: the painted price equals the positive cylinder volume P,
  the sum of the positive parts of the leaves.
* `net_eq`: the signed net equals P − N.
* `fees_eq`: the accumulated fees equal 𝒜 = min(P, N), the cylinder's
  smaller volume.

So `bill = log q · P = log q · (max(P−N,0) + 𝒜)`, and the cap test `Small`
asks for this volume to be small at cofinal powers.

OPENAI MARKS: `Scale`, `primeWeight` (0a7d702b). Tensor geometry: none.
-/
noncomputable section
namespace ClassChebotarev.PaintVolumes
open GreenQuatGuard Real

/-- Positive cylinder volume of the leaves on the dyadic paint tree. -/
def pos (f : ℝ → ℝ) : ℕ → ℝ → ℝ → ℝ
  | 0, a, b => max ((b-a)*f b) 0
  | n+1, a, b => pos f n a ((a+b)/2) + pos f n ((a+b)/2) b

/-- Negative cylinder volume of the leaves. -/
def neg (f : ℝ → ℝ) : ℕ → ℝ → ℝ → ℝ
  | 0, a, b => max (-((b-a)*f b)) 0
  | n+1, a, b => neg f n a ((a+b)/2) + neg f n ((a+b)/2) b

theorem split (x : ℝ) : x = max x 0 - max (-x) 0 := by
  rcases le_total x 0 with h | h
  · rw [max_eq_right h, max_eq_left (by linarith)]; ring
  · rw [max_eq_left h, max_eq_right (by linarith)]; ring

theorem price_eq_pos (f : ℝ → ℝ) (n : ℕ) (a b : ℝ) : price f n a b = pos f n a b := by
  induction n generalizing a b with
  | zero => show max ((b-a)*f b) 0 + 0 = max ((b-a)*f b) 0; ring
  | succ n ih => rw [price_join, ih, ih]; rfl

theorem net_eq (f : ℝ → ℝ) (n : ℕ) (a b : ℝ) :
    (GreenQuatGuard.read f n a b).1 = pos f n a b - neg f n a b := by
  induction n generalizing a b with
  | zero => exact split ((b-a)*f b)
  | succ n ih =>
    show (GreenQuatGuard.read f n a ((a+b)/2)).1 + (GreenQuatGuard.read f n ((a+b)/2) b).1 =
      (pos f n a ((a+b)/2) + pos f n ((a+b)/2) b) - (neg f n a ((a+b)/2) + neg f n ((a+b)/2) b)
    rw [ih, ih]; ring

theorem fees_eq (f : ℝ → ℝ) (n : ℕ) (a b : ℝ) :
    (GreenQuatGuard.read f n a b).2 = min (pos f n a b) (neg f n a b) := by
  have h1 := price_eq_pos f n a b
  have h2 := net_eq f n a b
  unfold price at h1
  rw [h2] at h1
  rcases le_total (pos f n a b) (neg f n a b) with h | h
  · rw [min_eq_left h]; rw [max_eq_right (by linarith)] at h1; linarith
  · rw [min_eq_right h]; rw [max_eq_left (by linarith)] at h1; linarith

theorem price_net_fees (f : ℝ → ℝ) (n : ℕ) (a b : ℝ) :
    price f n a b = max (pos f n a b - neg f n a b) 0 + min (pos f n a b) (neg f n a b) := by
  rw [price, net_eq, fees_eq]

variable {K : Type} [Field K] [NumberField K]

/-- The cap's bill is log q times the positive cylinder volume of the sample. -/
theorem bill_eq (g : Gal(K/ℚ)) (P : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams)
    (q b m : ℕ) :
    bill g P q b m =
      log q * pos (sample g b m (P.c/2)) (depth P q b m) (-2*log b) (2*log b) := by
  rw [bill, price_eq_pos]

/-! ## Complement volumes (Liu's subgroup/complement step, read on the cylinder)

Liu (Hexagon 2612.04369, §117 and §1.5) proves only *upper* bounds, for a
class set and for its complement, and gets the lower bound from their sum,
the rational reading. On the cylinder this is a statement about volumes:
the deficit volume of one class is at most the total's deficit volume plus
the excess volumes of the other classes. -/

theorem max_add_le (x y : ℝ) : max (x + y) 0 ≤ max x 0 + max y 0 := by
  rcases le_total x 0 with hx | hx <;> rcases le_total y 0 with hy | hy <;>
    simp only [max_eq_left, max_eq_right, hx, hy] <;>
    first
    | (rw [max_le_iff]; constructor <;> linarith)
    | linarith [le_max_left (x+y) 0, le_max_right (x+y) 0]

theorem neg_split (x y : ℝ) : max (-x) 0 ≤ max (-(x + y)) 0 + max y 0 := by
  have := max_add_le (-(x+y)) y
  rw [show -(x+y) + y = -x by ring] at this
  exact this

/-- Excess volume is subadditive over the paint. -/
theorem pos_add (f g : ℝ → ℝ) (n : ℕ) (a b : ℝ) :
    pos (fun u => f u + g u) n a b ≤ pos f n a b + pos g n a b := by
  induction n generalizing a b with
  | zero =>
    show max ((b-a)*(f b + g b)) 0 ≤ max ((b-a)*f b) 0 + max ((b-a)*g b) 0
    rw [mul_add]; exact max_add_le _ _
  | succ n ih =>
    show pos (fun u => f u + g u) n a ((a+b)/2) + pos (fun u => f u + g u) n ((a+b)/2) b ≤
      (pos f n a ((a+b)/2) + pos f n ((a+b)/2) b) + (pos g n a ((a+b)/2) + pos g n ((a+b)/2) b)
    linarith [ih a ((a+b)/2), ih ((a+b)/2) b]

/-- A deficit is bounded by the deficit of a sum plus the excess of the added part. -/
theorem neg_le (f g : ℝ → ℝ) (n : ℕ) (a b : ℝ) :
    neg f n a b ≤ neg (fun u => f u + g u) n a b + pos g n a b := by
  induction n generalizing a b with
  | zero =>
    show max (-((b-a)*f b)) 0 ≤ max (-((b-a)*(f b + g b))) 0 + max ((b-a)*g b) 0
    rw [mul_add]; exact neg_split _ _
  | succ n ih =>
    show neg f n a ((a+b)/2) + neg f n ((a+b)/2) b ≤
      (neg (fun u => f u + g u) n a ((a+b)/2) + neg (fun u => f u + g u) n ((a+b)/2) b) +
        (pos g n a ((a+b)/2) + pos g n ((a+b)/2) b)
    linarith [ih a ((a+b)/2), ih ((a+b)/2) b]

theorem pos_zero (n : ℕ) (a b : ℝ) : pos (fun _ => (0:ℝ)) n a b = 0 := by
  induction n generalizing a b with
  | zero => show max ((b-a)*0) 0 = 0; simp
  | succ n ih =>
    show pos (fun _ => (0:ℝ)) n a ((a+b)/2) + pos (fun _ => (0:ℝ)) n ((a+b)/2) b = 0
    rw [ih, ih]; ring

/-- Excess volume of a sum of class samples is at most the sum of their excess volumes. -/
theorem pos_sum {ι : Type} (s : Finset ι) (f : ι → ℝ → ℝ) (n : ℕ) (a b : ℝ) :
    pos (fun u => ∑ c ∈ s, f c u) n a b ≤ ∑ c ∈ s, pos (f c) n a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; rw [pos_zero]
  | insert c s hc ih =>
    simp only [Finset.sum_insert hc]
    exact (pos_add (f c) (fun u => ∑ c ∈ s, f c u) n a b).trans (by linarith)

/-- **Complement volumes.** For a finite family of class samples, the deficit volume
of class `g` is at most the deficit volume of the total plus the excess volumes of
the other classes. With the rational sample as the total this is Liu's (1199)→(1200)
step on the cylinder: one-sided caps on every class give the missing lower bounds. -/
theorem neg_complement {ι : Type} [DecidableEq ι] (s : Finset ι) (f : ι → ℝ → ℝ)
    {g : ι} (hg : g ∈ s) (n : ℕ) (a b : ℝ) :
    neg (f g) n a b ≤ neg (fun u => ∑ c ∈ s, f c u) n a b +
      ∑ c ∈ s.erase g, pos (f c) n a b := by
  have hsum : (fun u => ∑ c ∈ s, f c u) = fun u => f g u + ∑ c ∈ s.erase g, f c u := by
    funext u; rw [← Finset.add_sum_erase s _ hg]
  have h1 := neg_le (f g) (fun u => ∑ c ∈ s.erase g, f c u) n a b
  have h2 := pos_sum (s.erase g) f n a b
  rw [hsum]; linarith

/-- The quaternion fees of one class (its cancellation volume 𝒜) obey the same bound. -/
theorem fees_complement {ι : Type} [DecidableEq ι] (s : Finset ι) (f : ι → ℝ → ℝ)
    {g : ι} (hg : g ∈ s) (n : ℕ) (a b : ℝ) :
    (GreenQuatGuard.read (f g) n a b).2 ≤ neg (fun u => ∑ c ∈ s, f c u) n a b +
      ∑ c ∈ s.erase g, pos (f c) n a b := by
  rw [fees_eq]
  exact (min_le_right _ _).trans (neg_complement s f hg n a b)

end ClassChebotarev.PaintVolumes
end


/-!
# The class masses sum to one at unramified primes

`PaintVolumes.neg_complement` (Liu's complement step on cylinder volumes) holds for any family of
class samples summing to a total. To apply it to the actual Frobenius classes we need
Σ_g classMass g p = 1. OpenAI's `classMass g p` sums the place weights of the places over p whose Frobenius
is g, and `Frob v g` asks e(v) = 1 and g•x ≡ x^p mod v.

* `frob_exists`: at every place there is a g with g•x ≡ x^p (Mathlib's
  `IsArithFrobAt.exists_of_isInvariant`); with e = 1 this is OpenAI's `IsFrob`.
* `frob_unique`: two such g differ by an inertia element, and inertia has order e = 1
  (Mathlib's `Ideal.card_inertia_eq_ramificationIdxIn`).
* `sum_mass`: if every place over p has e = 1, then Σ_g classMass g p = 1.

OpenAI marks: `mass`, `IsFrob`, `frobPlaces`, `pPlaces`, `sum_weight_pPlaces`, `FinPlace` (definitions
and one lemma from OAI Primes/Arith). Tensor geometry: none.
-/
noncomputable section
namespace ClassChebotarev.FrobMass
open NumberField
open scoped Classical Pointwise

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]

local notation "Place" => OAI.NumberTheory.Transcendence.Arith.FinPlace
local notation "Frob" => OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.IsFrob
local notation "classMass" => OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.mass
local notation "places" => OAI.NumberTheory.Transcendence.Arith.pPlaces

theorem card_eq_resPrime (v : Place K) :
    Nat.card (ℤ ⧸ v.asIdeal.under ℤ) = (v.resPrime : ℕ) := by
  show _ = Ideal.absNorm (Ideal.under ℤ v.asIdeal)
  rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]

theorem frob_exists (v : Place K) (he : v.e = 1) : ∃ g : Gal(K/ℚ), Frob v g := by
  have : Finite (𝓞 K ⧸ v.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot _ v.ne_bot
  obtain ⟨σ, hσ⟩ := IsArithFrobAt.exists_of_isInvariant ℤ Gal(K/ℚ) v.asIdeal
  refine ⟨σ, he, fun x => ?_⟩
  have := hσ x
  rwa [card_eq_resPrime] at this

theorem frob_unique (v : Place K) {g g' : Gal(K/ℚ)} (hg : Frob v g) (hg' : Frob v g') :
    g = g' := by
  have : Finite (𝓞 K ⧸ v.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot _ v.ne_bot
  have h1 : IsArithFrobAt ℤ g v.asIdeal := fun x => by rw [card_eq_resPrime]; exact hg.2 x
  have h2 : IsArithFrobAt ℤ g' v.asIdeal := fun x => by rw [card_eq_resPrime]; exact hg'.2 x
  have hin := h1.mul_inv_mem_inertia h2
  have hcard : Nat.card (Ideal.inertia Gal(K/ℚ) v.asIdeal) = 1 := by
    rw [Ideal.card_inertia_eq_ramificationIdxIn (v.asIdeal.under ℤ) v.asIdeal,
      Ideal.ramificationIdxIn_eq_ramificationIdx (v.asIdeal.under ℤ) v.asIdeal Gal(K/ℚ)]
    exact hg.1
  have hsub : Subsingleton (Ideal.inertia Gal(K/ℚ) v.asIdeal) :=
    (Nat.card_eq_one_iff_unique.mp hcard).1
  have : (⟨g * g'⁻¹, hin⟩ : Ideal.inertia Gal(K/ℚ) v.asIdeal) = ⟨1, Subgroup.one_mem _⟩ :=
    Subsingleton.elim _ _
  have h3 : g * g'⁻¹ = 1 := congrArg Subtype.val this
  exact mul_inv_eq_one.mp h3

/-- **Class masses sum to one** at a prime all of whose places are unramified. -/
theorem sum_mass (p : Nat.Primes) (hp : ∀ v ∈ places K p, v.e = 1) :
    ∑ g : Gal(K/ℚ), classMass g p = 1 := by
  have hcount : ∀ v ∈ places K p,
      ∑ g : Gal(K/ℚ), (if Frob v g then v.place.weight else 0) = v.place.weight := by
    intro v hv
    obtain ⟨g0, hg0⟩ := frob_exists v (hp v hv)
    rw [Finset.sum_eq_single g0]
    · rw [if_pos hg0]
    · intro g _ hne
      rw [if_neg]
      intro hg
      exact hne (frob_unique v hg hg0)
    · intro h; exact absurd (Finset.mem_univ g0) h
  calc ∑ g : Gal(K/ℚ), classMass g p
      = ∑ g : Gal(K/ℚ), ∑ v ∈ places K p, (if Frob v g then v.place.weight else 0) := by
        refine Finset.sum_congr rfl fun g _ => ?_
        rw [OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.mass,
          OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.frobPlaces, Finset.sum_filter]
    _ = ∑ v ∈ places K p, ∑ g : Gal(K/ℚ), (if Frob v g then v.place.weight else 0) :=
        Finset.sum_comm
    _ = ∑ v ∈ places K p, v.place.weight := Finset.sum_congr rfl hcount
    _ = 1 := OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.sum_weight_pPlaces K p

/-- The class prime weights (as read by `sample`, through g⁻¹) add up to the rational weight
`dLog p = (p−1) log p / p²` at every unramified prime. So the class samples sum to the rational
sample there, which is what `PaintVolumes.neg_complement` needs as its total. -/
theorem sum_primeWeight (p : Nat.Primes) (hp : ∀ v ∈ places K p, v.e = 1) :
    ∑ g : Gal(K/ℚ), OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.primeWeight g⁻¹ p =
      OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.dLog p := by
  simp only [OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.primeWeight]
  have hinv : ∑ g : Gal(K/ℚ), classMass g⁻¹ p = ∑ g : Gal(K/ℚ), classMass g p :=
    Fintype.sum_bijective (·⁻¹) inv_involutive.bijective _ _ (fun _ => rfl)
  rw [← Finset.sum_mul, hinv, sum_mass p hp, one_mul]

/-! ## The spire clock is Liu's residue entropy

The spire projection reads a class through the clock of order `orderOf g`. Liu (§1.1, §10.2)
charges a uniform residue at a place of residue degree f the entropy f·log p and compensates the
excess with a window of log-length (f−1)·log p. At an unramified place the two coincide:
the order of the Frobenius is the residue degree, and the residue field has p^f elements. -/

attribute [local instance] Ideal.Quotient.field in
/-- At an unramified place, the order of the Frobenius equals the residue degree. -/
theorem orderOf_frob (v : Place K) {g : Gal(K/ℚ)} (hg : Frob v g) :
    orderOf g = Module.finrank (ℤ ⧸ v.asIdeal.under ℤ) (𝓞 K ⧸ v.asIdeal) := by
  have hQ : v.asIdeal.IsMaximal := v.isMaximal
  have hP : (v.asIdeal.under ℤ).IsMaximal := inferInstance
  have : Finite (𝓞 K ⧸ v.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot _ v.ne_bot
  have : Finite (ℤ ⧸ v.asIdeal.under ℤ) := .of_injective _ Ideal.algebraMap_quotient_injective
  letI := Fintype.ofFinite (ℤ ⧸ v.asIdeal.under ℤ)
  have h1 : IsArithFrobAt ℤ g v.asIdeal := fun x => by rw [card_eq_resPrime]; exact hg.2 x
  let s : MulAction.stabilizer Gal(K/ℚ) v.asIdeal := ⟨g, h1.mem_stabilizer⟩
  let φ := Ideal.Quotient.stabilizerHom v.asIdeal (v.asIdeal.under ℤ) Gal(K/ℚ)
  have hφs : φ s = FiniteField.frobeniusAlgEquivOfAlgebraic (ℤ ⧸ v.asIdeal.under ℤ) (𝓞 K ⧸ v.asIdeal) := by
    apply AlgEquiv.ext
    intro y
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [Ideal.Quotient.stabilizerHom_apply, FiniteField.coe_frobeniusAlgEquivOfAlgebraic]
    show Ideal.Quotient.mk _ (s • x) = (Ideal.Quotient.mk _ x) ^ Fintype.card (ℤ ⧸ v.asIdeal.under ℤ)
    rw [← map_pow, Ideal.Quotient.eq, ← Nat.card_eq_fintype_card]
    exact h1 x
  have hinj : Function.Injective φ := by
    rw [injective_iff_map_eq_one]
    intro a ha
    have hk : a ∈ φ.ker := ha
    rw [Ideal.Quotient.ker_stabilizerHom] at hk
    have hcard : Nat.card (Ideal.inertia Gal(K/ℚ) v.asIdeal) = 1 := by
      rw [Ideal.card_inertia_eq_ramificationIdxIn (v.asIdeal.under ℤ) v.asIdeal,
        Ideal.ramificationIdxIn_eq_ramificationIdx (v.asIdeal.under ℤ) v.asIdeal Gal(K/ℚ)]
      exact hg.1
    have hsub : Subsingleton (Ideal.inertia Gal(K/ℚ) v.asIdeal) :=
      (Nat.card_eq_one_iff_unique.mp hcard).1
    have hmem : (a : Gal(K/ℚ)) ∈ Ideal.inertia Gal(K/ℚ) v.asIdeal := fun x => hk x
    have h4 : (⟨a, hmem⟩ : Ideal.inertia Gal(K/ℚ) v.asIdeal) = ⟨1, Subgroup.one_mem _⟩ :=
      Subsingleton.elim _ _
    have h3 : (a : Gal(K/ℚ)) = 1 := congrArg (fun z : Ideal.inertia Gal(K/ℚ) v.asIdeal => (z : Gal(K/ℚ))) h4
    exact Subtype.ext h3
  calc orderOf g = orderOf s := Subgroup.orderOf_coe s
    _ = orderOf (φ s) := (orderOf_injective φ hinj s).symm
    _ = _ := by rw [hφs, FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic]

attribute [local instance] Ideal.Quotient.field in
/-- **Liu's residue entropy is the spire clock.** At an unramified place, the entropy of a uniform
residue, log #(𝓞K/v), equals (order of the Frobenius) · log p. -/
theorem log_card_residue (v : Place K) {g : Gal(K/ℚ)} (hg : Frob v g) :
    Real.log (Nat.card (𝓞 K ⧸ v.asIdeal)) = orderOf g * Real.log (v.resPrime : ℕ) := by
  have hQ : v.asIdeal.IsMaximal := v.isMaximal
  have hP : (v.asIdeal.under ℤ).IsMaximal := inferInstance
  have : Finite (𝓞 K ⧸ v.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot _ v.ne_bot
  have : Finite (ℤ ⧸ v.asIdeal.under ℤ) := .of_injective _ Ideal.algebraMap_quotient_injective
  letI := Fintype.ofFinite (ℤ ⧸ v.asIdeal.under ℤ)
  letI := Fintype.ofFinite (𝓞 K ⧸ v.asIdeal)
  rw [orderOf_frob v hg, ← card_eq_resPrime, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Module.card_eq_pow_finrank (K := ℤ ⧸ v.asIdeal.under ℤ), Nat.cast_pow, Real.log_pow]

/-- The finite prime set read by `GreenQuatGuard.sample` (same term as `PaintExchange.samplePool`). -/
def pool (b m : ℕ) : Finset Nat.Primes :=
  ((Set.finite_Iic ⌊OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Xval b m * (b:ℝ)^2⌋₊).preimage
    Nat.Primes.coe_nat_injective.injOn).toFinset

/-- **The class samples add up to the rational sample.** If every prime whose window contains `u`
is unramified, the sum over all classes of the cap's samples at `u` is the rational short Mertens
sample Σ (p−1) log p/p² over the window, minus h. This is the total that
`PaintVolumes.neg_complement` uses: one class's deficit volume is at most the rational deficit
volume plus the other classes' excess volumes. -/
theorem sum_samples (b m : ℕ) (h u : ℝ)
    (hp : ∀ p ∈ pool b m, Real.log p.val - Real.log (OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Xval b m)
        ∈ Set.Icc (u - h) u → ∀ v ∈ places K p, v.e = 1) :
    ∑ g : Gal(K/ℚ), GreenQuatGuard.sample g b m h u =
      GreenQuatGuard.back (pool b m) OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.dLog
        (fun p => Real.log p.val - Real.log (OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Xval b m)) 0 h u
        - h := by
  have hcard : (Fintype.card Gal(K/ℚ) : ℝ) = Module.finrank ℚ K := by
    rw [← Nat.card_eq_fintype_card]; exact_mod_cast IsGalois.card_aut_eq_finrank ℚ K
  have hd : (Module.finrank ℚ K : ℝ) ≠ 0 := by
    have := Module.finrank_pos (R := ℚ) (M := K); positivity
  simp only [GreenQuatGuard.sample, GreenQuatGuard.back, GreenQuatGuard.box]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard,
    mul_div_cancel₀ _ hd]
  congr 1
  change ∑ g : Gal(K/ℚ), ∑ p ∈ pool b m, _ = ∑ p ∈ pool b m, _
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p hpool => ?_
  simp only [Set.indicator_apply]
  split_ifs with hmem
  · rw [sum_primeWeight p (hp p hpool ⟨by linarith [hmem.2], by linarith [hmem.1]⟩)]
  · simp

end ClassChebotarev.FrobMass
end


/-! # Cap-level complement on the actual Frobenius classes

Combines `PaintVolumes.neg_complement` / `fees_complement` with `FrobMass.sum_samples`:
on any paint window [l, r] whose primes are unramified, the deficit volume (and the quaternion
fee volume 𝒜) of one class's cap sample is at most the deficit volume of the rational sample plus
the excess volumes of the other classes. This is Liu's (1199)→(1200) step on the cylinder.
OpenAI marks: as in FrobMass and PaintVolumes. Tensor geometry: none. -/
noncomputable section
namespace ClassChebotarev.CapComplement
open ClassChebotarev.PaintVolumes ClassChebotarev.FrobMass
open scoped Classical

theorem neg_congr {f g : ℝ → ℝ} (n : ℕ) {a b : ℝ} (hab : a ≤ b)
    (hfg : ∀ u ∈ Set.Ioc a b, f u = g u) : neg f n a b = neg g n a b := by
  induction n generalizing a b with
  | zero =>
    show max (-((b-a)*f b)) 0 = max (-((b-a)*g b)) 0
    rcases hab.eq_or_lt with h | h
    · subst h; simp
    · rw [hfg b ⟨h, le_rfl⟩]
  | succ n ih =>
    show neg f n a ((a+b)/2) + neg f n ((a+b)/2) b = neg g n a ((a+b)/2) + neg g n ((a+b)/2) b
    rw [ih (by linarith) (fun u hu => hfg u ⟨hu.1, by linarith [hu.2]⟩),
      ih (by linarith) (fun u hu => hfg u ⟨by linarith [hu.1], hu.2⟩)]

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]

/-- The rational short Mertens sample read by the cap, with the class weights summed. -/
def ratSample (b m : ℕ) (h u : ℝ) : ℝ :=
  GreenQuatGuard.back (pool b m) OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.dLog
    (fun p => Real.log p.val - Real.log (OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Xval b m)) 0 h u - h

/-- **Cap-level complement.** -/
theorem cap_complement (g : Gal(K/ℚ)) (b m : ℕ) (h : ℝ) (n : ℕ) {l r : ℝ} (hlr : l ≤ r)
    (hp : ∀ u ∈ Set.Ioc l r, ∀ p ∈ pool b m,
      Real.log p.val - Real.log (OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Xval b m) ∈ Set.Icc (u - h) u →
        ∀ v ∈ OAI.NumberTheory.Transcendence.Arith.pPlaces K p, v.e = 1) :
    neg (GreenQuatGuard.sample g b m h) n l r ≤
      neg (ratSample b m h) n l r +
        ∑ c ∈ (Finset.univ : Finset Gal(K/ℚ)).erase g, pos (GreenQuatGuard.sample c b m h) n l r := by
  have h1 := neg_complement (Finset.univ : Finset Gal(K/ℚ)) (fun c => GreenQuatGuard.sample c b m h)
    (Finset.mem_univ g) n l r
  have h2 : neg (fun u => ∑ c ∈ (Finset.univ : Finset Gal(K/ℚ)), GreenQuatGuard.sample c b m h u) n l r =
      neg (ratSample b m h) n l r :=
    neg_congr n hlr (fun u hu => sum_samples b m h u (fun p hpool hc => hp u hu p hpool hc))
  rw [h2] at h1
  exact h1

/-- The same bound for the quaternion fee volume 𝒜 = min(P, N) of one class. -/
theorem cap_fees_complement (g : Gal(K/ℚ)) (b m : ℕ) (h : ℝ) (n : ℕ) {l r : ℝ} (hlr : l ≤ r)
    (hp : ∀ u ∈ Set.Ioc l r, ∀ p ∈ pool b m,
      Real.log p.val - Real.log (OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Xval b m) ∈ Set.Icc (u - h) u →
        ∀ v ∈ OAI.NumberTheory.Transcendence.Arith.pPlaces K p, v.e = 1) :
    (GreenQuatGuard.read (GreenQuatGuard.sample g b m h) n l r).2 ≤
      neg (ratSample b m h) n l r +
        ∑ c ∈ (Finset.univ : Finset Gal(K/ℚ)).erase g, pos (GreenQuatGuard.sample c b m h) n l r := by
  rw [fees_eq]
  exact (min_le_right _ _).trans (cap_complement g b m h n hlr hp)

end ClassChebotarev.CapComplement
end

#print axioms ClassChebotarev.CapComplement.neg_congr
#print axioms ClassChebotarev.CapComplement.cap_complement
#print axioms ClassChebotarev.CapComplement.cap_fees_complement
