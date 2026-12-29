import DirectProbe
import PrimeOrbResidueGraph29
import PrimeOrbSignedCorrection29

/-!
# Direct integer tests from private off-diagonal coordinates

Use a different adjacent cut for each column. All private coordinates
refer to original inputs, before choosing cuts. The source of the local
table format is OpenAI math, Tensor/Diagonal/PatchCrossing,
Apache-2.0, revision 0a7d702ba75db81ba09de7600adeefcd637588c1.
The second cut follows PrimeOrbRawRank29.exact_u and the direct
sum estimate adapts PrimeOrbWidthBudget29 to the input Quad w.
-/
noncomputable section
namespace PrimeOrb.PrivateTest
open FieldTarget FieldTarget.CylinderTest FieldTarget.AxisTables
open OAI.NumberTheory.Transcendence.Tensor.Diagonal.Crossing
open PrimeOrb.PrivateResidue Finset
open scoped Classical
variable {w r : ℕ}
set_option maxHeartbeats 1100000
set_option maxRecDepth 4000

def bound (w : ℕ) : ℕ := 2 ^ (2*w)
def cost (t : Term w) : ℕ := 2 ^ (2 * min t.u t.v)

def entries (t : Term w) (x y : Pair w) : ℤ :=
  if t.v ≤ t.u then read t (x,y) else read t ((x.1,y.2),(y.1,x.2))

theorem diagonal (t : Term w) (x : Pair w) : entries t x x = read t (x,x) := by
  simp [entries]

/-- Split the opposite way without constructing another priced term. -/
theorem trace_flip (t : Term w) (x y : Pair w) :
    read t ((x.1,y.2),(y.1,x.2)) =
      ∑ z : Pair t.u,
        (∑ b, t.t₁ x.1 z.1 b * t.t₄ x.2 z.2 b) *
        (∑ a, t.t₃ y.1 z.2 a * t.t₂ y.2 z.1 a) := by
  simp only [CylinderTest.read,Term.contract,Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [Finset.sum_mul]
  exact sum_congr rfl fun b _ => by ac_rfl

theorem factors (t : Term w) : Factors (entries t) (cost t) := by
  by_cases h : t.v ≤ t.u
  · refine ⟨Pair t.v, inferInstance,
      fun x z => CylinderShop.top t x.1 x.2 z.1 z.2,
      fun z y => CylinderShop.bottom t y.1 y.2 z.2 z.1,
      by rw [CylinderTest.card_pair,cost,min_eq_right h], ?_⟩
    intro x y
    simp only [entries,h,↓reduceIte,CylinderTest.read]
    exact CylinderShop.trace_split t _ _ _ _
  · refine ⟨Pair t.u, inferInstance,
      fun x z => ∑ b, t.t₁ x.1 z.1 b * t.t₄ x.2 z.2 b,
      fun z y => ∑ a, t.t₃ y.1 z.2 a * t.t₂ y.2 z.1 a,
      by rw [CylinderTest.card_pair,cost,min_eq_left (le_of_not_ge h)], ?_⟩
    intro x y
    simpa only [entries,h,↓reduceIte] using trace_flip t x y

def privateRows (t : Fin r → Term w) (j : Fin r) : Finset (Quad w) :=
  univ.filter fun z => target z = 0 ∧ read (t j) z ≠ 0 ∧
    ∀ l, l ≠ j → read (t l) z = 0

def modulus (t : Fin r → Term w) (j : Fin r) :=
  (privateRows t j).gcd fun z => (read (t j) z).natAbs

def weight (t : Fin r → Term w) (j : Fin r) := scale (bound w) (modulus t j)

def edges (t : Fin r → Term w) (j : Fin r) :=
  arcs (allowed (entries (t j)) (modulus t j))

def Room (t : Fin r → Term w) : Prop :=
  (∑ j, weight t j * cost (t j)) *
    ((bound w : ℝ) + ∑ j, weight t j * edges t j) < (bound w : ℝ)^2

/-- The third field is still essential in passing from actual to external width. -/
theorem capacity (t : Term w) : t.u + t.v ≤ w := by
  rcases t with ⟨_,_,h,_,_,_,_,_⟩
  exact h

theorem actual (t : Term w) (ht : Binary t) (x : Quad w) :
    |read t x| ≤ 2^(2*(t.u+t.v)) := by
  have each {n : ℕ} {f : Label n → ℤ} {b : ℤ} (h : ∀ i, |f i| ≤ b) :
      |∑ i, f i| ≤ 2^n * b := by
    apply (Finset.abs_sum_le_sum_abs ..).trans
    simpa [Label] using sum_le_sum (s := univ) (fun i _ => h i)
  have unit {a b : ℤ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) : |a*b| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_mul ha hb (abs_nonneg _) (by norm_num)).trans (by norm_num)
  unfold CylinderTest.read Term.contract
  apply le_trans (b := 2^t.u * (2^t.u * (2^t.v * (2^t.v * 1))))
  · refine each fun i => each fun j => each fun a => each fun b => ?_
    exact unit (unit (unit (ht.1 _ _ _) (ht.2.1 _ _ _)) (ht.2.2.1 _ _ _)) (ht.2.2.2 _ _ _)
  rw [mul_one,← pow_add,← pow_add,← pow_add]
  exact le_of_eq (congrArg (fun n : ℕ => (2:ℤ)^n) (by omega))

theorem valid (t : Term w) (ht : Binary t) (x : Quad w) :
    |read t x| ≤ (bound w : ℤ) := by
  rw [bound,Nat.cast_pow,Nat.cast_ofNat]
  exact (actual t ht x).trans (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left 2 (capacity t)))

private theorem gt (hw : 0 < w) : 1 < bound w := by
  exact Nat.one_lt_two_pow (show 2*w ≠ 0 by omega)

theorem isolated {t : Fin r → Term w} {j l : Fin r} {z : Quad w}
    (hj : z ∈ privateRows t j) (hl : z ∈ privateRows t l) : j = l := by
  by_contra h
  exact (mem_filter.mp hj).2.2.1 ((mem_filter.mp hl).2.2.2 j h)

private theorem correct_here (t : Fin r → Term w) (ht : ∀ j, Binary (t j))
    (x : Pair w) (m : ℕ) (hm : 0 < m)
    (div : ∀ j, (modulus t j : ℤ) ∣ (m : ℤ) * read (t j) (x,x)) (j : Fin r) :
    ∃ c : Quad w → ℤ, (∀ z, |c z| ≤ (m : ℤ) * bound w) ∧
      (∀ z, z ∉ privateRows t j → c z = 0) ∧
      ∑ z ∈ privateRows t j, c z * read (t j) z = -((m : ℤ)*read (t j) (x,x)) := by
  have cap : (bound w : ℤ) ≤ (m : ℤ) * bound w :=
    le_mul_of_one_le_left (by positivity) (by exact_mod_cast hm)
  refine correct (privateRows t j) (read (t j)) (by positivity)
    (fun z => (valid (t j) (ht j) z).trans cap) _ (dvd_neg.mpr (div j)) ?_
  change |-((m : ℤ)*read (t j) (x,x))| ≤ (m : ℤ) * bound w * modulus t j
  by_cases h : modulus t j = 0
  · have hz := div j
    simp [h,hm.ne'] at hz
    simp [h,hz]
  rw [abs_neg,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (m : ℤ))]
  apply (mul_le_mul_of_nonneg_left (valid (t j) (ht j) (x,x)) (by positivity : 0 ≤ (m : ℤ))).trans
  exact le_mul_of_one_le_right (by positivity) (by exact_mod_cast Nat.pos_of_ne_zero h)

/-- One chosen diagonal and disjoint private corrections. The multiplier
is the exact value of the final target pairing. -/
theorem assemble (t : Fin r → Term w) (ht : ∀ j, Binary (t j))
    (x : Pair w) (m : ℕ) (hm : 0 < m)
    (div : ∀ j, (modulus t j : ℤ) ∣ (m : ℤ) * read (t j) (x,x)) :
    ∃ f : Quad w → ℤ, (∀ z, |f z| ≤ (m : ℤ)*bound w) ∧
      (∀ j, ∑ z, f z * read (t j) z = 0) ∧ ∑ z, f z * target z = (m : ℤ) := by
  choose c hc hs he using correct_here t ht x m hm div
  let C := fun z => ∑ j, c j z
  have at_private {z : Quad w} {j : Fin r} (hj : z ∈ privateRows t j) :
      C z = c j z := by
    refine sum_eq_single_of_mem j (mem_univ _) fun l _ ne => ?_
    exact hs l z fun hl => ne (isolated hl hj)
  have at_diag (z : Quad w) (hz : target z ≠ 0) : C z = 0 := by
    exact sum_eq_zero fun j _ => hs j z (fun h => hz (mem_filter.mp h).2.1)
  have c_bound (z : Quad w) : |C z| ≤ (m : ℤ)*bound w := by
    by_cases h : ∃ j, z ∈ privateRows t j
    · obtain ⟨j,hj⟩ := h
      rw [at_private hj]
      exact hc j z
    have h0 : C z = 0 := sum_eq_zero fun j _ => hs j z (fun hj => h ⟨j,hj⟩)
    rw [h0,abs_zero]
    positivity
  have orth (j : Fin r) : (∑ z, C z * read (t j) z) = -((m : ℤ)*read (t j) (x,x)) := by
    rw [← he j]
    calc
      _ = ∑ z, c j z * read (t j) z := by
        refine sum_congr rfl fun z _ => ?_
        unfold C
        rw [sum_mul]
        refine sum_eq_single_of_mem j (mem_univ _) fun l _ ne => ?_
        by_cases h : z ∈ privateRows t l
        · rw [(mem_filter.mp h).2.2.2 j ne.symm, mul_zero]
        · rw [hs l z h,zero_mul]
      _ = _ := by
        symm
        exact sum_subset (subset_univ _) fun z _ hz => by rw [hs j z hz,zero_mul]
  have tx : target (x,x) = 1 := by simp [target]
  refine ⟨fun z => (if z = (x,x) then (m : ℤ) else 0) + C z, ?_, ?_, ?_⟩
  · intro z
    by_cases hz : z = (x,x)
    · subst z
      simp only [↓reduceIte,at_diag _ (by rw [tx]; decide),add_zero,abs_of_nonneg (Int.natCast_nonneg m)]
      exact le_mul_of_one_le_right (by positivity) (by
        exact_mod_cast (show 1 ≤ bound w from Nat.two_pow_pos _))
    · simpa [hz] using c_bound z
  · intro j
    simp only [add_mul,sum_add_distrib,orth j]
    simp [ite_mul]
  · have zero : (∑ z, C z * target z) = 0 := by
      apply sum_eq_zero
      intro z _
      by_cases hz : target z = 0
      · rw [hz,mul_zero]
      · rw [at_diag z hz,zero_mul]
    simp only [add_mul,sum_add_distrib,zero]
    simp [ite_mul,tx]

theorem separate (hw : 0 < w) (t : Fin r → Term w) (ht : ∀ j, Binary (t j))
    (h : Room t) : Separates 4 t := by
  obtain ⟨x,m,hm,hmB,hdiv⟩ := multiplier (fun j => entries (t j)) (modulus t)
    (fun j => cost (t j)) (CylinderTest.card_pair w) (gt hw)
    (fun j x => by rw [diagonal]; exact valid (t j) (ht j) _)
    (fun j => factors (t j)) h
  simp only [diagonal] at hdiv
  obtain ⟨f,hf,ho,he⟩ := assemble t ht x m hm hdiv
  refine ⟨f,fun z => (hf z).trans ?_,ho,by rw [he]; positivity⟩
  calc
    _ ≤ (bound w : ℤ)*bound w := mul_le_mul_of_nonneg_right (by exact_mod_cast hmB.le) (by positivity)
    _ = _ := by simp [bound,← pow_add,show 2*w+2*w=4*w by omega]

theorem unweighted (hw : 0 < w) (t : Fin r → Term w) (ht : ∀ j, Binary (t j))
    (h : (∑ j, cost (t j)) * (bound w + ∑ j, edges t j) < (bound w)^2) :
    Separates 4 t := by
  have le (j : Fin r) : weight t j ≤ 1 := by
    apply scale_le_one (gt hw)
    have hh := gcd_bound (privateRows t j) (read (t j)) (by positivity : 0 ≤ (bound w : ℤ))
      (valid (t j) (ht j))
    exact_mod_cast hh
  have nn (j : Fin r) : 0 ≤ weight t j := scale_nonneg (gt hw) _
  apply separate hw t ht
  unfold Room
  refine lt_of_le_of_lt ?_ (show ((∑ j, cost (t j) : ℕ) : ℝ) *
      (↑(bound w + ∑ j, edges t j : ℕ) : ℝ) < (bound w : ℝ)^2 by exact_mod_cast h)
  simp only [Nat.cast_sum,Nat.cast_add]
  exact mul_le_mul (sum_le_sum fun j _ => mul_le_of_le_one_left (by positivity) (le j))
    (add_le_add_right (sum_le_sum fun j _ => mul_le_of_le_one_left (by positivity) (le j)) _)
    (add_nonneg (by positivity) (sum_nonneg fun j _ => mul_nonneg (nn j) (by positivity)))
    (by positivity)

end PrimeOrb.PrivateTest
end
#print axioms PrimeOrb.PrivateTest.trace_flip
#print axioms PrimeOrb.PrivateTest.valid
#print axioms PrimeOrb.PrivateTest.factors
#print axioms PrimeOrb.PrivateTest.assemble
#print axioms PrimeOrb.PrivateTest.separate
#print axioms PrimeOrb.PrivateTest.unweighted
