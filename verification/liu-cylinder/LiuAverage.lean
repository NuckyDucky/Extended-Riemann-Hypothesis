import LiuAverageRows
import LiuDifference

/-!
A single length works for every shift of a late mesh. Below p², a gcd
with the splitting selector retains the whole p-exponent or none of it.
This gives a positive average of central binomial rows. The estimate
for the average itself is kept separate from the error of averaging.
-/
noncomputable section
namespace FieldTarget.LiuAverage
open Filter Real NumberField Topology Finset LiuPrime
open scoped Classical

def length (T : ℝ) : ℕ := ⌈8 * exp (3*T/2)⌉₊

def tolerance (δ T : ℝ) : ℝ := exp ((-1/2+3*δ)*T)

def support (δ T : ℝ) (i : ℕ) (P : Finset Nat.Primes) : Prop :=
  ∀ p, p ∈ P ↔ |log p.val - T + (i:ℝ)/T| ≤ δ*T/20000

def kernel (d : ℕ) (δ T : ℝ) (i : ℕ) (p : Nat.Primes) : ℝ :=
  log p.val * gaussian (δ^2/10^12*T) (log p.val - (T - (i:ℝ)/T)) /
    ((p.val:ℝ) * (1 - theta / d))

/-- The two integer exponents in a row come from one phase sequence and one selector D. -/
def paintRow (d D : ℕ) (δ T : ℝ) (i : ℕ) (P : Finset Nat.Primes) (n : ℕ) : ℝ :=
  let m := decode dottieHeight n
  ∑ p ∈ P, kernel d δ T i p *
    ((m.factorization p.val : ℝ) - theta * (m.gcd D).factorization p.val)

theorem gcd_carry (D n : ℕ) (p : Nat.Primes) (h : 2*n < p.val^2) :
    ((decode dottieHeight n).gcd D).factorization p.val =
    if p.val ∣ D then (decode dottieHeight n).factorization p.val else 0 := by
  rw [decode_eq dottie_pos.ne']
  by_cases hd : D = 0
  · simp [hd]
  rw [Nat.factorization_gcd (Nat.centralBinom_pos n).ne' hd, Finsupp.inf_apply]
  split
  next hdiv =>
    have he : n.centralBinom.factorization p.val ≤ 1 :=
      Nat.factorization_choose_le_one h
    exact inf_eq_left.mpr (he.trans ((p.property.dvd_iff_one_le_factorization hd).mp hdiv))
  next hn => simp [Nat.factorization_eq_zero_of_not_dvd hn]

theorem length_pos (T : ℝ) : 0 < length T := Nat.ceil_pos.mpr (by positivity)

theorem tolerance_bounds {δ T : ℝ} (hδ : δ ≤ 1/16) (hT : 0 ≤ T) :
    0 < tolerance δ T ∧ tolerance δ T ≤ 1 := by
  refine ⟨exp_pos _,?_⟩
  rw [tolerance, exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg (by linarith) hT

theorem length_bound {T : ℝ} (hT : 128 ≤ T) :
    4 * (length T : ℝ) < exp (9*T/10) ^ 2 := by
  have hu := Nat.ceil_lt_add_one (show (0:ℝ) ≤ 8 * exp (3*T/2) by positivity)
  have h1 := add_one_le_exp (3*T/2)
  have h2 : (36:ℝ) < exp (3*T/10) := by linarith [add_one_le_exp (3*T/10)]
  calc
    _ ≤ 36 * exp (3*T/2) := by unfold length; linarith
    _ < exp (3*T/10) * exp (3*T/2) := by gcongr
    _ = exp (9*T/10) ^ 2 := by rw [sq,← exp_add,← exp_add]; ring_nf

/-- Uniform cutoffs, independent of the field and of the mesh position. -/
theorem window {δ T : ℝ} (hd : 0 < δ) (hδ : δ ≤ 1/16) (hT : 128 ≤ T)
    {i : ℕ} (hi : (i:ℝ)/T ≤ δ*T) {P : Finset Nat.Primes} (hs : support δ T i P)
    (p : Nat.Primes) (hp : p ∈ P) :
    p.val ≠ 2 ∧ 4*length T < p.val^2 ∧
    (p.val:ℝ)/length T ≤ tolerance δ T / 8 := by
  have ht : 0 < T := by linarith
  have hpp : (0:ℝ) < p.val := by exact_mod_cast p.property.pos
  have hu : δ*T ≤ 1/16*T := by gcongr
  have hz : 0 ≤ (i:ℝ)/T := by positivity
  have hl := abs_le.mp ((hs p).mp hp)
  have hlo : 9*T/10 ≤ log p.val := by linarith [hl.1]
  have hhi : log p.val ≤ (-1/2+3*δ)*T + 3*T/2 := by
    linarith [hl.2, mul_pos hd ht]
  refine ⟨?_,?_,?_⟩
  · have h2 : (2:ℝ) < p.val := by linarith [log_le_sub_one_of_pos hpp]
    exact (show 2 < p.val by exact_mod_cast h2).ne'
  · have hh := exp_monotone hlo
    rw [exp_log hpp] at hh
    exact_mod_cast (length_bound hT).trans_le (pow_le_pow_left₀ (exp_pos _).le hh 2)
  · have he := exp_monotone hhi
    rw [exp_log hpp, exp_add] at he
    rw [div_le_iff₀ (by exact_mod_cast length_pos T : (0:ℝ) < length T)]
    calc
      _ ≤ tolerance δ T * exp (3*T/2) := he
      _ = tolerance δ T / 8 * (8 * exp (3*T/2)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Nat.le_ceil _) (by unfold tolerance; positivity)

variable (K : Type) [Field K] [NumberField K]

def coeff (δ T : ℝ) (i : ℕ) (p : Nat.Primes) : ℝ :=
  kernel (Module.finrank ℚ K) δ T i p *
    (1 - theta * (if Split K p then 1 else 0))

def mass (δ T : ℝ) (i : ℕ) (P : Finset Nat.Primes) : ℝ :=
  ∑ p ∈ P, weight K p * gaussian (δ^2/10^12*T) (log p.val - (T - (i:ℝ)/T))

theorem coeff_nonneg (δ T : ℝ) (i : ℕ) (p : Nat.Primes) :
    0 ≤ coeff K δ T i p := by
  have h : 0 < 1 - theta / Module.finrank ℚ K := by
    have := LiuDifference.positive K
    unfold LiuDifference.scale at this
    linarith
  have hp : (1:ℝ) ≤ p.val := by exact_mod_cast p.property.one_lt.le
  have hp' := log_nonneg hp
  apply mul_nonneg
  · unfold kernel gaussian
    positivity
  · split <;> linarith [LiuDifference.theta_range.2]

theorem mass_eq (δ T : ℝ) (i : ℕ) (P : Finset Nat.Primes) :
    mass K δ T i P = ∑ p ∈ P, coeff K δ T i p * density p := by
  apply sum_congr rfl
  intro p _
  unfold weight coeff kernel density
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

theorem paint_eq (D : ℕ) (δ T : ℝ) (i : ℕ) (P : Finset Nat.Primes)
    (hD : ∀ p ∈ P, Split K p ↔ p.val ∣ D)
    (n : ℕ) (hn : ∀ p ∈ P, 2*n < p.val^2) :
    paintRow (Module.finrank ℚ K) D δ T i P n = row dottieHeight P (coeff K δ T i) n := by
  unfold paintRow row
  apply sum_congr rfl
  intro p hp
  simp only [coeff, gcd_carry D n p (hn p hp), ← hD p hp]
  split <;> push_cast <;> ring

def meanRow (d D : ℕ) (δ T : ℝ) (i : ℕ) (P : Finset Nat.Primes) (n : ℕ) : ℝ :=
  box (length T) (paintRow d D δ T i P) n

theorem estimate {δ T : ℝ} (hd : 0 < δ) (hδ : δ ≤ 1/16) (hT : 128 ≤ T)
    {i : ℕ} (hi : (i:ℝ)/T ≤ δ*T) {P : Finset Nat.Primes} (hs : support δ T i P)
    {D : ℕ} (hD : ∀ p ∈ P, Split K p ↔ p.val ∣ D)
    {n : ℕ} (hn : n ≤ length T) :
    |meanRow (Module.finrank ℚ K) D δ T i P n - mass K δ T i P| ≤
      tolerance δ T / 2 * mass K δ T i P := by
  have hw := window hd hδ hT hi hs
  have hh (p : Nat.Primes) (hp : p ∈ P) :
      p.val ≠ 2 ∧ 2*(n+1*length T) < p.val^2 := by
    obtain ⟨ho,hb,_⟩ := hw p hp
    exact ⟨ho,by omega⟩
  have he : meanRow (Module.finrank ℚ K) D δ T i P n =
      avg (length T) (row dottieHeight P (coeff K δ T i)) 1 n := by
    change avg (length T) (paintRow _ _ _ _ _ _) 1 n = _
    apply avg_congr
    intro j _ hj
    apply paint_eq K _ _ _ _ _ hD
    intro p hp
    exact (Nat.mul_le_mul_left 2 hj).trans_lt (hh p hp).2
  rw [he,mass_eq]
  apply (row_error dottie_pos.ne' (length_pos T) 1 n P _ hh).trans
  rw [mul_sum]
  apply sum_le_sum
  intro p hp
  have hc := coeff_nonneg K δ T i p
  rw [abs_of_nonneg hc, pow_one, mul_left_comm (tolerance δ T / 2)]
  apply mul_le_mul_of_nonneg_left _ hc
  calc
    _ ≤ tolerance δ T / 8 := (hw p hp).2.2
    _ = tolerance δ T / 2 * (1/4) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (density_bounds p).1 (by unfold tolerance; positivity)

def inflate (C : ℝ) : ℝ := 1 + 2 * max C 0

theorem transfer {A R E C : ℝ} (he : 0 < E) (hu : E ≤ 1)
    (h : |R - A| ≤ E / 2 * A) :
    (R ≤ 1/2 + C*E → A ≤ 1/2 + inflate C * E) ∧
    (A ≤ 1/2 + C*E → R ≤ 1/2 + inflate C * E) := by
  have hc := mul_le_mul_of_nonneg_right (le_max_left C 0) he.le
  have hp := mul_nonneg (le_max_right C 0) he.le
  have ha : E/2 * A ≤ E/4 + max (A-1/2) 0 / 2 := by
    rcases le_total (A-1/2) 0 with h1|h1
    · rw [max_eq_right h1]
      nlinarith [mul_nonpos_of_nonneg_of_nonpos he.le h1]
    · rw [max_eq_left h1]
      nlinarith [mul_le_mul_of_nonneg_right hu h1]
  obtain ⟨hl,hr⟩ := abs_le.mp h
  unfold inflate
  rcases le_total (A-1/2) 0 with h1|h1
  · rw [max_eq_right h1] at ha
    constructor <;> intro hb <;> linarith
  · rw [max_eq_left h1] at ha
    constructor <;> intro hb <;> linarith

theorem compare {δ T C : ℝ} (hd : 0 < δ) (hδ : δ ≤ 1/16) (hT : 128 ≤ T)
    {i : ℕ} (hi : (i:ℝ)/T ≤ δ*T) {P : Finset Nat.Primes} (hs : support δ T i P)
    {D : ℕ} (hD : ∀ p ∈ P, Split K p ↔ p.val ∣ D)
    {n : ℕ} (hn : n ≤ length T) :
    (meanRow (Module.finrank ℚ K) D δ T i P n ≤ 1/2 + C*tolerance δ T →
      mass K δ T i P ≤ 1/2 + inflate C*tolerance δ T) ∧
    (mass K δ T i P ≤ 1/2 + C*tolerance δ T →
      meanRow (Module.finrank ℚ K) D δ T i P n ≤ 1/2 + inflate C*tolerance δ T) := by
  have ht := tolerance_bounds hδ (show 0 ≤ T by linarith)
  exact transfer ht.1 ht.2 (estimate K hd hδ hT hi hs hD hn)

/-- A finite selector constructed from the splitting predicate itself.
It is used only to prove the converse direction. -/
def selector (T : ℝ) : ℕ :=
  ∏ m ∈ (range (length T)).filter (fun m => ∃ p : Nat.Primes, p.val = m ∧ Split K p), m

omit [NumberField K] in
theorem selector_spec {δ T : ℝ} (hd : 0 < δ) (hδ : δ ≤ 1/16) (hT : 128 ≤ T)
    {i : ℕ} (hi : (i:ℝ)/T ≤ δ*T) {P : Finset Nat.Primes} (hs : support δ T i P)
    (p : Nat.Primes) (hp : p ∈ P) : Split K p ↔ p.val ∣ selector K T := by
  have hb := (window hd hδ hT hi hs p hp).2.2
  have hlt : p.val < length T := by
    have he := (tolerance_bounds hδ (show 0 ≤ T by linarith)).2
    have hh : (p.val:ℝ)/length T < 1 := by linarith
    rw [div_lt_one (by exact_mod_cast length_pos T : (0:ℝ) < length T)] at hh
    exact_mod_cast hh
  rw [selector,p.property.prime.dvd_finsetProd_iff]
  constructor
  · intro h
    exact ⟨p.val,mem_filter.mpr ⟨mem_range.mpr hlt,p,rfl,h⟩,dvd_refl _⟩
  · rintro ⟨m,hm,hdiv⟩
    obtain ⟨_,q,rfl,hq⟩ := mem_filter.mp hm
    have e : q = p := Subtype.ext ((q.property.dvd_iff_eq p.property.ne_one).mp hdiv)
    exact e ▸ hq

/-- One D for all shifts. The starting cut can be chosen separately for each shift. -/
def Test : Prop :=
  ∃ᶠ δ : ℝ in 𝓝[>] (0 : ℝ), ∃ C : ℝ, ∃ᶠ T : ℝ in atTop,
    ∃ D : ℕ, ∀ i : ℕ, (i:ℝ)/T ≤ δ*T →
    ∃ P : Finset Nat.Primes, support δ T i P ∧
      (∀ p ∈ P, Split K p ↔ p.val ∣ D) ∧
      ∃ n ≤ length T, meanRow (Module.finrank ℚ K) D δ T i P n ≤
        1/2 + C * tolerance δ T

theorem iff_test : Test K ↔ LiuPrime.Test K := by
  have hsmall : ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ), 0 < δ ∧ δ < 1/16 :=
    Ioo_mem_nhdsGT (by norm_num : (0:ℝ) < 1/16)
  constructor
  · intro h
    apply (h.and_eventually hsmall).mono
    rintro δ ⟨⟨C,hC⟩,hd,hδ⟩
    refine ⟨inflate C, (hC.and_eventually (eventually_ge_atTop 128)).mono ?_⟩
    rintro T ⟨⟨D,good⟩,hT⟩ i hi
    obtain ⟨P,hs,hD,n,hn,hr⟩ := good i hi
    exact ⟨P,hs,(compare K hd hδ.le hT hi hs hD hn).1 hr⟩
  · intro h
    apply (h.and_eventually hsmall).mono
    rintro δ ⟨⟨C,hC⟩,hd,hδ⟩
    refine ⟨inflate C, (hC.and_eventually (eventually_ge_atTop 128)).mono ?_⟩
    rintro T ⟨good,hT⟩
    refine ⟨selector K T,?_⟩
    intro i hi
    obtain ⟨P,hs,hb⟩ := good i hi
    have hD := selector_spec K hd hδ.le hT hi hs
    exact ⟨P,hs,hD,0,Nat.zero_le _,(compare K hd hδ.le hT hi hs hD (Nat.zero_le _)).2 hb⟩

theorem iff_bound :
    (∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L], Test L) ↔ LiuPrime.Bound := by
  constructor
  · intro h L _ _ _
    exact (iff_test L).mp (h L)
  · intro h L _ _ _
    exact (iff_test L).mpr (h L)

end FieldTarget.LiuAverage
end

#print axioms FieldTarget.LiuAverage.gcd_carry
#print axioms FieldTarget.LiuAverage.window
#print axioms FieldTarget.LiuAverage.mass_eq
#print axioms FieldTarget.LiuAverage.paint_eq
#print axioms FieldTarget.LiuAverage.estimate
#print axioms FieldTarget.LiuAverage.compare
#print axioms FieldTarget.LiuAverage.iff_test
#print axioms FieldTarget.LiuAverage.iff_bound
