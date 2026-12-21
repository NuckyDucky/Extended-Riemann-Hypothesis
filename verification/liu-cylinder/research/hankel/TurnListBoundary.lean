import TurnLink

/-!
A regression for the list quantifiers in TurnLimits.
The short- and long-list estimates adapt the adversarial ListChallenge.
The example is a real kernel. It makes no claim about a Frobenius sequence.
-/

open FieldTarget.CylinderThesis.TurnLists Finset
noncomputable section
namespace FieldTarget.CylinderThesis.ListBoundary
variable {I τ : Type} [Fintype I] {F : Kernel τ}

/-- A uniform upper bound for each entry gives a cost proportional to list length. -/
theorem short (g : I → τ) (s b : I → ℝ) {c u : ℝ} (hu : 0 ≤ u)
    (hb : ∀ i, 0 ≤ b i) (diag : ∀ a, F a a 0 = -2*c)
    (ub : ∀ a d x, F a d x ≤ u) :
    pairSum F g s b ≤ (((Fintype.card I : ℝ)-1)*u/2-c) * ∑ i, (b i)^2 := by
  classical
  have bound (i j : I) :
      b i*b j/2 * F (g i) (g j) (s j - s i) ≤
        u/4 * (b i^2 + b j^2) - (if i=j then (c+u/2) * b i^2 else 0) := by
    by_cases h : i=j
    · subst j
      rw [ite_eq_left rfl, sub_self, diag]
      exact le_of_eq (by ring)
    rw [ite_eq_right h]
    have pos := mul_le_mul_of_nonneg_left (ub (g i) (g j) (s j - s i))
      (div_nonneg (mul_nonneg (hb i) (hb j)) (by norm_num : (0:ℝ) ≤ 2))
    nlinarith [mul_nonneg hu (sq_nonneg (b i - b j))]
  unfold pairSum
  refine le_trans (sum_le_sum fun i _ => sum_le_sum fun j _ => bound i j) ?_
  simp only [sum_sub_distrib, ← mul_sum, sum_add_distrib, sum_const, card_univ,
    nsmul_eq_mul, sum_ite_eq, mem_univ, ite_true]
  exact le_of_eq (by ring)

theorem large_lists (a : τ) (s : I → ℝ) {c d : ℝ}
    (diag : F a a 0 = -2*c)
    (apart : ∀ i j, i ≠ j → d ≤ F a a (s j - s i)) :
    (Fintype.card I : ℝ) * (((Fintype.card I : ℝ)-1)*d/2-c) ≤
      pairSum F (fun _ => a) s (fun _ => 1) := by
  classical
  have bound (i j : I) : d/2 - (if i=j then c+d/2 else 0) ≤
      1*1/2 * F a a (s j - s i) := by
    by_cases h : i=j
    · subst j
      rw [ite_eq_left rfl, sub_self, diag]
      linarith
    rw [ite_eq_right h]
    linarith [apart i j h]
  unfold pairSum
  refine le_trans ?_ (sum_le_sum fun i _ => sum_le_sum fun j _ => bound i j)
  simp only [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, sum_ite_eq,
    mem_univ, ite_true]
  exact le_of_eq (by ring)

def starts (n : ℕ) : Fin n → ℝ := fun i => 40 * (i.val : ℝ)

theorem fits_starts (a : τ) {β : ℝ} (hb : β ≤ 1/10) (n : ℕ) :
    fits β (40*n) (fun _ : Fin n => a) (starts n) (fun _ => 1) := by
  refine ⟨fun _ => zero_le_one, ?_, ?_⟩
  · intro i
    have hi : (i.val : ℝ) + 1 ≤ n := by exact_mod_cast i.isLt
    dsimp [starts]
    constructor
    · positivity
    · linarith
  · intro i j hij _ _ _
    have ne : i.val ≠ j.val := fun e => hij (Fin.ext e)
    dsimp [starts]
    rcases lt_or_gt_of_ne ne with lt|gt
    · have he : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast (show i.val + 1 ≤ j.val by omega)
      linarith [neg_le_abs (40*(i.val : ℝ) - 40*(j.val : ℝ))]
    · have he : (j.val : ℝ) + 1 ≤ i.val := by exact_mod_cast (show j.val + 1 ≤ i.val by omega)
      linarith [le_abs_self (40*(i.val : ℝ) - 40*(j.val : ℝ))]

/-- Only the differences of lattice starts need to have positive scores. -/
def coherent (F : Kernel τ) (a : τ) (d : ℝ) : Prop :=
  ∀ i j : ℕ, i ≠ j → d ≤ F a a (40 * (j : ℝ) - 40 * (i : ℝ))

theorem lattice_lower (a : τ) {c d : ℝ} (diag : F a a 0 = -2*c)
    (far : coherent F a d) (n : ℕ) :
    (n : ℝ) * (((n : ℝ)-1)*d/2-c) ≤ pairSum F (fun _ => a) (starts n) (fun _ => 1) := by
  simpa only [Fintype.card_fin] using large_lists a (starts n) diag (d:=d)
    (fun i j h => far i.val j.val (fun e => h (Fin.ext e)))

theorem obstruction (a : τ) {β c d : ℝ} (hb : β ≤ 1/10) (hd : 0 < d)
    (diag : F a a 0 = -2*c) (far : coherent F a d) :
    ¬ Sublinear F β := by
  intro h
  obtain ⟨T,hT⟩ := h (d/160) (by positivity)
  obtain ⟨n, hn⟩ := exists_nat_gt (max T (max 0 ((4*c+2*d)/d)))
  obtain ⟨ht,hn'⟩ := max_lt_iff.mp hn
  obtain ⟨hn0, hc⟩ := max_lt_iff.mp hn'
  have big := (div_lt_iff₀ hd).mp hc
  have both := (lattice_lower a diag far n).trans (hT (40*n) (by linarith) _ _ _ _ (fits_starts a hb n))
  simp only [one_pow, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at both
  nlinarith [mul_lt_mul_of_pos_left big hn0]

def ShortMargin (F : Kernel τ) (c : ℝ) : Prop :=
  ∀ (I : Type) [Fintype I] (g : I → τ) (s b : I → ℝ),
    Fintype.card I ≤ 201 → (∀ i, 0 ≤ b i) →
      pairSum F g s b ≤ -(9*c/10000) * ∑ i, b i ^ 2

theorem lattice_positive {c d : ℝ} {n : ℕ} (a : τ) (diag : F a a 0 = -2*c)
    (far : coherent F a d) (hp : (0:ℝ) < n * (((n : ℝ)-1)*d/2-c)) :
    0 < pairSum F (fun _ => a) (starts n) (fun _ => 1) :=
  hp.trans_le (lattice_lower a diag far n)

set_option maxRecDepth 4096 in
theorem threshold {β c : ℝ} (a : τ) (hb : β ≤ 1/10) (hc : 0 < c)
    (diag : ∀ a, F a a 0 = -2*c) (ub : ∀ a d x, F a d x ≤ 9991*c/1000000)
    (far : coherent F a (997*c/100000)) :
    ShortMargin F c ∧
      (fits β (40*202) (fun _ : Fin 202 => a) (starts 202) (fun _ => 1) ∧
       0 < pairSum F (fun _ => a) (starts 202) (fun _ => 1)) ∧
      ¬ Sublinear F β := by
  refine ⟨?_, ⟨?_, ?_⟩, obstruction a hb (by positivity) (diag a) far⟩
  · intro J _ g s b hn h
    refine (short g s b (by positivity) h diag ub).trans ?_
    apply mul_le_mul_of_nonneg_right _ (sum_nonneg fun _ _ => sq_nonneg _)
    have hcard : (Fintype.card J : ℝ) ≤ 201 := by exact_mod_cast hn
    nlinarith
  · simpa only [Nat.cast_ofNat] using fits_starts a hb 202
  · have hp : (0:ℝ) < (202 : ℕ) * ((((202 : ℕ) : ℝ)-1)*(997*c/100000)/2-c) := by
      norm_num
      linarith
    exact lattice_positive (n:=202) (F:=F) (c:=c) (d:=997*c/100000) a (diag a) far hp

/-- A fully explicit example for the abstract predicate. -/
def wave (c : ℝ) : Kernel Unit := fun _ _ x =>
  if x = 0 then -2*c else (499*c/50000) * Real.cos (x/40 * (2*Real.pi))

theorem wave_example {β c : ℝ} (hb : β ≤ 1/10) (hc : 0 < c) :
    Symmetric (wave c) ∧ ShortMargin (wave c) c ∧
      (fits β (40*202) (fun _ : Fin 202 => ()) (starts 202) (fun _ => 1) ∧
       0 < pairSum (wave c) (fun _ => ()) (starts 202) (fun _ => 1)) ∧
      ¬ Sublinear (wave c) β := by
  refine ⟨?_, threshold () hb hc ?_ ?_ ?_⟩
  · intro _ _ x
    simp [wave, neg_div, neg_mul]
  · intro a
    simp [wave]
  · intro a d x
    unfold wave
    split
    · linarith
    · nlinarith [Real.cos_le_one (x/40 * (2*Real.pi))]
  · intro i j hij
    have neq : (j : ℝ) ≠ (i : ℝ) := by exact_mod_cast Ne.symm hij
    have hx : 40*(j : ℝ)-40*(i : ℝ) ≠ 0 := by intro h; apply neq; linarith
    unfold wave
    rw [ite_eq_right hx, show (40*(j : ℝ)-40*(i : ℝ))/40 * (2*Real.pi) =
      ((j : ℤ) - (i : ℤ) : ℤ) * (2*Real.pi) by push_cast; ring, Real.cos_int_mul_two_pi]
    linarith

/-- For a field kernel meeting the lattice lower bound, the signed-list
    premise of the transfer must fail too. -/
theorem signed_obstruction [Fintype τ] {w : TurnPulse.Weights τ} {β c d : ℝ}
    (a : τ) (h0 : 0 < β) (hb : β ≤ 1/10) (hd : 0 < d)
    (hw : TurnPulse.Exchange w) (density : TurnPulse.Density w β c)
    (diag : TurnPulse.field w β c a a 0 = -2*c)
    (far : coherent (TurnPulse.field w β c) a d) :
    ¬ Sublinear (TurnPulse.signed w β) β :=
  fun h => obstruction a hb hd diag far (TurnPulse.sublinear h0 hb hw density h)

/- A negative frequency contribution changes every finite score by a sum
of negative squares. Zero-height padding is allowed throughout. -/
variable {κ : Type} [Fintype κ]

theorem gram_sum (b : I → ℝ) (v : I → κ → ℝ) :
    (∑ i, ∑ j, b i*b j/2*(∑ k, v i k*v j k)) =
      (∑ k, (∑ i, b i * v i k)^2) / 2 := by
  simp_rw [mul_sum, sq, sum_mul, mul_sum]
  rw [sum_div]
  calc
    _ = ∑ k, ∑ i, ∑ j, b i * b j / 2 * (v i k * v j k) := by
      simp_rw [show ∀ i : I, (∑ j, ∑ k, b i * b j / 2 * (v i k * v j k)) =
          ∑ k, ∑ j, b i * b j / 2 * (v i k * v j k) from fun i => sum_comm]
      rw [sum_comm]
    _ = _ := by
      simp_rw [sum_div]
      refine sum_congr rfl fun k _ => sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      ring

theorem subtract_squares (R : Kernel τ) (g : I → τ) (s b : I → ℝ) (v : I → κ → ℝ)
    (h : ∀ i j, F (g i) (g j) (s j-s i) =
      R (g i) (g j) (s j-s i) - ∑ k, v i k * v j k) :
    pairSum F g s b =
      pairSum R g s b - (∑ k, (∑ i, b i * v i k)^2) / 2 := by
  classical
  unfold pairSum
  simp only [h, mul_sub, sum_sub_distrib]
  congr 1
  exact gram_sum b v

/-- The cosine at a difference of phases supplies two real coordinates. -/
theorem phase (x y a b : ℝ) :
    a*b*Real.cos (y-x) =
      (a*Real.cos x)*(b*Real.cos y) + (a*Real.sin x)*(b*Real.sin y) := by
  rw [Real.cos_sub]
  ring

/-- A symmetric nonnegative majorant for the *active* pairs is enough.
    It is free to vanish on every row and column of a padding entry. -/
theorem row_estimate (R : Kernel τ) (g : I → τ) (s b : I → ℝ)
    (A : I → I → ℝ) {B : ℝ} (hb : ∀ i, 0 ≤ b i)
    (ha : ∀ i j, 0 ≤ A i j) (sym : ∀ i j, A i j = A j i)
    (h : ∀ i j, b i ≠ 0 → b j ≠ 0 → R (g i) (g j) (s j-s i) ≤ A i j)
    (rows : ∀ i, (∑ j, A i j) ≤ B) :
    pairSum R g s b ≤ B/2 * ∑ i, (b i)^2 := by
  have point (i j : I) :
      b i*b j/2*R (g i) (g j) (s j-s i) ≤
        b i^2 * A i j /4 + b j^2 * A j i /4 := by
    rw [sym j i]
    by_cases hi : b i = 0
    · rw [hi]
      nlinarith [mul_nonneg (sq_nonneg (b j)) (ha i j)]
    by_cases hj : b j = 0
    · rw [hj]
      nlinarith [mul_nonneg (sq_nonneg (b i)) (ha i j)]
    have pos := mul_le_mul_of_nonneg_left (h i j hi hj)
      (div_nonneg (mul_nonneg (hb i) (hb j)) (by norm_num : (0:ℝ) ≤ 2))
    nlinarith [mul_nonneg (sq_nonneg (b i-b j)) (ha i j)]
  have half : (∑ i, ∑ j, b i^2 * A i j /4) ≤ B/4 * ∑ i, (b i)^2 := by
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [← sum_div, ← mul_sum]
    nlinarith [mul_le_mul_of_nonneg_left (rows i) (sq_nonneg (b i))]
  unfold pairSum
  refine le_trans (sum_le_sum fun i _ => sum_le_sum fun j _ => point i j) ?_
  simp only [sum_add_distrib]
  rw [sum_comm (f:=fun i j => b j^2 * A j i /4)]
  linarith

theorem signed_bound (R : Kernel τ) (g : I → τ) (s b : I → ℝ)
    (A : I → I → ℝ) {B : ℝ} (hb : ∀ i, 0 ≤ b i)
    (ha : ∀ i j, 0 ≤ A i j) (sym : ∀ i j, A i j = A j i)
    (h : ∀ i j, b i ≠ 0 → b j ≠ 0 → R (g i) (g j) (s j-s i) ≤ A i j)
    (rows : ∀ i, (∑ j, A i j) ≤ B) (v : I → κ → ℝ)
    (decomp : ∀ i j, F (g i) (g j) (s j-s i) =
      R (g i) (g j) (s j-s i) - ∑ k, v i k * v j k) :
    pairSum F g s b ≤ B/2 * ∑ i, (b i)^2 := by
  rw [subtract_squares R g s b v decomp]
  exact le_trans (sub_le_self _ (div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (by norm_num)))
    (row_estimate R g s b A hb ha sym h rows)

def band (β x : ℝ) := ⌊|x|/β⌋₊

theorem radial_sum [Fintype τ] {g : I → τ} {s b : I → ℝ} {β T q : ℝ}
    (hβ : 0 < β) (hq : 0 ≤ q) (h1 : q < 1)
    (hf : fits β T g s b) (hp : ∀ i, b i ≠ 0) (i : I) :
    ∑ j, q ^ band β (s j-s i) ≤ 2 * (Fintype.card τ : ℝ)/(1-q) := by
  classical
  let k : I → ℕ := fun j => band β (s j-s i)
  let side : I → Bool := fun j => decide (s i ≤ s j)
  let addr : I → (τ × Bool) × ℕ := fun j => ((g j,side j), k j)
  have inj : Function.Injective addr := by
    intro j l he
    have hgl : g j = g l := congrArg (fun z => z.1.1) he
    have hs : side j = side l := congrArg (fun z => z.1.2) he
    have hk : k j = k l := congrArg Prod.snd he
    have cell (v : I) :
        (k v : ℝ)*β ≤ |s v-s i| ∧ |s v-s i| < ((k v : ℝ)+1)*β :=
      ⟨(le_div_iff₀ hβ).mp (Nat.floor_le (div_nonneg (abs_nonneg _) hβ.le)),
       (div_lt_iff₀ hβ).mp (Nat.lt_floor_add_one _)⟩
    have hj := cell j
    have hl := cell l
    rw [hk] at hj
    have side_eq : s i ≤ s j ↔ s i ≤ s l := by simpa [side] using hs
    by_contra hn
    have dist := hf.2.2 j l hn hgl (hp j) (hp l)
    by_cases hx : s i ≤ s j
    · rw [abs_of_nonneg (sub_nonneg.mpr hx)] at hj
      rw [abs_of_nonneg (sub_nonneg.mpr (side_eq.mp hx))] at hl
      exact (not_le.mpr dist) (abs_le.mpr (by constructor <;> linarith))
    · rw [abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge hx))] at hj
      rw [abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge (mt side_eq.mpr hx)))] at hl
      exact (not_le.mpr dist) (abs_le.mpr (by constructor <;> linarith))
  let N := univ.sup k + 1
  have sub : univ.image addr ⊆ univ ×ˢ range N := by
    intro r hr
    obtain ⟨j,_,rfl⟩ := mem_image.mp hr
    exact mem_product.mpr ⟨mem_univ _,mem_range.mpr (Nat.lt_succ_of_le
      (le_sup (f:=k) (mem_univ j)))⟩
  have ser : ∑ n ∈ range N, q^n ≤ 1/(1-q) := by
    rw [show range N = Ico 0 N by ext n; simp]
    simpa only [pow_zero] using
      (geom_sum_Ico_le_of_lt_one (m:=0) (n:=N) hq h1)
  calc
    _ = ∑ z ∈ univ.image addr, q^z.2 := (sum_image inj.injOn).symm
    _ ≤ ∑ z ∈ univ ×ˢ range N, q^z.2 :=
      sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => by positivity
    _ = ((Fintype.card τ : ℝ)*2)*(∑ n ∈ range N, q^n) := by
      rw [sum_product]
      simp [Fintype.card_prod]
    _ ≤ _ := by
      refine (mul_le_mul_of_nonneg_left ser (by positivity : 0 ≤ (Fintype.card τ : ℝ)*2)).trans ?_
      exact le_of_eq (by ring)

open Filter Topology in
/-- Take the limit only after fixing a finite list. -/
theorem limit_squares {R : Kernel τ}
    (v : ℕ → τ → ℝ → ℝ)
    (series : ∀ a d t u,
      Tendsto (fun n => R a d (u-t) - ∑ k ∈ range n, v k a t * v k d u)
        atTop (𝓝 (F a d (u-t))))
    {J : Type} [Fintype J] (g : J → τ) (s b : J → ℝ) :
    pairSum F g s b ≤ pairSum R g s b := by
  let f := fun n (i j : J) => (b i*b j/2) * (R (g i) (g j) (s j-s i) -
      ∑ k ∈ range n, v k (g i) (s i) * v k (g j) (s j))
  have lim : Tendsto (fun n => ∑ i, ∑ j, f n i j) atTop (𝓝 (pairSum F g s b)) := by
    exact tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
      (series (g i) (g j) (s i) (s j)).const_mul (b i*b j/2)
  refine le_of_tendsto lim (Eventually.of_forall fun n => ?_)
  let z := fun i (k : Fin n) => v k.val (g i) (s i)
  have eq (i j : J) : (∑ k ∈ range n, v k (g i) (s i) * v k (g j) (s j))
        = ∑ k, z i k * z j k := (Fin.sum_univ_eq_sum_range _ n).symm
  dsimp only [f]
  simp_rw [eq, mul_sub, sum_sub_distrib]
  apply sub_le_self
  rw [gram_sum b z]
  exact div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (by norm_num)

/-- The error allowance ε is per ordered pair. The diagonal constant D
    is paid once per site, even when different labels share a start. -/
theorem diagonal_error {R : Kernel τ} {β T D ε : ℝ} (D0 : 0 ≤ D) (ε0 : 0 ≤ ε)
    (diag : ∀ a, R a a 0 ≤ 2*D+ε)
    (away : ∀ a d x, (a ≠ d ∨ β < |x|) → R a d x ≤ ε)
    (g : I → τ) (s b : I → ℝ) (hf : fits β T g s b) :
    pairSum R g s b ≤ (D + (Fintype.card I : ℝ)*ε/2) * ∑ i, b i ^ 2 := by
  classical
  let A := fun i j : I => ε + if i = j then 2*D else 0
  have ha (i j : I) : 0 ≤ A i j := by
    dsimp [A]
    split <;> positivity
  have hs (i j : I) : A i j = A j i := by
    simp only [A, eq_comm]
  have h (i j : I) (hi : b i ≠ 0) (hj : b j ≠ 0) : R (g i) (g j) (s j-s i) ≤ A i j := by
    by_cases he : i = j
    · subst j
      simpa only [A, sub_self, ite_true, add_comm] using diag (g i)
    simp only [A, ite_eq_right he, add_zero]
    apply away
    by_cases hg : g i = g j
    · exact Or.inr (hf.2.2 j i (Ne.symm he) hg.symm hj hi)
    · exact Or.inl hg
  have rows (i : I) : ∑ j, A i j ≤ 2 * (D + (Fintype.card I : ℝ)*ε/2) := by
    simp only [A, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, sum_ite_eq,
      mem_univ, ite_true]
    exact le_of_eq (by ring)
  simpa only [mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    using row_estimate R g s b A hf.1 ha hs h rows

open Filter Topology in
/-- Same-label intervals are disjoint. For different labels the off-diagonal
    hypothesis includes zero separation. -/
theorem diagonal_cap {R : Kernel τ} {β D : ℝ} (D0 : 0 ≤ D)
    (diag : ∀ a, R a a 0 ≤ 2*D)
    (away : ∀ a d x, (a ≠ d ∨ β < |x|) → R a d x ≤ 0)
    (v : ℕ → τ → ℝ → ℝ)
    (series : ∀ a d t u,
      Tendsto (fun n => R a d (u-t) - ∑ k ∈ range n, v k a t * v k d u)
        atTop (𝓝 (F a d (u-t)))) (T : ℝ) :
    Cap F β T D := by
  intro J _ g s b hf
  refine (limit_squares v series g s b).trans ?_
  simpa only [mul_zero, zero_div, add_zero] using
    diagonal_error (ε:=0) D0 le_rfl (by simpa only [add_zero]) away g s b hf

open Filter Topology in
/-- The whole list bound with a geometric remainder and a pointwise limit
    of negative sums of squares. No convergence uniform in the list is required. -/
theorem geometric_cap [Fintype τ] {R : Kernel τ} {β q C : ℝ} (hβ : 0 < β)
    (hq : 0 ≤ q) (h1 : q < 1) (hc : 0 ≤ C)
    (hr : ∀ a d x, R a d x ≤ C*q^band β x)
    (v : ℕ → τ → ℝ → ℝ)
    (series : ∀ a d t u,
      Tendsto (fun n => R a d (u-t) - ∑ k ∈ range n, v k a t * v k d u)
        atTop (𝓝 (F a d (u-t)))) (T : ℝ) :
    Cap F β T (C * Fintype.card τ / (1-q)) := by
  refine of_positive ?_
  intro J _ g s b hf hp
  let A := fun i j => C*q^band β (s j-s i)
  have sym : ∀ i j, A i j = A j i := by
    intro i j
    simp only [A,band,abs_sub_comm (s j) (s i)]
  have rows (i : J) : ∑ j, A i j ≤ C*(2 * (Fintype.card τ : ℝ)/(1-q)) := by
    dsimp [A]
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (radial_sum hβ hq h1 hf hp i) hc
  have base := row_estimate R g s b A hf.1 (fun i j => by dsimp [A]; positivity)
      sym (fun i j _ _ => hr _ _ _) rows
  rw [show C*(2 * (Fintype.card τ : ℝ)/(1-q))/2 = C * Fintype.card τ / (1-q) by ring] at base
  exact (limit_squares v series g s b).trans base

#print axioms short
#print axioms large_lists
#print axioms fits_starts
#print axioms lattice_lower
#print axioms obstruction
#print axioms lattice_positive
#print axioms threshold
#print axioms wave_example
#print axioms signed_obstruction
#print axioms gram_sum
#print axioms subtract_squares
#print axioms phase
#print axioms row_estimate
#print axioms signed_bound
#print axioms radial_sum
#print axioms limit_squares
#print axioms diagonal_error
#print axioms diagonal_cap
#print axioms geometric_cap

end FieldTarget.CylinderThesis.ListBoundary
