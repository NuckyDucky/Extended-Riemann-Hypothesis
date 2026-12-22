import GreenGridStride

/-! A single finite sum, with a fixed progression and integer endpoints. -/
noncomputable section
namespace GreenGrid
open Real Filter FieldTarget GreenTower GreenWordWeight GreenFixedMotion GreenFieldEnergy
open ArtinPrimitiveRootsConjecture

def Often (L : Type) [Field L] [NumberField L] (r : ℕ) : Prop :=
  ∀ N : ℕ, ∃ n ≥ N, price L n (n^r) ≤ 1

def OneSum (L : Type) [Field L] [NumberField L] : Prop :=
  ∀ r : ℕ, 2 ≤ r → Often L r

variable {F : Type} [Field F] [NumberField F] [IsGalois ℚ F]

theorem endpoint {n r : ℕ} (hn : 0 < n) (hr : 2 ≤ r) :
    n ≤ n^r ∧ log ((n^r:ℕ):ℝ) = (1+((r:ℝ)-1))*log n := by
  refine ⟨?_,?_⟩
  · simpa using (Nat.pow_le_pow_right hn (show 1 ≤ r by omega))
  · rw [Nat.cast_pow,Real.log_pow]
    ring

omit [IsGalois ℚ F] in
theorem passes {r : ℕ} (hr : 2 ≤ r) (p : Often F r) {k : ℝ} (hk : 1 < k) :
    RouteA.passes F k ((r:ℝ)-1) := by
  intro t
  have ht : Tendsto (fun n : ℕ => log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlarge : ∀ᶠ n : ℕ in atTop, 12 * rate F ≤ root n := by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop ((12 * rate F)^2))] with n hn
    exact Real.le_sqrt_of_sq_le hn
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    ((ht.eventually (eventually_ge_atTop (max t (1/(k-1))))).and
      (hlarge.and (eventually_ge_atTop (1:ℕ))))
  obtain ⟨n,hn,hp⟩ := p N
  obtain ⟨hl,hR,hn'⟩ := hN n hn
  obtain ⟨ht',he⟩ := max_le_iff.mp hl
  have hn0 : 0 < (n:ℝ) := Nat.cast_pos.mpr hn'
  obtain ⟨hm,hm'⟩ := endpoint hn' hr
  have hh := (abs_le.mp (sample_error F hn' hm)).1
  rw [hm'] at hh
  have hr' : 12 * rate F / root n ≤ 1 := div_le_one_of_le₀ hR (root_pos hn').le
  have hpos : pos (centeredSplitPrimeCellScore F) (log n) ((1+((r:ℝ)-1))*log n) /
      n ≤ 2 := by linarith only [hh,hp,hr']
  have hk' : 2 ≤ exp ((k-1)*log n) := by
    have hx := (div_le_iff₀ (by linarith : 0 < k-1)).mp he
    linarith only [hx,add_one_le_exp ((k-1)*log n)]
  refine ⟨log n,ht',log_natCast_nonneg _,(GreenFieldPulse.test F _ _ (exp_pos _)).mp ?_⟩
  refine ((div_le_iff₀ hn0).mp hpos).trans
    ((mul_le_mul_of_nonneg_right hk' hn0.le).trans_eq ?_)
  calc
    _ = exp ((k-1)*log n) * exp (log n) := by rw [Real.exp_log hn0]
    _ = _ := by rw [← exp_add]; ring_nf

theorem price_ceiling {r : ℕ} (hr : 2 ≤ r) (p : Often F r)
    {Z : ℂ → ℂ} (hZ : IsDedekindZeta F Z) {w : ℂ} (h1 : w.re < 1) (hz : Z w = 0) :
    w.re ≤ 1/2 + 1/(r:ℝ) := by
  have hr' : (2:ℝ) ≤ r := by exact_mod_cast hr
  have hpos : 0 < (r:ℝ) := by linarith
  by_contra! hbad
  have hh : 1 < (w.re-1/2)*(r:ℝ) := (div_lt_iff₀ hpos).mp (by linarith)
  obtain ⟨k,hk,hk'⟩ := exists_between hh
  have h := RouteA.zero_bound F hZ h1 hz (by linarith : 0 < k)
    (by linarith : 0 < (r:ℝ)-1) (passes hr p hk)
  rw [show (1:ℝ)+(r-1) = r by ring] at h
  linarith only [h,(div_lt_iff₀ hpos).mpr hk']

theorem one_sum_rh (p : OneSum F) : DedekindZetaRH F := by
  by_contra bad
  obtain ⟨Z,hZ,w,hw,h1,hz⟩ := GreenTower.right bad
  have ha : 0 < w.re-1/2 := by linarith
  obtain ⟨r,hr⟩ := exists_nat_gt (max 2 (1/(w.re-1/2)))
  obtain ⟨hr,hl⟩ := max_lt_iff.mp hr
  have hr' : 2 ≤ r := by exact_mod_cast hr.le
  have hh := price_ceiling hr' (p r hr') hZ h1 hz
  have hx := (div_lt_iff₀ ha).mp hl
  have hd := (div_lt_iff₀ (by linarith : 0 < (r:ℝ))).mpr
    (show 1 < (w.re-1/2)*r by linarith)
  linarith

theorem one_sum_erh
    (p : ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L],
      (∃ ζ : L, IsPrimitiveRoot ζ 12) → (Discriminant23GaloisField →ₐ[ℚ] L) → OneSum L)
    (M : Type*) [Field M] [NumberField M] : DedekindZetaRH M :=
  allRH_of_twelfth_root_sextic_overfield_RH
    (fun L _ _ _ hz hi => one_sum_rh (p L hz hi)) M

theorem late_price (h : DedekindZetaRH F) {r : ℕ} (hr : 2 ≤ r) :
    ∀ᶠ n : ℕ in atTop, price F n (n^r) ≤ (1+12*rate F) / root n := by
  have hr' : (2:ℝ) ≤ r := by exact_mod_cast hr
  have hl := (GreenFieldWindows.late_iff F).mpr h (1/2) ((r:ℝ)-1) (by norm_num) (by linarith)
  have ht : Tendsto (fun n : ℕ => log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually hl,eventually_ge_atTop (1:ℕ)] with n hp hn
  obtain ⟨hm,hm'⟩ := endpoint hn hr
  have hh := (abs_le.mp (sample_error F hn hm)).2
  rw [hm'] at hh
  have he := (GreenFieldPulse.test F _ _ (exp_pos _)).mpr hp
  have hn0 : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  rw [show (1:ℝ)/2*log n = log n/2 by ring,Real.exp_half,Real.exp_log hn0] at he
  have he' := div_le_div_of_nonneg_right he hn0.le
  have eq : Real.sqrt n / n = 1 / root n := by
    rw [root,div_eq_div_iff hn0.ne' (Real.sqrt_pos.mpr hn0).ne',← sq,Real.sq_sqrt hn0.le,one_mul]
  rw [eq] at he'
  rw [add_div]
  linarith only [hh,he']

theorem one_sum_iff : OneSum F ↔ DedekindZetaRH F := by
  refine ⟨one_sum_rh,fun h r hr N => ?_⟩
  obtain ⟨n,hp,hn,hl⟩ := ((late_price h hr).and
    ((eventually_ge_atTop N).and (tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop ((1+12*rate F)^2))))).exists
  exact ⟨n,hn,hp.trans (div_le_one_of_le₀ (Real.le_sqrt_of_sq_le hl) (Real.sqrt_nonneg _))⟩

#print axioms endpoint
#print axioms passes
#print axioms price_ceiling
#print axioms one_sum_rh
#print axioms one_sum_erh
#print axioms late_price
#print axioms one_sum_iff
end GreenGrid
