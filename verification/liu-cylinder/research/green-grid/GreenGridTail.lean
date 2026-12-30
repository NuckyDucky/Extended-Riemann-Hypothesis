import GreenGridHead

/-! Only the progression from the square onwards needs an arithmetic
bound. The bound may depend on the field and the integer endpoint power. -/
noncomputable section
namespace GreenGrid
open Real Filter FieldTarget GreenTower GreenWordWeight GreenFixedMotion GreenFieldEnergy
open ArtinPrimitiveRootsConjecture Finset

def tail (L : Type) [Field L] [NumberField L] (n r : ℕ) :=
  ∑ i ∈ (Ico (n^2) (n^r)).filter (fun i => i%n = 0),
    width i * max (centeredSplitPrimeCellScore L i) 0

def BoundedTail (L : Type) [Field L] [NumberField L] (r : ℕ) (C : ℝ) : Prop :=
  ∀ N : ℕ, ∃ n ≥ N, tail L n r ≤ C

def TailBudget (L : Type) [Field L] [NumberField L] : Prop :=
  ∀ r : ℕ, 3 ≤ r → ∃ C : ℝ, BoundedTail L r C

theorem split_at_square (L : Type) [Field L] [NumberField L] {n r : ℕ}
    (hn : 0 < n) (hr : 2 ≤ r) : price L n (n^r) = price L n (n^2) + tail L n r := by
  simp only [price,tail,sum_filter]
  exact (sum_Ico_consecutive _ (show n ≤ n^2 by simpa using Nat.pow_le_pow_right hn (by decide : 1 ≤ 2)) (Nat.pow_le_pow_right hn hr)).symm

variable {F : Type} [Field F] [NumberField F] [IsGalois ℚ F]

omit [IsGalois ℚ F] in
theorem tail_passes {r : ℕ} (hr : 3 ≤ r) {C : ℝ} (p : BoundedTail F r C) {k : ℝ} (hk : 1 < k) :
    RouteA.passes F k ((r:ℝ)-1) := by
  intro t
  have ht : Tendsto (fun n : ℕ => log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlarge : ∀ᶠ n : ℕ in atTop, 12 * rate F ≤ root n := by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop ((12 * rate F)^2))] with n hn
    exact Real.le_sqrt_of_sq_le hn
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    ((ht.eventually (eventually_ge_atTop (max t ((C+1)/(k-1))))).and
      (hlarge.and (eventually_ge_atTop (1:ℕ))))
  obtain ⟨n,hn,hp⟩ := p N
  obtain ⟨hl,hR,hn'⟩ := hN n hn
  obtain ⟨ht',he⟩ := max_le_iff.mp hl
  have hn0 : 0 < (n:ℝ) := Nat.cast_pos.mpr hn'
  obtain ⟨hm,hm'⟩ := endpoint hn' (by omega : 2 ≤ r)
  have hh := (abs_le.mp (sample_error F hn' hm)).1
  rw [hm'] at hh
  have hr' : 12 * rate F / root n ≤ 1 := div_le_one_of_le₀ hR (root_pos hn').le
  have hprice : price F n (n^r) ≤ 1+C := by
    rw [split_at_square F hn' (by omega : 2 ≤ r)]
    exact add_le_add (head F hn') hp
  have hpos : pos (centeredSplitPrimeCellScore F) (log n) ((1+((r:ℝ)-1))*log n) /
      n ≤ C+2 := by linarith only [hh,hprice,hr']
  have hk' : C+2 ≤ exp ((k-1)*log n) := by
    have hx := (div_le_iff₀ (by linarith : 0 < k-1)).mp he
    linarith only [hx,add_one_le_exp ((k-1)*log n)]
  refine ⟨log n,ht',log_natCast_nonneg _,(GreenFieldPulse.test F _ _ (exp_pos _)).mp ?_⟩
  refine ((div_le_iff₀ hn0).mp hpos).trans
    ((mul_le_mul_of_nonneg_right hk' hn0.le).trans_eq ?_)
  calc
    _ = exp ((k-1)*log n) * exp (log n) := by rw [Real.exp_log hn0]
    _ = _ := by rw [← exp_add]; ring_nf

theorem tail_ceiling {r : ℕ} (hr : 3 ≤ r) {C : ℝ} (p : BoundedTail F r C)
    {Z : ℂ → ℂ} (hZ : IsDedekindZeta F Z) {w : ℂ} (h1 : w.re < 1) (hz : Z w = 0) :
    w.re ≤ 1/2 + 1/(r:ℝ) := by
  have hr' : (2:ℝ) ≤ r := by exact_mod_cast (show 2 ≤ r by omega)
  have hpos : 0 < (r:ℝ) := by linarith
  by_contra! hbad
  have hh : 1 < (w.re-1/2)*(r:ℝ) := (div_lt_iff₀ hpos).mp (by linarith)
  obtain ⟨k,hk,hk'⟩ := exists_between hh
  have h := RouteA.zero_bound F hZ h1 hz (by linarith : 0 < k)
    (by linarith : 0 < (r:ℝ)-1) (tail_passes hr p hk)
  rw [show (1:ℝ)+(r-1) = r by ring] at h
  linarith only [h,(div_lt_iff₀ hpos).mpr hk']

theorem tail_rh (p : TailBudget F) : DedekindZetaRH F := by
  by_contra bad
  obtain ⟨Z,hZ,w,hw,h1,hz⟩ := GreenTower.right bad
  have ha : 0 < w.re-1/2 := by linarith
  obtain ⟨r,hr⟩ := exists_nat_gt (max 3 (1/(w.re-1/2)))
  obtain ⟨hr,hl⟩ := max_lt_iff.mp hr
  have hr' : 3 ≤ r := by exact_mod_cast hr.le
  obtain ⟨C,hC⟩ := p r hr'
  have hh := tail_ceiling hr' (C := C) hC hZ h1 hz
  have hx := (div_lt_iff₀ ha).mp hl
  have hd := (div_lt_iff₀ (by linarith : 0 < (r:ℝ))).mpr
    (show 1 < (w.re-1/2)*r by linarith)
  linarith

theorem tail_erh
    (p : ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L],
      (∃ ζ : L, IsPrimitiveRoot ζ 12) → (Discriminant23GaloisField →ₐ[ℚ] L) → TailBudget L)
    (M : Type*) [Field M] [NumberField M] : DedekindZetaRH M :=
  allRH_of_twelfth_root_sextic_overfield_RH
    (fun L _ _ _ hz hi => tail_rh (p L hz hi)) M

theorem tail_iff : TailBudget F ↔ DedekindZetaRH F := by
  refine ⟨tail_rh,fun h r hr => ⟨1,fun N => ?_⟩⟩
  obtain ⟨n,hn,hp⟩ := one_sum_iff.mpr h r (by omega) (max N 1)
  obtain ⟨hn,hn'⟩ := max_le_iff.mp hn
  have h0 : 0 ≤ price F n (n^2) := by
    refine sum_nonneg fun i hi => ?_
    have hw := cap_nonneg hn' i
    rw [cap,max_eq_right (mem_Ico.mp (mem_filter.mp hi).1).1] at hw
    exact mul_nonneg hw (le_max_right _ _)
  rw [split_at_square F hn' (by omega : 2 ≤ r)] at hp
  exact ⟨n,hn,by linarith only [hp,h0]⟩

#print axioms split_at_square
#print axioms tail_passes
#print axioms tail_ceiling
#print axioms tail_rh
#print axioms tail_erh
#print axioms tail_iff
end GreenGrid
