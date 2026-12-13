import SiftedOrder

namespace CylinderBand.Twelve
open PrimeHorn Finset Real CylinderBand.Order CylinderBand.Sieve
open scoped Classical
noncomputable section

def channel (u : Label → ℝ) (k : Idx) :=
  ∑ i ∈ labels, size i * u i * M (ix i) k

theorem project_one (u : Label → ℝ) {i : Label} (hi : i ∈ labels) :
    (∑ k, M (ix i) k * channel u k) = 24*u i := by
  unfold channel
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm,Finset.sum_eq_single_of_mem i hi]
  · have he := dot_as_class hi hi
    rw [dot,ite_eq_left (rfl : i=i)] at he
    have hs := size_min i
    have hpos : 0 < size i := by linarith
    calc
      _ = size i*u i * (∑ k, M (ix i) k * M (ix i) k) := by
        rw [Finset.mul_sum]
        exact sum_congr rfl fun _ _ => by ring
      _ = _ := by
        rw [(div_eq_iff (by norm_num : (24:ℝ) ≠ 0)).mp he]
        field_simp
  · intro j hj hne
    have he := dot_as_class hi hj
    rw [dot,ite_eq_right (Ne.symm hne),div_eq_zero_iff] at he
    have hz := he.resolve_right (by norm_num)
    calc
      _ = size j*u j * (∑ k, M (ix i) k * M (ix j) k) := by
        rw [Finset.mul_sum]
        exact sum_congr rfl fun _ _ => by ring
      _ = 0 := by rw [hz,mul_zero]

theorem parseval (u : Label → ℝ) :
    (∑ k, (channel u k)^2) = 24 * norm2 u := by
  simp_rw [pow_two]
  conv_lhs => enter [2,k,1]; rw [channel]
  simp only [Finset.sum_mul]
  rw [sum_comm]
  unfold norm2
  rw [Finset.mul_sum]
  refine sum_congr rfl fun i hi => ?_
  simp only [mul_assoc,← Finset.mul_sum,project_one u hi]
  ring

/-- The center has just one coordinate. -/
theorem center_column (k : Idx) :
    channel (fun _ => 1) k = if k=(0,0) then 24 else 0 := by
  have q1 (j : Fin 4) : Q j 0 = 1 := by fin_cases j <;> rfl
  have a1 (j : Fin 3) : A j 0 = 1 := by fin_cases j <;> rfl
  have h0 : channel (fun _ => 1) (0,0) = 24 := by
    simp only [channel,M,Matrix.kroneckerMap_apply,q1,a1,mul_one,total_size]
  split
  · rename_i h
    rw [h,h0]
  · rename_i h
    have hall := parseval (fun _ => 1)
    simp only [norm2,one_pow,mul_one,total_size] at hall
    have hh : (channel (fun _ => 1) k)^2 ≤
        (∑ j ∈ univ.erase ((0,0) : Idx), (channel (fun _ => 1) j)^2) :=
      single_le_sum (f:=fun j => (channel (fun _ => 1) j)^2)
        (fun _ _ => sq_nonneg _) (mem_erase.mpr ⟨h,mem_univ _⟩)
    rw [sum_erase_eq_sub (mem_univ _),hall,h0] at hh
    nlinarith only [hh]

theorem centered (u : Label → ℝ) (x : ℝ) (k : Idx) :
    channel (fun i => u i - x/24) k =
      channel u k - if k=(0,0) then x else 0 := by
  have he : channel (fun i => u i-x/24) k =
      channel u k - (x/24)*channel (fun _ => 1) k := by
    unfold channel
    rw [Finset.mul_sum,← Finset.sum_sub_distrib]
    exact sum_congr rfl fun _ _ => by ring
  rw [he,center_column]
  split <;> ring

/-- One contribution at any legal row gives the exact 12 coordinates. -/
theorem channel_pick (j : Label) (hj : j ∈ labels) (k : Idx) :
    channel (fun i => pick i j) k = M (ix j) k := by
  rw [channel,sum_eq_single_of_mem j hj]
  · have hs := size_min j
    have hpos : 0 < size j := by linarith
    simp only [pick,ite_true]
    field_simp
  · intro i _ hne
    simp [pick,Ne.symm hne]

/-- Sign convention of the -k quaternion axis. -/
def signAxis (j : Fin 4) : ℝ := if j = 3 then -1 else 1
def twistSign (i : Label) (j : Fin 4) := signAxis j * Q (res i.1) j
def fixed3 (i : Label) : ℝ := 1 - A (col i.2) 2
def doublet (x : ℝ) := 1 + x

/-- Permutation-character dictionary, at the level of fixed counts.
N = 1 + χ, D = 1 + dχ, C = fixed cubic roots, V = C*N. -/
theorem fixed_dictionary (i : Label) (j : Fin 4) :
    let χ := twistSign i j
    let N := doublet χ
    let D := doublet (A (col i.2) 1 * χ)
    let C := fixed3 i
    let V := C*N
    signAxis j * M (ix i) (j,0) = N-1 ∧
    signAxis j * M (ix i) (j,1) = D-1 ∧
    signAxis j * M (ix i) (j,2) = N-1-V+C := by
  have h : A (col i.2) 0 = 1 := by cases i.2 <;> rfl
  simp only [M,ix,Matrix.kroneckerMap_apply,h,doublet,fixed3,twistSign]
  constructor
  · ring
  constructor <;> ring

/-- The common scale, cut and offset are shared across all coordinates. -/
theorem cofinal_channels (P : PlaceChoices) {δ B l : ℝ} (hd : 0 < δ) (hd' : δ < 1/1000)
    (hB : 0 < B) (hl : 0 < l)
    (h : ∀ t : ℝ, ∃ T ≥ t, ∃ z : Label → ℝ,
      ∀ x ∈ Set.Icc (T-2*radius T δ) (T+2*radius T δ+l), ∀ s, ∀ k,
        exp x * (channel (sieveState P T (T-2*radius T δ) z s x) k)^2 ≤ 2*exp (δ*T)) :
    ∀ t : ℝ, ∃ T ≥ t, 0 ≤ T ∧ Good P δ B l T := by
  apply cofinal_sieve P hd hd' hB hl
  intro t
  obtain ⟨T,ht,z,hz⟩ := h t
  refine ⟨T,ht,z,?_⟩
  intro x hx s
  have hh := sum_le_sum (s:=univ) (fun k _ => hz x hx s k)
  rw [← Finset.mul_sum,parseval,sum_const,card_univ,dimension,nsmul_eq_mul] at hh
  push_cast at hh
  linarith only [hh]

open Filter

/-- If simultaneous escape fails beyond a threshold, one *fixed* channel
must breach its budget arbitrarily late for each prescribed offset rule. -/
theorem recurring_channel (P : PlaceChoices) {δ B l : ℝ} (hd : 0 < δ) (hd' : δ < 1/1000)
    (hB : 0 < B) (hl : 0 < l) (z : ℝ → Label → ℝ)
    (hbad : ¬ (∀ t : ℝ, ∃ T ≥ t, 0 ≤ T ∧ Good P δ B l T)) :
    ∃ k : Idx, ∀ t : ℝ, ∃ T ≥ t,
      ∃ x ∈ Set.Icc (T-2*radius T δ) (T+2*radius T δ+l), ∃ s,
        2*exp (δ*T) < exp x *
          (channel (sieveState P T (T-2*radius T δ) (z T) s x) k)^2 := by
  by_contra! h
  apply hbad
  apply cofinal_channels P hd hd' hB hl
  choose t₀ ht₀ using h
  have hev : ∀ᶠ T : ℝ in atTop, ∀ k, t₀ k ≤ T :=
    eventually_all.mpr (fun k => eventually_ge_atTop (t₀ k))
  intro t
  obtain ⟨T,hT,hh⟩ := ((eventually_ge_atTop t).and hev).exists
  exact ⟨T,hT,z T,fun x hx s k => ht₀ k T (hh k) x hx s⟩

end
end CylinderBand.Twelve
#print axioms CylinderBand.Twelve.project_one
#print axioms CylinderBand.Twelve.parseval
#print axioms CylinderBand.Twelve.center_column
#print axioms CylinderBand.Twelve.centered
#print axioms CylinderBand.Twelve.channel_pick
#print axioms CylinderBand.Twelve.fixed_dictionary
#print axioms CylinderBand.Twelve.cofinal_channels
#print axioms CylinderBand.Twelve.recurring_channel
