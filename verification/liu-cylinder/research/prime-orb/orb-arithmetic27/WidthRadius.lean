import WidthPacking

/-! ## A uniform radius bound using only the ordinary prime number theorem -/
noncomputable section
namespace OrbArithmetic.Peak
open Filter Real Finset NumberField
open OAI.NumberTheory.ExtendedRiemannHypothesis Primes
open OrbArithmetic.Points OrbArithmetic.Sharp OrbArithmetic.Varying
open scoped Classical Topology
set_option maxHeartbeats 1000000
set_option maxRecDepth 6000
set_option linter.concreteInstances false

variable {K : Type} [Field K] [NumberField K] {q : ℕ} {sa : ScaleParams} {s : Scale q sa}

open Asymptotics
lemma half_total (s : Scale q sa) (hq : q.Prime) :
    primeTotal (s.b*s.X) ≤ primeTotal (s.b*s.X/2) + (upperHalf s).card := by
  have q2 : (2:ℝ) ≤ q := by exact_mod_cast hq.two_le
  have b : 0 < (s.b:ℝ) := by exact_mod_cast s.b_pos
  have sub : Nat.primesLE ⌊s.b*s.X⌋₊ ⊆
      Nat.primesLE ⌊s.b*s.X/2⌋₊ ∪ (upperHalf s).image (fun p : Nat.Primes => p.val) := by
    intro p hp
    obtain ⟨le,pr⟩ := Nat.mem_primesLE.mp hp
    apply mem_union.mpr
    rcases le_or_gt (p:ℝ) (s.b*s.X/2) with h|h
    · exact Or.inl (Nat.mem_primesLE.mpr ⟨Nat.le_floor h,pr⟩)
    have pp := (Nat.le_floor_iff (mul_pos b s.X_pos).le).mp le
    obtain ⟨lo,ne⟩ := edge s hq
    exact Or.inr (mem_image.mpr ⟨⟨p,pr⟩,mem_filter.mpr
      ⟨(mem_span s).mpr ⟨lo.trans ((div_le_div_of_nonneg_left (mul_pos b s.X_pos).le (by norm_num) q2).trans h.le),pp.lt_of_ne (ne ⟨p,pr⟩)⟩,h⟩,rfl⟩)
  have c := (card_le_card sub).trans ((card_union_le ..).trans (Nat.add_le_add_left
    (card_image_le (s:=upperHalf s) (f:=(fun p : Nat.Primes => p.val))) _))
  simpa only [primeTotal,Nat.primesLE_card_eq_primeCounting] using c

lemma pnt_half : Tendsto (fun x : ℝ => ((primeTotal x:ℝ)-primeTotal (x/2)-1)/(x/log x))
    atTop (𝓝 (1/2)) := by
  have pnt : Tendsto (fun x : ℝ => (primeTotal x:ℝ)/(x/log x)) atTop (𝓝 1) := by
    apply (isEquivalent_iff_tendsto_one (u:=fun x : ℝ => (primeTotal x:ℝ))
      (v:=fun x : ℝ => x/log x) ?_).mp Nat.isEquivalent_primeCounting
    filter_upwards [eventually_gt_atTop (1:ℝ)] with x hx
    exact div_ne_zero (zero_lt_one.trans hx).ne' (log_pos hx).ne'
  have tp : Tendsto (fun x : ℝ => (primeTotal x:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (Nat.tendsto_primeCounting.comp tendsto_nat_floor_atTop)
  have g := (((tendsto_const_nhds (x:=(1:ℝ))).sub (total_ratio (by norm_num : (0:ℝ)<2))).sub
    ((tendsto_const_nhds (x:=(1:ℝ))).div_atTop tp)).mul pnt
  rw [show ((1:ℝ)-1/2-0)*1 = 1/2 by norm_num] at g
  refine g.congr' ?_
  filter_upwards [tp.eventually (eventually_gt_atTop 0),eventually_gt_atTop (1:ℝ)] with x hp hx
  have xp := zero_lt_one.trans hx
  have lx := log_pos hx
  field_simp

theorem radius_bound (hq : q.Prime) {c : ℝ} (hc : 1 < c) :
    ∀ᶠ s : Scale q sa in Scale.large q sa, ∀ ρ : ℝ, 0 ≤ ρ → Separates (span s) ρ →
      ρ*(s.b*s.X) < c*log (s.b*s.X) := by
  have p := zero_lt_one.trans hc
  have e : 1/(2*c) < 1/2 := one_div_lt_one_div_of_lt (by norm_num) (by linarith)
  filter_upwards [(pnt_half.comp (total_top (sa:=sa) (q:=q))).eventually (Ioi_mem_nhds e),
    total_top.eventually (eventually_gt_atTop 1)] with s ht hu
  intro ρ nn law
  let x := (s.b:ℝ)*s.X
  have xp : 1 < x := hu
  have xp0 := zero_lt_one.trans xp
  have lx := log_pos xp
  have count : (primeTotal x:ℝ) ≤ primeTotal (x/2)+((upperHalf s).card:ℝ) :=
    by exact_mod_cast half_total s hq
  have h : 1/(2*c) < ((primeTotal x:ℝ)-primeTotal (x/2)-1)/(x/log x) := ht
  rw [div_div_eq_mul_div,div_lt_div_iff₀ (by positivity) xp0,one_mul] at h
  by_cases z : ρ = 0
  · rw [z,zero_mul];exact mul_pos p lx
  have a := mul_lt_mul_of_pos_left h (nn.lt_of_ne (Ne.symm z))
  have b := mul_le_mul_of_nonneg_right (packed law nn) (mul_pos p lx).le
  have d := mul_le_mul_of_nonneg_right count (by positivity : 0 ≤ ρ*c*log x)
  change ρ*x < c*log x
  linarith only [a,b,d]

#print axioms pnt_half
#print axioms radius_bound
end OrbArithmetic.Peak
