import OrbitDenseRound

/-!
# The lower band and the exact reading

I translate all cells by -R before taking the exponential.
Adapted from FieldTarget.OrbitBands.make, pair and OrbitTransfer.exact_sum,
using OpenAI math's public Mesh and Band API, revision
0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
-/
noncomputable section
namespace PrimeOrb.Lower30
open FieldTarget Real Finset Filter
open FieldTarget.OrbitExposure (center)
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Round
open scoped Classical
set_option maxHeartbeats 1200000
set_option maxRecDepth 6200
variable {B R U V M δ C E : ℝ} {N : ℕ}

def Reads (R : ℝ) (g : Mesh B N) (a : Fin N → ℤ) (r : ℝ) (L : Band) : Prop :=
  ∀ x : ℝ, x ∈ L.carrier ↔ 0 < x ∧
    ∃ i, g.left i (a i) - R + r ≤ log x ∧ log x ≤ g.right i (a i) - R - r

theorem make (R : ℝ) {B : ℝ} {N : ℕ} (g : Mesh B N) (a : Fin N → ℤ) {r : ℝ}
    (hr : 0 ≤ r) (hs : 2*r < B/N/2) :
    ∃ L : Band, Reads R g a r L ∧ L.card = N ∧ L.logLength = B - N*(2*r) := by
  let lo (i : Fin N) := exp (g.left i (a i) - R + r)
  let hi (i : Fin N) := exp (g.right i (a i) - R - r)
  have width (i : Fin N) : lo i < hi i := by
    apply exp_lt_exp.mpr
    linarith only [hs, (g.length i (a i)).1]
  have disjoint {i j : Fin N} (hne : i ≠ j) : hi i ≤ lo j ∨ hi j ≤ lo i := by
    rcases g.separated hne (a i) (a j) with h | h
    · exact Or.inl (exp_le_exp.mpr (by linarith only [h,hr]))
    · exact Or.inr (exp_le_exp.mpr (by linarith only [h,hr]))
  let e : Fin N ↪ ℝ × ℝ := ⟨fun i => (lo i, hi i), by
    intro i j hij
    have he : lo i = lo j := congrArg Prod.fst hij
    by_contra hne
    rcases disjoint hne with h | h <;> linarith only [width i, width j, he, h]⟩
  let L : Band := {
    intervals := univ.map e
    pos := by
      intro I h
      obtain ⟨i,_,rfl⟩ := mem_map.mp h
      exact exp_pos _
    lt := by
      intro I h
      obtain ⟨i,_,rfl⟩ := mem_map.mp h
      exact width i
    separated := by
      intro I h J h' hne
      obtain ⟨i,_,rfl⟩ := mem_map.mp h
      obtain ⟨j,_,rfl⟩ := mem_map.mp h'
      exact disjoint (fun he : i = j => hne (congrArg e he)) }
  refine ⟨L, ?_, ?_, ?_⟩
  · intro x
    constructor
    · intro hx
      have hx0 := L.pos_of_mem hx
      obtain ⟨I,hI,hxI⟩ := L.mem_carrier.mp hx
      obtain ⟨i,_,rfl⟩ := mem_map.mp hI
      exact ⟨hx0, i, (le_log_iff_exp_le hx0).mpr hxI.1, (log_le_iff_le_exp hx0).mpr hxI.2⟩
    · rintro ⟨hx,i,hl,hu⟩
      exact L.mem_carrier.mpr ⟨e i, mem_map.mpr ⟨i,mem_univ _,rfl⟩,
        (le_log_iff_exp_le hx).mp hl, (log_le_iff_le_exp hx).mp hu⟩
  · change (univ.map e).card = N
    rw [card_map, card_univ, Fintype.card_fin]
  · change (∑ I ∈ univ.map e, (log I.2 - log I.1)) = _
    rw [sum_map]
    change (∑ i : Fin N, (log (hi i) - log (lo i))) = _
    have total : (∑ i : Fin N, (g.cut (i.val + 1) - g.cut i.val)) = B := by
      rw [Fin.sum_univ_eq_sum_range (fun t => g.cut (t+1) - g.cut t) N,
        sum_range_sub, g.last, g.zero, sub_zero]
    calc
      _ = ∑ i : Fin N, ((g.cut (i.val + 1) - g.cut i.val) - 2*r) := by
        apply sum_congr rfl
        intro i _
        simp only [hi, lo, log_exp, Mesh.right, Mesh.left]
        ring
      _ = _ := by
        rw [sum_sub_distrib, total, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

theorem pair {b m q N : ℕ} (hb : 0 < (b:ℝ)) (hq : 0 < (q:ℝ))
    (g : Mesh (Real.log q) N) {a : Fin N → ℤ}
    (ha : ∀ i, 0 ≤ g.left i (a i) ∧ g.right i (a i) ≤ log b)
    (hN : N ≤ m^100) {δ : ℝ} (hδ : 0 < δ) (hsmall : 2*δ < Real.log q/N/2)
    (hbuffer : 1/(m:ℝ)^100 < δ*(1/(b:ℝ))) (hloss : N*(2*δ) ≤ 1/(m:ℝ)^3) :
    ∃ L core, RegularL b m q L core ∧ L.carrier ⊆ Set.Icc (1/(b:ℝ)) 1 ∧ Reads (log b) g a δ core ∧
      L.card=N ∧ core.card=N ∧ core.logLength = Real.log q - N*(2*δ) := by
  obtain ⟨L,hL,cardL,lenL⟩ := make (log b) g a (le_refl (0:ℝ)) (by linarith only [hδ,hsmall])
  obtain ⟨core,hc,cardC,lenC⟩ := make (log b) g a hδ.le hsmall
  have low (i : Fin N) : 1/(b:ℝ) ≤ exp ((g.left i (a i) - log b)) := by
    simpa only [one_div, exp_neg, exp_log hb] using exp_le_exp.mpr (show -log b ≤ g.left i (a i) - log b by linarith [(ha i).1])
  have read (x : ℝ) : x ∈ L.carrier ↔
      0 < x ∧ ∃ i, (g.left i (a i) - log b) ≤ log x ∧ log x ≤ (g.right i (a i) - log b) := by
    simpa only [add_zero, sub_zero] using hL x
  have near : L.carrier ⊆ Set.Icc (1/(b:ℝ)) 1 := by
    intro x hx
    obtain ⟨hx0,i,hl,hr⟩ := (read x).mp hx
    refine ⟨(low i).trans ((le_log_iff_exp_le hx0).mp hl),?_⟩
    rw [← log_le_log_iff hx0 one_pos,log_one]
    linarith only [hr,(ha i).2]
  refine ⟨L,core,?_,near,hc,cardL,cardC,lenC⟩
  refine ⟨?_,cardL.le.trans hN,⟨?_,by simpa using lenL⟩,?_,?_,?_⟩
  · intro x hx
    obtain ⟨hx0,i,hl,hr⟩ := (read x).mp hx
    exact ⟨(low i).trans ((le_log_iff_exp_le hx0).mp hl),
      (log_le_log_iff hx0 hb).mp (by linarith only [hr,(ha i).1,(ha i).2,(g.length i (a i)).1,show 0 ≤ log q/N/2 from div_nonneg (div_nonneg g.period_pos.le (Nat.cast_nonneg _)) (by norm_num)])⟩
  · intro x hx
    obtain ⟨i,k,hl,hr⟩ := g.cover (log x + log b)
    have hp := zpow_pos hq (a i - k)
    refine ⟨a i - k, (read _).mpr ⟨mul_pos hx hp,i,?_⟩⟩
    rw [log_mul hx.ne' hp.ne', log_zpow, Int.cast_sub]
    unfold Mesh.left Mesh.right at *
    constructor <;> linarith only [hl,hr]
  · intro x hx
    obtain ⟨hx0,i,hl,hr⟩ := (hc x).mp hx
    exact (read x).mpr ⟨hx0,i,by linarith only [hl,hδ],by linarith only [hr,hδ]⟩
  · intro x hx y hy
    obtain ⟨hx0,i,hl,hr⟩ := (hc x).mp hx
    let l := (g.left i (a i) - log b)
    let u := (g.right i (a i) - log b)
    have sub : Set.Ioo (exp l) (exp u) ⊆ L.carrier := by
      intro z hz
      have hz0 := (exp_pos l).trans hz.1
      exact (read z).mpr ⟨hz0,i,(le_log_iff_exp_le hz0).mpr hz.1.le,
        (log_le_iff_le_exp hz0).mpr hz.2.le⟩
    apply interior_maximal sub isOpen_Ioo
    have lower : exp l * exp δ ≤ x := by
      rw [← exp_add]
      exact (le_log_iff_exp_le hx0).mp hl
    have upper : x * exp δ ≤ exp u := by
      apply (log_le_iff_le_exp (mul_pos hx0 (exp_pos δ))).mp
      rw [log_mul hx0.ne' (exp_pos δ).ne', log_exp]
      exact le_sub_iff_add_le.mp hr
    have hxl : exp l ≤ x := (le_log_iff_exp_le hx0).mp
      ((le_add_of_nonneg_right hδ.le).trans hl)
    have hle : 1/(b:ℝ) ≤ exp l := low i
    have hshift {s : ℝ} (hs : 1/(b:ℝ) ≤ s) (hs0 : 0 < s) :
        s + 1/(m:ℝ)^100 < s * exp δ := by
      have hm := mul_le_mul_of_nonneg_left hs hδ.le
      have he := mul_le_mul_of_nonneg_left (add_one_le_exp δ) hs0.le
      linarith only [hbuffer,hm,he]
    obtain ⟨hm,hp⟩ := abs_le.mp hy
    exact ⟨by linarith only [hm, (hshift hle (exp_pos l)).trans_le lower],
      by linarith only [hp, (hshift (hle.trans hxl) hx0).trans_le upper]⟩
  · rw [lenC]
    exact sub_le_sub_left hloss _

variable {B δ R : ℝ} {N : ℕ} {g : Mesh B N} {a : Fin N → ℤ} {core : Band}

/-- Exact reading on the finite sample, allowing signed weights. -/
theorem exact_sum (hδ : 0 < δ) (hc : Reads R g a δ core)
    (P : Finset Nat.Primes) (w : Nat.Primes → ℝ) {s X : ℝ} (hs : 0 < s) (hX : 0 < X) :
    (∑ i, g.score P (fun p => Real.log p.val - Real.log X) w δ i (a i) (R + Real.log s)) =
      ∑ p ∈ P, if p ∈ core.primes (s / X) then w p else 0 := by
  unfold Mesh.score
  rw [sum_comm]
  apply sum_congr rfl
  intro p _
  have hp : 0 < (p.val : ℝ) := by exact_mod_cast p.property.pos
  have hsx : 0 < s / X := div_pos hs hX
  have he : log (s / X * p.val) + R = log p.val - log X + (R + log s) := by
    rw [log_mul hsx.ne' hp.ne', log_div hs.ne' hX.ne']
    ring
  let hit (i : Fin N) := g.left i (a i) + δ ≤ log p.val - log X + (R + log s) ∧
    log p.val - log X + (R + log s) ≤ g.right i (a i) - δ
  have hm : p ∈ core.primes (s / X) ↔ ∃ i, hit i := by
    rw [Band.mem_primes, hc _, and_iff_right (mul_pos hsx hp)]
    apply exists_congr
    intro i
    unfold hit
    constructor <;> rintro ⟨u,v⟩ <;> constructor <;> linarith only [he,u,v]
  by_cases h : p ∈ core.primes (s / X)
  · obtain ⟨i, hi⟩ := hm.mp h
    rw [ite_eq_left h, sum_eq_single_of_mem i (mem_univ i)]
    · exact ite_eq_left hi
    · intro j _ hji
      apply ite_eq_right
      rintro ⟨hl, hr⟩
      rcases g.separated hji (a j) (a i) with e | e <;>
        linarith only [e, hl, hr, hi.1, hi.2, hδ]
  · rw [ite_eq_right h]
    exact sum_eq_zero fun i _ => ite_eq_right fun hi => h (hm.mpr ⟨i, hi⟩)


#print axioms pair
#print axioms exact_sum
end PrimeOrb.Lower30

namespace PrimeOrb.Lower30
open FieldTarget Real Finset Filter
open FieldTarget.OrbitExposure (center)
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Round
open scoped Classical
variable {B R U V M δ C E : ℝ} {N : ℕ}
/-- The period sum is taken over every integer. No regularity
or probability condition on any discrete mesh is assumed. -/
structure Test (R B C : ℝ) (f : ℝ → ℝ) : Prop where
  pos : ∀ y, 0 ≤ f y
  supp : ∀ y, f y ≠ 0 → y ∈ Set.Icc 0 (R-B)
  lip : ∀ y z, |f y - f z| ≤ C*|y-z|
  full : ∀ y, ∑' k : ℤ, f (y+k*B) = 1

theorem Test.le_one {f : ℝ → ℝ} (h : Test R B C f) (y : ℝ) : f y ≤ 1 := by
  have a : Summable fun k : ℤ => f (y+k*B) := by
    by_contra e
    have z := h.full y
    rw [tsum_eq_zero_of_not_summable e] at z
    exact zero_ne_one z
  have b := a.le_tsum 0 (fun k _ => h.pos _)
  rw [h.full] at b
  simpa using b

def Lifts (R B : ℝ) (K : Finset ℤ) : Prop :=
  ∀ k : ℤ, k ∈ K ↔ 0 ≤ (k:ℝ)*B ∧ (k:ℝ)*B + B ≤ R

theorem lifts (hB : 0 < B) (hR : 4*B ≤ R) :
    ∃ K : Finset ℤ, K.Nonempty ∧ (K.card:ℝ) ≤ 2*R/B ∧ Lifts R B K := by
  obtain ⟨A,_,hs,hA⟩ := OrbitPeriods.choose hB hR
  let K := A.filter fun k : ℤ => 0 ≤ (k:ℝ)*B
  have hk : Lifts R B K := by
    intro k
    unfold K
    rw [mem_filter,hA]
    constructor
    · exact fun h => ⟨h.2,h.1.2⟩
    · exact fun h => ⟨⟨by linarith [h.1],h.2⟩,h.1⟩
  exact ⟨K,⟨0,(hk 0).mpr (by push_cast; constructor <;> linarith)⟩,
    le_trans (Nat.cast_le.mpr (card_filter_le _ _)) hs,hk⟩

variable {f : ℝ → ℝ} {K : Finset ℤ}

theorem law (g : Mesh B N) (hf : Test R B C f) (hk : Lifts R B K) (i : Fin N) :
    ∑ k ∈ K, f (center g i + (k:ℝ)*B) = 1 := by
  have hB := g.period_pos
  have hn : 0 < (N:ℝ) := by exact_mod_cast g.size_pos
  have ha := g.bounds i 0
  have hc := (g.length i 0).1
  simp only [Mesh.left,Mesh.right,Int.cast_zero,zero_mul,add_zero] at ha hc
  have step : 0 < B/N/2 := by positivity
  have cen : 0 ≤ center g i ∧ center g i < B := by
    unfold center
    constructor <;> linarith
  have full := hf.full (center g i)
  rw [tsum_eq_sum (s := K)] at full
  · exact full
  intro k h
  by_contra he
  obtain ⟨l,r⟩ := hf.supp _ he
  apply h
  refine (hk k).mpr ⟨?_,by linarith⟩
  by_contra! e
  have neg : k < 0 := by
    by_contra! h'
    exact e.not_ge (mul_nonneg (Int.cast_nonneg.mpr h') hB.le)
  have ne : (k:ℝ) ≤ -1 := by exact_mod_cast (by omega : k ≤ -1)
  linarith [mul_le_mul_of_nonneg_right ne hB.le]

def Hit (g : Mesh B N) (δ y : ℝ) (i : Fin N) (k : ℤ) :=
  g.left i k + δ ≤ y ∧ y ≤ g.right i k - δ

theorem unique (g : Mesh B N) (hδ : 0 < δ) {y : ℝ} {i j : Fin N} {k l : ℤ}
    (a : Hit g δ y i k) (b : Hit g δ y j l) : i = j ∧ k = l := by
  obtain ⟨u,v⟩ := a
  obtain ⟨s,t⟩ := b
  constructor
  · by_contra h
    rcases g.separated h k l with e|e <;> linarith
  · have hB := g.period_pos
    rcases lt_trichotomy k l with h|h|h
    · have m : (k:ℝ) + 1 ≤ l := by exact_mod_cast Int.add_one_le_iff.mpr h
      linarith [(g.bounds i k).2,(g.bounds j l).1,mul_le_mul_of_nonneg_right m hB.le]
    · exact h
    · have m : (l:ℝ) + 1 ≤ k := by exact_mod_cast Int.add_one_le_iff.mpr h
      linarith [(g.bounds j l).2,(g.bounds i k).1,mul_le_mul_of_nonneg_right m hB.le]

def Contact (g : Mesh B N) (R δ y : ℝ) :=
  ∃ (i : Fin N) (k : ℤ), |(k:ℝ)*B| ≤ R ∧ |y - g.left i k| ≤ δ

/-- At the seam y = 0 the covering cell could be the last cell
of the preceding period. A point away from contacts cannot lie there. -/
theorem locate (g : Mesh B N) (hδ : 0 < δ) (hR : 4*B ≤ R)
    (hk : Lifts R B K) {y : ℝ} (hy : y ∈ Set.Icc 0 (R-B))
    (away : ¬Contact g R δ y) :
    ∃ (i : Fin N) (k : ℤ), k ∈ K ∧ Hit g δ y i k := by
  obtain ⟨i,k,hl,hr⟩ := g.cover y
  obtain ⟨ha,hb⟩ := g.bounds i k
  obtain ⟨h₀,h₁⟩ := hy
  have hB := g.period_pos
  have left : δ < |y - g.left i k| :=
    lt_of_not_ge fun h => away ⟨i,k,abs_le.mpr (by constructor <;> linarith),h⟩
  have right : δ < |y - g.right i k| := by
    obtain ⟨j,l,h,he⟩ := g.right_eq_left i k
    have hl' : |(l:ℝ)*B| ≤ R := by
      rcases h with rfl|rfl <;> rw [abs_le] <;> push_cast <;> constructor <;> linarith
    rw [he]
    exact lt_of_not_ge fun h => away ⟨j,l,hl',h⟩
  rw [abs_of_nonneg (sub_nonneg.mpr hl)] at left
  rw [abs_of_nonpos (sub_nonpos.mpr hr)] at right
  refine ⟨i,k,(hk k).mpr ⟨?_,by linarith⟩,by unfold Hit; constructor <;> linarith⟩
  by_contra! e
  have neg : k < 0 := by
    by_contra! h'
    exact e.not_ge (mul_nonneg (Int.cast_nonneg.mpr h') hB.le)
  have ne : (k:ℝ) ≤ -1 := by exact_mod_cast (by omega : k ≤ -1)
  linarith [mul_le_mul_of_nonneg_right ne hB.le]

theorem expected (g : Mesh B N) (P : Finset Nat.Primes) (x w : Nat.Primes → ℝ)
    (hf : Test R B C f) (hC : 0 ≤ C) (hδ : 0 < δ) (hR : 4*B ≤ R)
    (hk : Lifts R B K) (hM : 0 ≤ M) (hw : ∀ p ∈ P, w p ∈ Set.Icc 0 M)
    (free : GlobalSquareMesh.Unique g P x R δ) (t : ℝ) :
    |(∑ i, ∑ k ∈ K, f (center g i+(k:ℝ)*B) * g.score P x w δ i k t) -
      ∑ p ∈ P, w p * f (x p+t)| ≤ M + (∑ p ∈ P, w p)*(C*(B/N)) := by
  let bad (p : Nat.Primes) := Contact g R δ (x p + t)
  let S := P.filter bad
  have hcount := OrbitDenseExposure.single free t S (filter_subset _ _)
    (fun _ hp => (mem_filter.mp hp).2)
  have hbad : (∑ p ∈ P, if bad p then w p else 0) ≤ M := by
    rw [← sum_filter]
    have h := sum_le_card_nsmul S w M (fun p hp => (hw p (mem_filter.mp hp).1).2)
    rw [nsmul_eq_mul] at h
    exact h.trans (mul_le_of_le_one_left hM hcount)
  let A (p : Nat.Primes) (i : Fin N) (k : ℤ) :=
    f (center g i + (k:ℝ)*B) * if Hit g δ (x p+t) i k then w p else 0
  have eq : (∑ i, ∑ k ∈ K, f (center g i+(k:ℝ)*B) * g.score P x w δ i k t) =
      ∑ p ∈ P, ∑ i, ∑ k ∈ K, A p i k := by
    rw [sum_comm (s := P)]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm (s := P)]
    refine sum_congr rfl fun k _ => ?_
    rw [Mesh.score,mul_sum]
    apply sum_congr rfl
    intro p _
    unfold A Hit
    congr 1
  have hB := g.period_pos
  have step (p : Nat.Primes) (hp : p ∈ P) :
      |(∑ i, ∑ k ∈ K, A p i k) - w p * f (x p+t)| ≤
        (if bad p then w p else 0) + w p*(C*(B/N)) := by
    have h0 := (hw p hp).1
    have cost : 0 ≤ w p*(C*(B/N)) := by positivity
    have e : 0 ≤ if bad p then w p else 0 := by split <;> [exact h0; exact le_rfl]
    by_cases yes : ∃ (i : Fin N) (k : ℤ), k ∈ K ∧ Hit g δ (x p+t) i k
    · obtain ⟨i,k,k₀,a⟩ := yes
      have val : (∑ i, ∑ k ∈ K, A p i k) = f (center g i + (k:ℝ)*B) * w p := by
        rw [sum_eq_single_of_mem i (mem_univ _)]
        · rw [sum_eq_single_of_mem k k₀]
          · unfold A
            rw [ite_eq_left a]
          · intro l _ h
            have ne : ¬ Hit g δ (x p+t) i l := fun b => h (unique g hδ b a).2
            simp [A,ne]
        · intro j _ h
          apply sum_eq_zero
          intro l _
          have ne : ¬ Hit g δ (x p+t) j l := fun b => h (unique g hδ b a).1
          simp [A,ne]
      have hd : |(center g i + (k:ℝ)*B) - (x p+t)| ≤ B/N := by
        have he : center g i + (k:ℝ)*B = (g.left i k + g.right i k)/2 := by
          unfold center Mesh.left Mesh.right
          ring
        rw [he,abs_le]
        constructor <;> linarith only [a.1,a.2,hδ,(g.length i k).2]
      rw [val,mul_comm _ (w p),← mul_sub,abs_mul,abs_of_nonneg h0]
      exact le_trans (mul_le_mul_of_nonneg_left ((hf.lip _ _).trans
        (mul_le_mul_of_nonneg_left hd hC)) h0) (le_add_of_nonneg_left e)
    have zero : (∑ i, ∑ k ∈ K, A p i k) = 0 := by
      apply sum_eq_zero
      intro i _
      apply sum_eq_zero
      intro k h
      have ne : ¬ Hit g δ (x p+t) i k := fun a => yes ⟨i,k,h,a⟩
      simp [A,ne]
    rw [zero,zero_sub,abs_neg,abs_of_nonneg (mul_nonneg h0 (hf.pos _))]
    by_cases h : bad p
    · rw [ite_eq_left h]
      exact (mul_le_of_le_one_right h0 (hf.le_one _)).trans (le_add_of_nonneg_right cost)
    · have z : f (x p+t) = 0 := by
        by_contra hn
        exact yes (locate g hδ hR hk (hf.supp _ hn) h)
      rw [z,mul_zero]
      exact add_nonneg e cost
  rw [eq,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum step).trans ?_)
  rw [sum_add_distrib,← sum_mul]
  exact add_le_add hbad le_rfl

#print axioms law
#print axioms locate
#print axioms expected
end PrimeOrb.Lower30

namespace PrimeOrb.Lower30
open Real Filter

structure Bounds (q b m L U n δ C : ℝ) : Prop where
  b_gt : 1 < b
  m_pos : 0 < m
  l_pos : 0 < L
  z_pos : 0 < log U
  n_pos : 0 < n
  d_pos : 0 < δ
  m_log : 0 < log m
  primes : q < L
  window : 4*log q ≤ log b
  gap : 2*δ < 1/(U*(9*n*q)^2*b^2)
  events : ((2*(n*(2*log b/log q)*U)+1)*U)*2 ≤
    exp (500*log m - (1:ℝ)^2/2*((2*(log q/n)*U+1)*(144*log U)))
  errors : 3*log U/L + U*(3*log U/L)*(C*(log q/n)) ≤ log m/√U
  count : n ≤ m^100
  small : 2*δ < log q/n/2
  buffer : 1/m^100 < δ*(1/b)
  loss : n*(2*δ) ≤ 1/m^3

theorem parameters {q b m L U n δ C : ℝ}
    (hq : 1 < q) (hb : 1 < b) (hm : 0 < m)
    (hw : 4 * log q ≤ log b) (hbig : 10 ≤ log b)
    (hlo : 128 * log b ≤ log m) (blo : -log b ≤ log (log q))
    (hC : C ≤ b)
    (hL : L = m^2*b^100 / b^2) (hU : U = m^2*b^100*b^2)
    (hn : n = m^3) (hd : δ = 1/m^32) :
    Bounds q b m L U n δ C := by
  have b0 := zero_lt_one.trans hb
  have q0 := zero_lt_one.trans hq
  have L0 : 0 < L := hL.symm ▸ by positivity
  have U0 : 0 < U := hU.symm ▸ by positivity
  have n0 : 0 < n := hn.symm ▸ by positivity
  have d0 : 0 < δ := hd.symm ▸ by positivity
  have m2 : 0 < log m := by linarith
  have B0 := log_pos hq
  have bhi := log_le_self B0.le
  have b1 := log_pos hb
  have b2 := log_le_self b1.le
  have zl : log L = 2*log m + 98*log b := by
    rw [hL,log_div (by positivity) (by positivity),log_mul (by positivity) (by positivity),
      log_pow,log_pow,log_pow]
    push_cast
    ring
  have zu : log U = 2*log m + 102*log b := by
    rw [hU,log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
      log_pow,log_pow,log_pow]
    push_cast
    ring
  have zn : log n = 3*log m := by rw [hn, log_pow]; norm_num
  have zd : log δ = -(32*log m) := by rw [hd, one_div, log_inv, log_pow]; norm_num
  have Z : 0 < log U := by linarith
  have h2 := log_le_self (by norm_num : (0:ℝ) ≤ 2)
  have h3 := log_le_self (by norm_num : (0:ℝ) ≤ 3)
  have h9 := log_le_self (by norm_num : (0:ℝ) ≤ 9)
  have zle : log U ≤ 3*log m := by linarith
  have hmass := log_le_log Z zle
  rw [log_mul (by norm_num) m2.ne'] at hmass
  have hsmall : 2*(log q/n)*U ≤ 1 := by
    rw [← log_le_log_iff (by positivity) (by positivity)]
    simp (disch := positivity) only [log_mul,log_div,log_one]
    linarith
  have henergy : (1:ℝ)^2/2*((2*(log q/n)*U+1)*(144*log U)) ≤ 432*log m := by
    have h := mul_le_mul_of_nonneg_right hsmall Z.le
    linarith only [h,zle]
  have hcard : ((2*(n*(2*log b/log q)*U)+1)*U)*2 ≤
      exp (500*log m - (1:ℝ)^2/2*((2*(log q/n)*U+1)*(144*log U))) := by
    rw [add_mul,add_mul]
    refine (add_le_add ?_ ?_).trans_eq (add_halves _)
    all_goals
      rw [← log_le_log_iff (by positivity) (by positivity)]
      simp (disch := positivity) only [log_div,log_mul,log_exp,log_one]
      linarith
  have herr : 3*log U/L + U*(3*log U/L)*(C*(log q/n)) ≤ log m/√U := by
    refine le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hC (by positivity : 0 ≤ log q/n))
      (by positivity : 0 ≤ U*(3*log U/L)))) ?_
    refine (add_le_add ?_ ?_).trans_eq (add_halves _)
    all_goals
      rw [← log_le_log_iff (by positivity) (by positivity)]
      simp (disch := positivity) only [log_div,log_mul,log_sqrt]
      linarith
  refine ⟨hb,hm,L0,Z,n0,d0,m2,?_,hw,?_,hcard,herr,?_,?_,?_,?_⟩
  all_goals
    first
    | rw [← log_lt_log_iff (by positivity) (by positivity)]
    | rw [← log_le_log_iff (by positivity) (by positivity)]
  all_goals
    try simp (disch := positivity) only [log_div,log_mul,log_pow,log_one]
    try push_cast
    linarith

theorem large {q : ℝ} {J : ℕ} (hq : 1 < q) (hJ : 128 ≤ J) (C : ℝ) :
    ∀ᶠ b : ℕ in atTop,
      let m := b^J
      let X := (m:ℝ)^2*(b:ℝ)^100
      Bounds q b m (X/b^2) (X*b^2) ((m^3:ℕ):ℝ) (1/(m:ℝ)^32) C := by
  have hcast : Tendsto (fun b : ℕ => (b:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlog := Real.tendsto_log_atTop.comp hcast
  filter_upwards [hcast.eventually (eventually_gt_atTop 1),
    hlog.eventually (eventually_ge_atTop (4*log q)),
    hlog.eventually (eventually_ge_atTop 10),
    hlog.eventually (eventually_ge_atTop (-log (log q))),
    hcast.eventually (eventually_ge_atTop C)] with b hb hw hbig hlo hc
  change 1 < (b:ℝ) at hb
  change -log (log q) ≤ log b at hlo
  have b0 := zero_lt_one.trans hb
  have hj : 128 ≤ (J:ℝ) := by exact_mod_cast hJ
  dsimp
  push_cast
  refine parameters hq hb (by positivity) hw hbig ?_ (by linarith) hc rfl rfl rfl rfl
  rw [log_pow]
  exact mul_le_mul_of_nonneg_right hj (log_pos hb).le

#print axioms parameters
#print axioms large
end PrimeOrb.Lower30

