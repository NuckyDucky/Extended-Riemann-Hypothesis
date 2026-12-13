import OrbitBands
import Mathlib.Tactic.Positivity

/-!
# Exact interval counts and trimming loss

Uses the public Mesh and Band interfaces of OpenAI math, revision
0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0. The interval
partition is a map along an embedding, so no labels are discarded.
-/
namespace FieldTarget.OrbitBands
open Real Finset
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Round

theorem make {B : ℝ} {N : ℕ} (g : Mesh B N) (a : Fin N → ℤ) {r : ℝ}
    (hr : 0 ≤ r) (hs : 2*r < B/N/2) :
    ∃ L : Band, Reads g a r L ∧ L.card = N ∧ L.logLength = B - N*(2*r) := by
  let lo (i : Fin N) := exp (g.left i (a i) + r)
  let hi (i : Fin N) := exp (g.right i (a i) - r)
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
    (ha : ∀ i, -Real.log b ≤ g.left i (a i) ∧ g.right i (a i) ≤ Real.log b)
    (hN : N ≤ m^100) {δ : ℝ} (hδ : 0 < δ) (hsmall : 2*δ < Real.log q/N/2)
    (hbuffer : 1/(m:ℝ)^100 < δ*(1/(b:ℝ))) (hloss : N*(2*δ) ≤ 1/(m:ℝ)^3) :
    ∃ L core, RegularL b m q L core ∧ Reads g a 0 L ∧ Reads g a δ core ∧
      L.card=N ∧ core.card=N ∧ core.logLength = Real.log q - N*(2*δ) := by
  obtain ⟨L,hL,cardL,lenL⟩ := make g a (le_refl (0:ℝ)) (by linarith only [hδ,hsmall])
  obtain ⟨core,hc,cardC,lenC⟩ := make g a hδ.le hsmall
  have low (i : Fin N) : 1/(b:ℝ) ≤ exp (g.left i (a i)) := by
    simpa only [one_div, exp_neg, exp_log hb] using exp_le_exp.mpr (ha i).1
  have read (x : ℝ) : x ∈ L.carrier ↔
      0 < x ∧ ∃ i, g.left i (a i) ≤ log x ∧ log x ≤ g.right i (a i) := by
    simpa only [add_zero, sub_zero] using hL x
  refine ⟨L,core,?_,hL,hc,cardL,cardC,lenC⟩
  refine ⟨?_,cardL.le.trans hN,⟨?_,by simpa using lenL⟩,?_,?_,?_⟩
  · intro x hx
    obtain ⟨hx0,i,hl,hr⟩ := (read x).mp hx
    exact ⟨(low i).trans ((le_log_iff_exp_le hx0).mp hl),
      (log_le_log_iff hx0 hb).mp (hr.trans (ha i).2)⟩
  · intro x hx
    obtain ⟨i,k,hl,hr⟩ := g.cover (log x)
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
    let l := g.left i (a i)
    let u := g.right i (a i)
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

end FieldTarget.OrbitBands

#print axioms FieldTarget.OrbitBands.make
#print axioms FieldTarget.OrbitBands.pair
