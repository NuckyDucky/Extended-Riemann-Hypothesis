import Capture
open Function Filter Set SuperZeta.Reciprocal
open scoped Topology NNReal ComplexConjugate
namespace Dottie

/-- One unit of time is one update, including the sign change. -/
def clock (a b : ℕ) : ℕ :=
  if a % 2 = 0 then
    if b % 2 = 0 then Nat.lcm a b else if 2 * (b % a) = a then a / 2 else a
  else if b % 2 = 0 then (if 2 * (a % b) = b then b / 2 else b)
  else if a = b then a else a+b

theorem clock_symm (a b : ℕ) : clock a b = clock b a := by
  unfold clock
  split_ifs <;> first | rfl | exact Nat.lcm_comm _ _ | omega

noncomputable section
abbrev Ray := ℂ × ℂ
def ray (z : Ray) : Ray := (-z.1,z.1 * Complex.exp z.2)
def paint (z : Ray × Ray) := (Complex.exp z.2.2, Complex.exp z.1.2)
def Tagged (L : ℂ) (z : Ray × Ray) := z.1.1 = L ∧ z.2.1 = -L
def loadPair (L : ℂ) (z : ℂ × ℂ) : Ray × Ray := ((L,-L*z.1),(-L,L*z.2))

theorem unfold_ray {L : ℂ} {z : Ray × Ray} (hz : Tagged L z) :
    pair ray z = loadPair L (paint z) ∧ paint (pair ray z) = step L (paint z) ∧
    Tagged L (pair ray z) := by
  simp [pair,ray,loadPair,paint,hz.1,hz.2,step,Tagged]

theorem orbit {L : ℂ} {z : Ray × Ray} (hz : Tagged L z) (n : ℕ) :
    Tagged L ((pair ray)^[n] z) ∧ paint ((pair ray)^[n] z) = (step L)^[n] (paint z) := by
  induction n with
  | zero => exact ⟨hz,rfl⟩
  | succ n ih =>
    rw [iterate_succ_apply',iterate_succ_apply']
    exact ⟨(unfold_ray ih.1).2.2, (unfold_ray ih.1).2.1.trans (congrArg _ ih.2)⟩

/-- Even though exp is many-to-one, an equality of values determines the next lift. -/
theorem project_period {L : ℂ} {z : Ray × Ray} (hz : Tagged L z)
    (hp : 0 < minimalPeriod (pair ray) z) :
    minimalPeriod (step L) (paint z) = minimalPeriod (pair ray) z := by
  apply minimalPeriod_eq_minimalPeriod_iff.mpr
  intro n
  constructor
  · intro e
    have h : IsPeriodicPt (pair ray) n (pair ray z) := by
      change (pair ray)^[n] (pair ray z) = pair ray z
      rw [← iterate_succ_apply,iterate_succ_apply', (unfold_ray (orbit hz n).1).1,
          (orbit hz n).2,e.eq]
      exact (unfold_ray hz).1.symm
    rw [isPeriodicPt_iff_minimalPeriod_dvd,
      minimalPeriod_apply (minimalPeriod_pos_iff_mem_periodicPts.mp hp)] at h
    exact isPeriodicPt_iff_minimalPeriod_dvd.mpr h
  · intro e
    change (step L)^[n] (paint z) = paint z
    rw [← (orbit hz n).2,e.eq]

def box (L : ℂ) (D : Set ℂ) : Set Ray := {z | z.1 = L ∧ z.2 ∈ D}

structure Evidence (L : ℂ) (D : Set ℂ) (a b : ℕ) : Prop where
  parameter : L ≠ 0
  closed : IsClosed D
  origin : (0 : ℂ) ∈ D
  plus : Arc ray (box L D ∪ box (-L) D) (box L D)
    (if a%2 = 0 then box L D else box (-L) D) a
  minus : Arc ray (box L D ∪ box (-L) D) (box (-L) D)
    (if b%2 = 0 then box (-L) D else box L D) b

theorem box_complete {L : ℂ} {D : Set ℂ} (h : IsClosed D) : IsComplete (box L D) :=
  ((isClosed_eq continuous_fst continuous_const).inter (h.preimage continuous_snd)).isComplete

theorem clock_pos {a b : ℕ} (ha : 0 < a) (hb : 0 < b) : 0 < clock a b := by
  unfold clock
  split_ifs <;> first | exact Nat.lcm_pos ha hb | omega

theorem lifted {L : ℂ} {D : Set ℂ} {a b : ℕ} (e : Evidence L D a b) :
    Capture ray (L,0) (-L,0) (clock a b) := by
  have ca : IsComplete (box L D) := box_complete e.closed
  have cb : IsComplete (box (-L) D) := box_complete e.closed
  have x : (L,(0:ℂ)) ∈ box L D := ⟨rfl,e.origin⟩
  have y : (-L,(0:ℂ)) ∈ box (-L) D := ⟨rfl,e.origin⟩
  have f : Continuous ray := continuous_fst.neg.prodMk
    (continuous_fst.mul (Complex.continuous_exp.comp continuous_snd))
  have h := e.plus
  have k := e.minus
  unfold clock
  split_ifs at h k ⊢ <;> try omega
  all_goals first
    | exact even_case h k (by omega) ca cb x y
    | exact (by
        have q := mixed_case h k (by omega) (by omega) ca x y f
        split at q <;> first | exact q | omega)
    | exact (by
        rw [union_comm] at h k
        have q := (mixed_case k h (by omega) (by omega) cb y x f).swap
        split at q <;> first | exact q | omega)
    | exact (by
        have d : Disjoint (box L D) (box (-L) D) := by
          apply disjoint_left.mpr
          intro z hz hw
          exact e.parameter (neg_eq_self.mp (hw.1.symm.trans hz.1))
        have q := exchange_case h k (by omega) (by omega) ca cb x y d
        split at q <;> first | exact q | omega)

theorem spire_capture {L : ℂ} {D : Set ℂ} {a b : ℕ} (e : Evidence L D a b) :
    ∃ z, minimalPeriod (step L) z = clock a b ∧
      ∃ N r : ℕ, 0 < r ∧ Tendsto (fun k : ℕ => capOrbit L (N+r*k)) atTop (𝓝 z) := by
  obtain ⟨z,per,N,r,hr,ht⟩ := lifted e
  have h0 : Tagged L ((L,0),(-L,0)) := ⟨rfl,rfl⟩
  have closed : IsClosed {w | Tagged L w} :=
    (isClosed_eq continuous_fst.fst continuous_const).inter
      (isClosed_eq continuous_snd.fst continuous_const)
  have hz : Tagged L z := closed.mem_of_tendsto ht (Eventually.of_forall fun k =>
    (orbit h0 (N+r*k)).1)
  have hp := clock_pos e.plus.positive e.minus.positive
  refine ⟨paint z,(project_period hz (per.symm ▸ hp)).trans per,N,r,hr,?_⟩
  have pc : Continuous paint := (Complex.continuous_exp.comp continuous_snd.snd).prodMk
    (Complex.continuous_exp.comp continuous_fst.snd)
  apply (pc.continuousAt.tendsto.comp ht).congr
  intro k
  simp only [comp_apply, (orbit h0 _).2]
  suffices q : ∀ n, (step L)^[n] (paint ((L,0),(-L,0))) = capOrbit L n from q _
  intro n
  induction n with
  | zero => simp [paint,capOrbit]
  | succ n ih => rw [iterate_succ_apply',ih,capOrbit]

def direction (K E : ℂ) := K.re * Real.cos E.im - K.im * Real.sin E.im

theorem projection (K E : ℂ) :
    (K * Complex.exp E).re = Real.exp E.re * direction K E := by
  rw [Complex.mul_re,Complex.exp_re,Complex.exp_im]
  unfold direction
  ring

theorem two_step_radius (K E : ℂ) :
    ‖(ray (ray (K,E))).2‖ = ‖K‖ * Real.exp (Real.exp E.re * direction K E) := by
  simp only [ray,norm_mul,norm_neg,Complex.norm_exp,projection]

theorem reinject {K E : ℂ} {A d ε : ℝ}
    (hA : A ≤ E.re) (hd : direction K E ≤ -d) (hpos : 0 ≤ d)
    (small : ‖K‖ * Real.exp (Real.exp A * -d) < ε) :
    ‖(ray (ray (K,E))).2‖ < ε := by
  rw [two_step_radius]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    ((mul_le_mul_of_nonneg_left hd (Real.exp_pos _).le).trans
      (mul_le_mul_of_nonpos_right (Real.exp_le_exp.mpr hA) (neg_nonpos.mpr hpos))))
      (norm_nonneg _)) small
end
end Dottie
