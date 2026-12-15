import Bounds

/-! A paired period can conceal two genuinely different scalar clocks. -/
noncomputable section
open Function Set Filter SuperZeta.Reciprocal
open scoped Topology ComplexConjugate
namespace Dottie

theorem reflected (L : ℂ) (n : ℕ) :
    capOrbit (-conj L) n = (conjugatePair (capOrbit L n)).swap := by
  rw [cap_neg,cap_conj]

theorem ray_period {K z : ℂ} {a : ℕ} (h : minimalPeriod ray (K,z) = a)
    (hp : 0 < a) (he : a % 2 = 0) :
    minimalPeriod (scalarReturn (-K)) (Complex.exp z) = a/2 := by
  have eq : ∀ n, (ray^[2])^[n] (K,z) =
      (K, ((fun w : ℂ => -K * Complex.exp (K * Complex.exp w))^[n] z)) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [iterate_succ_apply',ih,iterate_succ_apply']; simp [ray,iterate_succ_apply']
  let f := fun w : ℂ => -K * Complex.exp (K * Complex.exp w)
  have m : minimalPeriod f z = a/2 := by
    have t : minimalPeriod f z = minimalPeriod (ray^[2]) (K,z) := by
      apply minimalPeriod_eq_minimalPeriod_iff.mpr
      intro n
      change f^[n] z = z ↔ (ray^[2])^[n] (K,z) = _
      rw [eq]
      simp [f]
    rw [t, minimalPeriod_iterate_eq_div_gcd (by decide : 2 ≠ 0),h,
        Nat.gcd_eq_right (Nat.dvd_of_mod_eq_zero he)]
  have sc : Semiconj Complex.exp f (scalarReturn (-K)) := by
    intro w
    simp [f,scalarReturn]
  have back : Semiconj (fun w : ℂ => -K * Complex.exp (K * w)) (scalarReturn (-K)) f := by
    intro w
    simp [f,scalarReturn]
  have hpos : z ∈ periodicPts f := minimalPeriod_pos_iff_mem_periodicPts.mp (by omega)
  rw [← m]
  apply minimalPeriod_eq_minimalPeriod_iff.mpr
  intro n
  constructor
  · intro hn
    have hh : IsPeriodicPt f n (f z) := hn.map back
    rwa [isPeriodicPt_iff_minimalPeriod_dvd, minimalPeriod_apply hpos,
      ← isPeriodicPt_iff_minimalPeriod_dvd] at hh
  · exact fun hn => hn.map sc

/-- Both scalar periods at the very same attracting phase of the paired cap.
The plus ray starts at Q, so its two-step period occurs in the second slot. -/
theorem two_clocks {L : ℂ} {D : Set ℂ} {a b : ℕ} (e : Evidence L D a b)
    (ha : a%2 = 0) (hb : b%2 = 0) :
    ∃ z : ℂ × ℂ, minimalPeriod (step L) z = Nat.lcm a b ∧
      minimalPeriod (scalarReturn L) z.1 = b/2 ∧
      minimalPeriod (scalarReturn (-L)) z.2 = a/2 ∧
      Tendsto (fun k : ℕ => capOrbit L (Nat.lcm a b * k)) atTop (𝓝 z) := by
  have h := e.plus
  have k := e.minus
  rw [ite_eq_left ha] at h
  rw [ite_eq_left hb] at k
  have u : (L,(0:ℂ)) ∈ box L D := ⟨rfl,e.origin⟩
  have v : (-L,(0:ℂ)) ∈ box (-L) D := ⟨rfl,e.origin⟩
  obtain ⟨⟨s,x⟩,hx,ex,tx⟩ := h.closedLoop (box_complete e.closed) u
  obtain ⟨⟨t,y⟩,hy,ey,ty⟩ := k.closedLoop (box_complete e.closed) v
  have hs : s = L := hx.1
  have ht : t = -L := hy.1
  subst s t
  have fx : First ray (box L D ∪ box (-L) D) (L,x) a :=
    ⟨Or.inl hx,h.positive,Or.inl (h.maps hx),h.excludes _ hx⟩
  have fy : First ray (box L D ∪ box (-L) D) (-L,y) b :=
    ⟨Or.inr hy,k.positive,Or.inr (k.maps hy),k.excludes _ hy⟩
  have per := separate fx fy ex ey ha
  have hp := Nat.lcm_pos h.positive k.positive
  have hz : Tagged L ((L,x),(-L,y)) := ⟨rfl,rfl⟩
  refine ⟨paint ((L,x),(-L,y)),(project_period hz (per.symm ▸ hp)).trans per,?_,
    ray_period (fx.period ex) h.positive ha,?_⟩
  · simpa only [paint,neg_neg] using ray_period (fy.period ey) k.positive hb
  have dl := Nat.dvd_lcm_left a b
  have lim := aligned ((tx _ u).multiple dl hp) ((ty _ v).multiple (Nat.dvd_lcm_right _ _) hp)
    hp (Nat.mod_eq_zero_of_dvd (dvd_trans (Nat.dvd_of_mod_eq_zero ha) dl))
  have pc : Continuous paint := (Complex.continuous_exp.comp continuous_snd.snd).prodMk
    (Complex.continuous_exp.comp continuous_fst.snd)
  have h0 : Tagged L ((L,0),(-L,0)) := ⟨rfl,rfl⟩
  apply (pc.continuousAt.tendsto.comp lim).congr
  intro i
  simp only [comp_apply,(orbit h0 _).2]
  suffices ∀ n, (step L)^[n] (paint ((L,0),(-L,0))) = capOrbit L n from this _
  intro n
  induction n with
  | zero => simp [paint,capOrbit]
  | succ n ih => rw [iterate_succ_apply',ih,capOrbit]

/-- These are properties of two different ordered pairs of first returns.
No analytic witness for a particular floating-point parameter is assumed here. -/
theorem collision :
    clock 46 84 = 1932 ∧ clock 92 84 = 1932 ∧
    (46/2 : ℕ) = 23 ∧ (92/2 : ℕ) = 46 ∧ (84/2 : ℕ) = 42 := by decide +kernel

theorem no_scalar_decoder :
    ¬ ∃ g : ℕ → ℕ, ∀ a b : ℕ, 0 < a → 0 < b → a%2 = 0 → b%2 = 0 →
      g (clock a b) = min (a/2) (b/2) := by
  rintro ⟨g,h⟩
  have p := h 46 84 (by decide) (by decide) (by decide) (by decide)
  have q := h 92 84 (by decide) (by decide) (by decide) (by decide)
  rw [collision.1] at p
  rw [collision.2.1] at q
  omega

theorem other_samples : clock 80 126 = 5040 ∧ clock 128 17 = 128 ∧
    clock 128 17 ≠ 144 := by decide +kernel

/-- Shifting by one step swaps the two primitive scalar clocks on any
periodic pair. The unordered pair is consequently invariant under rotation. -/
theorem clock_swap {L : ℂ} {z : ℂ × ℂ} (hp : z ∈ periodicPts (step L)) :
    minimalPeriod (scalarReturn L) (step L z).1 = minimalPeriod (scalarReturn (-L)) z.2 ∧
    minimalPeriod (scalarReturn (-L)) (step L z).2 = minimalPeriod (scalarReturn L) z.1 := by
  have q : (step L)^[2] = Prod.map (scalarReturn L) (scalarReturn (-L)) := by
    funext w
    exact step_twice L w
  have mem : z ∈ periodicPts (Prod.map (scalarReturn L) (scalarReturn (-L))) := by
    obtain ⟨n,hn,e⟩ := hp
    rw [← q]
    exact ⟨n,hn,e.iterate 2⟩
  have m1 : z.1 ∈ periodicPts (scalarReturn L) := by
    obtain ⟨n,hn,e⟩ := mem
    exact ⟨n,hn,e.map (show Semiconj Prod.fst _ _ from fun _ => rfl)⟩
  have m2 : z.2 ∈ periodicPts (scalarReturn (-L)) := by
    obtain ⟨n,hn,e⟩ := mem
    exact ⟨n,hn,e.map (show Semiconj Prod.snd _ _ from fun _ => rfl)⟩
  have s : Semiconj (fun w => Complex.exp (L*w)) (scalarReturn (-L)) (scalarReturn L) := by
    intro w
    simp [scalarReturn]
  have t : Semiconj (fun w => Complex.exp (-L*w)) (scalarReturn L) (scalarReturn (-L)) := by
    intro w
    simp [scalarReturn]
  constructor
  · apply minimalPeriod_eq_minimalPeriod_iff.mpr
    refine fun n => ⟨fun e => ?_,fun e => e.map s⟩
    have h : IsPeriodicPt (scalarReturn (-L)) n (scalarReturn (-L) z.2) := by
      simpa only [step,scalarReturn,neg_neg] using e.map t
    rwa [isPeriodicPt_iff_minimalPeriod_dvd,minimalPeriod_apply m2,
      ← isPeriodicPt_iff_minimalPeriod_dvd] at h
  · apply minimalPeriod_eq_minimalPeriod_iff.mpr
    refine fun n => ⟨fun e => ?_,fun e => e.map t⟩
    have h : IsPeriodicPt (scalarReturn L) n (scalarReturn L z.1) := e.map s
    rwa [isPeriodicPt_iff_minimalPeriod_dvd,minimalPeriod_apply m1,
      ← isPeriodicPt_iff_minimalPeriod_dvd] at h
end Dottie
