import SuperZeta.Reciprocal
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith

/-! Actual exponents on the marked orbit. Both parities use the same two-step
return. This avoids any choice of logarithm or division by the parameter. -/

noncomputable section
namespace OrbStrip
open Filter Topology SuperZeta.Reciprocal
open scoped ComplexConjugate

def captured (L : ℂ) : Prop :=
  ∃ p, step L p = p ∧ Tendsto (capOrbit L) atTop (𝓝 p)

def ret (L z : ℂ) : ℂ := L * Complex.exp (-L * Complex.exp z)

def liftAt (L : ℂ) : ℕ → ℂ
  | 0 => 0
  | n + 1 => L * (capOrbit L n).2

def pairAt (L z : ℂ) : ℂ × ℂ :=
  (Complex.exp z, Complex.exp (-L * Complex.exp z))

theorem lift_first (L : ℂ) (n : ℕ) :
    Complex.exp (liftAt L n) = (capOrbit L n).1 := by
  cases n with
  | zero => simp [liftAt, capOrbit]
  | succ n => rfl

theorem lift_step (L : ℂ) (n : ℕ) :
    liftAt L (n + 2) = ret L (liftAt L n) := by
  change L * Complex.exp (-L * (capOrbit L n).1) =
    L * Complex.exp (-L * Complex.exp (liftAt L n))
  rw [lift_first]

theorem lift_even (L : ℂ) (n : ℕ) :
    liftAt L (2 * n) = (ret L)^[n] 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.mul_succ, lift_step, ih, Function.iterate_succ_apply']

theorem lift_odd (L : ℂ) (n : ℕ) :
    liftAt L (2 * n + 1) = (ret L)^[n] L := by
  induction n with
  | zero => simp [liftAt, capOrbit]
  | succ n ih =>
    rw [show 2 * (n + 1) + 1 = (2 * n + 1) + 2 by omega,
      lift_step, ih, Function.iterate_succ_apply']

theorem ret_derivative (L z : ℂ) :
    HasDerivAt (ret L) (-(ret L z) * (L * Complex.exp z)) z := by
  have h := (((Complex.hasDerivAt_exp z).const_mul (-L)).cexp).const_mul L
  change HasDerivAt (ret L)
    (L * (Complex.exp (-L * Complex.exp z) * (-L * Complex.exp z))) z at h
  rw [show -(ret L z) * (L * Complex.exp z) =
    L * (Complex.exp (-L * Complex.exp z) * (-L * Complex.exp z)) by unfold ret; ring]
  exact h

theorem fixed_pair {L z : ℂ} (hz : ret L z = z) :
    step L (pairAt L z) = pairAt L z := by
  change (Complex.exp (ret L z), Complex.exp (-L * Complex.exp z)) = _
  simp only [hz, pairAt]

theorem fixed_of_cap_limit {L : ℂ} {p : ℂ × ℂ}
    (hp : Tendsto (capOrbit L) atTop (𝓝 p)) : step L p = p := by
  have hc : Continuous (step L) := by unfold step; fun_prop
  have hs : Tendsto (fun n => capOrbit L (n + 1)) atTop (𝓝 p) :=
    (tendsto_add_atTop_iff_nat 1).mpr hp
  exact tendsto_nhds_unique ((hc.tendsto p).comp hp) hs

theorem captured_of_limit {L : ℂ} {p : ℂ × ℂ}
    (hp : Tendsto (capOrbit L) atTop (𝓝 p)) : captured L :=
  ⟨p, fixed_of_cap_limit hp, hp⟩

theorem cap_of_lift_limit {L z : ℂ}
    (hz : Tendsto (liftAt L) atTop (𝓝 z)) :
    Tendsto (capOrbit L) atTop (𝓝 (pairAt L z)) := by
  have hp : Tendsto (fun n => (capOrbit L n).1) atTop (𝓝 (Complex.exp z)) :=
    ((Complex.continuous_exp.tendsto z).comp hz).congr'
      (Eventually.of_forall (lift_first L))
  have hq : Tendsto (fun n => (capOrbit L n).2) atTop
      (𝓝 (Complex.exp (-L * Complex.exp z))) := by
    apply (tendsto_add_atTop_iff_nat 1).mp
    exact (Complex.continuous_exp.tendsto _).comp
      ((tendsto_const_nhds (x := -L)).mul hp)
  exact hp.prodMk_nhds hq

theorem combine_parities {α : Type*} [TopologicalSpace α] {u : ℕ → α} {z : α}
    (he : Tendsto (fun n => u (2*n)) atTop (𝓝 z))
    (ho : Tendsto (fun n => u (2*n+1)) atTop (𝓝 z)) :
    Tendsto u atTop (𝓝 z) := by
  refine tendsto_iff_forall_eventually_mem.mpr ?_
  intro S hS
  obtain ⟨N,hN⟩ := eventually_atTop.mp (he.eventually_mem hS)
  obtain ⟨M,hM⟩ := eventually_atTop.mp (ho.eventually_mem hS)
  refine eventually_atTop.mpr ⟨2*(N+M), ?_⟩
  intro n hn
  rcases (show n = 2*(n/2) ∨ n = 2*(n/2)+1 by omega) with h | h
  · rw [h]
    exact hN (n/2) (by omega)
  · rw [h]
    exact hM (n/2) (by omega)

theorem cap_of_seed_limits {L z : ℂ}
    (h0 : Tendsto (fun n => (ret L)^[n] 0) atTop (𝓝 z))
    (h1 : Tendsto (fun n => (ret L)^[n] L) atTop (𝓝 z)) :
    Tendsto (capOrbit L) atTop (𝓝 (pairAt L z)) := by
  apply cap_of_lift_limit
  apply combine_parities
  · simpa only [lift_even] using h0
  · simpa only [lift_odd] using h1

theorem captured_neg {L : ℂ} (h : captured L) : captured (-L) := by
  obtain ⟨p,_,hp⟩ := h
  apply captured_of_limit (p := p.swap)
  exact (hp.snd_nhds.prodMk_nhds hp.fst_nhds).congr'
    (Eventually.of_forall fun n => (cap_neg L n).symm)

theorem captured_conj {L : ℂ} (h : captured L) : captured (conj L) := by
  obtain ⟨p,_,hp⟩ := h
  have hc : Continuous conjugatePair := by unfold conjugatePair; fun_prop
  apply captured_of_limit (p := conjugatePair p)
  exact ((hc.tendsto p).comp hp).congr'
    (Eventually.of_forall fun n => (cap_conj L n).symm)

theorem captured_zero : captured 0 := by
  have he : ∀ n, capOrbit 0 n = (1,1) := by
    intro n
    cases n with
    | zero => rfl
    | succ n => simp [capOrbit, step]
  exact captured_of_limit ((tendsto_const_nhds (x := ((1,1) : ℂ × ℂ))).congr'
    (Eventually.of_forall fun n => (he n).symm))

end OrbStrip

#print axioms OrbStrip.cap_of_seed_limits
#print axioms OrbStrip.captured_neg
#print axioms OrbStrip.captured_conj
#print axioms OrbStrip.ret_derivative
