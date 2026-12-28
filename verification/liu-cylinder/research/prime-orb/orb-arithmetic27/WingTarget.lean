import WingLow
import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.Multiply
import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.Action
import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Geometry.Tactic

/-! ## The boost remains valid down to slope zero

Adapted from Resonance/Tangent/{Target,Zones,Power,Boost,API,Transfer}, OpenAI math revision
0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
Only the contact region, input support and circuit setup change. The original strip and multiplication bounds remain valid.
-/
noncomputable section
set_option linter.concreteInstances false
set_option maxRecDepth 5000
set_option maxHeartbeats 950000
attribute [local irreducible] OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.count OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.W OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.extent


open OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Spread
open OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent
open OAI.NumberTheory.Transcendence.Tensor (Plane)
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params
variable {q : ℕ} (p : Params q)

/-- Horizontal range (in coordinate per degree) and slope range
where the boost is proved. -/
def fanRegion : Set Plane :=
  {P | P 0 / p.k ∈ Set.Icc (1 + 2 * p.eta) (q - 2 * p.eta) ∧
       slope P ∈ Set.Icc 0 p.T}

/-- Boosted depth on the target region, zero off it. -/
def fanDepth : Plane → ℝ :=
  p.fanRegion.indicator fun P => p.c * (1 + p.sigma) * p.k * p.psi (P 0 / p.k)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent
open OAI.NumberTheory.Transcendence.Tensor (Plane)

variable {q : ℕ} {p : Params q} (l : Tangent p p.psi)

variable {l} {i j : ℕ} {P Q : Plane}

/-- Part of the target region where this particular tangent makes fanContact. -/
def fanContact (l : Tangent p p.psi) : Set Plane :=
  {P ∈ p.fanRegion | l.A * (P 0 / p.k) + l.C = p.psi (P 0 / p.k)}

theorem fanCover (p : Params q) :
    ∃ S : Finset (Tangent p p.psi), ∀ P ∈ p.fanRegion, ∃ l ∈ S, P ∈ l.fanContact := by
  obtain ⟨S, hS⟩ := p.psi_cover.2
  refine ⟨S, fun P hP => ?_⟩
  obtain ⟨l, hl, h⟩ := hS _ hP.1
  exact ⟨l, hl, hP, h⟩

theorem fanContact_zone : l.fanContact ⊆ l.zone p.k := by
  rintro P ⟨⟨⟨hl, hu⟩, hs⟩, he⟩
  have hin : P 0 / p.k ∈ Set.Icc 1 (q : ℝ) :=
    ⟨by linarith [p.eta_pos], by linarith [p.eta_pos]⟩
  have hp : 0 < P 0 := lt_of_lt_of_le zero_lt_one (hz_one p.k_pos hin.1)
  refine ⟨?_, ?_, ?_⟩
  · by_contra! h
    linarith [l.gap _ hin h, p.zeta_pos]
  · rw [← le_div_iff₀ hp]
    exact le_trans (by linarith [p.T_pos]) hs.1
  · rw [← div_lt_iff₀ hp]
    exact hs.2.trans_lt (by pulse_bound p)

theorem fanContact_strip_unit (h : P ∈ l.fanContact) : (p.k : ℝ)⁻¹ • P ∈ l.strip 1 := by
  have hs := zone_strip (fanContact_zone h)
  change |P 0 / p.k - l.t0| ≤ _ at hs
  simpa [strip, dev, div_eq_inv_mul] using hs

theorem fanGoal_bound (h : P ∈ l.fanContact) : goal p P ≤ l.aff p.k P + p.zeta := by
  rw [slope_decomp p.k_pos, h.2]
  have hZ := fanContact_zone h
  have hx := zone_upper p.k_pos le_rfl hZ
  have hy : P 1 ≤ p.T * P 0 :=
    (div_le_iff₀ (zone_pos p.k_pos hZ)).mp h.1.2.2
  have hz : p.psi (P 0 / p.k) ≤ q := p.psi_cover.1 _ (zone_band hZ)
  have hsum :
      p.sigma * p.k * p.psi (P 0 / p.k) +
        p.kappa * (2 * p.T * P 0 + P 1) ≤ p.zeta := by
    pulse_bound p [hx, hy, hz]
  unfold goal
  linear_combination hsum

theorem fanGoal_small (h : P ∈ l.fanContact) : goal p P ≤ p.B ^ 4 :=
  (fanGoal_bound h).trans (zone_paid p.k_pos le_rfl (fanContact_zone h))

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent

section
/-!
### Depth transfer (statement)

The depth model abstracts the radial-probe calculus, `Supports` the
availability of depth from cell holdings. `Seeded` is the output of
probe propagation (t:good). See `fanDepth` for the explicit region
and profile, as in (t:boost).
-/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Spread

open OAI.NumberTheory.Transcendence.Tensor (Plane)
open Probes (Depth)

/-- Whenever all main nodes have the seed depth as provided by
propagation, the difference between a pulse output and the scrambled
input reaches the boosted depth. -/
def DepthTransfer : Prop :=
  ∀ {q : ℕ} [Fact q.Prime] {p : Params q} {E : Type} {V : View Plane E} {n : ℕ}
    {s : Setup p V n (ZMod q)} {D : Depth q E} {o : Sig n E (ZMod q)},
    Pulse s o → D.Supports V → s.Seeded D →
      ∀ j, D.Has (D.ι ((o - s.b) j)) p.fanDepth

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Spread
end

section
/-!
### Recovering the power

We apply filtered multiplication to each pair of bins, linearity across
the fans, and controller compatibility across the two branches. Then
cancel the lower packet in the graded quotient: we can even do this
locally, at each stage independently, because the product we compare
to is already made of two upward factors.

Thus in the quotient the pulse computes an ordinary power: the power
of a single representative.
-/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent
open OAI.NumberTheory.Transcendence.Tensor (Plane)

open Probes (Depth)

variable {q : ℕ} {p : Params q} {l : Tangent p p.psi} {E : Type} {D : Depth q E}
  {n : ℕ} {V : View Plane E} {s : Setup p V n (ZMod q)}

/-- Held vectors get their cell support; derived vectors at the relevant
degrees and heights are ready. -/
structure FanContext (s : Setup p V n (ZMod q)) (D : Depth q E) : Prop where
  cell : ∀ {U : Cell} {x : Sig n E (ZMod q)}, Held V U x → Deep p (lift D x) U.support
  ready : ∀ {i h : ℕ} {x}, Derived s i h x → i ≤ p.k → h ≤ 4 * p.k → Ready p D i x

variable {i h : ℕ} {x y : Sig n E (ZMod q)} {U : Cell}

namespace FanContext

variable (t : FanContext s D)

include t

theorem permWall : PermWall p D s.ctrl := by
  intro j
  let z := fun a => permEntry (ZMod q) s.ctrl a j
  have hz : Held V p.S z := fun a =>
    s.hctrl.map fun π => if j = π.symm a then 1 else 0
  exact (t.cell hz).mono p.S_lower

theorem wall_off {b : p.Bin} (hx : Held V (U ⊔ s.walls.poly b) x) :
    High p (lift D x) (off b) :=
  (t.cell (hx.mono le_sup_right)).high fun P h => h.2.trans (s.walls.wall b P h.1)

private theorem slope_tight (l : Tangent p p.psi) (hx : Ready p D i x)
    (hw : Held V U x) {S : Set Plane}
    (h : ∀ {P : Plane}, p.eta ≤ P 0 → U.support P ≤ p.B ^ 4 → P ∈ S) :
    l.Tight i (l.rep D i x) S := by
  refine (hx.tighten l ?_).enlarge Set.inter_subset_right
  refine (t.cell hw).high fun P hp => le_of_not_ge fun hs => hp.2 (h ?_ hs)
  exact le_trans (by pulse_bound p) (zone_one hx.pos hp.1)

theorem slope_up (l : Tangent p p.psi) (hx : Ready p D i x) (hw : Held V p.Kup x) :
    l.Tight i (l.rep D i x) (up p) :=
  t.slope_tight l hx hw fun h hs => (p.Kup_slope h hs).le

theorem slope_down (l : Tangent p p.psi) (hx : Ready p D i x) (hU : U = p.inputCell ∨ U = p.Kdown)
    (hw : Held V U x) : l.Tight i (l.rep D i x) (down p) := by
  refine t.slope_tight l hx hw ?_
  rcases hU with rfl | rfl
  · exact fun h hs => (p.input_slope h hs).le
  · exact fun h hs => (p.Kdown_slope h hs).le

theorem upper (l : Tangent p p.psi) (hx : Ready p D i x) (hw : Held V p.Kup x) :
    l.Tight i (l.rep D i x) {P | 0 ≤ P 1} := by
  refine ((hx.tight l).inter (t.slope_up l hx hw)).enlarge ?_
  rintro P ⟨hz, hs⟩
  have := (le_div_iff₀ (zone_pos hx.pos hz)).mp
    (show 0 ≤ slope P from le_trans (by linarith [p.g_pos]) hs)
  rwa [zero_mul] at this

theorem lower (l : Tangent p p.psi) (hx : Ready p D i x) (hw : Held V p.Kdown x) :
    l.Tight i (l.rep D i x) {P | P 1 < 0} := by
  refine ((hx.tight l).inter (t.slope_down l hx (.inr rfl) hw)).enlarge ?_
  rintro P ⟨hz, hs⟩
  have hn : slope P < 0 := lt_of_le_of_lt hs (by linarith [p.g_pos])
  have := (div_lt_iff₀ (zone_pos hx.pos hz)).mp hn
  rwa [zero_mul] at this

/-- Branch output represents the product. -/
theorem branch (l : Tangent p p.psi) (hik : i + 1 ≤ p.k) (hh : h + 1 ≤ 4 * p.k)
    (hU : U = p.inputCell ∨ U = p.Kdown) {g : Branch p n E (ZMod q)}
    (hg : g.Valid V s.walls U x y) (dx : Derived s 1 h x) (dy : Derived s i h y) :
    l.Cong (i + 1) (l.rep D (i + 1) (g.out (i + 1))) (l.rep D 1 x * l.rep D i y) := by
  have hcom : p.Kcom ≤ U := by
    rcases hU with rfl | rfl
    · exact p.Kcom_le_inputCell
    · exact p.Kcom_le_Kdown
  have rx := t.ready dx (by omega) (by omega)
  have ry := t.ready dy (by omega) (by omega)
  have rout := t.ready (hg.derived_out hcom dx dy) hik hh
  have rb b := t.ready (hg.derived_x hcom dx b) rx.le (by omega)
  have rc c := t.ready (hg.derived_y dy c) ry.le (by omega)
  have rw' b c w (hw : w ∈ retained (i + 1) b c) :=
    t.ready (hg.derived_w hcom dx dy (mem_retained.mp hw)) hik hh
  -- Expand both factors into packet representatives.
  have mx : l.Cong 1 (l.rep D 1 x) (∑ b, l.rep D 1 (g.x b)) := by
    apply rx.cong
    rw [← hg.sum_x]
    exact Models.sum fun b _ => (rb b).models l
  have my : l.Cong i (l.rep D i y) (∑ c, l.rep D i (g.y c)) := by
    apply ry.cong
    rw [← hg.sum_y]
    exact Models.sum fun c _ => (rc c).models l
  -- Expand the output similarly, and compare at each pair of bins.
  refine (rout.cong (Models.sum fun b _ =>
    Models.sum fun c _ => Models.sum fun w hw => (rw' b c w hw).models l)).trans ?_
  have hm := mx.mul my
  rw [add_comm 1 i] at hm
  simp_rw [Finset.sum_mul, Finset.mul_sum] at hm
  refine (Cong.sum fun b _ => Cong.sum fun c _ => ?_).trans hm.symm
  exact multiply hik (rb b) (rc c)
    (t.wall_off (hg.held_x b)) (t.wall_off (hg.held_y c))
    (t.slope_down l (rb b) hU ((hg.held_x b).mono le_sup_left))
    (t.slope_up l (rc c) ((hg.held_y c).mono le_sup_left))
    (fun _ => mem_retained) (rw' b c)
    (fun w => t.wall_off (hg.held_w b c w)) (hg.sum_w b c)

variable {u a v : Sig n E (ZMod q)} {f : Fork p n E (ZMod q)}

theorem ready_u (hr : Run s u a i v) : Ready p D 1 u :=
  t.ready hr.derived_u p.k_pos (by have := p.k_pos; omega)

theorem ready_v (hr : Run s u a i v) (hik : i ≤ p.k) : Ready p D i v :=
  t.ready hr.derived hik (by omega)

/-- The two branches combine to one multiplication. -/
theorem fork (l : Tangent p p.psi) (hr : Run s u a i v)
    (hf : f.Valid s a v) (hik : i + 1 ≤ p.k) :
    l.Cong (i + 1) (l.rep D (i + 1) (f.raw s.ctrl (i + 1))) (l.rep D 1 u * l.rep D i v) := by
  -- Branch inputs, at height 3i+1.
  have dY : Derived s 1 (3 * i + 1) s.Y := Derived.input.mono (by omega)
  have dinv := hr.derived.perm s.hctrl_inv
  have da := hr.derived_a.mono (show 1 ≤ 3 * i + 1 by omega)
  have dv := hr.derived.mono (Nat.le_succ _)
  have rY := t.ready dY p.k_pos (by omega)
  have rb := t.ready s.derived_b p.k_pos (by omega)
  have ra := t.ready da p.k_pos (by omega)
  have rv := t.ready_v hr (by omega)
  have rinv := t.ready dinv rv.le (by omega)
  -- First branch, after permutation, represents b times v.
  have df := hf.fst.derived_out p.Kcom_le_inputCell dY dinv
  have rf := t.ready df hik (by omega)
  have rp := t.ready (df.perm s.hctrl) hik (by omega)
  have first : l.Cong (i + 1) (l.rep D (i + 1) (scramble s.ctrl (f.fst.out (i + 1))))
      (l.rep D 1 s.b * l.rep D i v) := by
    refine (rf.action l rp t.permWall).trans ?_
    have br := t.branch l hik (by omega) (.inl rfl) hf.fst dY dinv
    refine (br.action t.permWall).trans ?_
    rw [map_mul, add_comm i 1]
    refine (rY.action l rb t.permWall).symm.mul ?_
    simpa only [act_inv, RingEquiv.apply_symm_apply] using
      (rv.action l rinv t.permWall.inv).action t.permWall
  -- Second branch represents a times v. Combine.
  have rs := t.ready (hf.snd.derived_out p.Kcom_le_Kdown da dv) hik (by omega)
  have second := t.branch l hik (by omega) (.inr rfl) hf.snd da dv
  have rr := t.ready (hr.derived_raw hf) hik (by omega)
  refine (rr.cong ((rp.models l).sub (rs.models l))).trans ((first.sub second).trans ?_)
  rw [← sub_mul, add_comm i 1]
  refine Cong.mul ?_ (rv.tight l).reflCong
  apply Cong.symm
  apply (t.ready_u hr).cong
  rw [← show s.b - a = u by rw [← hr.initial.add_eq, add_sub_cancel_right]]
  exact (rb.models l).sub (ra.models l)

/-- The gap split of an already upper-localized result preserves it
modulo the ideal: possible shallowness of the difference would have to
be simultaneously upstairs and downstairs. -/
theorem gap {z : Sig n E (ZMod q)}
    (hz : Ready p D i z) (hx : Ready p D i x) (hy : Ready p D i y)
    (sp : Gap p V z x y) (h : l.Tight i (l.rep D i z) {P | 0 ≤ P 1}) :
    l.Cong i (l.rep D i x) (l.rep D i z) := by
  have hc : l.Cong i (l.rep D i y) (l.rep D i z - l.rep D i x) := by
    apply hy.cong
    rw [← show z - x = y by rw [← sp.add_eq, add_sub_cancel_left]]
    exact (hz.models l).sub (hx.models l)
  apply Cong.symm
  refine ⟨h.univ, ?_⟩
  exact ((hc.tight (t.lower l hy sp.held_down)).inter (h.sub (t.upper l hx sp.held_up))).enlarge
    (fun P hp => not_lt_of_ge (show 0 ≤ P 1 from hp.2) hp.1)

theorem step (l : Tangent p p.psi) (hr : Run s u a i v)
    (hf : f.Valid s a v) (hik : i + 1 ≤ p.k)
    (sp : Gap p V (f.raw s.ctrl (i + 1)) x y) :
    l.Cong (i + 1) (l.rep D (i + 1) x) (l.rep D 1 u * l.rep D i v) := by
  have dz := hr.derived_raw hf
  have rz := t.ready dz hik (by omega)
  have rx := t.ready (dz.gap sp) hik (by omega)
  have ry := t.ready (dz.gap_down sp) hik (by omega)
  have hf' := t.fork l hr hf hik
  refine (t.gap rz rx ry sp (hf'.symm.tight ?_)).trans hf'
  rw [add_comm i 1]
  exact (t.upper l (t.ready_u hr) hr.initial.held_up).mul
    (t.upper l (t.ready_v hr (by omega)) hr.held) fun P hp Q hq =>
      show 0 ≤ P 1 + Q 1 from add_nonneg hp hq

theorem run (l : Tangent p p.psi) (hr : Run s u a i v) (hik : i ≤ p.k) :
    l.Cong i (l.rep D i v) ((l.rep D 1 u) ^ i) := by
  induction hr with
  | start sp =>
    rw [pow_one]
    exact ((t.ready_u (.start sp)).tight l).reflCong
  | step prev hf sp ih =>
    refine (t.step l prev hf hik sp).trans ?_
    rw [pow_succ', Nat.add_comm _ 1]
    exact ((t.ready_u prev).tight l).reflCong.mul (ih (by omega))

theorem raw (l : Tangent p p.psi) (hr : Run s u a i v)
    (hf : f.Valid s a v) (hik : i + 1 ≤ p.k) :
    l.Cong (i + 1) (l.rep D (i + 1) (f.raw s.ctrl (i + 1))) ((l.rep D 1 u) ^ (i + 1)) := by
  refine (t.fork l hr hf hik).trans ?_
  rw [pow_succ', Nat.add_comm i 1]
  exact ((t.ready_u hr).tight l).reflCong.mul (t.run l hr (by omega))

/-- **Power in the graded quotient** (t:power, final degree). -/
theorem power (l : Tangent p p.psi) {o : Sig n E (ZMod q)} (ho : Pulse s o) :
    Ready p D p.k o ∧ ∃ u a, Gap p V s.b u a ∧ Ready p D 1 u ∧
      l.Cong p.k (l.rep D p.k o) ((l.rep D 1 u) ^ p.k) := by
  refine ⟨t.ready ho.derived le_rfl (by omega), ?_⟩
  rcases ho with ⟨_, ⟨u, a, _, hr, hf⟩, rfl⟩
  refine ⟨u, a, hr.initial, t.ready_u hr, ?_⟩
  have e := Nat.sub_add_cancel p.k_pos
  simpa only [e] using t.raw l hr hf e.le

end FanContext

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent
end

section
/-!
### Frobenius and the boost

The exponent in the power computation is a power of q, so *before*
passing to the quotient we have an exact identity: the power of a
representative plus that of the remainder recovers the genuine
signal. (No Frobenius fixed-point property on general
formal vectors is needed.) We check depth after this rewrite on the
fanContact set of the tangent, then take the finite maximum.
-/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent
open OAI.NumberTheory.Transcendence.Tensor (Plane)

open Probes (Depth)

variable {q : ℕ} {p : Params q} {l : Tangent p p.psi} {E : Type} {D : Depth q E}
  {n : ℕ} {V : View Plane E} {s : Setup p V n (ZMod q)}

variable {o u a : Sig n E (ZMod q)}

theorem Deep.fan_pow_k {x : Vec D n} {f : Plane → ℝ} (hx : Deep p x f) :
    Deep p (x ^ p.k) (fun P => p.k * f ((p.k : ℝ)⁻¹ • P)) := by
  obtain ⟨j, hj⟩ := p.k_pow
  intro a
  simp only [hj, Pi.pow_apply, Nat.cast_pow]
  exact ((hx a).pow j).mono fun _ => (mul_left_comm ..).le

private theorem high_unit (l : Tangent p p.psi) (hu : Ready p D 1 u) :
    High p ((l.rem D 1 u) ^ p.k) l.fanContact := by
  refine (hu.rem_high l).fan_pow_k.high fun _ hp => ?_
  rw [cap_on (fanContact_strip_unit hp)]
  exact le_mul_of_one_le_left (by positivity) (by exact_mod_cast p.k_pos)

private theorem high_lower (l : Tangent p p.psi) (t : FanContext s D)
    (ha : Held V p.Kdown a) : High p (lift D a) l.fanContact := by
  refine (t.cell ha).high fun P hp => ?_
  have hz := fanContact_zone hp
  have h1 := zone_one p.k_pos hz
  refine le_trans ?_ (p.Kdown_lower (zone_pos p.k_pos hz)
    (le_trans (by linarith [p.g_pos]) hp.1.2.1))
  pulse_bound p [h1]

variable [Fact q.Prime]

/-- Frobenius fixes genuine vectors. -/
theorem fan_pow_fix (p : Params q) (D : Depth q E) (u : Sig n E (ZMod q)) :
    (lift D u) ^ p.k = lift D u := by
  obtain ⟨j, hj⟩ := p.k_pow
  rw [← map_pow, hj]
  congr 1
  funext i e
  exact ZMod.pow_card_pow _

private theorem rem_pow :
    (l.rem D 1 u) ^ p.k = lift D u - (l.rep D 1 u) ^ p.k := by
  have hh (x y : Vec D n) : (x - y) ^ p.k = x ^ p.k - y ^ p.k := by
    obtain ⟨j, hj⟩ := p.k_pow
    rw [hj]
    funext i
    simp only [Pi.pow_apply, Pi.sub_apply]
    exact sub_pow_char_pow ..
  rw [rem, hh, fan_pow_fix]

/-- Boost for one tangent, on its fanContact set. -/
theorem FanContext.local_boost (t : FanContext s D) (l : Tangent p p.psi) (ho : Pulse s o) :
    Deep p (lift D (o - s.b)) (l.fanContact.indicator (goal p)) := by
  obtain ⟨ro, u, a, sp, ru, hc⟩ := t.power l ho
  have h :
      lift D (o - s.b) = (l.rep D p.k o - (l.rep D 1 u) ^ p.k) +
        (l.rem D p.k o - (l.rem D 1 u) ^ p.k - lift D a) := by
    rw [rem_pow, rem, ← sp.add_eq, map_sub, map_add]
    abel
  rw [h]
  apply Deep.add
  · refine (hc.err.sup Deep.bot).mono fun P => ?_
    by_cases hp : P ∈ l.fanContact
    · rw [Set.indicator_of_mem hp, ask_off (Set.notMem_empty _)]
      exact le_max_of_le_left (fanGoal_bound hp)
    · rw [Set.indicator_of_notMem hp]
      exact le_max_right _ _
  · have hout : High p (l.rem D p.k o) l.fanContact :=
      (ro.rem_high l).restrict (fanContact_zone.trans zone_strip)
    refine ((hout.sub (high_unit l ru)).sub (high_lower l t sp.held_down)).mono fun P => ?_
    by_cases hp : P ∈ l.fanContact
    · rw [Set.indicator_of_mem hp, cap_on hp]
      exact fanGoal_small hp
    · rw [Set.indicator_of_notMem hp]
      exact cap_nonneg

theorem FanContext.boost (t : FanContext s D) (ho : Pulse s o) (j : Fin n) :
    D.Has (D.ι ((o - s.b) j)) p.fanDepth := by
  obtain ⟨S, hS⟩ := fanCover p
  refine Depth.cover_finset (fun l (_ : l ∈ S) => t.local_boost l ho j) fun P h => ?_
  have hp : P ∈ p.fanRegion := by
    by_contra hn
    rw [Params.fanDepth, Set.indicator_of_notMem hn] at h
    exact lt_irrefl _ h
  obtain ⟨l, hl, hm⟩ := hS P hp
  refine ⟨l, hl, ?_⟩
  rw [Params.fanDepth, Set.indicator_of_mem hp, Set.indicator_of_mem hm]
  simp only [goal, mul_assoc, le_refl]

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent
end

section
/-!
### Depth transfer (t:transfer)

We conclude by unpacking the input bounds in units of c and applying
the localization result.
-/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Spread

open OAI.NumberTheory.Transcendence.Tensor (Plane)
open Probes (Depth)

namespace Tangent

variable {q : ℕ} {p : Params q} {E : Type} {V : View Plane E} {D : Depth q E}
  {n : ℕ} {s : Setup p V n (ZMod q)}

private theorem cell_depth (hsup : D.Supports V) {U : Cell} {x : Sig n E (ZMod q)}
    (hx : Held V U x) : Deep p (lift D x) U.support :=
  fun j => (hsup (hx j)).mono fun P =>
    mul_le_of_le_one_left (U.support_nonneg P) (by pulse_bound p)

private theorem context (hsup : D.Supports V) (hseed : s.Seeded D) : FanContext s D := by
  refine ⟨fun hx => cell_depth hsup hx, ?_⟩
  intro i h x hx hi hh
  have hband : Deep p (lift D x) (fun P => p.seedDep i P / p.c) :=
    fun j => (hseed hx hi hh j).mono fun _ => (mul_div_cancel₀ _ p.c_pos.ne').le
  refine ⟨hx.pos, hi, _, (cell_depth hsup hx.held).sup hband, ?_, ?_⟩
  · intro P
    apply le_max_of_le_left
    rw [mul_max_of_nonneg _ _ p.W_pos.le, mul_zero]
    exact max_le (p.Kcom.support_nonneg P) (p.Kcom_lower P)
  · intro P hp
    apply le_max_of_le_right
    rw [Params.seedDep, ite_eq_left ⟨hp.1, hp.2⟩, mul_assoc, mul_div_cancel_left₀ _ p.c_pos.ne']

end Tangent

/-- **Depth transfer** for the filtered pulse in a depth model. -/
theorem depthTransfer : DepthTransfer := by
  intro q hq p E V n s D o ho hsup hseed
  exact (Tangent.context hsup hseed).boost ho

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Spread
end

#print axioms OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.FanContext.boost
#print axioms OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Spread.depthTransfer
