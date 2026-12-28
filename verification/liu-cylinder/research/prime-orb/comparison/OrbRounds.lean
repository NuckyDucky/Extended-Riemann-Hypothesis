import OAI.NumberTheory.Transcendence.Tensor.Diagonal.GrammarStep
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# A finite schedule of patch widths and separator areas

The schedule and compression arguments below are adapted from OpenAI
math, Tensor/Diagonal/GrammarStep.lean, revision
0a7d702ba75db81ba09de7600adeefcd637588c1 (Apache-2.0), with the project's
Lean 4.37 changes. The proof reuses the original stage, local catalogue,
bounds and terminal invariant. Only the current round may ask for a patch
or a separator. The numerical hypotheses are eventually available before
either finite list is supplied.
-/

noncomputable section
namespace PrimeOrb.Schedule
open Filter OAI.NumberTheory.Transcendence.Tensor.Diagonal
open Grammar Grammar.Params
set_option linter.concreteInstances false
set_option maxHeartbeats 1500000
set_option maxRecDepth 6500

variable (p : Params)

structure Rounds (m z t : ℕ) (s : Scale) (e : ℕ) : Prop where
  shrink : p.a = 2^(m+1)
  reserve : 4*p.a*p.K ≤ s.B 1
  initial : s.B m * 2^(s.B t) ≤ 2^(s.B (t+1))
  basic : 12*p.K ≤ s.B (t+1)
  buffer : p.buffer (width t s s.T) ≤ s.B (t+50)
  depth : p.depth (width t s s.T) (p.quota z s 0) ≤ s.D
  labels :
    overhead p.K e (area m s s.T) (p.cap t s s.T) (dim s.T) ≤ 2^(s.B (t+1))
  patch (r : ℕ) : r < s.T → p.CanPatch (width t s r)
  dimensions : dim s.T ≤ s.B 1
  final_width : (p.K+1) * width t s s.T + 3 ≤ s.B (t+14)
  final_cap : p.cap t s s.T ≤ 2^(s.B 1)

variable (m z t : ℕ) (s : Scale)

namespace Rounds

variable {p m z t s} {e : ℕ} (π : Rounds p m z t s e)
include π

theorem quota_drop {r} (hr : r < s.T) :
    p.quota z s (r+1) < p.quota z s r := by
  have ha : 1 < p.a := by rw [π.shrink]; exact Nat.one_lt_two_pow (by omega)
  rw [quota_step p z s hr]
  simpa using Nat.mul_lt_mul_of_pos_right ha (p.quota_pos z s (r+1))

theorem quota_start : terminals z s * s.B m ≤ p.quota z s 0 := by
  rw [quota, Nat.sub_zero, π.shrink, ← pow_mul, ← s.B_eq, mul_left_comm]
  apply Nat.mul_le_mul_left
  rw [← s.B_add]
  exact s.B_mono (by omega)

theorem terminals_le_quota (r) : 4*p.a*p.K * terminals z s ≤ p.quota z s r := by
  rw [mul_comm]
  exact (Nat.mul_le_mul_left _ π.reserve).trans
    (Nat.le_mul_of_pos_left _ (Nat.pow_pos p.apos))

theorem basic_width (r) : 12*p.K ≤ width t s r :=
  π.basic.trans (start_width t s r)

theorem buffer_le_cap {r} (hr : r ≤ s.T) :
    p.buffer (width t s r) ≤ p.cap t s r := by
  have h : s.B (t+50) ≤ p.cap t s r := by
    simpa [cap] using p.cap_mono t s (Nat.zero_le r)
  refine le_trans ?_ (π.buffer.trans h)
  unfold Params.buffer patchBits
  gcongr
  exact width_mono _ _ hr

theorem labels_ok {r d} (hr : r ≤ s.T) (hd : d ≤ dim r) :
    overhead p.K e (area m s r) (p.cap t s r) d ≤ 2^(width t s r) :=
  (overhead_mono (area_mono _ _ hr) (p.cap_mono _ _ hr) (hd.trans (dim_mono hr))).trans
    (π.labels.trans (Nat.pow_le_pow_right (by decide) (start_width _ _ _)))

theorem depth_ok {r} (hr : r ≤ s.T) :
    p.depth (width t s r) (p.quota z s r) ≤ s.D := by
  refine le_trans ?_ π.depth
  unfold Params.depth patchBits
  gcongr
  · exact width_mono _ _ hr
  · exact p.quota_anti _ _ (Nat.zero_le r)

end Rounds

variable {X : Type} {b : X → ℕ}
  (S : ∀ x, Slab (b x))

namespace Rounds

variable {p m z t s S} {e : ℕ} (π : Rounds p m z t s e)
include π

theorem start (hb : ∀ x, 0 < b x) (hs : ∀ x, (S x).Small (s.B m) (s.B t)) :
    Nonempty (p.Stage m z t s S 0) := by
  refine ⟨{
    D := Unit
    dim_le := by simp [dim]
    G := Init.gate
    ok := ⟨fun _ => by simp [Init.gate], fun _ => by simp [Init.gate], rfl, rfl⟩
    U := fun x => Init.kit (S x) (hb x) (hs x)
    well := fun x => ?_
    invariant := ?_
  }⟩
  · simpa [width, area] using
      Init.well (K := p.K) (Z := p.cap t s 0) (S x) (hb x) (hs x) π.initial
  · intro I _ a ha x j hj
    constructor
    · rw [Init.bundle _ _ _ hj]
      exact (Near.refl _).mono (err_nonneg _)
    · exact Init.budgeted _ _ _
        ((Nat.mul_le_mul_right _ ha).trans π.quota_start) (by simp)

theorem advance [HasPanelCert] [HasOpenLift] [SparseGenus]
    {r : ℕ} (hr : r < s.T) (u : p.Stage m z t s S r)
    (hb : ∀ x, b x ≤ area m s r)
    (sep : SepScheme (area m s r) p.rate p.K)
    (hsep : Nat.card sep.alphabet ≤ (area m s r + 2)^e) :
    Nonempty (p.Stage m z t s S (r+1)) := by
  have hw := π.basic_width r
  have h4 : 4 ≤ width t s r := by have := p.kpos; omega
  have hpos : 0 < width t s r := by omega
  choose L ref ready using fun x =>
    reset (u.well x) h4 (hb x) sep hsep (π.labels_ok hr.le u.dim_le)
  choose A h using fun x =>
    p.catalog (ready x) (π.patch r hr) u.G
  let refines x := Classical.choice (ref x)
  let := Fintype.ofFinite u.D
  refine ⟨{
    D := Extended u.D
    dim_le := ?_
    G := p.gate (width t s r) (p.quota z s r) u.G
    ok := p.gate_ok u.ok hpos (π.depth_ok hr.le)
    U := fun x => (A x).output.full
    well := ?_
    invariant := ?_
  }⟩
  · rw [extended_card]
    exact (Nat.add_le_add_right u.dim_le 4).trans (by unfold dim; omega)
  · intro x
    unfold width cap area
    rw [pow_succ', pow_succ', pow_succ', mul_assoc, mul_assoc, mul_assoc]
    exact (h x).well hw (π.buffer_le_cap hr.le)
  · intro I _ a ha x j hj
    obtain ⟨hn,hb⟩ := u.invariant a ha x j hj
    have hb' := hb.of_proj (fun i => (refines (a i)).toProj)
    have ht : 4*p.a*p.K * ∑ i, b (a i) ≤ p.quota z s r :=
      (Nat.mul_le_mul_left _ ha).trans (π.terminals_le_quota r)
    have ht' : ∑ i, b (a i) ≤ p.quota z s r :=
      (Nat.le_mul_of_pos_left _ (Nat.mul_pos (Nat.mul_pos (by decide) p.apos) p.kpos)).trans ht
    constructor
    · rw [← Kit.Refines.value (fun i => refines (a i))] at hn
      have drop := π.quota_drop hr
      exact hn.trans_budget (Step.near (fun i => h (a i)) hpos ht' u.ok hb') drop (by omega)
    · rw [ite_eq_right (by omega)]
      exact Step.budgeted (fun i => h (a i)) hpos ht (p.quota_step _ _ hr).le
        (π.depth_ok hr.le)

/-- The record width is a separate output constraint. -/
theorem finish (v : ℕ) (slack : t+14 ≤ v+100) (u : p.Stage m z t s S s.T) :
    Nonempty (Compression s z v S) := by
  refine ⟨{
    D := u.D
    dim := u.dim_le.trans π.dimensions
    costGate := u.G
    slope := u.ok.slope
    limit := u.ok.limit
    kit := fun x => (u.U x).trim
    tiny := fun x => (u.well x).tiny_trim (π.final_width.trans (s.B_mono slack)) π.final_cap
    near := ?_
    bounds := ?_
  }⟩
  · intro I _ a ha x j hj
    rw [Kit.Refines.value (fun i => (u.U (a i)).trimRefines), ← p.quota_end]
    exact (u.invariant a ha x j hj).1
  · intro I _ a ha x j hj c
    change u.G.Accept j (bill c) → _
    intro h
    have hb := (u.invariant a ha x j hj).2
    rw [ite_eq_right s.T_pos.ne', quota_end] at hb
    obtain ⟨hv,hd⟩ := hb.of_proj (fun i => (u.U (a i)).trimRefines.toProj) c h
    exact ⟨(size_le_volume p.qpos c).trans hv, hd, u.ok.nonpos h⟩

theorem compressAs (v : ℕ) (slack : t+14 ≤ v+100) [HasPanelCert] [HasOpenLift] [SparseGenus]
    (sep : ∀ r < s.T, ∃ c : SepScheme (area m s r) p.rate p.K,
      Nat.card c.alphabet ≤ (area m s r + 2)^e)
    (hb : ∀ x, 0 < b x) (hs : ∀ x, (S x).Small (s.B m) (s.B t)) :
    Nonempty (Compression s z v S) := by
  suffices h : ∀ r ≤ s.T, Nonempty (p.Stage m z t s S r) from
    π.finish v slack (Classical.choice (h s.T le_rfl))
  intro r hr
  induction r with
  | zero => exact π.start hb hs
  | succ r ih =>
    obtain ⟨u⟩ := ih (by omega)
    obtain ⟨sp,hsp⟩ := sep r hr
    refine π.advance hr u ?_ sp hsp
    intro x
    calc
      b x ≤ Nat.card (S x).V := by
        simpa using Nat.card_le_card_of_injective _ (S x).panel.root_injective
      _ ≤ s.B m := (hs x).size
      _ ≤ _ := by simpa [area] using area_mono m s (Nat.zero_le r)

theorem compress [HasPanelCert] [HasOpenLift] [SparseGenus]
    (sep : ∀ r < s.T, ∃ c : SepScheme (area m s r) p.rate p.K,
      Nat.card c.alphabet ≤ (area m s r + 2)^e)
    (hb : ∀ x, 0 < b x) (hs : ∀ x, (S x).Small (s.B m) (s.B t)) :
    Nonempty (Compression s z t S) :=
  π.compressAs t (by omega) sep hb hs

end Rounds

/-- Numerical tolerances are eventual. The geometric calls live on a finite schedule. -/
theorem prepare (e : ℕ) (ha : p.a = 2^(m+1)) :
    ∀ᶠ s in large, (∀ r < s.T, p.CanPatch (width t s r)) → Rounds p m z t s e := by
  filter_upwards [large_B (4*p.a*p.K), initial_slack m t, large_B (12*p.K),
    width_slack t ((p.H+p.M)*2) (p.K*p.q^p.K + p.B), depth_slack p z t,
    label_slack p m t e, dim_bound, width_slack t (p.K+1) 3,
    (cap_cost p t).close (by decide)]
    with s hres hini hbasic hbuf hdep hl hdim hwidth hcap calls
  have hb : s.B 1 ≤ s.B (t+1) := s.B_mono (by omega)
  refine ⟨ha,hres,hini,hbasic.trans hb,?_,hdep,
    hl.trans (Nat.pow_le_pow_right (by decide) hb),?_,
    hdim.trans (Cost.below s (by decide)).le,?_,hcap⟩
  · rw [buffer, patchBits, ← mul_assoc]
    exact hbuf.trans (s.B_mono (by omega))
  · exact calls
  · rw [add_comm]
    exact hwidth

end PrimeOrb.Schedule
end
#print axioms PrimeOrb.Schedule.Rounds.advance
#print axioms PrimeOrb.Schedule.Rounds.compressAs
#print axioms PrimeOrb.Schedule.Rounds.compress
#print axioms PrimeOrb.Schedule.prepare
