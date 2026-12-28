import OrbWindows

/-!
# Compression along a finite sequence of widths

Adapted from OpenAI math, Tensor/Diagonal/GrammarStep, revision
0a7d702ba75db81ba09de7600adeefcd637588c1 (Apache-2.0).
There can be fewer rounds than the scale index. The reserve at
the start pays for the library and the last quota stays unchanged.
The widths need only grow by a factor of at least 4096 per round.
-/
noncomputable section
namespace PrimeOrb.Flex
open Filter OAI.NumberTheory.Transcendence.Tensor.Diagonal
open Grammar Grammar.Params
set_option exponentiation.threshold 6100
set_option linter.concreteInstances false
set_option maxHeartbeats 1900000
set_option maxRecDepth 6400

def left (p : Params) (z : ℕ) (s : Scale) (R r : ℕ) :=
  p.a^(R-r) * (terminals z s * s.B 1)

theorem left_step (p : Params) (z : ℕ) (s : Scale) {R r : ℕ} (hr : r < R) :
    left p z s R r = p.a * left p z s R (r+1) := by
  rw [left,left,show R-r = R-(r+1)+1 by omega, pow_succ',mul_assoc]

theorem left_end (p : Params) (z : ℕ) (s : Scale) (R : ℕ) :
    left p z s R R = s.N * s.B z * s.B 1 := by simp [left,terminals]

theorem widen {n K w w' Z area : ℕ} {D : Type} {U : Kit n D}
    (h : Well U K w Z area) (le : w ≤ w') : Well U K w' Z area :=
  ⟨h.size,h.heat,h.charge,fun t => (h.records t).trans
    (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ le))⟩

/-- All estimates in this record are uniform over the schedule and round count. -/
structure Bounds (p : Params) (m z e : ℕ) (s : Scale) : Prop where
  reserve : 4*p.a*p.K ≤ s.B 1
  basic : 12*p.K ≤ s.B 1
  buffer : p.buffer (width 1005 s s.T) ≤ s.B (1005+50)
  depth : p.depth (width 1005 s s.T) (p.quota z s 0) ≤ s.D
  labels : overhead p.K e (area m s s.T) (p.cap 1005 s s.T) (dim s.T) ≤ 2^(s.B 1)
  dimensions : dim s.T ≤ s.B 1
  final_cap : p.cap 1005 s s.T ≤ 2^(s.B 1)

theorem eventual_bounds (p : Params) (m z e : ℕ) :
    ∀ᶠ s in large, Bounds p m z e s := by
  filter_upwards [large_B (4*p.a*p.K),large_B (12*p.K),
    width_slack 1005 ((p.H+p.M)*2) (p.K*p.q^p.K + p.B), depth_slack p z 1005,
    label_slack p m 1005 e, dim_bound, (cap_cost p 1005).close (by decide)]
    with s hres hbasic hbuf hdep hl hdim hcap
  refine ⟨hres,hbasic,?_,hdep,hl,hdim.trans (Cost.below s (by decide)).le,hcap⟩
  rw [buffer,patchBits,← mul_assoc]
  exact hbuf.trans (s.B_mono (by decide))

structure Path (p : Params) (m z e : ℕ) (s : Scale) (R u h : ℕ) (W : ℕ → ℕ) : Prop where
  base : Bounds p m z e s
  rounds : 0 < R
  limit : R ≤ s.T
  shrink : 1 < p.a
  stock : s.B m ≤ p.a^R
  initial : s.B m * 2^u ≤ 2^(W 0)
  lower (r : ℕ) : r ≤ R → s.B 1 ≤ W r
  upper (r : ℕ) : r ≤ R → W r ≤ width 1005 s s.T
  grows (r : ℕ) : r < R → 4096*W r ≤ W (r+1)
  patch (r : ℕ) : r < R → p.CanPatch (W r)
  final_width : (p.K+1) * W R + 3 ≤ h

variable {p : Params} {m z e R u h : ℕ} {s : Scale} {W : ℕ → ℕ}
namespace Path
variable (π : Path p m z e s R u h W)
include π

theorem drop {r} (hr : r < R) : left p z s R (r+1) < left p z s R r := by
  have hpos : 0 < left p z s R (r+1) :=
    Nat.mul_pos (Nat.pow_pos p.apos)
      (Nat.mul_pos (Nat.mul_pos s.N_pos (s.B_pos _)) (s.B_pos _))
  rw [left_step p z s hr]
  simpa using Nat.mul_lt_mul_of_pos_right π.shrink hpos

theorem start_supply : terminals z s * s.B m ≤ left p z s R 0 := by
  rw [left,Nat.sub_zero,mul_left_comm]
  exact Nat.mul_le_mul_left _ (π.stock.trans (Nat.le_mul_of_pos_right _ (s.B_pos _)))

theorem terminals_bound (r) : 4*p.a*p.K * terminals z s ≤ left p z s R r := by
  rw [mul_comm]
  exact (Nat.mul_le_mul_left _ π.base.reserve).trans
    (Nat.le_mul_of_pos_left _ (Nat.pow_pos p.apos))

theorem buffer_le_cap {r} (hr : r ≤ R) :
    p.buffer (W r) ≤ p.cap 1005 s r := by
  have h : s.B (1005+50) ≤ p.cap 1005 s r := by
    simpa [cap] using p.cap_mono 1005 s (Nat.zero_le r)
  refine le_trans ?_ (π.base.buffer.trans h)
  unfold Params.buffer patchBits
  gcongr
  exact π.upper _ hr

theorem labels_ok {r d} (hr : r ≤ R) (hd : d ≤ dim r) :
    overhead p.K e (area m s r) (p.cap 1005 s r) d ≤ 2^(W r) := by
  have le := hr.trans π.limit
  exact (overhead_mono (area_mono _ _ le) (p.cap_mono _ _ le) (hd.trans (dim_mono le))).trans
    (π.base.labels.trans (Nat.pow_le_pow_right (by decide) (π.lower _ hr)))

theorem depth_ok {r} (hr : r ≤ R) : p.depth (W r) (left p z s R r) ≤ s.D := by
  refine le_trans ?_ π.base.depth
  have wl := π.upper _ hr
  have ll : left p z s R r ≤ p.quota z s 0 := by
    unfold left quota
    rw [Nat.sub_zero]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right p.apos
      ((Nat.sub_le _ _).trans π.limit))
  unfold Params.depth patchBits
  gcongr

end Path

variable {X : Type} {b : X → ℕ}

structure Level (p : Params) (m z : ℕ) (s : Scale) (R : ℕ) (W : ℕ → ℕ)
    (S : ∀ x : X, Slab (b x)) (r : ℕ) where
  D : Type
  [finite : Finite D]
  dim_le : Nat.card D ≤ dim r
  G : CostGate D
  ok : GateOK G s.D
  U : ∀ x, Kit (b x) D
  well (x : X) : Well (U x) p.K (W r) (p.cap 1005 s r) (area m s r)
  invariant {I : Type} [Fintype I] (a : I → X)
      (ha : ∑ i, b (a i) ≤ terminals z s)
      (x : ∀ i, Fin (b (a i)) → Bool) (j : ℤ) (hj : j ≤ 0) :
    Near (err (left p z s R r)) ((2:ℝ)^j * ((∏ i, (S (a i)).value (x i) : ℤ) : ℝ))
      (bundleValue (fun i => U (a i)) G x j) ∧
    Budgeted (fun i => U (a i)) G x j p.q (left p z s R r)
      (if r = 0 then fun _ => True else fun v => -(s.D:ℤ) ≤ v)

attribute [instance] Level.finite

namespace Path

variable {S : ∀ x : X, Slab (b x)} (π : Path p m z e s R u h W)
include π

theorem start (hb : ∀ x, 0 < b x) (hs : ∀ x, (S x).Small (s.B m) u) :
    Nonempty (Level p m z s R W S 0) := by
  refine ⟨{
    D := Unit
    dim_le := by simp [dim]
    G := Init.gate
    ok := ⟨fun _ => by simp [Init.gate], fun _ => by simp [Init.gate], rfl, rfl⟩
    U := fun x => Init.kit (S x) (hb x) (hs x)
    well := fun x => ?_
    invariant := ?_
  }⟩
  · simpa [area] using
      Init.well (K := p.K) (Z := p.cap 1005 s 0) (S x) (hb x) (hs x) π.initial
  · intro I _ a ha x j hj
    constructor
    · rw [Init.bundle _ _ _ hj]
      exact (Near.refl _).mono (err_nonneg _)
    · exact Init.budgeted _ _ _
        ((Nat.mul_le_mul_right _ ha).trans π.start_supply) (by simp)

theorem advance [HasPanelCert] [HasOpenLift] [SparseGenus]
    {r : ℕ} (hr : r < R) (u : Level p m z s R W S r)
    (hb : ∀ x, b x ≤ area m s r)
    (sep : SepScheme (area m s r) p.rate p.K)
    (hsep : Nat.card sep.alphabet ≤ (area m s r + 2)^e) :
    Nonempty (Level p m z s R W S (r+1)) := by
  have hw := π.base.basic.trans (π.lower r hr.le)
  have h4 : 4 ≤ W r := by have := p.kpos; omega
  have hpos : 0 < W r := by omega
  choose L ref ready using fun x =>
    reset (u.well x) h4 (hb x) sep hsep (π.labels_ok hr.le u.dim_le)
  choose A h using fun x =>
    p.catalog (ready x) (π.patch r hr) u.G
  let refines x := Classical.choice (ref x)
  let := Fintype.ofFinite u.D
  refine ⟨{
    D := Extended u.D
    dim_le := ?_
    G := p.gate (W r) (left p z s R r) u.G
    ok := p.gate_ok u.ok hpos (π.depth_ok hr.le)
    U := fun x => (A x).output.full
    well := ?_
    invariant := ?_
  }⟩
  · rw [extended_card]
    exact (Nat.add_le_add_right u.dim_le 4).trans (by unfold dim; omega)
  · intro x
    refine widen ?_ (π.grows _ hr)
    unfold cap area
    rw [pow_succ', pow_succ', mul_assoc, mul_assoc]
    exact (h x).well hw (π.buffer_le_cap hr.le)
  · intro I _ a ha x j hj
    obtain ⟨hn,hb⟩ := u.invariant a ha x j hj
    have hb' := hb.of_proj (fun i => (refines (a i)).toProj)
    have ht : 4*p.a*p.K * ∑ i, b (a i) ≤ left p z s R r :=
      (Nat.mul_le_mul_left _ ha).trans (π.terminals_bound r)
    have ht' : ∑ i, b (a i) ≤ left p z s R r :=
      (Nat.le_mul_of_pos_left _ (Nat.mul_pos (Nat.mul_pos (by decide) p.apos) p.kpos)).trans ht
    constructor
    · rw [← Kit.Refines.value (fun i => refines (a i))] at hn
      have drop := π.drop hr
      exact hn.trans_budget (Step.near (fun i => h (a i)) hpos ht' u.ok hb') drop (by omega)
    · rw [ite_eq_right (by omega)]
      exact Step.budgeted (fun i => h (a i)) hpos ht (left_step p z s hr).le
        (π.depth_ok hr.le)

theorem finish (v : ℕ) (slack : h ≤ s.B (v+100)) (u : Level p m z s R W S R) :
    ∃ c : Compression s z v S, ∀ x, Nat.card (c.kit x).R ≤ 2^h := by
  have hc := (p.cap_mono 1005 s π.limit).trans π.base.final_cap
  refine ⟨{
    D := u.D
    dim := u.dim_le.trans ((dim_mono π.limit).trans π.base.dimensions)
    costGate := u.G
    slope := u.ok.slope
    limit := u.ok.limit
    kit := fun x => (u.U x).trim
    tiny := fun x => (u.well x).tiny_trim (π.final_width.trans slack) hc
    near := ?_
    bounds := ?_
  },fun x => ((u.well x).tiny_trim π.final_width hc).records⟩
  · intro I _ a ha x j hj
    rw [Kit.Refines.value (fun i => (u.U (a i)).trimRefines), ← left_end p z s R]
    exact (u.invariant a ha x j hj).1
  · intro I _ a ha x j hj c
    change u.G.Accept j (bill c) → _
    intro h
    have hb := (u.invariant a ha x j hj).2
    rw [ite_eq_right π.rounds.ne', left_end] at hb
    obtain ⟨hv,hd⟩ := hb.of_proj (fun i => (u.U (a i)).trimRefines.toProj) c h
    exact ⟨(size_le_volume p.qpos c).trans hv, hd, u.ok.nonpos h⟩

theorem compress (v : ℕ) (slack : h ≤ s.B (v+100)) [HasPanelCert] [HasOpenLift] [SparseGenus]
    (sep : ∀ r < R, ∃ c : SepScheme (area m s r) p.rate p.K,
      Nat.card c.alphabet ≤ (area m s r + 2)^e)
    (hb : ∀ x, 0 < b x) (hs : ∀ x, (S x).Small (s.B m) u) :
    ∃ c : Compression s z v S, ∀ x, Nat.card (c.kit x).R ≤ 2^h := by
  suffices h : ∀ r ≤ R, Nonempty (Level p m z s R W S r) from
    π.finish v slack (Classical.choice (h R le_rfl))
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

end Path
end PrimeOrb.Flex
end
#print axioms PrimeOrb.Flex.widen
#print axioms PrimeOrb.Flex.eventual_bounds
#print axioms PrimeOrb.Flex.Path.advance
#print axioms PrimeOrb.Flex.Path.finish
#print axioms PrimeOrb.Flex.Path.compress
