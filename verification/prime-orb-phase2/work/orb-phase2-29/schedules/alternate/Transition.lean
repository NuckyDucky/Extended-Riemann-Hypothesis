import Barrier

/-!
Localize the first inaccessible level to a single cut deck.  Quantitative
bounds and the projected bundle computation adapt Tensor/Diagonal/GrammarStep
(OpenAI math, 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0).
-/
noncomputable section
namespace PrimeOrb.Barrier
open Filter OAI.NumberTheory.Transcendence.Tensor.Diagonal
open Grammar Grammar.Params

set_option exponentiation.threshold 6100
set_option maxRecDepth 6500
set_option maxHeartbeats 2100000
set_option linter.concreteInstances false

def Stalled (p : Params) (w : ℕ) : Prop :=
  ∃ (b Z n : ℕ) (D : Type) (_ : Finite D) (G : CostGate D)
    (L : CutDeck b D p.rate p.K), Ready L w Z n ∧
      ¬ ∃ A : L.Catalog (Extended D), p.Correct w Z n G A

theorem budget (p : Params) (u : Run) (e : ℕ) :
    ∀ᶠ s in large, ∀ r < rounds u s, ∀ d ≤ dim r,
      overhead p.K e (area u.m s r) (bank p u s r) d ≤ 2^(width u.t s r) := by
  have a : Cost 5 (fun s => area u.m s (rounds u s)) := by
    simp only [area,rounds,pow_mul]
    exact (Cost.const (12^u.d)).powT.mul (Cost.B _)
  have b := bank_cost p u
  have one := Cost.const 1
  have two := Cost.const 2
  have profile := (a.add one).mul (two.mul
    ((Cost.const (p.K+1)).mul (((two.mul b).add one).pow_aux (dims u))))
  have cert := (((a.add a).add two).pow 1000).mul ((a.add two).pow e)
  have label := profile.mul cert
  have all := (((label.mul ((label.mul (Cost.const 4)).pow 4)).add two).pow p.K).close
    (by decide)
  filter_upwards [all] with s h r hr d hd
  refine (overhead_mono (area_mono _ _ hr.le) (p.cap_mono _ _ hr.le)
    (hd.trans (dim_mono hr.le))).trans ?_
  exact h.trans (Nat.pow_le_pow_right (by decide)
    ((s.B_mono (show 1 ≤ u.t+1 by omega)).trans (start_width ..)))

theorem depth_budget (p : Params) (u : Run) :
    ∀ᶠ s in large, ∀ r, r ≤ rounds u s →
      p.depth (width u.t s r) (left p u s r) ≤ s.D := by
  have x := (Cost.const (2*p.L)).mul ((Cost.const 2).mul (Cost.B (u.t+1+12*u.d)))
  have y := (Cost.const (p.a^u.d)).powT.mul ((Cost.B u.z).mul (Cost.B 1))
  filter_upwards [(x.mul y).close (by decide)] with s h r hr
  have h' : 2^(s.B 1) ≤ s.N :=
    Nat.pow_le_pow_right (by decide) (s.B_mono (by decide))
  have last : p.depth (width u.t s (rounds u s)) (left p u s 0) ≤ s.D := by
    rw [width_last,depth,patchBits,left,Flex.left,terminals,rounds,Nat.sub_zero,pow_mul,
      Scale.D,pow_two]
    exact le_of_eq_of_le (by ac_rfl) (Nat.mul_le_mul_left s.N (h.trans h'))
  refine le_trans ?_ last
  unfold Params.depth patchBits left Flex.left
  gcongr
  · exact width_mono _ _ hr
  · exact p.apos
  · omega

theorem locate (p : Params) (u : Run) {e : ℕ} (shrink : 1 < p.a)
    (sep : Schedule.Separators p e) :
    ∀ᶠ s in large, ∀ r < rounds u s, Broken p u s r →
      12*p.K ≤ width u.t s r ∧ Stalled p (width u.t s r) := by
  let : HasPanelCert := @HasPanelCert.assemblyStep HasNames.assemblyStep
  let : HasOpenLift := HasOpenLift.assemblyStep
  let : SparseGenus := SparseGenus.assemblyStep
  filter_upwards [large_B (12*p.K), large_B (4*p.a*p.K), budget p u e, depth_budget p u,
    pay u (p.K*p.q^p.K+p.B) ((p.H+p.M)*2)] with s basic reserve labels dep buf r hr bad
  obtain ⟨X,b,S,_,hs,prev,deny⟩ := bad
  obtain ⟨q⟩ := prev r le_rfl
  have hw := basic.trans ((s.B_mono (show 1 ≤ u.t+1 by omega)).trans (start_width u.t s r))
  have hpos : 0 < width u.t s r := by have := p.kpos; omega
  have h4 : 4 ≤ width u.t s r := by have := p.kpos; omega
  have cover (x : X) : b x ≤ area u.m s r := calc
    b x ≤ Nat.card (S x).V := by
      simpa using Nat.card_le_card_of_injective _ (S x).panel.root_injective
    _ ≤ s.B u.m := (hs x).size
    _ ≤ _ := by simpa [area] using area_mono u.m s (Nat.zero_le r)
  obtain ⟨sp,hsp⟩ := sep (area u.m s r)
  choose L ref ready using fun x =>
    reset (q.well x) h4 (cover x) sp hsp (labels r hr _ q.dim_le)
  refine ⟨hw,?_⟩
  by_contra absent
  have good (x) : ∃ A : (L x).Catalog (Extended q.D),
      p.Correct (width u.t s r) (bank p u s r) (area u.m s r) q.G A := by
    by_contra no
    exact absent ⟨_,_,_,q.D,q.finite,q.G,L x,ready x,no⟩
  choose A h using good
  let φ x := Classical.choice (ref x)
  let := Fintype.ofFinite q.D
  have le := dep r hr.le
  have cap : p.buffer (width u.t s r) ≤ bank p u s r := by
    have t : s.B (u.v+100) ≤ bank p u s r := by
      have mono : s.B (u.v+100) ≤ s.B ((u.v+100)+50) := s.B_mono (by omega)
      exact mono.trans (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega)))
    rw [buffer,patchBits,← mul_assoc]
    exact (Nat.add_le_add_left (Nat.mul_le_mul_left _ (width_mono _ _ hr.le)) _).trans
      (buf.trans t)
  have step : left p u s r = p.a * left p u s (r+1) := Flex.left_step p u.z s hr
  apply deny
  refine ⟨{ D := Extended q.D
            dim_le := ?_
            G := p.gate (width u.t s r) (left p u s r) q.G
            ok := p.gate_ok q.ok hpos le
            U := fun x => (A x).output.full
            well := ?_
            invariant := ?_ }⟩
  · rw [extended_card]
    exact (Nat.add_le_add_right q.dim_le 4).trans (by unfold dim; omega)
  · intro x
    unfold width bank Params.cap area
    rw [pow_succ',pow_succ',pow_succ',mul_assoc,mul_assoc,mul_assoc]
    exact (h x).well hw cap
  · intro I _ a ha x j hj
    obtain ⟨hn,hb⟩ := q.invariant a ha x j hj
    have hb' := hb.of_proj (fun i => (φ (a i)).toProj)
    have ht : 4*p.a*p.K * ∑ i, b (a i) ≤ left p u s r := by
      rw [mul_comm]
      exact (Nat.mul_le_mul ha reserve).trans (Nat.le_mul_of_pos_left _ (Nat.pow_pos p.apos))
    constructor
    · have ht' : ∑ i, b (a i) ≤ left p u s r :=
        (Nat.le_mul_of_pos_left _ (Nat.mul_pos (Nat.mul_pos (by decide) p.apos) p.kpos)).trans ht
      rw [← Kit.Refines.value (fun i => φ (a i))] at hn
      have drop : left p u s (r+1) < left p u s r := by
        have pos : 0 < left p u s (r+1) :=
          Nat.mul_pos (Nat.pow_pos p.apos)
            (Nat.mul_pos (Nat.mul_pos s.N_pos (s.B_pos _)) (s.B_pos _))
        rw [step]
        simpa using Nat.mul_lt_mul_of_pos_right shrink pos
      exact hn.trans_budget (Step.near (fun i => h (a i)) hpos ht' q.ok hb') drop (by omega)
    · rw [ite_eq_right (by omega)]
      exact Step.budgeted (fun i => h (a i)) hpos ht step.le le

end PrimeOrb.Barrier
#print axioms PrimeOrb.Barrier.locate
