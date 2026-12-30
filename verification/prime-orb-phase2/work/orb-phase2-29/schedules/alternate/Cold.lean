import Transition

/-!
A cofinal failure on a connected, cold, high-volume window.
The alternative constructors and charge rule are from Tensor/Diagonal/
GrammarExpand (OpenAI math, 0a7d702ba75db81ba09de7600adeefcd637588c1,
Apache-2.0).  The additional no-change test pays for a window directly
from its own volume plus its boundary allowance.
-/
noncomputable section
namespace PrimeOrb.Barrier
open Filter OAI.NumberTheory.Transcendence.Tensor.Diagonal
open Grammar Grammar.Params Grammar.CutDeck
open private Params.cooled Params.cooled_bounds Params.fresh Params.fresh_bounds
    from OAI.NumberTheory.Transcendence.Tensor.Diagonal.GrammarExpand
set_option exponentiation.threshold 6200
set_option maxRecDepth 6800
set_option maxHeartbeats 2300000
set_option linter.concreteInstances false

variable {p : Params} {w Z n b : ℕ} {D : Type} {L : CutDeck b D p.rate p.K}

def Options (p : Params) (w : ℕ) {L : CutDeck b D p.rate p.K} (d : L.Desc) : Prop :=
  ∃ (c : ℕ) (a : Fin c → Alt d), c ≤ 2^(2 * patchBits w) ∧
    (∀ i, p.AltBounds w (a i)) ∧
    ∀ y, (d.value y : ℝ) = ∑ i, (2:ℝ) ^ (a i).e * (a i).value y

theorem unavailable (h : Stalled p w) :
    ∃ (b Z n : ℕ) (D : Type) (L : CutDeck b D p.rate p.K) (d : L.Desc),
      Ready L w Z n ∧ ¬ Options p w d := by
  obtain ⟨b,Z,n,D,_,G,L,rd,none⟩ := h
  by_contra! no
  have all : ∀ d : L.Desc, Options p w d := fun d => no b Z n D L d rd
  unfold Options at all
  choose c a hc ha he using all
  exact none ⟨⟨c,a,fun d i => p.tariff w G d.cost (d.mass p.q) (a d i).e⟩,
    rd,hc,ha,he,fun _ _ => rfl⟩

theorem keep (d : L.Desc) (h : p.AltBounds w (Params.cooled p d)) : Options p w d := by
  refine ⟨1,fun _ => Params.cooled p d,Nat.one_le_pow _ _ (by decide), fun _ => h, fun _ => ?_⟩
  simp [Params.cooled,Alt.value,Desc.value]

theorem cold (d : L.Desc) (rd : Ready L w Z n) (bad : ¬ Options p w d) :
    d.terms = 0 ∧ (∀ v, L.heat (d.row v) = 0) ∧ d.size + p.rate*d.k < 4*p.a*d.size := by
  have hf : ¬ (0 < d.terms ∨ ∃ v, 0 < L.heat (d.row v)) :=
    fun h => bad (keep d (Params.cooled_bounds p rd d h))
  push Not at hf
  have z (v) : L.heat (d.row v) = 0 := Nat.eq_zero_of_le_zero (hf.2 v)
  refine ⟨Nat.eq_zero_of_le_zero hf.1,z,?_⟩
  by_contra! le
  apply bad
  apply keep
  refine ⟨?_,?_,d.card.trans_le (Nat.le_mul_of_pos_left _ (by decide)),
    fun v => (Nat.sub_le _ _).trans (rd.heat _),fun v => p.wide rd _,?_,?_⟩
  · change -(p.L:ℤ) * patchBits w ≤ 0
    rw [neg_mul]; exact neg_nonpos.mpr (by positivity)
  · change (0:ℤ) ≤ _
    positivity
  · intro v
    change d.W.V at v
    have h := rd.states (d.row v)
    rw [z v,zero_add,one_mul] at h
    change Nat.card (L.rule (d.row v)).state ≤ 2^(1000*(L.heat (d.row v)-1+1)*patchBits w)
    rw [z v,patchBits]
    exact h.trans (Nat.pow_le_pow_right (by decide) (by omega))
  · let := Fintype.ofFinite d.W.V
    have old : d.mass p.q = d.size := by
      rw [Desc.mass,Knit.mass,← d.tab_row,Multiset.map_tab,Multiset.sum_tab]
      change (∑ v : d.W.V, p.q ^ (L.heat (d.row v))) = d.size
      simp only [z,pow_zero,Finset.sum_const,smul_eq_mul,Finset.card_univ,mul_one,
        Fintype.card_eq_nat_card,d.card]
    have new : (Params.cooled p d).mass p.q = d.size := by
      change (Multiset.tab fun v => p.q^(L.heat (d.row v) - 1)).sum = _
      rw [Multiset.sum_tab]
      simp only [z,Nat.zero_sub,pow_zero,Finset.sum_const,smul_eq_mul,Finset.card_univ,
        mul_one,Fintype.card_eq_nat_card,d.card]
    rw [new,allowance,old]
    omega

def Expansion (p : Params) (w : ℕ) {V : Type} [Finite V] (G : Map V)
    (r : V → LocalRule) {s : ℕ} (leg : Fin s → Dart V) : Prop :=
  ∃ (c : ℕ) (t : Fin c → Patch.Piece s), c ≤ 2^(2*patchBits w) ∧
    (∀ i, (t i).Bounds p.K p.M p.L p.H (patchBits w)) ∧
    ∀ x : Fin s → ℕ × ℕ, (G.partition r leg x : ℝ) = ∑ i, (2 : ℝ) ^ (t i).e * (t i).eval x

structure Instance (p : Params) (w : ℕ) where
  V : Type
  [finite : Finite V]
  G : Map V
  r : V → LocalRule
  s : ℕ
  leg : Fin s → Dart V
  cap : Nat.card V ≤ p.K
  pos : 0 < s
  inj : Function.Injective leg
  fixed (i) : G.flip (leg i) = leg i
  conn : G.Preconn
  lift : G.OpenLift (List.ofFn leg)
  small (v) : (r v).Small (patchBits w)
  states (v) : Nat.card (r v).state ≤ 2^w
  dense : Nat.card V + 12*p.a*s < 4*p.a*Nat.card V
  bad : ¬ Expansion p w G r leg

attribute [instance] Instance.finite

theorem localize (h : Stalled p w) : Nonempty (Instance p w) := by
  obtain ⟨b,Z,n,D,L,d,rd,bad⟩ := unavailable h
  obtain ⟨zero,clean,lt⟩ := cold d rd bad
  refine ⟨{ V := d.W.V
            G := d.W.G
            r := d.rule
            s := d.k
            leg := d.W.stub
            cap := d.card.trans_le d.small
            pos := d.k_pos zero
            inj := d.W.inj
            fixed := d.W.fixed
            conn := d.W.conn
            lift := d.layout.lift
            small := fun v => rd.clean (d.row v) (clean v)
            states := ?_
            dense := ?_
            bad := ?_ }⟩
  · intro v
    have h := rd.states (d.row v)
    rw [clean,zero_add,one_mul] at h
    exact h
  · rw [d.card]
    exact lt
  · rintro ⟨c,t,hc,ht,he⟩
    exact bad ⟨c,fun i => Params.fresh p d zero (t i) (ht i),hc,
      fun i => Params.fresh_bounds p d zero (t i) (ht i),he⟩

theorem Instance.fails (x : Instance p w) : ¬ p.CanPatch w :=
  fun h => x.bad (h x.cap x.G x.r x.small x.pos x.leg x.inj x.fixed)

def rateChoice (u : Run) := 2^(u.m/u.d+1)

theorem repaired (u : Run) :
    ∃ p : Params, p.a = rateChoice u ∧ 2^u.m ≤ p.a^u.d*2 ∧ p.M = 12000*p.K+3 ∧
      ∀ᶠ s in large, ∀ r < rounds u s, Broken p u s r →
        12*p.K ≤ width u.t s r ∧ Nonempty (Instance p (width u.t s r)) := by
  have ha : 1 < rateChoice u := Nat.one_lt_two_pow (Nat.succ_ne_zero (u.m/u.d))
  obtain ⟨K,e,hK,sep⟩ := @HasSeparator.scheme HasSeparator.assemblyStep (12*rateChoice u)
  let p := Schedule.parameters (rateChoice u) (Nat.zero_lt_of_lt ha) K (12000*K+3) hK
  refine ⟨p,rfl,?_,rfl,?_⟩
  · change 2^u.m ≤ (2^(u.m/u.d+1))^u.d * 2
    rw [← pow_mul,← pow_succ]
    apply Nat.pow_le_pow_right (by decide)
    rw [mul_comm,Nat.mul_succ]
    have := Nat.mod_lt u.m u.pos
    have := Nat.div_add_mod u.m u.d
    omega
  · filter_upwards [locate p u (e := e) ha sep] with s h r hr br
    exact ⟨(h r hr br).1,localize (h r hr br).2⟩

theorem repair (u : Run) : Repair u := by
  obtain ⟨p,_,stock,m,h⟩ := repaired u
  refine ⟨p,stock,m,?_⟩
  filter_upwards [h] with s f r hr br
  obtain ⟨x⟩ := (f r hr br).2
  exact x.fails

theorem price : type_of% (@OrbArithmetic.price_pair) :=
  conditional_price fun u _ => repair u

end PrimeOrb.Barrier

#print axioms PrimeOrb.Barrier.cold
#print axioms PrimeOrb.Barrier.localize
#print axioms PrimeOrb.Barrier.repaired
#print axioms PrimeOrb.Barrier.price
