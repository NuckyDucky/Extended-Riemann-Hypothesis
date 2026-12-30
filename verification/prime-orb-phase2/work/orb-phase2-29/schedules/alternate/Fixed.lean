import Cuts

/-! One enlarged first-stage schedule or one long second-stage schedule. -/
noncomputable section
namespace PrimeOrb.Barrier
open Filter OAI.NumberTheory.Transcendence.Tensor.Diagonal
open Grammar Grammar.Params
set_option maxRecDepth 6800
set_option maxHeartbeats 2000000
set_option linter.concreteInstances false
set_option exponentiation.threshold 6200

/-- The first output can spend up to 999 in the scale index. -/
def wide : Run := ⟨Two.size, Two.volumeA, 100, 899, 74, by decide, by decide⟩

theorem either (s : Scale) : Hard wide s ∨ Hard recut s := by
  by_contra! no
  apply Slots.pointwise s
  · intro q small
    obtain ⟨c⟩ : Nonempty (Compression s Two.volumeA 899 (fun _ : Unit => q)) := by
      by_contra empty
      have arity : 0 < s.arity := (Nat.mul_pos s.L_pos s.n_pos).trans_le (Nat.le_add_left ..)
      exact no.1 ⟨Unit,fun _ => s.arity,fun _ => q,fun _ => arity,fun _ => small,empty⟩
    have le : 2^(s.B 999) ≤ 2^(s.B 1000) :=
      Nat.pow_le_pow_right (by decide) (s.B_mono (by decide))
    refine ⟨{ D := c.D
              dim := c.dim
              costGate := c.costGate
              slope := c.slope
              limit := c.limit
              kit := c.kit
              tiny := fun x => ⟨(c.tiny x).records.trans le,(c.tiny x).finiteKey,
                (c.tiny x).alphabet.trans le,(c.tiny x).charge⟩
              near := c.near
              bounds := c.bounds },?_⟩
    refine (c.tiny ()).records.trans (Nat.pow_le_pow_right (by decide) ?_)
    rw [Nat.le_div_iff_mul_le (by decide : 0 < 4)]
    diag_bound s
  · intro S hs
    by_contra empty
    have pay : s.B 1000 + 10 ≤ s.B 1001 := by diag_bound s
    exact no.2 ⟨_,_,S,Recut.terminals_pos,fun n => (hs n).mono le_rfl pay,empty⟩

theorem fixed : ∃ u, (u = wide ∨ u = recut) ∧ Cofinal u := by
  by_cases h : Cofinal recut
  · exact ⟨recut,.inr rfl,h⟩
  unfold Cofinal at h
  push Not at h
  obtain ⟨n,hn⟩ := h
  refine ⟨wide,.inl rfl,fun N => ?_⟩
  obtain ⟨s,hs⟩ := Scale.exists_large (max n N)
  obtain ⟨a,b⟩ := max_le_iff.mp hs
  exact ⟨s,b,(either s).resolve_right (hn s a)⟩

theorem fixed_widths (u : Run) (f : Cofinal u) :
    ∃ p : Params, p.a = rateChoice u ∧ p.M = 12000*p.K+3 ∧
      ∃ᶠ w in atTop, Nonempty (Instance p w) := by
  obtain ⟨p,rate,stock,m,go⟩ := repaired u
  refine ⟨p,rate,m,?_⟩
  obtain ⟨n,b⟩ := eventually_atTop.mp (eventually_comap.mp (go.and (stuck p u stock)))
  intro away
  obtain ⟨N,hN⟩ := eventually_atTop.mp away
  obtain ⟨s,hs,hard⟩ := f (max n N)
  obtain ⟨l,z⟩ := max_le_iff.mp hs
  obtain ⟨here,miss⟩ := b _ l s rfl
  obtain ⟨r,hr,br⟩ := miss hard
  have lower : N ≤ width u.t s r :=
    z.trans ((show s.T ≤ s.B 1 by rw [s.B_one]; exact Nat.lt_two_pow_self.le).trans
      ((s.B_mono (show 1 ≤ u.t+1 by omega)).trans (start_width ..)))
  exact hN _ lower (here _ hr br).2

theorem failure : PrimeOrb.Cofinal.Failure := by
  obtain ⟨u,_,h⟩ := fixed
  obtain ⟨p,_,m,bad⟩ := fixed_widths u h
  refine ⟨p.K,p.L,p.H,?_⟩
  rw [← m]
  intro away
  obtain ⟨N,hN⟩ := eventually_atTop.mp away
  obtain ⟨w,⟨x⟩,hw⟩ := (bad.and_eventually (eventually_ge_atTop N)).exists
  exact hN (patchBits w) (by unfold patchBits;omega) x.fails

theorem fixed_price : type_of% (@OrbArithmetic.price_pair) := PrimeOrb.Cofinal.pair failure

/-- The same arity, vertex count, and rank cut recur cofinally. -/
theorem constants :
    ∃ (u : Run) (p : Params) (s v j : ℕ), (u = wide ∨ u = recut) ∧
      p.a = rateChoice u ∧ p.M = 12000*p.K+3 ∧
      1330 ≤ s ∧ 3991 ≤ v ∧ v ≤ p.K ∧ j < s ∧
      ∃ᶠ w in atTop, ∃ x : Instance p w, x.s = s ∧ Nat.card x.V = v ∧
        2^(664*w) < (cut x.table ((List.ofFn id).drop j)).rank := by
  obtain ⟨u,kind,h⟩ := fixed
  obtain ⟨p,rate,m,inf⟩ := fixed_widths u h
  let I := Fin (p.K+1) × Fin (p.K+1) × Fin (p.K+1)
  have all : ∃ᶠ w in atTop, ∃ t : I, ∃ x : Instance p w,
      x.s = t.1.val ∧ Nat.card x.V = t.2.1.val ∧ t.2.2.val < x.s ∧
      2^(664*w) < (cut x.table ((List.ofFn id).drop t.2.2.val)).rank := by
    apply (inf.and_eventually (Patch.eventually_exp (2*p.K+665) 2 1 (by decide))).mono
    rintro w ⟨⟨x⟩,grow⟩
    rw [Nat.div_one,add_mul] at grow
    obtain ⟨k,hk,hq⟩ := x.high_rank (by omega) grow
    have lt : 4*p.a*(3*x.s) < 4*p.a*Nat.card x.V := by
      rw [show 4*p.a*(3*x.s) = 12*p.a*x.s by ring]
      exact (Nat.le_add_left ..).trans_lt x.dense
    have := Nat.lt_of_mul_lt_mul_left lt
    have cap := x.cap
    exact ⟨⟨⟨x.s,by omega⟩,⟨Nat.card x.V,by omega⟩,⟨k,by omega⟩⟩,x,rfl,rfl,hk,hq⟩
  obtain ⟨t,ht⟩ := frequently_exists.mp all
  obtain ⟨w,x,n,v,j,q⟩ := ht.exists
  obtain ⟨_,_,s,many⟩ := x.many_legs q
  have cap := x.cap
  refine ⟨u,p,t.1,t.2.1,t.2.2,kind,rate,m,by omega,by omega,by omega,by omega,?_⟩
  exact ht.mono fun _ ⟨y,e,f,_,q'⟩ => ⟨y,e,f,q'⟩

end PrimeOrb.Barrier
#print axioms PrimeOrb.Barrier.fixed_price
#print axioms PrimeOrb.Barrier.constants
