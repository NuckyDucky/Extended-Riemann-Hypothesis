import OrbSlots

/-!
# A missing interval in one of the two compression schedules

All choices of patch width within each slot are admitted. If each slot
in both schedules offers a patch, the flexible iteration gives both
approximations to the same host. The switch then gives a contradiction.
-/
noncomputable section
namespace PrimeOrb.Slots
open Filter OAI.NumberTheory.Transcendence.Tensor.Diagonal
open Grammar Grammar.Params PrimeOrb.Schedule

set_option linter.concreteInstances false
set_option exponentiation.threshold 6200
set_option maxHeartbeats 2200000
set_option maxRecDepth 6800

def low (n T R : ℕ) := 1000*T - 2*gap n*R
def high (n T R : ℕ) := 1000*T + gap n*R

structure ReadyAt (p : Params) (e : ℕ) (s : Scale) : Prop where
  first : Flex.Bounds p Two.size Two.volumeA e s
  second : Flex.Bounds p Two.size Recut.recutIndex e s
  left : s.B Two.size * 2^(s.B 100) ≤ 2^(s.B 101)
  right : (Two.size+10)*s.T ≤ s.B 1

theorem ready (p : Params) (e : ℕ) : ∀ᶠ s in large, ReadyAt p e s := by
  filter_upwards [Flex.eventual_bounds p Two.size Two.volumeA e,
    Flex.eventual_bounds p Two.size Recut.recutIndex e,
    initial_slack Two.size 100, initial_slack (Two.size+10) 0]
    with s a b l r
  refine ⟨a,b,l,?_⟩
  rw [s.B_eq (Two.size+10),← pow_add] at r
  exact (Nat.le_add_right _ _).trans ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp r)

variable {p : Params} {s : Scale} {e n R : ℕ}

theorem lock (hr : 0 < R) (hg : gap n*R ≤ s.T) :
    R ≤ s.T ∧ 101*s.T ≤ low n s.T R ∧
    R + (low n s.T R + gap n*R + n + 1) ≤ 1000*s.T ∧
    s.T ≤ high n s.T R ∧
    R + (high n s.T R + gap n*R + n + 1) ≤ 1006*s.T := by
  have h₂ := Nat.mul_le_mul_right R (show 13 ≤ gap n by unfold gap; omega)
  have h₃ : R+n+1 ≤ gap n*R := by
    have := Nat.le_mul_of_pos_right n hr
    unfold gap
    rw [Nat.add_mul]
    omega
  unfold low high
  rw [Nat.mul_assoc 2]
  omega

theorem contradiction (sep : Separators p e) (bd : ReadyAt p e s)
    (hr : 0 < R) (hg : gap n*R ≤ s.T) (late : 4*(p.K+4) ≤ 2^R)
    (shrink : 1 < p.a) (stock : s.B Two.size ≤ p.a^R)
    (a : Available p n (low n s.T R) R) (b : Available p n (high n s.T R) R) : False := by
  let : HasPanelCert := @HasPanelCert.assemblyStep HasNames.assemblyStep
  let : HasOpenLift := HasOpenLift.assemblyStep
  let : SparseGenus := SparseGenus.assemblyStep
  obtain ⟨limit,la,ua,lb,ub⟩ := lock hr hg
  have ini : Two.size*s.T+s.B 100 ≤ 2^(low n s.T R) := by
    have x := bd.left
    rw [s.B_eq Two.size, ← pow_add, s.B_eq 101] at x
    exact ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp x).trans
      (Nat.pow_le_pow_right (by decide) la)
  have inb : Two.size*s.T+(s.B 1000+10) ≤ 2^(high n s.T R) := by
    have t := s.T_pos
    have y := bd.right.trans (s.B_mono (by decide : 1 ≤ 1000))
    rw [Nat.add_mul] at y
    have one : 1 ≤ gap n*R := Nat.mul_pos (by unfold gap; omega) hr
    apply le_trans _ (Nat.pow_le_pow_right (by decide)
      (show 1000*s.T+1 ≤ high n s.T R by unfold high; omega))
    rw [pow_succ,← s.B_eq]
    omega
  have budgetA : 2^(R + (low n s.T R + gap n*R+n+1))/4 ≤ s.B 1000/4 := by
    rw [s.B_eq]
    exact Nat.div_le_div_right (Nat.pow_le_pow_right (by decide) ua)
  have budgetB : 2^(R + (high n s.T R + gap n*R+n+1))/4 ≤ s.B (10000+100) := by
    apply le_trans (Nat.div_le_self _ _)
    rw [s.B_eq]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  obtain ⟨A,pa⟩ := route bd.first hr limit late shrink stock ini (by omega)
    (by omega) budgetA a
  obtain ⟨B,pb⟩ := route bd.second hr limit late shrink stock inb lb (by omega) budgetB b
  have pos : 0 < s.arity := (Nat.mul_pos s.L_pos s.n_pos).trans_le (Nat.le_add_left ..)
  apply pointwise s
  · intro q small
    obtain ⟨c,hc⟩ := pa.compress (S := fun _ : Unit => q) 900 (Nat.div_le_self _ _)
      (fun r _ => sep (area Two.size s r)) (fun _ => pos) (fun _ => small)
    exact ⟨c,hc ()⟩
  · intro S small
    obtain ⟨c,_⟩ := pb.compress (S := S) 10000 le_rfl
      (fun r _ => sep (area Two.size s r)) Recut.terminals_pos small
    exact ⟨c⟩

def lower (d n : ℕ) := 1000*d - 2*gap n
def upper (d n : ℕ) := 1000*d + 3*gap n

/-- The full interval of missing grammar calls, before integer division. -/
def Missing (p : Params) (n k : ℕ) : Prop :=
  ∀ w, 2^k ≤ w → w ≤ 2^(k+n+1) → ¬ p.CanPatch w

theorem extract {d : ℕ} (hr : 0 < R)
    (bad : ¬ (Available p n (low n (d*R) R) R ∧ Available p n (high n (d*R) R) R)) :
    ∃ k, lower d n * R ≤ k ∧ k+n+2 ≤ upper d n * R ∧ Missing p n k := by
  have g : n+2 ≤ gap n*R :=
    (show n+2 ≤ gap n by unfold gap; omega).trans (Nat.le_mul_of_pos_right _ hr)
  have lowEq : lower d n*R = low n (d*R) R := by
    rw [lower,Nat.sub_mul, low, Nat.mul_assoc 1000]
  have upEq : upper d n*R = 1000*(d*R)+3*(gap n*R) := by
    rw [upper,Nat.add_mul,Nat.mul_assoc,Nat.mul_assoc]
  rw [lowEq,upEq]
  by_contra! deny
  apply bad
  have slot (t : ℕ) (ht : t = low n (d*R) R ∨ t = high n (d*R) R) :
      Available p n t R := by
    intro r h
    have := Nat.mul_le_mul_left (gap n) h.le
    have low₀ : low n (d*R) R ≤ t+gap n*r := by
      rcases ht with rfl|rfl
      · omega
      · unfold low high; omega
    have up₀ : t+gap n*r+n+2 ≤ 1000*(d*R)+3*(gap n*R) := by
      rcases ht with rfl|rfl
      · unfold low; omega
      · unfold high; omega
    have x := deny _ low₀ up₀
    unfold Missing at x
    push Not at x
    exact x
  exact ⟨slot _ (.inl rfl),slot _ (.inr rfl)⟩

theorem windows (d : ℕ) (hd : 0 < d) (a : ℕ) (ha : 0 < a)
    (formula : a = 2^((Two.size+1)*d)) :
    ∃ K, ∃ hk : 0 < K, ∀ M,
      ∀ᶠ R : ℕ in atTop, ∀ n, gap n ≤ d →
        ∃ k, lower d n * R ≤ k ∧ k+n+2 ≤ upper d n * R ∧
          Missing (parameters a ha K M hk) n k := by
  obtain ⟨K,e,hK,sep⟩ := @HasSeparator.scheme HasSeparator.assemblyStep (12*a)
  refine ⟨K,hK,fun M => ?_⟩
  let p := parameters a ha K M hK
  obtain ⟨U,hu⟩ := eventually_atTop.mp (every_scale.and (eventually_comap.mp (ready p e)))
  filter_upwards [eventually_ge_atTop U,eventually_ge_atTop (4*(K+4))]
    with R hR hlate n hn
  have hT : U ≤ d*R := hR.trans (Nat.le_mul_of_pos_left _ hd)
  obtain ⟨⟨s,hs⟩,ok⟩ := hu _ hT
  have go := ok s hs
  have hr : 0 < R := by omega
  have hg := Nat.mul_le_mul_right R hn
  rw [← hs] at hg
  have late : 4*(p.K+4) ≤ 2^R := hlate.trans Nat.lt_two_pow_self.le
  have shrink : 1 < p.a := by
    change 1 < a
    rw [formula]
    exact Nat.one_lt_two_pow (Nat.mul_pos (Nat.succ_pos _) hd).ne'
  have stock : s.B Two.size ≤ p.a^R := by
    change s.B Two.size ≤ a^R
    rw [s.B_eq,hs,formula,← pow_mul,mul_assoc]
    exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (Nat.le_succ _))
  apply extract hr
  rw [← hs]
  exact fun x => contradiction (p := p) (e := e) sep go hr hg late shrink stock x.1 x.2

end PrimeOrb.Slots
end
#print axioms PrimeOrb.Slots.ready
#print axioms PrimeOrb.Slots.lock
#print axioms PrimeOrb.Slots.contradiction
#print axioms PrimeOrb.Slots.extract
#print axioms PrimeOrb.Slots.windows
