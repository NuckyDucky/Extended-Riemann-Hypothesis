import PrimeOrbEnergy29

/-!
# Choosing the common compression scale after the widths

The two compression calls use disjoint portions of a geometrically increasing
sequence. Neither sequence has to hit prescribed slots. The intermediate
entries pay for the integral choice of scale and the record count of the first
compression. They need no patch. Counting every thirteenth occupied dyadic
interval gives a density estimate on intervals of integer tests.
-/

noncomputable section
namespace PrimeOrb.Schedules
open Filter OAI.NumberTheory.Transcendence.Tensor.Diagonal
open Grammar Grammar.Params PrimeOrb.Schedule
open scoped Classical
set_option linter.concreteInstances false
set_option exponentiation.threshold 6200
set_option maxHeartbeats 2200000
set_option maxRecDepth 7000

variable {d R g K j a N : ℕ} {W : ℕ → ℕ} {s : Scale} {p : Params}

/-- No patch assumption enters the geometric growth estimate. -/
theorem skip (grow : ∀ i < N, 4096 * W i ≤ W (i+1))
    (i l : ℕ) (hi : i+l ≤ N) : 2^(12*l) * W i ≤ W (i+l) := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [Nat.mul_succ, pow_add, mul_comm _ (2^12), mul_assoc]
    exact (Nat.mul_le_mul_left 4096 (ih (by omega))).trans (grow (i+l) hi)

theorem ordered (grow : ∀ i < N, 4096 * W i ≤ W (i+1))
    {i j : ℕ} (h : i ≤ j) (hj : j ≤ N) : W i ≤ W j := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le h
  exact (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))).trans (skip grow i l hj)

/-- Choose an integer scale after seeing the positions of the successful calls.
The gap g may be fixed independently of R. -/
theorem split_scale (hr : 0 < R) (hd : 0 < d) (hg : 1001 ≤ g) (gr : g ≤ R)
    (lo : 2^(1000*(d*R)) ≤ W 0) (hi : W (2*R+g) ≤ 2^(1001*(d*R)))
    (grow : ∀ i < 2*R+g, 4096 * W i ≤ W (i+1)) :
    ∃ T v, d*R ≤ T ∧ T ≤ 2*d*R ∧ W R ≤ 2^v ∧ g+v ≤ 1000*T ∧
      2^(1000*T+1) ≤ W (R+g) := by
  let j := Nat.log 2 (W R)
  have left := lo.trans (ordered grow (show 0 ≤ R by omega) (by omega))
  have right := (ordered grow (show R ≤ 2*R+g by omega) le_rfl).trans hi
  have pos : 0 < W R := (Nat.pow_pos (by decide : 0 < 2)).trans_le left
  have lower : 1000*(d*R) ≤ j := Nat.le_log_of_pow_le (by decide) left
  have base : 2^j ≤ W R := Nat.pow_log_le_self 2 pos.ne'
  have upper := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (base.trans right)
  have dr : R ≤ d*R := Nat.le_mul_of_pos_left R hd
  let T := (j+g)/1000+1
  have coarse : j+g+1 ≤ 1000*T ∧ 1000*T ≤ j+g+1000 := by unfold T; omega
  refine ⟨T,j+1,by omega,?_,(Nat.lt_pow_succ_log_self (by decide : 1 < 2) (W R)).le,
    by omega,?_⟩
  · rw [mul_assoc]; omega
  · calc
      2^(1000*T+1) ≤ 2^(12*g+j) := Nat.pow_le_pow_right (by decide) (by omega)
      _ = 2^(12*g) * 2^j := pow_add _ _ _
      _ ≤ 2^(12*g) * W R := Nat.mul_le_mul_left _ base
      _ ≤ W (R+g) := skip grow _ _ (by omega)

/-- The pointwise contradiction needs just these two paths at one scale. -/
theorem collide {e : ℕ} {X Y : ℕ → ℕ} (sep : Separators p e)
    (pa : Flex.Path p Two.size Two.volumeA e s R (s.B 100) (s.B 1000/4) X)
    (pb : Flex.Path p Two.size Recut.recutIndex e s R (s.B 1000+10) (s.B (10000+100)) Y) :
    False := by
  let : HasPanelCert := @HasPanelCert.assemblyStep HasNames.assemblyStep
  let : HasOpenLift := HasOpenLift.assemblyStep
  let : SparseGenus := SparseGenus.assemblyStep
  have pos : 0 < s.arity := (Nat.mul_pos s.L_pos s.n_pos).trans_le (Nat.le_add_left ..)
  apply Slots.pointwise s
  · intro q small
    obtain ⟨c,hc⟩ := pa.compress (S := fun _ : Unit => q) 900 (Nat.div_le_self _ _)
      (fun r _ => sep (area Two.size s r)) (fun _ => pos) (fun _ => small)
    exact ⟨c,hc ()⟩
  · intro S small
    obtain ⟨c,_⟩ := pb.compress (S := S) 10000 le_rfl
      (fun r _ => sep (area Two.size s r)) Recut.terminals_pos small
    exact ⟨c⟩

/-- The two blocks are [0,R) and [R+g,2R+g). The other samples are spacers. -/
def Blocked (p : Params) (d R g : ℕ) : Prop :=
  ∀ W : ℕ → ℕ, 2^(1000*(d*R)) ≤ W 0 → W (2*R+g) ≤ 2^(1001*(d*R)) →
    (∀ i < 2*R+g, 4096 * W i ≤ W (i+1)) →
    ¬ ((∀ i < R, p.CanPatch (W i)) ∧ (∀ i < R, p.CanPatch (W (R+g+i))))

theorem packing (d : ℕ) (hd : 0 < d) (a : ℕ) (ha : 0 < a)
    (formula : a = 2^((Two.size+1)*(2*d))) :
    ∃ K, ∃ hk : 0 < K, ∃ g, ∀ M, ∀ᶠ R : ℕ in atTop,
      Blocked (parameters a ha K M hk) d R g := by
  obtain ⟨K,e,hK,sep⟩ := @HasSeparator.scheme HasSeparator.assemblyStep (12*a)
  let g := 1001 + 4*(K+4)
  refine ⟨K,hK,g,fun M => ?_⟩
  let p := parameters a ha K M hK
  obtain ⟨U,hu⟩ := eventually_atTop.mp (every_scale.and (eventually_comap.mp (Slots.ready p e)))
  filter_upwards [eventually_ge_atTop U,eventually_ge_atTop g] with R hR gr
  intro W lo hi grow calls
  have hg : 1001 ≤ g := Nat.le_add_right _ _
  have hr : 0 < R := by omega
  obtain ⟨T,v,tl,tu,sv,av,bv⟩ := split_scale hr hd hg gr lo hi grow
  have dr : R ≤ d*R := Nat.le_mul_of_pos_left R hd
  obtain ⟨⟨s,hs⟩,h⟩ := hu T (by omega)
  have bd := h s hs
  subst T
  have shrink : 1 < p.a := by
    change 1 < a
    rw [formula]
    exact Nat.one_lt_two_pow (Nat.mul_pos (Nat.succ_pos _) (by omega)).ne'
  have stock : s.B Two.size ≤ p.a^R := by
    change s.B Two.size ≤ a^R
    rw [s.B_eq,formula,← pow_mul,mul_assoc]
    exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul (Nat.le_succ _) tu)
  have late : 4*(p.K+4) ≤ 2^g :=
    (show 4*(K+4) ≤ g by unfold g; omega).trans Nat.lt_two_pow_self.le
  have low (i) (h : i ≤ 2*R+g) : s.B 1 ≤ W i := by
    rw [s.B_one]
    rw [mul_assoc] at tu
    exact (Nat.pow_le_pow_right (by decide) (by omega)).trans
      (lo.trans (ordered grow (Nat.zero_le _) h))
  have high (i) (h : i ≤ 2*R+g) : W i ≤ width 1005 s s.T := by
    refine (ordered grow h le_rfl).trans (hi.trans (le_trans ?_ (start_width 1005 s s.T)))
    rw [s.B_eq]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have ia : s.B Two.size * 2^(s.B 100) ≤ 2^(W 0) := by
    rw [s.B_eq Two.size,← pow_add]
    have x := bd.left
    rw [s.B_eq Two.size, ← pow_add, s.B_eq 101] at x
    rw [mul_assoc] at tu
    apply Nat.pow_le_pow_right (by decide)
    exact ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp x).trans
      ((Nat.pow_le_pow_right (by decide) (by omega)).trans lo)
  have ib : s.B Two.size * 2^(s.B 1000+10) ≤ 2^(W (R+g+0)) := by
    rw [s.B_eq Two.size,← pow_add]
    have y := bd.right.trans (s.B_mono (by decide : 1 ≤ 1000))
    have t := s.T_pos
    rw [Nat.add_mul] at y
    apply Nat.pow_le_pow_right (by decide)
    apply le_trans _ bv
    rw [pow_succ,← s.B_eq]
    omega
  have fa : (p.K+1)*W R + 3 ≤ s.B 1000/4 := by
    apply Slots.finish late sv
    rw [s.B_eq]
    exact Nat.div_le_div_right (Nat.pow_le_pow_right (by decide) av)
  have fb : (p.K+1)*W (R+g+R) + 3 ≤ s.B (10000+100) := by
    rw [show R+g+R = 2*R+g by omega]
    apply Slots.finish late hi
    rw [s.B_eq]
    exact (Nat.div_le_self _ _).trans (Nat.pow_le_pow_right (by decide) (by omega))
  refine collide (p := p) (s := s) (R := R) (X := W) (Y := fun i => W (R+g+i))
    (e := e) sep ?_ ?_
  · exact ⟨bd.first,hr,by omega,shrink,stock,ia,fun i h => low i (by omega),
      fun i h => high i (by omega),fun i h => grow i (by omega),calls.1,fa⟩
  · exact ⟨bd.second,hr,by omega,shrink,stock,ib,fun i h => low _ (by omega),
      fun i h => high _ (by omega),fun i h => grow _ (by omega),calls.2,fb⟩

end PrimeOrb.Schedules
end
#print axioms PrimeOrb.Schedules.packing
