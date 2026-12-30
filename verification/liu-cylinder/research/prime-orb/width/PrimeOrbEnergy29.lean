import PrimeOrbPatchChild29

/-!
# The energy drop in the full price construction

We sharpen both the initial energy ceiling and the drop in the induction. The height, list and precision
estimates and downstream implications come from PrimeOrbWidthBudget29.
The original construction uses OpenAI math,
Tensor/Diagonal/{PatchPolygon,PatchUncross,PatchStraighten,PatchFinish}, Apache-2.0,
revision 0a7d702ba75db81ba09de7600adeefcd637588c1.
-/

namespace PrimeOrb.Energy
open Filter

/-- Exactly when the linear energy ceiling fits into d steps of size 2*(w/J).
All widths and quotients here are natural numbers. -/
theorem threshold (M J d : ℕ) (hJ : 0 < J) :
    (∀ᶠ w : ℕ in atTop, M*w < d*(2*(w/J))) ↔ M*J < 2*d := by
  constructor
  · intro h
    obtain ⟨w,hw⟩ := h.exists
    by_contra! e
    have bound : d*(2*(w/J)) ≤ M*w := calc
      _ = (2*d)*(w/J) := by ring
      _ ≤ (M*J)*(w/J) := Nat.mul_le_mul_right _ e
      _ = M*(J*(w/J)) := by ring
      _ ≤ M*w := Nat.mul_le_mul_left M (Nat.mul_div_le ..)
    exact (Nat.not_lt_of_ge bound) hw
  · intro h
    filter_upwards [eventually_ge_atTop ((M*J+1)*J)] with w hw
    have big : M*J+1 ≤ w/J := (Nat.le_div_iff_mul_le hJ).mpr hw
    have rem : M*(w%J) < w/J :=
      lt_of_le_of_lt (Nat.mul_le_mul_left M (Nat.mod_lt w hJ).le) big
    calc
      _ = M*(w%J + J*(w/J)) := congrArg (fun z => M*z) (Nat.mod_add_div w J).symm
      _ = M*(w%J) + (M*J)*(w/J) := by ring
      _ < w/J + (M*J)*(w/J) := Nat.add_lt_add_right rem _
      _ = (M*J+1)*(w/J) := by ring
      _ ≤ (2*d)*(w/J) := Nat.mul_le_mul_right _ h
      _ = d*(2*(w/J)) := by ring

def steps (M J : ℕ) : ℕ := M*J / 2 + 1

theorem least (M J d : ℕ) (hJ : 0 < J) :
    (∀ᶠ w : ℕ in atTop, M*w < d*(2*(w/J))) ↔ steps M J ≤ d := by
  rw [threshold M J d hJ]
  unfold steps
  omega


open OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch
variable {N w : ℕ} {X : Space}

theorem incidence (e : Edge N) : ∑ i ∈ Finset.range N, inc i e = 2 := by
  have hs := e.le.trans_lt e.lt
  simp [inc, Finset.sum_add_distrib, hs, e.lt]

/-- Each strand occurs at both endpoints, including a loop at its one site. -/
theorem total_load (W : Web N X) :
    ∑ i ∈ Finset.range N, W.cost (inc i) = (∑ e, W.d e) * 2 := by
  unfold Web.cost
  rw [Finset.sum_comm, Finset.sum_mul]
  exact Finset.sum_congr rfl fun e _ => by rw [← Finset.mul_sum, incidence]

theorem chord (e : Edge N) : potential e ≤ N*N/4 := by
  let t := e.tgt - e.src
  have ht : t ≤ N := (Nat.sub_le ..).trans e.lt.le
  change t * (N-t) ≤ _
  rw [Nat.le_div_iff_mul_le (by decide : 0 < 4)]
  have aux (a b : ℕ) : a*b*4 ≤ (a+b)*(a+b) := by
    have h : (a:ℤ)*b*4 ≤ (a+b)*(a+b) := by
      nlinarith only [sq_nonneg ((a:ℤ)-b)]
    exact_mod_cast h
  simpa only [Nat.add_sub_of_le ht] using aux t (N-t)

def cap (N : ℕ) := 16*N*(N*N/4)

theorem bound (W : Web N X) (h : ∀ i, W.cost (inc i) ≤ 32*w) :
    W.cost potential ≤ cap N * w := by
  have hc : (∑ e, W.d e) * 2 ≤ (16*N*w)*2 := calc
    _ = ∑ i ∈ Finset.range N, W.cost (inc i) := (total_load W).symm
    _ ≤ ∑ _i ∈ Finset.range N, 32*w := Finset.sum_le_sum fun i _ => h i
    _ = N * (32*w) := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
    _ = _ := by ring
  have hw : (∑ e, W.d e) ≤ 16*N*w := by omega
  calc
    _ ≤ ∑ e, W.d e * (N*N/4) :=
      Finset.sum_le_sum fun e _ => Nat.mul_le_mul_left _ (chord e)
    _ = (∑ e, W.d e) * (N*N/4) := (Finset.sum_mul ..).symm
    _ ≤ (16*N*w) * (N*N/4) := Nat.mul_le_mul_right _ hw
    _ = _ := by unfold cap; ring

theorem four_sites :
    (4*4)*(32*(4*4))*(2*(4*4+1))+1 = (278529 : ℕ) ∧
    steps ((4*4)*(32*(4*4))) (4*4+1) = 69633 ∧
    cap 4 = 256 ∧ steps (cap 4) (4*4+1) = 2177 := by decide

end PrimeOrb.Energy

noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Polygon
open Crossing
variable {N w s k C B : ℕ} {P : Polygon N w s}

theorem Spot.approx_by_energy (spot : P.Spot k) (hP : P.Small C) (hk : k ≤ w)
    {r prec n m d d₁ d₂ : ℕ}
    (t : Fin r → Term k) (ht : ∀ i, (t i).Small B)
    (htest : ∀ z, Almost prec (spot.test z)
      (∑ i, (2:ℝ)^(t i).e * (spot.resolved (t i) z : ℝ)))
    (ih : ∀ Q : Polygon N w s,
      Q.Small (C+4*B+4) → Q.energy + 2*k ≤ P.energy → Q.Approx m d₂)
    (hr : r ≤ 2^d₁) (hd : d₁+d₂ ≤ d)
    (hp : C*w + (C*w + (n+1)) ≤ prec)
    (hm : B*k + (d₁ + (n+1)) ≤ m) :
    P.Approx n d := by
  choose Q hQ he eq using fun i => spot.child_double (t i) (FieldTarget.AxisTables.capacity (t i)) hk hP (ht i)
  refine Approx.combine (fun i => (t i).e) (fun i => (ht i).1) Q
    (fun i => ih _ (hQ i) (he i)) ?_ hr hd hm
  intro x
  rw [spot.eval_test]
  simp only [eq, Int.cast_sum, Int.cast_mul, Finset.mul_sum]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin r)))]
  refine Almost.sum (fun y => ?_) hP.card le_rfl
  have hb : |spot.kernel (x,y)| ≤ 2^(C*w) := by
    unfold Spot.kernel
    split
    · exact hP.weight _
    · rw [abs_zero]; positivity
  simp only [mul_left_comm _ (spot.kernel (x,y) : ℝ), ← Finset.mul_sum]
  exact (htest _).scale ((Above.int _).mono (by omega)) (Below.int hb) hp

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Polygon
end

noncomputable section
namespace PrimeOrb.Descent
open Filter FieldTarget FieldTarget.CylinderTest
open OAI.NumberTheory.Transcendence.Tensor.Diagonal
open Patch Patch.Polygon Crossing
open private Patch.Polygon.Approx.exact_expansion Patch.Piece.masked
  Patch.Piece.Bounds.masked Patch.mask_id Patch.partition_mask Patch.Legal Patch.to_bdy
  from OAI.NumberTheory.Transcendence.Tensor.Diagonal.PatchFinish
set_option linter.concreteInstances false
set_option maxHeartbeats 1600000
set_option maxRecDepth 6500

theorem descend_by_energy (N J : ℕ) (hJ : 0 < J) (hN : N*N ≤ J) (depth : ℕ) :
    ∀ (C A D : ℕ), 0 < D → ∃ c d : ℕ, 0 < d ∧ ∀ᶠ w in atTop,
      ¬ Tests c d (w/J) →
      ∀ s : ℕ, 0 < s → s ≤ N →
      ∀ P : Polygon N w s, P.Small C → P.energy < depth * (2*(w/J)) →
        P.Approx (A*w) (w/D) := by
  induction depth with
  | zero =>
    intro C A D _
    refine ⟨0,1,one_pos,Eventually.of_forall fun w _ s _ _ P _ h => ?_⟩
    simp at h
  | succ depth ih =>
    intro C A D hD
    let R := (C+C+A+1) * (2*J)
    let B := 2*R+9
    obtain ⟨c,d,hd,hchild⟩ := ih (C+4*B+4) (B+A+2) (D*2) (by omega)
    refine ⟨max c (2*R+3),max d (D*2),hd.trans_le (le_max_left ..),?_⟩
    filter_upwards [hchild, eventually_ge_atTop J, eventually_exp (2*C+100) 2 D hD]
      with w smaller ge grows bad
    have child := smaller (weaken (le_max_left ..) (le_max_left ..) hd bad)
    have hw := RootedPrice.local_rule_by_budget (fit_by_budget (Nat.div_pos ge hJ)
      (weaken (le_max_right ..) (le_max_right ..) (by omega : 0 < D*2) bad))
    intro s hs hsN P hP hen
    let k := w/J
    have hk : k ≤ w := Nat.div_le_self ..
    have hwpos : 0 < w := hJ.trans_le ge
    by_cases plan : Noncrossing (P.web.Fat k)
    · have hkN : (N*N)*k ≤ w :=
        (Nat.mul_le_mul_right k hN).trans (Nat.mul_div_le ..)
      rw [add_mul] at grows
      have gd : w/D ≤ w := Nat.div_le_self ..
      have save := grows.trans (Nat.pow_le_pow_right (by decide)
        (show w/D ≤ 35*w by omega))
      exact Approx.of_thin (hP.thin hkN hs hsN save plan) hP (by omega)
    obtain ⟨S⟩ := spot plan
    obtain ⟨r,t,hr,ht,test⟩ := hw
    have kd : k/(D*2) ≤ w/(D*2) := Nat.div_le_div_right hk
    refine S.approx_by_energy hP hk (B := B) (prec := R*k) (m := (B+A+2)*w) (d₂ := w/(D*2))
      t ht ?_ ?_ hr ?_ ?_ ?_
    · intro z
      obtain ⟨v,hv⟩ := test (S.a z) (S.b z) (S.c z) (S.d z)
      refine ⟨(2:ℝ)^((R*k : ℕ) : ℤ) * v, ⟨v,rfl⟩, ?_⟩
      rw [Below,zpow_neg,zpow_natCast,Spot.test]
      push_cast
      by_cases e : S.a z = S.c z ∧ S.b z = S.d z
      · simp only [ite_eq_left e] at hv ⊢
        exact hv
      · simp only [ite_eq_right e] at hv ⊢
        exact hv
    · intro Q hQ drop
      rw [Nat.succ_mul] at hen
      exact child s hs hsN Q hQ (Nat.add_lt_add_iff_right.mp (drop.trans_lt hen))
    · change k/(D*2)+_ ≤ _
      rw [← Nat.div_div_eq_div_mul w] at kd ⊢
      omega
    · calc
        _ ≤ (C+C+A+1)*w := by rw [add_mul,add_mul,add_mul]; omega
        _ ≤ R*k := by
          rw [show R*k = (C+C+A+1)*(2*J*k) from mul_assoc ..]
          exact Nat.mul_le_mul_left _ (div_lower w J hJ ge)
    · change _ + (k/(D*2) + _) ≤ _
      rw [Nat.add_mul (B+A) 2 w, Nat.add_mul B A w]
      have := Nat.mul_le_mul_left B hk
      have := (Nat.div_le_self k (D*2)).trans hk
      omega

theorem straighten_by_energy (N C A : ℕ) :
    ∃ c d : ℕ, 0 < d ∧ ∀ᶠ w in atTop, ¬ Tests c d (w/(N*N+1)) →
      ∀ s : ℕ, 0 < s → s ≤ N →
      ∀ P : Polygon N w s, P.Small C → P.Approx (A*w) w := by
  let J := N*N+1
  have hJ : 0 < J := Nat.succ_pos _
  let cap := Energy.cap N

  let depth := Energy.steps cap J
  have pays : ∀ᶠ w : ℕ in atTop, cap*w < depth*(2*(w/J)) :=
    (Energy.least cap J depth hJ).mpr le_rfl
  obtain ⟨c,d,hd,ih⟩ := descend_by_energy N J hJ (Nat.le_succ _) depth C A 1 (by decide)
  refine ⟨c,d,hd,?_⟩
  filter_upwards [ih, pays] with w h paid bad
  intro s hs hsN P hP
  have he : P.energy < depth*(2*(w/J)) := calc
    _ ≤ cap*w := Energy.bound P.web hP.load
    _ < _ := paid
  simpa using h bad s hs hsN P hP he

theorem failed_patch_by_energy (K L H : ℕ) :
    ∃ c d : ℕ, 0 < d ∧ ∀ᶠ w in atTop, ¬ CanExpand K (12000*K+3) L H w →
      Tests c d (w/divisor K) := by
  classical
  let M := 12000*K+3
  obtain ⟨c,d,hd,h⟩ := straighten_by_energy (4*K) K (L+H)
  refine ⟨c,d,hd,?_⟩
  filter_upwards [h, eventually_ge_atTop 1,
    eventually_exp (2*M) 2 1 (by decide)] with w atWidth hw grow fail
  by_contra bad
  have straight := atWidth bad
  apply fail
  intro V _ hK G r hr s hs leg hinj _
  have hsK := leg_bound hK hinj
  have hm : 12000*K*w+w+2 ≤ M*w := by
    unfold M
    rw [add_mul]
    omega
  obtain ⟨P,hp,pe⟩ := initial hK G r hr leg hinj
  obtain ⟨J,_,u,hc,hu,eq⟩ := Patch.Polygon.Approx.exact_expansion (straight s hs hsK P hp) hp hs hsK hm
  let σ := (Fintype.equivFin J).symm
  refine ⟨_, fun i => Patch.Piece.masked w (u (σ i)), hc.trans ?_, fun i => Patch.Piece.Bounds.masked w (hu _), fun x => ?_⟩
  · rw [Nat.div_one, mul_assoc] at grow
    calc
      _ ≤ 2^w + 2^w := by omega
      _ = 2^(w+1) := by rw [pow_succ, mul_two]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  · conv => lhs; rw [← Patch.mask_id w r leg hr]
    simp only [Patch.Piece.masked, Piece.eval, Patch.partition_mask]
    by_cases hx : Patch.Legal w x
    · simp only [ite_eq_left hx]
      obtain ⟨y,rfl⟩ := Patch.to_bdy w x hx
      rw [← pe, eq]
      exact (σ.sum_comp (fun i => (u i).term y)).symm
    · simp [hx]

end PrimeOrb.Descent
end

noncomputable section
namespace PrimeOrb.Dense
open Filter FieldTarget FieldTarget.CylinderTest
open OAI.NumberTheory.Transcendence.Tensor.Diagonal
open Schedule Slots Descent
set_option linter.concreteInstances false
set_option exponentiation.threshold 6200
set_option maxHeartbeats 1900000
set_option maxRecDepth 6000

variable {d n a b : ℕ}

theorem fixed_by_energy (d : ℕ) (hd : 0 < d) :
    ∃ C D : ℕ, 0 < D ∧ ∀ n, Slots.gap n ≤ d → ∀ a b : ℕ,
      upper d n*b < lower d n*a → Bands.Intervals (Tests C D) a b n := by
  obtain ⟨x,hx,eq⟩ := choose_parameter ((Two.size+1)*d)
  obtain ⟨K,hK,h⟩ := Slots.windows d hd x hx eq
  let M := 12000*K+3
  let p := parameters x hx K M hK
  obtain ⟨C,D,hD,atWidth⟩ := failed_patch_by_energy K p.L p.H
  obtain ⟨u,hu⟩ := eventually_atTop.mp atWidth
  have hj : 2 ≤ divisor K := by
    have hv : 0 < 4*K := by omega
    exact Nat.succ_le_succ (Nat.mul_pos hv hv)
  refine ⟨C,D,hD,?_⟩
  intro n hn a b ratio
  apply Bands.transfer (lower_pos hn) hj ratio
  unfold Bands.Frequent
  filter_upwards [h M, eventually_ge_atTop u] with R all late
  obtain ⟨k,lo,hi,none⟩ := all n hn
  refine ⟨k,lo,hi,?_⟩
  intro w hw he
  have le : u ≤ 2*w := calc
    _ ≤ R := late
    _ ≤ lower d n*R := Nat.le_mul_of_pos_left _ (lower_pos hn)
    _ ≤ k := lo
    _ ≤ 2^k := Nat.lt_two_pow_self.le
    _ ≤ w := hw
    _ ≤ 2*w := by omega
  apply hu _ le
  exact none w hw he

theorem intervals_by_energy (n : ℕ) (ba : b < a) :
    ∃ C D : ℕ, 0 < D ∧ Bands.Intervals (Tests C D) a b n := by
  obtain ⟨d,hd,hg,r⟩ := scale n ba
  obtain ⟨C,D,hD,h⟩ := fixed_by_energy d hd
  exact ⟨C,D,hD,h n hg a b r⟩

end PrimeOrb.Dense
end

noncomputable section
namespace PrimeOrb.Direct
open OAI.NumberTheory.Transcendence Tensor Schanuel.TensorPrice
open WireGeometry Diagonal Crossing Filter FieldTarget FieldTarget.AxisTables
open scoped Classical Pointwise
set_option maxHeartbeats 1400000
set_option maxRecDepth 6000

theorem separation_by_energy : CylinderTest.Separation := by
  obtain ⟨C,D,hD,h⟩ := Dense.intervals_by_energy 7 (show 100 < 101 by decide)
  refine ⟨C,D,hD,?_⟩
  intro away
  obtain ⟨u,hu⟩ := eventually_atTop.mp away
  unfold Bands.Intervals at h
  obtain ⟨Y,hit,late⟩ := (h.and (eventually_ge_atTop u)).exists
  obtain ⟨q,lo,_,ok⟩ := hit
  exact hu q (late.trans lo) (ok q le_rfl (Nat.le_mul_of_pos_left _ (by decide)))

theorem failure_by_energy : Four.Failure := fun h => cannot_buy separation_by_energy (h.buy rfl)

theorem pair_by_energy : type_of% (@OrbArithmetic.price_pair) := Four.pair (Four.of_failure failure_by_energy)

end PrimeOrb.Direct
end

#print axioms PrimeOrb.Energy.threshold
#print axioms PrimeOrb.Energy.least
#print axioms PrimeOrb.Energy.total_load
#print axioms PrimeOrb.Energy.chord
#print axioms PrimeOrb.Energy.bound
#print axioms PrimeOrb.Energy.four_sites
#print axioms PrimeOrb.Descent.descend_by_energy
#print axioms PrimeOrb.Descent.straighten_by_energy
#print axioms PrimeOrb.Direct.separation_by_energy
#print axioms PrimeOrb.Direct.pair_by_energy

example : type_of% (@OrbArithmetic.price_pair) := @PrimeOrb.Direct.pair_by_energy
