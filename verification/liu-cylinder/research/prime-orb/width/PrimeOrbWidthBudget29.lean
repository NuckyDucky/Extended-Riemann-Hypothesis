import OrbDirectPair

/-!
# Width accounting for the four-site price pair

Adapted from DirectProbe, AxisTables and RootedPrice, and from OpenAI math,
Tensor/Diagonal/{PatchUncross,PatchStraighten,PatchFinish}, Apache-2.0,
revision 0a7d702ba75db81ba09de7600adeefcd637588c1. This version factors
the four table estimate through a sum with unrestricted inner dimensions.
The proof keeps the two internal widths in the count before comparing them
to the external capacity. Structure elimination still uses the inequality
carried by Term. No width hypothesis is being discarded.
-/

noncomputable section
open OAI.NumberTheory.Transcendence.Tensor.Diagonal Crossing
namespace FieldTarget.AxisTables
variable {u v w : ℕ}

private lemma sum_bound_by_budget {n : ℕ} {f : Label n → ℤ} {b : ℤ} (h : ∀ x, |f x| ≤ b) :
    |∑ x, f x| ≤ 2^n * b := by
  apply (Finset.abs_sum_le_sum_abs ..).trans
  simpa [Label] using (Finset.sum_le_sum (s := Finset.univ) (fun x _ => h x))

private lemma unit_mul_by_budget {a b : ℤ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) : |a*b| ≤ 1 := by
  rw [abs_mul]
  exact (mul_le_mul ha hb (abs_nonneg _) (by norm_num)).trans (by norm_num)

/-- No external capacity or crossing term is required for this estimate. -/
theorem sum_four (f : Label u → Label u → Label v → Label v → ℤ)
    (hf : ∀ i j a b, |f i j a b| ≤ 1) :
    |∑ i, ∑ j, ∑ a, ∑ b, f i j a b| ≤ 2 ^ (2*(u+v)) := by
  apply le_trans (b := 2^u * (2^u * (2^v * (2^v * 1))))
  · exact sum_bound_by_budget fun i => sum_bound_by_budget fun j =>
      sum_bound_by_budget fun a => sum_bound_by_budget (hf i j a)
  rw [mul_one, ← pow_add, ← pow_add, ← pow_add]
  exact le_of_eq (congrArg (fun n : ℕ => (2:ℤ)^n) (by omega))

/-- All four tables constantly one saturate the unrestricted estimate. -/
theorem ones_four (u v : ℕ) :
    (∑ _i : Label u, ∑ _j : Label u, ∑ _a : Label v, ∑ _b : Label v, (1:ℤ)) =
      2 ^ (2*(u+v)) := by
  simp [Label, ← pow_add]
  ring

/-- Unrestricted signed tables of internal widths u,v satisfy the external
bound uniformly exactly when they fit into the available external width. -/
theorem binary_capacity_iff (u v w : ℕ) :
    (∀ A B C D : Label u → Label v → ℤ,
      (∀ i b, |A i b| ≤ 1) → (∀ i a, |B i a| ≤ 1) →
      (∀ j a, |C j a| ≤ 1) → (∀ j b, |D j b| ≤ 1) →
      |∑ i, ∑ j, ∑ a, ∑ b, A i b * B i a * C j a * D j b| ≤ 2^(2*w)) ↔ u+v ≤ w := by
  constructor
  · intro h
    let T : Label u → Label v → ℤ := fun _ _ => 1
    have hT : ∀ i b, |T i b| ≤ 1 := by simp [T]
    have p := h T T T T hT hT hT hT
    simp only [T, mul_one, ones_four, abs_of_nonneg (by positivity : (0:ℤ) ≤ 2^(2*(u+v)))] at p
    have e := (pow_le_pow_iff_right₀ (by norm_num : (1:ℤ) < 2)).mp p
    omega
  · intro hw A B C D hA hB hC hD
    refine le_trans (sum_four (u := u) (v := v) (fun i j a b => A i b * B i a * C j a * D j b) ?_)
      (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left 2 hw))
    exact fun i j a b => unit_mul_by_budget (unit_mul_by_budget
      (unit_mul_by_budget (hA i b) (hB i a)) (hC j a)) (hD j b)

theorem column_actual {t : Term w} (h : Binary t) (x : (cross w).X) :
    |column t x| ≤ 2 ^ (2*(t.u+t.v)) := by
  unfold column Term.contract
  refine sum_four (u := t.u) (v := t.v) _ fun i j a b => ?_
  exact unit_mul_by_budget (unit_mul_by_budget (unit_mul_by_budget (h.1 _ _ _) (h.2.1 _ _ _))
    (h.2.2.1 _ _ _)) (h.2.2.2 _ _ _)

/-- Eliminate the original constructor. This still uses its third field. -/
theorem capacity (t : Term w) : t.u + t.v ≤ w := by
  rcases t with ⟨_,_,h,_,_,_,_,_⟩
  exact h

theorem column_by_budget {t : Term w} (h : Binary t) (x : (cross w).X) :
    |column t x| ≤ 2 ^ (2*w) :=
  (column_actual h x).trans (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left 2 (capacity t)))

def scale_by_budget (t : Term w) (c e : ℤ) : Term w :=
  ⟨t.u, t.v, capacity t, fun x i a => c * t.t₁ x i a, t.t₂, t.t₃, t.t₄, e⟩

theorem scale_contract_by_budget (t : Term w) (c e : ℤ) (x : (cross w).X) :
    column (scale_by_budget t c e) x = c * column t x := by
  simp only [column, Term.contract, scale_by_budget, Finset.mul_sum, mul_assoc]
  rfl

theorem small_by_budget {t : Term w} (ht : Binary t) {A : ℕ} {c : ℤ}
    (hc : |c| ≤ 2 ^ ((2*A+9)*w)) :
    (scale_by_budget t c (-(((A+9)*w : ℕ) : ℤ))).Small (2*A+9) := by
  have h1 : (1:ℤ) ≤ 2 ^ ((2*A+9)*w) := one_le_pow₀ (by norm_num)
  refine ⟨?_, fun x i a => ?_, fun x i a => (ht.2.1 x i a).trans h1,
    fun x i a => (ht.2.2.1 x i a).trans h1, fun x i a => (ht.2.2.2 x i a).trans h1⟩
  · change |-(((A+9)*w : ℕ) : ℤ)| ≤ _
    rw [abs_neg, abs_of_nonneg (by positivity)]
    exact_mod_cast Nat.mul_le_mul_right w (show A+9 ≤ 2*A+9 by omega)
  · change |c * _| ≤ _
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left (ht.1 x i a) (abs_nonneg c)).trans
      (by simpa using hc)

end FieldTarget.AxisTables
end

noncomputable section
open OAI.NumberTheory.Transcendence Tensor Schanuel.TensorPrice
open WireGeometry Diagonal Crossing Filter
open scoped Classical Pointwise

namespace FieldTarget.RootedPrice
open AxisTables

theorem local_rule_by_budget {A D w : ℕ} (h : Fit A D w) :
    ∃ (r : ℕ) (t : Fin r → Term w),
      r ≤ 2 ^ (w / D) ∧ (∀ i, (t i).Small (2*A+9)) ∧
      ∀ a b d f : Label w, ∃ z : ℤ,
        |(if a = d ∧ b = f then (1:ℝ) else 0)
          - (∑ i, (2:ℝ)^(t i).e * ↑((t i).contract a b d f))
          - 2^(A*w)*z| ≤ (2^(A*w):ℝ)⁻¹ := by
  obtain ⟨l,code,inj,r,t,c,hr,ht,hc,approx⟩ := h
  let e := -(((A+9)*w : ℕ):ℤ)
  refine ⟨r, fun i => scale_by_budget (t i) (c i) e,hr,fun i => small_by_budget (ht i) (hc i),?_⟩
  intro a b d f
  obtain ⟨z,hz⟩ := approx a b d f
  refine ⟨z,?_⟩
  simp only [CylinderWire.crossing_eq,inj.eq_iff,← CylinderShop.around] at hz
  have hcol (i : Fin r) :
      (scale_by_budget (t i) (c i) e).contract a b d f = c i * (t i).contract a b d f :=
    scale_contract_by_budget (t i) (c i) e ((a,d),(b,f))
  simp only [hcol]
  exact hz

end FieldTarget.RootedPrice
end

noncomputable section
open Finset Filter
open OAI.NumberTheory.Transcendence.Tensor.Diagonal.Crossing
open scoped Classical
namespace FieldTarget.CylinderTest
open AxisTables
variable {w A D : ℕ}

theorem read_bound_by_budget (t : Term w) (h : Binary t) (x : Quad w) :
    |read t x| ≤ 2 ^ (2*w) :=
  column_by_budget h ((x.1.1,x.2.1),(x.1.2,x.2.2))

theorem fit_by_budget (hw : 0 < w) (h : ¬ Tests (2*A+3) D w) :
    RootedPrice.Fit A D w := by
  unfold Tests at h
  push Not at h
  obtain ⟨r,t,hr,ht,bad⟩ := h
  obtain ⟨c,hc,ok⟩ := AxisResidue.dyadic A w hw (card_quad w) (fun j => read (t j))
    target (fun j => read_bound_by_budget _ (ht j)) (by
      intro f hf hz
      have zero : ∑ x, f x * target x = 0 := by
        by_contra ne
        exact bad ⟨f,fun x => by exact_mod_cast hf x,fun j => by exact_mod_cast hz j,ne⟩
      exact_mod_cast zero)
  refine ⟨w,CylinderWire.encode,CylinderWire.encode_injective,r,t,c,hr,ht,hc,?_⟩
  intro a b d g
  obtain ⟨z,hz⟩ := ok ((a,b),(d,g))
  refine ⟨z,?_⟩
  rw [CylinderWire.binary]
  by_cases e : a = d ∧ b = g
  · simpa only [target,read,CylinderShop.around,Int.cast_ite,Int.cast_one,Int.cast_zero,ite_eq_left e] using hz
  · simpa only [target,read,CylinderShop.around,Int.cast_ite,Int.cast_one,Int.cast_zero,ite_eq_right e] using hz

end FieldTarget.CylinderTest
end

noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Polygon
open Crossing
variable {N w s k C B : ℕ} {P : Polygon N w s}
namespace Spot
variable (spt : P.Spot k) (t : Term k)

theorem aux_count : Fintype.card (spt.aux t).el = 2^(4*(t.u+t.v)) := by
  change Fintype.card (Tuple t) = _
  simp only [Tuple, Color, Label, Fintype.card_prod, Fintype.card_fin, ← pow_add]
  exact congrArg (fun n : ℕ => (2:ℕ)^n) (by omega)

theorem aux_by_budget (budget : t.u+t.v ≤ k) :
    Fintype.card (spt.aux t).el ≤ 2^(4*k) := by
  rw [spt.aux_count t]
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left 4 budget)

theorem child_by_budget (budget : t.u+t.v ≤ k) {C B : ℕ} (hk : k ≤ w) (hP : P.Small C) (ht : t.Small B) :
    ∃ Q : Polygon N w s,
      Q.Small (C + 4*B + 4) ∧ Q.energy + k ≤ P.energy ∧
      ∀ x, Q.eval x =
        ∑ y : P.Ω.el, spt.kernel (x,y) * spt.resolved t (x,y) := by
  classical
  obtain ⟨W,ok,cost⟩ := spt.new_web t
  let Q : Polygon N w s := ⟨_, W, _, spt.sep t⟩
  refine ⟨Q, ⟨?_, ?_, ?_⟩, ?_, fun x => ?_⟩
  · change Fintype.card (P.Ω.el × (spt.aux t).el) ≤ _
    rw [Fintype.card_prod]
    refine (Nat.mul_le_mul hP.card (spt.aux_by_budget t budget)).trans ?_
    rw [← pow_add, add_mul, add_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  · intro z
    change |spt.newKernel t z| ≤ _
    rw [newKernel, abs_mul]
    refine (mul_le_mul (hP.weight _) (spt.weight_bound t ht ..)
      (abs_nonneg _) (by positivity)).trans ?_
    rw [← pow_add, add_mul, add_mul, mul_assoc]
    have := Nat.mul_le_mul_left B hk
    exact pow_le_pow_right₀ (by decide) (by omega)
  · intro i
    change W.cost _ ≤ _
    refine le_trans ?_ (hP.load i)
    rw [cost, spt.cost, Quad.horiz_inc, Quad.vert_inc, ← add_mul]
    exact add_le_add le_rfl (Nat.mul_le_mul_right _ budget)
  · change W.cost _ + k ≤ P.web.cost _
    rw [cost, spt.cost, add_assoc]
    exact add_le_add le_rfl (spt.q.drop budget)
  · change (∑ p : P.Ω.el × Tuple t,
      if W.Ok (x,p) then P.g (x,p.1) * spt.weight t (x,p.1) p.2 else 0) = _
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    erw [spt.contract t (x,y), Finset.mul_sum]
    refine Finset.sum_congr rfl (fun r _ => ?_)
    simp only [kernel, ite_mul, zero_mul]
    simp only [mul_ite, mul_zero, ← ite_and]
    exact if_congr (ok (x,y,r)) rfl rfl

end Spot

theorem Spot.approx_by_budget (spot : P.Spot k) (hP : P.Small C) (hk : k ≤ w)
    {r prec n m d d₁ d₂ : ℕ}
    (t : Fin r → Term k) (ht : ∀ i, (t i).Small B)
    (htest : ∀ z, Almost prec (spot.test z)
      (∑ i, (2:ℝ)^(t i).e * (spot.resolved (t i) z : ℝ)))
    (ih : ∀ Q : Polygon N w s,
      Q.Small (C+4*B+4) → Q.energy + k ≤ P.energy → Q.Approx m d₂)
    (hr : r ≤ 2^d₁) (hd : d₁+d₂ ≤ d)
    (hp : C*w + (C*w + (n+1)) ≤ prec)
    (hm : B*k + (d₁ + (n+1)) ≤ m) :
    P.Approx n d := by
  choose Q hQ he eq using fun i => spot.child_by_budget (t i) (FieldTarget.AxisTables.capacity (t i)) hk hP (ht i)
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

theorem descend_by_budget (N J : ℕ) (hJ : 0 < J) (hN : N*N ≤ J) (depth : ℕ) :
    ∀ (C A D : ℕ), 0 < D → ∃ c d : ℕ, 0 < d ∧ ∀ᶠ w in atTop,
      ¬ Tests c d (w/J) →
      ∀ s : ℕ, 0 < s → s ≤ N →
      ∀ P : Polygon N w s, P.Small C → P.energy < depth * (w/J) →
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
    refine S.approx_by_budget hP hk (B := B) (prec := R*k) (m := (B+A+2)*w) (d₂ := w/(D*2))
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

theorem straighten_by_budget (N C A : ℕ) :
    ∃ c d : ℕ, 0 < d ∧ ∀ᶠ w in atTop, ¬ Tests c d (w/(N*N+1)) →
      ∀ s : ℕ, 0 < s → s ≤ N →
      ∀ P : Polygon N w s, P.Small C → P.Approx (A*w) w := by
  let J := N*N+1
  have hJ : 0 < J := Nat.succ_pos _
  let cap := (N*N) * (32 * (N*N))

  obtain ⟨c,d,hd,ih⟩ := descend_by_budget N J hJ (Nat.le_succ _) (cap*(2*J)+1) C A 1 (by decide)
  refine ⟨c,d,hd,?_⟩
  filter_upwards [ih, eventually_ge_atTop J] with w h hw bad
  intro s hs hsN P hP
  have he : P.energy < (cap*(2*J)+1) * (w/J) := calc
    _ ≤ (N*N) * (32*w*(N*N)) := energy_le P.web hP.load
    _ = cap*w := by unfold cap; ring
    _ ≤ cap*(2*J) * (w/J) := by
      rw [mul_assoc cap]
      exact Nat.mul_le_mul_left _ (div_lower w J hJ hw)
    _ < _ := Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (Nat.div_pos hw hJ)
  simpa using h bad s hs hsN P hP he

theorem failed_patch_by_budget (K L H : ℕ) :
    ∃ c d : ℕ, 0 < d ∧ ∀ᶠ w in atTop, ¬ CanExpand K (12000*K+3) L H w →
      Tests c d (w/divisor K) := by
  classical
  let M := 12000*K+3
  obtain ⟨c,d,hd,h⟩ := straighten_by_budget (4*K) K (L+H)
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

theorem fixed_by_budget (d : ℕ) (hd : 0 < d) :
    ∃ C D : ℕ, 0 < D ∧ ∀ n, Slots.gap n ≤ d → ∀ a b : ℕ,
      upper d n*b < lower d n*a → Bands.Intervals (Tests C D) a b n := by
  obtain ⟨x,hx,eq⟩ := choose_parameter ((Two.size+1)*d)
  obtain ⟨K,hK,h⟩ := Slots.windows d hd x hx eq
  let M := 12000*K+3
  let p := parameters x hx K M hK
  obtain ⟨C,D,hD,atWidth⟩ := failed_patch_by_budget K p.L p.H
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

theorem intervals_by_budget (n : ℕ) (ba : b < a) :
    ∃ C D : ℕ, 0 < D ∧ Bands.Intervals (Tests C D) a b n := by
  obtain ⟨d,hd,hg,r⟩ := scale n ba
  obtain ⟨C,D,hD,h⟩ := fixed_by_budget d hd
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

theorem separation_by_budget : CylinderTest.Separation := by
  obtain ⟨C,D,hD,h⟩ := Dense.intervals_by_budget 7 (show 100 < 101 by decide)
  refine ⟨C,D,hD,?_⟩
  intro away
  obtain ⟨u,hu⟩ := eventually_atTop.mp away
  unfold Bands.Intervals at h
  obtain ⟨Y,hit,late⟩ := (h.and (eventually_ge_atTop u)).exists
  obtain ⟨q,lo,_,ok⟩ := hit
  exact hu q (late.trans lo) (ok q le_rfl (Nat.le_mul_of_pos_left _ (by decide)))

theorem failure_by_budget : Four.Failure := fun h => cannot_buy separation_by_budget (h.buy rfl)

theorem pair_by_budget : type_of% (@OrbArithmetic.price_pair) := Four.pair (Four.of_failure failure_by_budget)

end PrimeOrb.Direct
end

#print axioms FieldTarget.AxisTables.sum_four
#print axioms FieldTarget.AxisTables.ones_four
#print axioms FieldTarget.AxisTables.column_actual
#print axioms FieldTarget.AxisTables.capacity
#print axioms OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Polygon.Spot.aux_count
#print axioms PrimeOrb.Direct.pair_by_budget

#print axioms FieldTarget.AxisTables.binary_capacity_iff

example : type_of% (@OrbArithmetic.price_pair) := @PrimeOrb.Direct.pair_by_budget
