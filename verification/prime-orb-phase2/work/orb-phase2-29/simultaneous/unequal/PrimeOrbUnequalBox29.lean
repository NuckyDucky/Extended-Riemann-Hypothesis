import PrimeOrbShort29
import PrimeOrbUnequalFit29

/-!
# Separate alphabet sizes for the two strips

Adapt the same equations and pivot selection as PrimeOrbFlagBox29 and
PrimeOrbFlagSelect29. Only the integer count and mask bound change.
-/
noncomputable section
namespace PrimeOrb.Unequal
open Finset FieldTarget FieldTarget.AxisTables FieldTarget.CylinderTest
open OAI.NumberTheory.Transcendence.Tensor.Diagonal.Crossing
open PrimeOrb.Ordered (Steps earlier tri card_steps twice_tri)
open PrimeOrb.Flags
attribute [local instance 2000] instDecidableEqFin
set_option linter.concreteInstances false
set_option maxHeartbeats 3200000
set_option maxRecDepth 7800
variable {w b h m l r : ℕ} {P Q : Type}

def letters (b h : ℕ) : Var w m → ℕ := Sum.elim (fun _ => h+b+1) (fun _ => h)

def charge (b h : ℕ) : Eqs P Q m → ℕ :=
  Sum.elim (fun _ => h+b+4)
    (Sum.elim (fun _ => h+b+3) (Sum.elim (fun _ => h+2) (fun _ => h)))

def cost (b h : ℕ) (W : Data w m) : ℤ :=
  ∑ v, ((2:ℤ)^w)^(letters b h v) * |W v|

theorem row_cost (j : Fin m) (W : Label w → ℤ) (R : ℤ) :
    (∑ t, R * |row j W t|) = R * ∑ a, |W a| := by
  rw [Fintype.sum_prod_type,sum_comm,mul_sum]
  refine sum_congr rfl fun a _ => ?_
  simp [row,apply_ite abs]

theorem first_cost (j : Fin m) (W : Label w → ℤ) :
    cost b h (firstRow j W) = ((2:ℤ)^w)^(h+b+1) * ∑ a, |W a| := by
  rw [cost,Fintype.sum_sum_type]
  simp only [letters,firstRow,Sum.elim_inl,Sum.elim_inr,abs_zero,mul_zero,sum_const_zero,
    add_zero,row_cost]

theorem second_cost (j : Fin m) (W : Label w → ℤ) :
    cost b h (secondRow j W) = ((2:ℤ)^w)^h * ∑ a, |W a| := by
  rw [cost,Fintype.sum_sum_type]
  simp only [letters,secondRow,Sum.elim_inl,Sum.elim_inr,abs_zero,mul_zero,sum_const_zero,
    zero_add,row_cost]

theorem row_bound (W : Label w → ℤ) (hm : ∀ a, |W a| ≤ 2^w) :
    ∑ a, |W a| ≤ ((2:ℤ)^w)^2 := by
  refine (sum_le_sum (s := univ) (fun a _ => hm a)).trans ?_
  simp [Label,sq]

theorem coeff_cost (d : Fin m → Label w) (x : Columns w m) (U : Form w)
    (hn : 2*m ≤ 2^w) (hx : ∀ j a, |x j a| ≤ 2^(b*w))
    (hU : ∀ a u, |U a u| ≤ 2^w) :
    cost b h (coeff d x U) ≤ ((2:ℤ)^w)^(h+b+4) := by
  let N := (2:ℤ)^w
  have pos : 0 < N := by unfold N; positivity
  have elem (v : Var w m) : N^(letters b h v) * |coeff d x U v| ≤ N^(h+b+2) := by
    rcases v with v|v
    · change N^(h+b+1)*|U v.2 (d v.1)| ≤ _
      rw [show h+b+2 = h+b+1+1 by omega,pow_succ]
      exact mul_le_mul_of_nonneg_left (hU _ _) (by positivity)
    · change N^h * |coeff d x U (Sum.inr v)| ≤ _
      have z := bound_coeff d x U hx hU (Sum.inr v)
      rw [mul_comm (b+2) w,pow_mul] at z
      rw [show h+b+2 = h+(b+2) by omega,pow_add N h (b+2)]
      exact mul_le_mul_of_nonneg_left z (by positivity)
  have count : (Fintype.card (Var w m):ℤ) ≤ N^2 := by
    unfold N
    rw [slots]
    exact_mod_cast (show 2*2^w*m ≤ ((2:ℕ)^w)^2 by
      linarith only [Nat.mul_le_mul_left (2^w) hn])
  refine (sum_le_sum (s := univ) (fun v _ => elem v)).trans ?_
  rw [sum_const,card_univ,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right count (show 0 ≤ N^(h+b+2) by positivity)).trans ?_
  change N^2 * N^(h+b+2) ≤ N^(h+b+4)
  rw [← pow_add,show 2+(h+b+2) = h+b+4 by omega]

theorem room [Fintype P] [Fintype Q]
    (cond : Weighted (2^w) m b h (Fintype.card P) (Fintype.card Q)) :
    (∑ k : Eqs P Q m, charge b h k) < ∑ i : Var w m, letters b h i := by
  simp only [Eqs,Var,Fintype.sum_sum_type,charge,letters,Sum.elim_inl,Sum.elim_inr,sum_const,card_univ,
    Fintype.card_prod,Fintype.card_fin,Label,card_steps,smul_eq_mul]
  unfold Weighted at cond
  linarith only [cond,congrArg (fun t : ℕ => (2*h+b+5)*Fintype.card P*t) (twice_tri m)]

theorem build [Fintype P] [Fintype Q] (A B : P → Form w) (U : Q → Form w)
    (d c : Fin m → Label w) (x : Columns w m)
    (hw : 0 < w) (hn : 2*m ≤ 2^w)
    (hA : ∀ i a u, |A i a u| ≤ 2^w) (hB : ∀ i a u, |B i a u| ≤ 2^w)
    (hU : ∀ i a u, |U i a u| ≤ 2^w) (hx : ∀ j a, |x j a| ≤ 2^(b*w))
    (cond : Weighted (2^w) m b h (Fintype.card P) (Fintype.card Q)) :
    ∃ z, Good A B U d c x z (h+b+1) ∧ (∀ j u, |G z j u| ≤ 2^(h*w)) := by
  let W : Eqs P Q m → Data w m := Sum.elim (fun i => coeff d x (U i))
    (Sum.elim (fun t => firstRow (earlier t.1) (fun a => A t.2 a (d t.1.1)))
      (Sum.elim (fun t => secondRow (earlier t.1) (fun a => B t.2 a (c t.1.1)))
        (fun t => secondRow t.1 (fun a => if a = d t.2 then 1 else 0))))
  let N := (2:ℤ)^w
  have pos : 0 < N := by unfold N; positivity
  have charge_bound (k : Eqs P Q m) :
      cost b h (W k) ≤ N^(charge b h k) := by
    rcases k with i|t|t|t <;> dsimp only [W,charge,Sum.elim_inl,Sum.elim_inr]
    · exact coeff_cost d x _ hn hx (hU i)
    · rw [first_cost]
      refine (mul_le_mul_of_nonneg_left
        (row_bound _ (fun a => hA t.2 a (d t.1.1))) (by positivity)).trans ?_
      change N^(h+b+1) * N^2 ≤ N^(h+b+3)
      rw [← pow_add,show h+b+1+2 = h+b+3 by omega]
    · rw [second_cost]
      refine (mul_le_mul_of_nonneg_left
        (row_bound _ (fun a => hB t.2 a (c t.1.1))) (by positivity)).trans ?_
      change N^h * N^2 ≤ N^(h+2)
      rw [← pow_add]
    · rw [second_cost]
      simp [apply_ite abs,N]
  have high : 1 < (2:ℕ)^w := Nat.one_lt_two_pow hw.ne'
  obtain ⟨z,hz,ker,act⟩ := alphabets W (letters b h) (charge b h) high
    (fun k => by simpa only [Nat.cast_pow,Nat.cast_ofNat,cost,N] using charge_bound k)
    (room cond)
  have bits (v : Var w m) : |z v| ≤ 2^(letters b h v*w) := by
    rw [mul_comm _ w,pow_mul]
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using hz v
  refine ⟨z,⟨?_,act,?_,?_,?_,?_⟩,fun j a => bits (.inr (j,a))⟩
  · intro v
    apply (bits v).trans
    apply pow_le_pow_right₀ (by decide)
    apply Nat.mul_le_mul_right
    cases v <;> simp [letters] <;> omega
  · intro i
    rw [eval]
    exact ker (.inl i)
  · intro j k hj i
    let t : Steps m := ⟨k,⟨j.val,Nat.lt_succ_of_le hj⟩⟩
    rw [← eval_first z j (fun a => A i a (d k))]
    exact ker (.inr (.inl (t,i)))
  · intro j k hj i
    let t : Steps m := ⟨k,⟨j.val,Nat.lt_succ_of_le hj⟩⟩
    rw [← eval_second z j (fun a => B i a (c k))]
    exact ker (.inr (.inr (.inl (t,i))))
  · intro j k
    have eq := ker (.inr (.inr (.inr (j,k))))
    change (∑ v, z v * secondRow j (fun a => if a = d k then 1 else 0) v) = 0 at eq
    rw [eval_second] at eq
    simpa [mul_ite] using eq

theorem mask_bound {d c : Fin m → Label w} {x : Columns w m} {z : Data w m}
    {A B : P → Form w} {U : Q → Form w}
    (hd : Function.Injective d) (hn : m ≤ 2^w)
    (hx : Frame A d x c b) (hz : Good A B U d c x z (h+b+1))
    (hg : ∀ j u, |G z j u| ≤ 2^(h*w)) :
    ∀ p, |mask d x z p| ≤ 2^((h+b+1)*w) := by
  rintro ⟨a,u⟩
  by_cases yes : ∃ j, d j = u
  · obtain ⟨j,rfl⟩ := yes
    simpa only [mask,hd.eq_iff,sum_ite_eq',mem_univ,ite_true,hz.cross,
      mul_zero,sum_const_zero,add_zero] using
      (show |Y z j a| ≤ 2^((h+b+1)*w) from hz.bound (.inl (j,a)))
  · push Not at yes
    simp only [mask,yes,if_false,sum_const_zero,zero_add]
    apply (abs_sum_le_sum_abs ..).trans
    calc
      _ ≤ ∑ _ : Fin m, (2:ℤ)^(b*w)*2^(h*w) := by
        apply sum_le_sum
        intro j _
        rw [abs_mul]
        exact mul_le_mul (hx.bound j a) (hg j u) (abs_nonneg _) (by positivity)
      _ ≤ (2:ℤ)^w * (2^(b*w)*2^(h*w)) := by
        rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hn) (by positivity)
      _ = _ := by rw [← pow_add,← pow_add,show w+(b*w+h*w) = (h+b+1)*w by ring]

theorem strips [Fintype P] [Fintype Q] (A B : P → Form w) (U : Q → Form w)
    (hw : 0 < w) (hn : 2*m ≤ 2^w) (hb : 0 < b)
    (hA : ∀ i a u, |A i a u| ≤ 2^w) (hB : ∀ i a u, |B i a u| ≤ 2^w)
    (hU : ∀ i a u, |U i a u| ≤ 2^w)
    (space : (b+2)*(Fintype.card P*m+m) ≤ b*2^w)
    (cond : Weighted (2^w) m b h (Fintype.card P) (Fintype.card Q)) :
    ∃ (F : Pair w → ℤ) (q : Pair w), (∀ p, |F p| ≤ 2^((h+b+1)*w)) ∧ F q ≠ 0 ∧
      (∀ i, ∑ p, F p * U i p.1 p.2 = 0) ∧ Vanish A B F q := by
  have len : m ≤ 2^w := by omega
  let d : Fin m → Label w := Fin.castLE len
  have hd : Function.Injective d := fun _ _ eq => Fin.ext (congrArg (fun a : Label w => a.val) eq)
  obtain ⟨x,c,hx⟩ := frame A d hw hb hA space m le_rfl
  obtain ⟨z,hz,hg⟩ := build A B U d c x hw hn hA hB hU hx.bound cond
  obtain ⟨q,hq,hkill⟩ := chooseOutput hd hx hz
  exact ⟨mask d x z,q,mask_bound hd len hx hz hg,hq,hz.kill,hkill⟩

end PrimeOrb.Unequal
end
#print axioms PrimeOrb.Unequal.build
#print axioms PrimeOrb.Unequal.mask_bound
#print axioms PrimeOrb.Unequal.strips
