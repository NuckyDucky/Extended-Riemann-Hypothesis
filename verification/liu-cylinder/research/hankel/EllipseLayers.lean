import EllipseDegree
import PaintOrders

/-!
The prime walk lives in the original quaternion matrices. One full
simultaneous turn translates the list of differences by 1 + W. The
last possible entry of the charged walk recovers the mass with a sign.
-/
noncomputable section
namespace FieldTarget.CylinderThesis.Ellipse
open FieldTarget.Spire FieldTarget.Spire.Orders Finset

def layers (d : ℕ) (f : ℕ → ℤ) (k : ℕ) : RingN (d+1) :=
  ∑ i ∈ range (d+1), term (d+1) i ((inc^[d-i] f k : ℤ) : H)

theorem layer_sub (N i : ℕ) (a b : ℤ) :
    term N i (a:H) - term N i (b:H) = term N i ((a-b:ℤ):H) := by
  ext u v : 1
  simp [term]
  split <;> simp

theorem layer_diff (d : ℕ) (f : ℕ → ℤ) (k : ℕ) :
    layers d f (k+1) - layers d f k = layers d (inc f) k := by
  rw [layers,layers,layers,←sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [layer_sub,←Function.iterate_succ_apply,Function.iterate_succ_apply']
  rfl

theorem layer_step {d : ℕ} {f : ℕ → ℤ} (k : ℕ) (h : inc^[d+1] f k = 0) :
    layers d f (k+1) = layers d f k * (1+W (d+1)) := by
  rw [mul_add,mul_one,add_comm (layers d f k),←sub_eq_iff_eq_add,layer_diff]
  unfold layers
  rw [sum_mul,sum_range_succ',sum_range_succ]
  have he : inc^[d] (inc f) k = 0 := by rw [←Function.iterate_succ_apply,h]
  have hz : term (d+1) (d+1) ((inc^[d-d] f k : ℤ) : H) = 0 :=
    (term_zero_iff _ _ _).mpr (Or.inl le_rfl)
  simp only [W,times,mul_one,Nat.sub_zero,he,Int.cast_zero,hz,add_zero,
    (term_zero_iff (d+1) 0 (0:H)).mpr (Or.inr rfl)]
  refine sum_congr rfl fun i hi => ?_
  have hn := mem_range.mp hi
  rw [←Function.iterate_succ_apply,show (d-(i+1)).succ = d-i by omega]

theorem last_layer (d : ℕ) (f : ℕ → ℤ) (k : ℕ) :
    layers d f k * W (d+1)^d = term (d+1) d ((inc^[d] f k : ℤ) : H) := by
  rw [layers,raised,sum_mul,sum_eq_single_of_mem 0 (mem_range.mpr (by omega))]
  · simp [times]
  · intro i _ hi
    rw [times]
    exact (term_zero_iff _ _ _).mpr (.inl (by omega))

theorem layer_walk {ps : List ℕ} (hi : independent ps) {n : ℤ}
    (hf : ∀ p ∈ ps, ¬(p:ℤ) ∣ n) {r : ℕ} (hr : ps.length = r+1) (k : ℕ) :
    layers (r+1) (shellWalk ps n) k =
      layers (r+1) (shellWalk ps n) 0 * (1 + W (r+2))^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [layer_step k (higher_difference hi hf hr k),ih,pow_succ,mul_assoc]

theorem signed_mass {ps : List ℕ} (hi : independent ps) {n : ℤ}
    (hf : ∀ p ∈ ps, ¬(p:ℤ) ∣ n) {r : ℕ} (hr : ps.length = r+1) (k : ℕ)
    (x : H) (hx : x^(r+1) = -1) :
    layers (r+1) (shellWalk ps n) k * (W (r+2) * put (r+2) x)^(r+1) =
      -term (r+2) (r+1) ((3^r * ((r+1).factorial:ℤ) * mass n : ℤ) : H) := by
  rw [charge_sign _ _ _ hx,mul_neg,last_layer,exact_difference hi hf hr]

theorem occupied_charge (r K n : ℕ) (hn : 0 < n) (hm : 0 < mass n) :
    ∃ ps : List ℕ, ps.length = r+1 ∧ independent ps ∧ (∀ p ∈ ps, K < p) ∧
    ∀ k, diff (level ps n k) = diff n ∧
      layers (r+1) (shellWalk ps n) k =
        layers (r+1) (shellWalk ps n) 0 * (1 + W (r+2))^k ∧
      layers (r+1) (shellWalk ps n) k * (W (r+2) * put (r+2) (root (r+1)))^(r+1) ≠ 0 ∧
      layers (r+1) (shellWalk ps n) k * W (r+2)^(r+2) = 0 := by
  obtain ⟨ps,hp,hi,hk,hf,hw⟩ := any_order n hn (r+1) K
  refine ⟨ps,hp,hi,hk,fun k => ⟨(hw k).1,layer_walk hi hf hp k,?_,?_⟩⟩
  · rw [signed_mass hi hf hp k _ (root_power (Nat.succ_pos r)),Ne,neg_eq_zero,term_zero_iff]
    refine fun h => h.elim (by omega) fun h₀ => ?_
    have he := congrArg QuaternionAlgebra.re h₀
    simp only [Quaternion.re_intCast,Quaternion.re_zero] at he
    have hp₀ : 0 < 3^r * ((r+1).factorial:ℤ) * mass n := by
      have := Nat.factorial_pos (r+1)
      positivity
    exact hp₀.ne' (by exact_mod_cast he)
  · rw [(Orders.exact_order _ _).mpr le_rfl,mul_zero]

#print axioms layer_step
#print axioms last_layer
#print axioms layer_walk
#print axioms signed_mass
#print axioms occupied_charge
end FieldTarget.CylinderThesis.Ellipse
