import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Prime.Basic

/-! ## Two forward paths approach the same logarithmic scale -/
noncomputable section
namespace OrbArithmetic.Sharp
open Filter Real Finset

open scoped Classical Topology
set_option maxHeartbeats 900000
set_option maxRecDepth 6000
set_option linter.concreteInstances false

/-- The logarithms of distinct primes have an irrational ratio. -/
theorem irrational_logs {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (ne : p ≠ q) :
    Irrational (log p / log q) := by
  rintro ⟨r, hr⟩
  have p1 : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  have q1 : (1:ℝ) < q := by exact_mod_cast hq.one_lt
  have s := log_pos p1
  have t := log_pos q1
  have hd : 0 < (r.den:ℝ) := by exact_mod_cast r.den_pos
  rw [Rat.cast_def,div_eq_div_iff hd.ne' t.ne'] at hr
  have u : 0 < (r.num:ℝ) := pos_of_mul_pos_left
    (hr.symm ▸ mul_pos s hd : 0 < (r.num:ℝ)*log q) t.le
  have v : 0 < r.num := by exact_mod_cast u
  have e : (p:ℝ)^r.den = (q:ℝ)^r.num.toNat := by
    have a := zero_lt_one.trans p1
    have b := zero_lt_one.trans q1
    apply log_injOn_pos (Set.mem_Ioi.mpr (pow_pos a _)) (Set.mem_Ioi.mpr (pow_pos b _))
    rw [log_pow,log_pow,← Int.cast_natCast r.num.toNat,Int.toNat_of_nonneg v.le]
    linarith only [hr]
  have eq : p^r.den = q^r.num.toNat := by exact_mod_cast e
  have dv : p ∣ q^r.num.toNat := eq ▸ dvd_pow_self p r.den_pos.ne'
  exact ne ((Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow dv))

private def steps (h k : ℝ) : AddSubgroup ℝ where
  carrier := {z | ∃ m n : ℤ, z = m*h+n*k}
  zero_mem' := ⟨0,0,by simp⟩
  add_mem' := by
    rintro _ _ ⟨a,b,rfl⟩ ⟨c,d,rfl⟩
    exact ⟨a+c,b+d,by push_cast; ring⟩
  neg_mem' := by
    rintro _ ⟨a,b,rfl⟩
    exact ⟨-a,-b,by push_cast; ring⟩

private lemma diff_parts (m : ℤ) : (m.toNat:ℝ) - ((-m).toNat:ℝ) = m := by
  exact_mod_cast (show (m.toNat:ℤ) - ((-m).toNat:ℤ) = m by omega)

theorem forward {h k ε : ℝ} (irr : Irrational (h/k)) (x y : ℝ) (pos : 0 < ε) :
    ∃ a b c d : ℕ, y+c*h+d*k < x+a*h+b*k ∧ x+a*h+b*k < y+c*h+d*k+ε := by
  have sub : AddSubgroup.closure ({h,k} : Set ℝ) ≤ steps h k := by
    rw [AddSubgroup.closure_le,Set.pair_subset_iff]
    exact ⟨⟨1,0,by simp⟩,⟨0,1,by simp⟩⟩
  have dense := (dense_addSubgroupClosure_pair_iff.mpr irr).mono
    (show (AddSubgroup.closure ({h,k} : Set ℝ) : Set ℝ) ⊆ (steps h k : Set ℝ) from sub)
  obtain ⟨z,hz,mem⟩ := dense_iff_inter_open.mp dense (Set.Ioo (y-x) (y-x+ε))
    isOpen_Ioo (Set.nonempty_Ioo.mpr (lt_add_of_pos_right _ pos))
  obtain ⟨m,n,eq⟩ := mem
  refine ⟨m.toNat,n.toNat,(-m).toNat,(-n).toNat,?_⟩
  rw [← diff_parts m,← diff_parts n] at eq
  constructor <;> linarith only [eq,hz.1,hz.2]

#print axioms irrational_logs
#print axioms forward
end OrbArithmetic.Sharp
