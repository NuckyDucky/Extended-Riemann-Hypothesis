import PrimeOrbSmallCut29
import PrimeOrbFlags29

/-!
# Width four, six arbitrary signed binary columns

At ordered lengths 3 and 13 only the multiplicities (1,2,0,2,1) survive
the direct and reflected strict tests. At this profile the simultaneous
two-cut flag construction pays 9 ports on each side.
-/
noncomputable section
namespace PrimeOrb.SmallCut
open Finset FieldTarget FieldTarget.AxisTables FieldTarget.CylinderTest
open OAI.NumberTheory.Transcendence.Tensor.Diagonal.Crossing
open PrimeOrb.Triangle.Minor
set_option maxHeartbeats 2600000
set_option maxRecDepth 8000

private theorem by_bin (v : Fin 6 → ℕ) (hv : ∀ i, v i ≤ 4) (f : ℕ → ℕ) :
    (∑ i, f (v i)) = f 0 * count v 0 + f 1 * count v 1 + f 2 * count v 2 +
      f 3 * count v 3 + f 4 * count v 4 := by
  simp only [count,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  have hi := hv i
  generalize v i = y at hi ⊢
  interval_cases y <;> simp [flag]

private theorem five_bins (a b c d e : ℕ) (total : 6 = a+b+c+d+e)
    (h₃ : 48 ≤ a+4*b+16*c+24*d+6*e ∧ 48 ≤ 6*a+24*b+16*c+4*d+e)
    (h₁₃ : 208 ≤ a+4*b+16*c+64*d+91*e ∧ 208 ≤ 91*a+64*b+16*c+4*d+e) :
    a=1 ∧ b=2 ∧ c=0 ∧ d=2 ∧ e=1 := by
  have ha : a ≤ 3 := by omega
  have he : e ≤ 3 := by omega
  have hc : c ≤ 1 := by omega
  interval_cases c <;> interval_cases a <;> interval_cases e <;> omega

theorem profile4 (t : Fin 6 → Term 4) (ht : ∀ i, Binary (t i))
    (bad : ¬ Separates 33 t) :
    let v := fun i => (t i).v
    count v 0=1 ∧ count v 1=2 ∧ count v 2=0 ∧ count v 3=2 ∧ count v 4=1 := by
  let v := fun i => (t i).v
  have hv (i) : v i ≤ 4 := (Nat.le_add_left _ _).trans (t i).width
  have total := by_bin v hv (fun _ => 1)
  simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one,one_mul] at total
  have h₃ := floor_cost (w:=4) (by decide) (by decide) t ht bad 3 (by decide)
  have h₁₃ := floor_cost (w:=4) (by decide) (by decide) t ht bad 13 (by decide)
  change 48 ≤ (∑ i, charge 4 3 (v i)) ∧ 48 ≤ (∑ i, charge 4 3 (4-v i)) at h₃
  change 208 ≤ (∑ i, charge 4 13 (v i)) ∧ 208 ≤ (∑ i, charge 4 13 (4-v i)) at h₁₃
  rw [by_bin v hv (charge 4 3), by_bin v hv (fun y => charge 4 3 (4-y))] at h₃
  rw [by_bin v hv (charge 4 13), by_bin v hv (fun y => charge 4 13 (4-y))] at h₁₃
  norm_num [charge,Ordered.tri] at h₃ h₁₃
  exact five_bins _ _ _ _ _ total h₃ h₁₃

theorem flags4 (v : Fin 6 → ℕ) (hv : ∀ i, v i ≤ 4)
    (prof : count v 0=1 ∧ count v 1=2 ∧ count v 2=0 ∧ count v 3=2 ∧ count v 4=1) :
    Flags.Feasible v 4 4 63 := by
  obtain ⟨a,b,c,d,e⟩ := prof
  have p : Flags.p v 4 2 = 9 := by
    unfold Flags.p
    rw [sum_filter,by_bin v hv (fun y => if 2<y then 4^(4-y) else 0),a,b,c,d,e]
    decide
  have q : Flags.q v 2 = 9 := by
    unfold Flags.q
    rw [sum_filter,by_bin v hv (fun y => if y≤2 then 4^y else 0),a,b,c,d,e]
    decide
  refine ⟨2,1,by decide,by decide,?_⟩
  rw [p,q]
  unfold Flags.Room
  decide

theorem at4 (t : Fin 6 → Term 4) (ht : ∀ i, Binary (t i)) : Separates 33 t := by
  by_contra bad
  let v := fun i => (t i).v
  have hv (i) : v i ≤ 4 := (Nat.le_add_left _ _).trans (t i).width
  have feasible := flags4 v hv (profile4 t ht bad)
  have sep := Flags.padded t ht v (fun _ => le_rfl) (fun i => (t i).width)
    (by decide) (by decide) (by decide) feasible
  exact exact_excludes t ((small_iff (w:=4) (by decide) (by decide) t ht).mp bad) _ sep

end PrimeOrb.SmallCut
end
#print axioms PrimeOrb.SmallCut.profile4
#print axioms PrimeOrb.SmallCut.flags4
#print axioms PrimeOrb.SmallCut.at4
