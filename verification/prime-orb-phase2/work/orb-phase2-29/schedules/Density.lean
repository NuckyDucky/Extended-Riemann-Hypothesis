import Packing

/-!
# Quantitative concentration of the missing patch argument

Count the integer exponents k for which even one test in [2^k,2^(k+n)] fails.
The offset e comes from the doubling of the patch variable and the fixed divisor.
-/
noncomputable section
namespace PrimeOrb.Schedules
open Filter FieldTarget.CylinderTest OAI.NumberTheory.Transcendence.Tensor.Diagonal
open Grammar Grammar.Params PrimeOrb.Schedule PrimeOrb.Descent
open scoped Classical
set_option linter.concreteInstances false
set_option exponentiation.threshold 6200
set_option maxHeartbeats 2200000
set_option maxRecDepth 7000

variable {d R g n e J k t N : ℕ} {p : Params}

theorem spacing {f : ℕ → ℕ} (inc : ∀ i j, i < j → j < N → f i < f j)
    (i l : ℕ) (hi : i+l < N) : f i + l ≤ f (i+l) := by
  induction l with
  | zero => simp
  | succ l ih =>
    exact Nat.succ_le_of_lt ((ih (by omega)).trans_lt (inc (i+l) (i+l+1) (by omega) hi))

/-- If a patch is usable somewhere in each selected interval, there can
be at most (n+13)(2R+g) selected exponents. The intervals may overlap. -/
theorem count (stop : Blocked p d R g) (n e : ℕ) (S : Finset ℕ)
    (occupied : ∀ k ∈ S, 1000*(d*R) ≤ k+e ∧ k+e+n+1 ≤ 1001*(d*R) ∧
      ∃ w, 2^(k+e) ≤ w ∧ w ≤ 2^(k+e+n+1) ∧ p.CanPatch w) :
    S.card ≤ (n+13)*(2*R+g) := by
  by_contra! many
  let index (i : ℕ) := if h : i < S.card then S.orderEmbOfFin rfl ⟨i,h⟩ else 0
  have mem (i) (hi : i < S.card) : index i ∈ S := by
    simp only [index, dite_eq_left hi]
    exact S.orderEmbOfFin_mem _ _
  have inc (i j) (lt : i < j) (hj : j < S.card) : index i < index j := by
    simp only [index, dite_eq_left hj, dite_eq_left (lt.trans hj)]
    exact (S.orderEmbOfFin rfl).strictMono (show (⟨i,lt.trans hj⟩ : Fin S.card) < ⟨j,hj⟩ from lt)
  have take (k : ℕ) : ∃ w, k ∈ S → 2^(k+e) ≤ w ∧ w ≤ 2^(k+e+n+1) ∧ p.CanPatch w := by
    by_cases h : k ∈ S
    · obtain ⟨w,hw⟩ := (occupied k h).2.2
      exact ⟨w,fun _ => hw⟩
    · exact ⟨0,fun q => (h q).elim⟩
  choose f hf using take
  let a (i : ℕ) := index ((n+13)*i)
  let W (i : ℕ) := f (a i)
  have bound (i) (hi : i ≤ 2*R+g) : (n+13)*i < S.card :=
    (Nat.mul_le_mul_left _ hi).trans_lt many
  have avail (i) (hi : i ≤ 2*R+g) : a i ∈ S := mem _ (bound i hi)
  have data (i) (hi : i ≤ 2*R+g) :
      2^(a i+e) ≤ W i ∧ W i ≤ 2^(a i+e+n+1) ∧ p.CanPatch (W i) := hf _ (avail i hi)
  apply stop W
  · exact (Nat.pow_le_pow_right (by decide) (occupied _ (avail 0 (by omega))).1).trans
      (data 0 (by omega)).1
  · exact (data _ le_rfl).2.1.trans (Nat.pow_le_pow_right (by decide)
      (occupied _ (avail _ le_rfl)).2.1)
  · intro i hi
    have h : a i + (n+13) ≤ a (i+1) := by
      unfold a
      rw [Nat.mul_succ]
      apply spacing inc
      rw [← Nat.mul_succ]
      exact bound _ hi
    calc
      4096 * W i ≤ 2^12 * 2^(a i+e+n+1) := Nat.mul_le_mul_left _ (data i hi.le).2.1
      _ = 2^(12+(a i+e+n+1)) := (pow_add _ _ _).symm
      _ ≤ 2^(a (i+1)+e) := Nat.pow_le_pow_right (by decide) (by omega)
      _ ≤ W (i+1) := (data _ hi).1
  · exact ⟨fun i hi => (data i (by omega)).2.2,fun i hi => (data _ (by omega)).2.2⟩

/-- Choosing W = ceil(tJ/2) costs precisely the shift floor(log₂ J) - 1
and at most one extra exponent in the covering interval. -/
theorem recenter (hj : 2 ≤ J) (he : e = Nat.log 2 J - 1)
    (lo : 2^k ≤ t) (hi : t ≤ 2^(k+n)) :
    2^(k+e) ≤ (t*J+1)/2 ∧ (t*J+1)/2 ≤ 2^(k+e+n+1) := by
  have hpos := Nat.log_pos (by decide : 1 < 2) hj
  have shift : Nat.log 2 J = e+1 := by omega
  have lower : 2^(k+e)*2 ≤ t*J := by
    rw [← pow_succ, Nat.add_assoc, ← shift, pow_add]
    exact Nat.mul_le_mul lo (Nat.pow_log_le_self 2 (by omega))
  have upper : t*J < 2^(k+e+n+1)*2 := by
    have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) J
    rw [← pow_succ, show k+e+n+1+1 = k+n+(Nat.log 2 J).succ by omega, pow_add]
    exact (Nat.mul_le_mul_right _ hi).trans_lt (Nat.mul_lt_mul_of_pos_left h
      (Nat.pow_pos (by decide)))
  omega

def exceptions (C D d R e n : ℕ) : Finset ℕ :=
  (Finset.Ico (1000*(d*R)-e) (1001*(d*R)-e-n)).filter
    (fun k => ∃ t, 2^k ≤ t ∧ t ≤ 2^(k+n) ∧ ¬ Tests C D t)

/-- The constants precede R and n. There are dR-n candidate exponents once
R is large. Each exponent outside the exceptional set supplies every integer
test width from 2^k through 2^(k+n), including the two endpoints. -/
theorem density (d : ℕ) (hd : 0 < d) :
    ∃ C D e g : ℕ, 0 < D ∧ ∀ᶠ R : ℕ in atTop, ∀ n : ℕ,
      (exceptions C D d R e n).card ≤ (n+13)*(2*R+g) := by
  obtain ⟨a,ha,eq⟩ := choose_parameter ((Two.size+1)*(2*d))
  obtain ⟨K,hK,g,h⟩ := packing d hd a ha eq
  let M := 12000*K+3
  let p := parameters a ha K M hK
  let J := divisor K
  let e := Nat.log 2 J - 1
  have hj : 2 ≤ J := by
    have hv : 0 < 4*K := by omega
    exact Nat.succ_le_succ (Nat.mul_pos hv hv)
  obtain ⟨C,D,hD,atWidth⟩ := failed_patch_by_energy K p.L p.H
  obtain ⟨u,hu⟩ := eventually_atTop.mp atWidth
  refine ⟨C,D,e,g,hD,?_⟩
  filter_upwards [h M,eventually_ge_atTop u] with R stop late
  intro n
  refine count stop n e _ ?_
  intro k hk
  obtain ⟨mem,t,lo,hi,bad⟩ := Finset.mem_filter.mp hk
  obtain ⟨left,right⟩ := Finset.mem_Ico.mp mem
  have lower : 1000*(d*R) ≤ k+e := by omega
  have upper : k+e+n+1 ≤ 1001*(d*R) := by omega
  obtain ⟨l,r⟩ := recenter (e := e) hj rfl lo hi
  refine ⟨lower,upper,(t*J+1)/2,l,r,?_⟩
  by_contra no
  have enough : u ≤ 2*((t*J+1)/2) := by
    have size : k+e < 2^(k+e) := Nat.lt_two_pow_self
    have dr : R ≤ d*R := Nat.le_mul_of_pos_left R hd
    omega
  have yes : Tests C D (2*((t*J+1)/2)/J) := hu _ enough no
  rw [Bands.exact_index hj] at yes
  exact bad yes

end PrimeOrb.Schedules
end
#print axioms PrimeOrb.Schedules.count
#print axioms PrimeOrb.Schedules.recenter
#print axioms PrimeOrb.Schedules.density


