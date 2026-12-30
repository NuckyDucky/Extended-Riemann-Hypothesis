import PrimeOrbResponseScan29

/-!
# Repeated nonzero readings at every split

The two-point separator is the one used in PrimeOrb.Assist.Ones.
Here the family has w+2 columns, with arbitrary full-width placements.
The vanishing conclusions concern every mask height and every scan order.
-/
noncomputable section
namespace PrimeOrb.ResponseArea.Ones
open Finset FieldTarget FieldTarget.CylinderTest FieldTarget.AxisTables
open OAI.NumberTheory.Transcendence.Tensor.Diagonal.Crossing
open PrimeOrb.Triangle
open scoped Classical
set_option maxHeartbeats 1200000
variable {w : ℕ}

def family (u v : Fin (w+2) → ℕ) (full : ∀ i, u i + v i = w) (i : Fin (w+2)) : Term w :=
  ⟨u i,v i,(full i).le,fun _ _ _ => 1,fun _ _ _ => 1,
    fun _ _ _ => 1,fun _ _ _ => 1,0⟩

variable (u v : Fin (w+2) → ℕ) (full : ∀ i, u i + v i = w)

theorem value (i : Fin (w+2)) (x : Quad w) :
    read (family u v full i) x = 2^(2*w) := by
  unfold CylinderTest.read Term.contract
  change (∑ _ : Label (u i), ∑ _ : Label (u i), ∑ _ : Label (v i), ∑ _ : Label (v i),
    (1:ℤ) * 1 * 1 * 1) = _
  simp only [mul_one,sum_const,card_univ,Label,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_pow,Nat.cast_ofNat]
  rw [← pow_add, ← pow_add, ← pow_add]
  congr 1
  have := full i
  omega

theorem separates (hw : 0 < w) : Separates 0 (family u v full) := by
  let a : Label w := ⟨0, by positivity⟩
  let b : Label w := ⟨1, one_lt_pow₀ (by decide : 1 < (2 : ℕ)) hw.ne'⟩
  have hab : a ≠ b := fun h => (by decide : (0 : ℕ) ≠ 1) (congrArg Fin.val h)
  let p : Quad w := ((a,a),(a,a))
  let q : Quad w := ((a,a),(b,a))
  let f (x : Quad w) : ℤ := point p x - point q x
  have eval (g : Quad w → ℤ) : ∑ x, f x * g x = g p - g q := by
    simp [f,point,sub_mul,ite_mul,sum_sub_distrib]
  refine ⟨f, ?_, fun j => ?_, ?_⟩
  · intro x
    unfold f point
    split_ifs <;> norm_num
  · rw [eval,value,value,sub_self]
  · rw [eval]
    simp [p,q,target,hab]

theorem repeated {r C : ℕ} (t : Fin r → Term w) (i j : Fin r) (ne : i ≠ j)
    (same : read (t i) = read (t j)) {f : Quad w → ℤ} (hf : masks C t j f) :
    pairing f (read (t j)) = 0 := same ▸ hf.2 i ne

theorem limitation (hw : 0 < w) :
    (∀ j, Binary (family u v full j)) ∧ Separates 0 (family u v full) ∧
    ∀ (C : ℕ) (j : Fin (w+2)) (f g : Quad w → ℤ),
      masks C (family u v full) j f → masks C (family u v full) j g →
      det (family u v full j) f g = 0 ∧ area (family u v full j) f g = 0 ∧
      ∀ σ τ : Quad w ≃ Quad w,
        exchange (scan (family u v full j) f σ) (scan (family u v full j) g τ) = 0 := by
  refine ⟨fun j => by simp [Binary,family],separates u v full hw,?_⟩
  intro C j f g hf hg
  let i := j.succAbove (0 : Fin (w+1))
  have hi : i ≠ j := Fin.succAbove_ne _ _
  have same : read (family u v full i) = read (family u v full j) := by
    funext x
    rw [value,value]
  have d : det (family u v full j) f g = 0 := by
    rw [det,repeated _ i j hi same hf,repeated _ i j hi same hg,zero_mul,zero_mul,sub_zero]
  refine ⟨d,by rw [integer,d,Int.cast_zero],fun σ τ => ?_⟩
  rw [exchange_det,d,Int.cast_zero,mul_zero]

#print axioms value
#print axioms separates
#print axioms limitation
end PrimeOrb.ResponseArea.Ones
end
/-! Independent kernel-environment walks for the numerical and geometric conclusions. -/
open Lean
open PrimeOrb.ResponseArea
set_option maxHeartbeats 180000000 in
run_cmd do
  let forbidden : List Name := [
    `sorryAx, `OrbArithmetic.price_pair, `OrbArithmetic.price_exists,
    `FieldTarget.OrbMatrixInput.matrix_obstruction, `FieldTarget.OrbPriceInput.local_product,
    `FieldTarget.RootedPrice.obstruction, `FieldTarget.RootedPrice.direct,
    `FieldTarget.RootedPrice.cannot_buy, `FieldTarget.RootedPrice.nonTree,
    `PrimeOrb.Direct.pair, `PrimeOrb.Direct.pair_by_budget, `PrimeOrb.Direct.pair_by_energy,
    `PrimeOrb.Direct.separation, `PrimeOrb.Direct.separation_by_energy,
    `PrimeOrb.Slots.windows, `FieldTarget.CylinderTest.fit, `PrimeOrb.Triangle.rigid,
    `PrimeOrb.Triangle.forced_ratio]
  let watch := [`OAI.NumberTheory.Transcendence.Tensor.Diagonal.Crossing.Term.width,
    `FieldTarget.AxisTables.capacity,`FieldTarget.CylinderTest.read_bound]
  let cases : Array (Name × List Name) := #[
    (``PrimeOrb.ResponseArea.Ones.limitation,[``PrimeOrb.ResponseArea.exchange_det,
      ``PrimeOrb.ResponseArea.Ones.repeated,``PrimeOrb.ResponseArea.Ones.value])]
  let env := (← getEnv).toKernelEnv
  for (root,required) in cases do
    let mut seen : Std.HashSet Name := {}
    seen := seen.insert root
    let mut todo := #[root]
    let mut i := 0
    while i < todo.size do
      let n := todo[i]!
      i := i + 1
      let some ci := env.find? n | throwError "Missing declaration {n}"
      for dep in ci.getUsedConstantsAsSet do
        unless seen.contains dep do
          seen := seen.insert dep
          todo := todo.push dep
    for n in forbidden do
      if seen.contains n then throwError "Forbidden dependency {n}"
    for n in required do
      unless seen.contains n do throwError "Missing expected dependency {n}"
    logInfo m!"{root} including root {seen.size}, missing 0, excluded {forbidden.length}, required {required.length}, observed {watch.filter (fun n => seen.contains n)}"


