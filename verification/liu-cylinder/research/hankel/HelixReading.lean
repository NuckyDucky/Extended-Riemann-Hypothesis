import HelixDigits

/-!
The height reading along an arbitrary direction is a product of affine
factors. Its first-order terms are the individual rises. The probe uses
only the length of the direction list and the observed initial height.
-/
noncomputable section
namespace FieldTarget.CylinderThesis.Ellipse.Corners
open Crossing Finset
variable {d : ℕ}

def radix (h : ℤ) : ℕ := h.toNat + 1

def offset (d B t : ℕ) (i : Fin d) := t * B^i.val

def level (ps : List ℕ) (n : ℤ) (B t : ℕ) :=
  mass (scale ps (offset ps.length B t) * n)

theorem rise_bounds {ps : List ℕ} (hi : independent ps) (n : ℤ) (i : Fin ps.length) :
    0 ≤ rises ps n i ∧ rises ps n i < (radix (mass n) : ℤ) := by
  have hn' : 0 ≤ mass n := by unfold mass reps; positivity
  suffices h : 0 ≤ rises ps n i ∧ rises ps n i ≤ mass n by
    unfold radix
    omega
  by_cases hn : n = 0
  · subst n
    simp [rises,rise,hn']
  obtain ⟨m,e,hf,rfl⟩ := strip hi hn
  have h := axis_rise hi hf e i
  change _ * rises ps (scale ps e*m) i = _ at h
  have hp : (0:ℤ) < e i + 1 := by positivity
  have hr := nonneg_of_mul_nonneg_right (h.symm ▸ hn' : 0 ≤ ((e i:ℤ)+1)*rises ps (scale ps e*m) i) hp
  refine ⟨hr,?_⟩
  rw [← h]
  exact le_mul_of_one_le_left hr (by omega)

/-- An exact integer remainder. No limiting argument is needed. -/
theorem expansion {ps : List ℕ} (hi : independent ps) (n : ℤ) (B t : ℕ) :
    ∃ z : ℤ, level ps n B t = mass n + (t:ℤ)*encode B (rises ps n) + (t:ℤ)^2*z := by
  by_cases hn : n = 0
  · subst n
    exact ⟨0,by simp [level,encode,rises,rise]⟩
  obtain ⟨m,e,hf,rfl⟩ := strip hi hn
  let a := fun i => (e i:ℤ) + 1
  let b := fun i : Fin ps.length => (B:ℤ)^i.val
  have hbase : mass (scale ps e*m) = (∏ j, a j) * mass m := (grid hi hf e).2
  have hr : ∀ i, rises ps (scale ps e*m) i = (∏ j ∈ univ.erase i, a j) * mass m := by
    intro i
    apply mul_left_cancel₀ (show a i ≠ 0 by unfold a; positivity)
    change ((e i:ℤ)+1)*rise _ _ = _
    rw [axis_rise hi hf,hbase,← mul_assoc,← mul_prod_erase _ a (mem_univ i)]
  have ht : level ps (scale ps e*m) B t = (∏ i, (a i + (t:ℤ)*b i))*mass m := by
    unfold level
    rw [(after hi hf e _).2]
    congr 1
    unfold height
    refine prod_congr rfl ?_
    intro i _
    simp only [a,b,offset,Nat.cast_add,Nat.cast_mul,Nat.cast_pow]
    ring
  have hs : encode (B:ℤ) (rises ps (scale ps e*m)) =
      (∑ i, b i * ∏ j ∈ univ.erase i, a j)*mass m := by
    rw [encode,Finset.sum_mul]
    refine sum_congr rfl ?_
    intro i _
    rw [hr,mul_assoc]
  obtain ⟨z,hz⟩ := linear_product a b (t:ℤ) univ
  refine ⟨z*mass m,?_⟩
  rw [ht,hz,hs,hbase]
  ring

theorem color_fixed {ps : List ℕ} (hi : independent ps) (n : ℤ) (B c : ℕ) :
    diff (scale ps (offset ps.length B (3*c))*n) = diff n := by
  by_cases hn : n = 0
  · simp [hn]
  obtain ⟨m,e,hf,rfl⟩ := strip hi hn
  rw [(after hi hf e _).1,(grid hi hf e).1]
  unfold factor
  congr 1
  refine prod_congr rfl ?_
  intro i _
  simp [wave,offset,Nat.add_mod,Nat.mul_mod]

def stride (d : ℕ) (h : ℤ) := 3*(radix h)^d

def extract (d : ℕ) (h y : ℤ) (i : Fin d) :=
  digit (radix h) ((y-h)/(stride d h:ℤ)) i.val

theorem extract_eq {ps : List ℕ} (hi : independent ps) (n : ℤ) :
    extract ps.length (mass n)
      (level ps n (radix (mass n)) (stride ps.length (mass n))) = rises ps n := by
  let B := radix (mass n)
  let t := stride ps.length (mass n)
  have hb : 0 < (B:ℤ) := by unfold B radix; positivity
  have ht : (t:ℤ) = 3*(B:ℤ)^ps.length := by simp [t,stride,B]
  obtain ⟨z,hz⟩ := expansion hi n B t
  have eq : (level ps n B t - mass n)/(t:ℤ) =
      encode (B:ℤ) (rises ps n) + (B:ℤ)^ps.length * (3*z) := by
    rw [hz,ht,show mass n + 3*(B:ℤ)^ps.length * encode (B:ℤ) (rises ps n) +
        (3*(B:ℤ)^ps.length)^2*z - mass n =
        (3*(B:ℤ)^ps.length)*(encode (B:ℤ) (rises ps n) + (B:ℤ)^ps.length*(3*z)) by ring]
    exact Int.mul_ediv_cancel_left _ (by positivity)
  funext i
  change digit B ((level ps n B t - mass n)/(t:ℤ)) i.val = _
  rw [eq]
  exact digits hb _ (rise_bounds hi n) _ _

def cornerAt (h : ℤ) (r : Fin d → ℤ) := step (chooseStep (infer h r))

/-- A height, a second height at a full turn, then one signed difference. -/
theorem three_readings {ps : List ℕ} (hi : independent ps) (n : ℤ) (k : Fin ps.length → ℕ) :
    let h := mass n
    let y := level ps n (radix h) (stride ps.length h)
    let r := extract ps.length h y
    let s := diff (scale ps (cornerAt h r)*n)
    predict h r s k = pair (scale ps k*n) := by
  dsimp only
  rw [extract_eq hi]
  exact forecast hi n k

#print axioms rise_bounds
#print axioms expansion
#print axioms color_fixed
#print axioms extract_eq
#print axioms three_readings
end FieldTarget.CylinderThesis.Ellipse.Corners
