import HelixFaces

/-!
Heights choose the signed sample. The reconstruction uses only the
initial mass, its rise on each axis, and one adaptively chosen difference.
In particular it does not take the prime factorization of the start as input.
-/
noncomputable section
namespace FieldTarget.CylinderThesis.Ellipse.Corners
open Crossing Finset
variable {d : ℕ}

def height (e : Fin d → ℕ) : ℤ := ∏ i, ((e i:ℤ)+1)
def factor (e : Fin d → ℕ) : ℤ := ∏ i, wave (e i)

theorem height_ne (e : Fin d → ℕ) : height e ≠ 0 := by
  unfold height
  apply prod_ne_zero_iff.mpr
  intro i _
  positivity

def oneAt (i : Fin d) (j : Fin d) : ℕ := if j = i then 1 else 0

theorem one_step (ps : List ℕ) (i : Fin ps.length) :
    scale ps (oneAt i) = ps.get i := by
  unfold scale
  rw [prod_eq_single i]
  · simp [oneAt]
  · intro j _ hj
    simp [oneAt,hj]
  · simp

theorem height_step (e : Fin d → ℕ) (i : Fin d) :
    ((e i:ℤ)+1) * (height (fun j => e j + oneAt i j) - height e) = height e := by
  unfold height
  rw [← mul_prod_erase _ _ (mem_univ i),← mul_prod_erase _ (fun j => (e j:ℤ)+1) (mem_univ i)]
  have same : (∏ j ∈ univ.erase i, (((e j + oneAt i j : ℕ):ℤ)+1)) =
      ∏ j ∈ univ.erase i, ((e j:ℤ)+1) := by
    refine prod_congr rfl ?_
    intro j hj
    simp [oneAt,(mem_erase.mp hj).1]
  rw [same]
  simp only [oneAt,ite_true,Nat.cast_add,Nat.cast_one]
  ring

theorem axis_rise {ps : List ℕ} (hi : independent ps) {m : ℤ} (hf : free ps m)
    (e : Fin ps.length → ℕ) (i : Fin ps.length) :
    ((e i:ℤ)+1) * rise (ps.get i) (scale ps e*m) = mass (scale ps e*m) := by
  have ht : ∀ f, mass (scale ps f*m) = height f * mass m := fun f => (grid hi hf f).2
  have he : (ps.get i:ℤ) * (scale ps e*m) =
      scale ps (fun j => e j + oneAt i j) * m := by
    rw [scale_add,one_step];ring
  rw [rise,he,ht,ht,← sub_mul,← mul_assoc,height_step]

def infer (h : ℤ) (r : Fin d → ℤ) (i : Fin d) : ℕ := (h / r i - 1).toNat

def rises (ps : List ℕ) (n : ℤ) (i : Fin ps.length) := rise (ps.get i) n

theorem infer_eq {ps : List ℕ} (hi : independent ps) {m : ℤ} (hf : free ps m)
    (e : Fin ps.length → ℕ) (hn : mass (scale ps e*m) ≠ 0) :
    infer (mass (scale ps e*m)) (rises ps (scale ps e*m)) = e := by
  funext i
  have h := axis_rise hi hf e i
  have hr := right_ne_zero_of_mul (show ((e i:ℤ)+1) * rises ps (scale ps e*m) i ≠ 0 from
    fun a => hn (h.symm.trans a))
  have hh : mass (scale ps e*m) / rises ps (scale ps e*m) i = (e i:ℤ)+1 := by
    rw [← h]
    exact Int.mul_ediv_cancel _ hr
  simp [infer,hh]

def chooseStep (e : Fin d → ℕ) : Vertex d := fun i => decide (e i % 3 = 2)

theorem recover_sign (e : Fin d → ℕ) :
    factor (fun i => e i + step (chooseStep e) i) ^ 2 = 1 := by
  unfold factor
  rw [← prod_pow]
  refine prod_eq_one ?_
  intro i _
  change wave (e i + (decide (e i % 3 = 2)).toNat) ^ 2 = 1
  have : ∀ k : ℕ, wave (k + (decide (k%3 = 2)).toNat) ^ 2 = 1 := by
    intro k
    rw [periodic]
    exact (show ∀ a : Fin 3, weight a (decide (a.val = 2)) ^ 2 = 1 by decide)
      ⟨k%3,by omega⟩
  exact this _

def sample (ps : List ℕ) (n : ℤ) : ℤ :=
  let e := infer (mass n) (rises ps n)
  diff (scale ps (step (chooseStep e))*n)

def predict (h : ℤ) (r : Fin d → ℤ) (s : ℤ) (k : Fin d → ℕ) : ℤ × ℤ :=
  if h = 0 then (0,0) else if ∀ i, r i = 0 then ((h+2*s)/3,(h-s)/3) else
    let e := infer h r
    let u := fun i => e i + k i
    let M := height u * (h / height e)
    let D := factor u * (factor (fun i => e i + step (chooseStep e) i) * s)
    ((M+2*D)/3,(M-D)/3)

theorem zero_mass {n : ℤ} (h : mass n = 0) : pair n = (0,0) := by
  unfold mass reps at h
  unfold pair reps
  exact Prod.ext (by dsimp; omega) (by dsimp; omega)

theorem invert (n : ℤ) : ((mass n+2*diff n)/3,(mass n-diff n)/3) = pair n := by
  unfold mass diff pair
  apply Prod.ext <;> dsimp <;> omega

theorem after {ps : List ℕ} (hi : independent ps) {m : ℤ} (hf : free ps m)
    (e k : Fin ps.length → ℕ) :
    let n := scale ps e*m
    let u := fun i => e i + k i
    diff (scale ps k*n) = factor u * diff m ∧
    mass (scale ps k*n) = height u * mass m := by
  dsimp only
  rw [show scale ps k*(scale ps e*m) = scale ps (fun i => e i+k i)*m by rw [scale_add];ring]
  exact grid hi hf _

/-- Height and the selected color recover both counts on the entire infinite grid. -/
theorem forecast {ps : List ℕ} (hi : independent ps) (n : ℤ) (k : Fin ps.length → ℕ) :
    predict (mass n) (rises ps n) (sample ps n) k = pair (scale ps k*n) := by
  by_cases hz : n = 0
  · subst n
    simp only [mul_zero,predict,sample,rises,rise,sub_self,implies_true,ite_true]
    split
    · exact (zero_mass ‹_›).symm
    · exact invert _
  obtain ⟨m,e,hf,rfl⟩ := strip hi hz
  have hbase : mass (scale ps e*m) = height e*mass m := (grid hi hf e).2
  obtain ⟨hd,hm⟩ := after hi hf e k
  by_cases h : mass (scale ps e*m) = 0
  · have h₁ := (mul_eq_zero.mp (hbase.symm.trans h)).resolve_left (height_ne e)
    rw [predict,ite_eq_left h,zero_mass (hm.trans (by rw [h₁,mul_zero]))]
  · have he := infer_eq hi hf e h
    have hc : sample ps (scale ps e*m) =
        factor (fun i => e i + step (chooseStep e) i)*diff m := by
      dsimp only [sample]
      rw [he]
      exact (after hi hf e _).1
    have hr : mass (scale ps e*m) / height e = mass m := by
      rw [hbase,Int.mul_ediv_cancel_left _ (height_ne e)]
    rw [predict,ite_eq_right h]
    split
    · rename_i hflat
      have : IsEmpty (Fin ps.length) := ⟨fun i => by
        have hh := axis_rise hi hf e i
        change _ * rises ps (scale ps e*m) i = _ at hh
        rw [hflat i,mul_zero] at hh
        exact h hh.symm⟩
      simpa [sample,scale] using invert m
    have hs : factor (fun i => e i + step (chooseStep e) i) * sample ps (scale ps e*m) =
        diff m := by rw [hc,← mul_assoc,← sq,recover_sign,one_mul]
    simp only [he,hr,hs]
    rw [← hd,← hm]
    exact invert _

#print axioms height_step
#print axioms axis_rise
#print axioms infer_eq
#print axioms recover_sign
#print axioms forecast
end FieldTarget.CylinderThesis.Ellipse.Corners
