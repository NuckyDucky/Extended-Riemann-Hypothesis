import LiuBetween

/-!
Liu pp. 135–136. Both enlarged columns use the SAME future digit.
A signed combination may therefore be taken before the absolute value
on each omitted row's center. Radius errors are still charged separately.
All conclusions below concern the supplied integer tests.
-/

namespace LiuJointAllocation
open LiuThirty

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

/-- A full continuation satisfying the integer inequalities at the final step.
This definition does not assume that any pruning algorithm accepted it. -/
def Completion : List Data → Candidate → List ℤ → Prop
  | [], v, [] => feasible (0, 0) v = true
  | r :: rs, v, j :: js => j ∈ LiuAllocation.digits r.1 ∧ Completion rs (step r v j) js
  | _, _, _ => False

instance (rows : List Data) (v : Candidate) (ds : List ℤ) :
    Decidable (Completion rows v ds) := by
  induction rows generalizing v ds with
  | nil => cases ds <;> simp only [Completion] <;> infer_instance
  | cons r rs ih =>
    cases ds with
    | nil => simp only [Completion]; infer_instance
    | cons j js =>
      haveI := ih (step r v j) js
      simp only [Completion]
      infer_instance

def Good (r : Data) : Prop :=
  let (e,u,x,w,y) := r
  (e = 1 ∨ e = 2) ∧ 0 ≤ u ∧ 0 ≤ x ∧ 0 ≤ w ∧ 0 ≤ y

instance (r : Data) : Decidable (Good r) := by
  rcases r with ⟨e,u,x,w,y⟩
  unfold Good
  infer_instance

def cost (p q : ℤ) (r : Data) : ℤ :=
  let (e,u,x,w,y) := r
  e * (|p*u-q*w| + p*x + q*y)

def budget (p q : ℤ) (rows : List Data) : ℤ :=
  (rows.map (cost p q)).sum

def pass (p q t : ℤ) (v : Candidate) : Bool :=
  let (_,a,b,h,k) := v
  decide (|p*a-q*b| ≤ p*h+q*k+t)

private theorem one_step {p q e u x w y a b h k t j : ℤ}
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hx : 0 ≤ x) (hy : 0 ≤ y) (hj : |j| ≤ e)
    (hnext : |p*(a+j*u)-q*(b+j*w)| ≤ p*(h+|j| * x)+q*(k+|j| * y)+t) :
    |p*a-q*b| ≤ p*h+q*k+(e*(|p*u-q*w|+p*x+q*y)+t) := by
  calc
    _ = |(p*(a+j*u)-q*(b+j*w))-j*(p*u-q*w)| := by congr 1; ring
    _ ≤ |p*(a+j*u)-q*(b+j*w)|+|j*(p*u-q*w)| := abs_sub _ _
    _ ≤ p*(h+|j| * x)+q*(k+|j| * y)+t + |j| * |p*u-q*w| := by
      rw [abs_mul]
      exact add_le_add_left hnext _
    _ = p*h+q*k+(|j| * (|p*u-q*w|+p*x+q*y)+t) := by ring
    _ ≤ _ := by gcongr

theorem necessary (p q : ℤ) (hp : 0 ≤ p) (hq : 0 ≤ q)
    {rows : List Data} {v : Candidate} {ds : List ℤ}
    (hg : ∀ r ∈ rows, Good r) (hc : Completion rows v ds) :
    pass p q (budget p q rows) v = true := by
  induction rows generalizing v ds with
  | nil =>
    rcases v with ⟨l,a,b,h,k⟩
    cases ds with
    | cons => contradiction
    | nil =>
      simp [Completion, feasible] at hc
      simp [pass, budget]
      refine (abs_sub _ _).trans ?_
      rw [abs_mul,abs_mul,abs_of_nonneg hp,abs_of_nonneg hq]
      exact add_le_add (mul_le_mul_of_nonneg_left hc.1 hp) (mul_le_mul_of_nonneg_left hc.2 hq)
  | cons r rs ih =>
    cases ds with
    | nil => contradiction
    | cons j js =>
      rcases r with ⟨e,u,x,w,y⟩
      rcases v with ⟨l,a,b,h,k⟩
      obtain ⟨he,_,hx,_,hy⟩ := hg _ List.mem_cons_self
      obtain ⟨hd, htail⟩ := hc
      have hj : |j| ≤ e := by
        rcases he with rfl | rfl <;> simp [LiuAllocation.digits] at hd <;>
          rcases hd with h|h
        · subst j; decide
        · subst j; decide
        · subst j; decide
        · rcases h with rfl|rfl <;> decide
      have ht := ih (fun z hz => hg z (List.mem_cons_of_mem _ hz)) htail
      simp only [step,pass,decide_eq_true_eq,Int.natCast_natAbs] at ht
      simp only [pass,decide_eq_true_eq,budget,List.map_cons,List.sum_cons,cost]
      exact one_step hp hq hx hy hj ht

private theorem axes {rows : List Data} (hg : ∀ r ∈ rows, Good r) :
    budget 1 0 rows = (remaining rows).1 ∧ budget 0 1 rows = (remaining rows).2 := by
  induction rows with
  | nil => simp [budget, remaining]
  | cons r rs ih =>
    rcases r with ⟨e,u,x,w,y⟩
    obtain ⟨_,hu,_,hw,_⟩ := hg _ List.mem_cons_self
    obtain ⟨ha,hb⟩ := ih (fun z hz => hg z (List.mem_cons_of_mem _ hz))
    unfold budget remaining at *
    simp [cost, abs_of_nonneg hu, abs_of_nonneg hw, ha, hb, add_comm]

theorem survives {rows : List Data} {v : Candidate} {ds : List ℤ}
    (hg : ∀ r ∈ rows, Good r) (hc : Completion rows v ds) :
    feasible (remaining rows) v = true := by
  rcases v with ⟨l,a,b,h,k⟩
  have ha := necessary 1 0 (by decide) (by decide) hg hc
  have hb := necessary 0 1 (by decide) (by decide) hg hc
  rw [(axes hg).1] at ha
  rw [(axes hg).2] at hb
  simpa [pass, feasible, Int.natCast_natAbs] using And.intro ha hb

/-- Every full feasible assignment reaches the enumerated prefix. -/
theorem reaches_prefix (n : ℕ) {rows : List Data} {v : Candidate} {ds : List ℤ}
    {vs : List Candidate} (hv : v ∈ vs)
    (hg : ∀ r ∈ rows, Good r) (hc : Completion rows v ds) :
    ∃ u ∈ (visit n rows vs).2, u.1 = v.1 ++ ds.take n ∧
      Completion (rows.drop n) u (ds.drop n) := by
  induction n generalizing rows v ds vs with
  | zero => exact ⟨v, hv, by simp, by simpa⟩
  | succ n ih =>
    cases rows with
    | nil =>
      cases ds with
      | nil => exact ⟨v, hv, by simp, by simpa⟩
      | cons => contradiction
    | cons r rs =>
      cases ds with
      | nil => contradiction
      | cons j js =>
        obtain ⟨hj,ht⟩ := hc
        have hgr : ∀ z ∈ rs, Good z := fun z hz => hg z (List.mem_cons_of_mem _ hz)
        have hw : step r v j ∈ (vs.flatMap fun w =>
            (LiuAllocation.digits r.1).map (step r w)).filter (feasible (remaining rs)) := by
          exact List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨v,hv,List.mem_map_of_mem hj⟩,
            survives hgr ht⟩
        obtain ⟨u,hu,hs,hu'⟩ := ih hw hgr ht
        refine ⟨u,hu,?_,hu'⟩
        rw [hs]
        rcases r with ⟨e,x,y,z,t⟩
        rcases v with ⟨l,a,b,h,k⟩
        simp [step]

def initial : Candidate :=
  ([],96993421000000000000,84924891000000000000,181000000000000,65000000000000)

theorem data_good : ∀ r ∈ inputs, Good r := by decide +kernel

def signed (n : ℕ) (p q : ℤ) :=
  (run n).2.filter (pass p q (budget p q (inputs.drop n)))

theorem retained (n : ℕ) (p q : ℤ) (hp : 0 ≤ p) (hq : 0 ≤ q)
    {ds : List ℤ} (hc : Completion inputs initial ds) :
    ds.take n ∈ (signed n p q).map Prod.fst := by
  obtain ⟨u,hu,hs,ht⟩ := reaches_prefix n (vs := [initial]) (by simp) data_good hc
  have ht' := necessary p q hp hq (fun z hz => data_good z (List.mem_of_mem_drop hz)) ht
  exact List.mem_map.mpr ⟨u,List.mem_filter.mpr ⟨hu,ht'⟩,hs⟩

def slots (d : List ℤ) := (d.drop 9).take 2

def compatible (d : List ℤ) : Bool := decide
  (d.take 2 = [0,0] ∧ (d.drop 2).take 9 ∈ (LiuAllocation.scan true true).2.map Prod.fst)

/-- The old three endings occur at step 16, alongside two other slot pairs
when the older test has not been imposed. -/
theorem coverage :
    choices 16 = [[-2,2],[0,0],[2,-2],[-2,0],[0,-2]] ∧
    let joined := ((run 16).2.map Prod.fst).filter compatible
    joined.length = 8 ∧ (joined.map slots).eraseDups = [[-2,2],[0,0],[2,-2]] := by
  decide +kernel

theorem counts :
    (run 15).2.length = 22 ∧ (signed 15 1 8).length = 5 ∧
    (((signed 15 1 8).map Prod.fst).map slots).eraseDups = [[0,0],[-2,0]] ∧
    (run 16).2.length = 13 ∧
    (signed 16 7 57).map Prod.fst = [[0,0,-1,0,1,0,0,-1,1,0,0,0,-1,0,0,1]] := by
  decide +kernel

theorem by_sixteen {ds : List ℤ} (hc : Completion inputs initial ds) :
    ds.take 16 = [0,0,-1,0,1,0,0,-1,1,0,0,0,-1,0,0,1] := by
  have h := retained 16 7 57 (by decide) (by decide) hc
  rw [counts.2.2.2.2] at h
  exact List.mem_singleton.mp h

/-- Among the five signed survivors it suffices to exclude the one spurious
pair. The old sum-zero condition implies this exclusion. -/
theorem pair_gate {d : List ℤ} (h : d ∈ (signed 15 1 8).map Prod.fst) :
    slots d = [0,0] ↔ slots d ≠ [-2,0] := by
  have hs := List.mem_eraseDups.mpr (List.mem_map_of_mem (f := slots) h)
  rw [counts.2.2.1] at hs
  rcases List.mem_cons.mp hs with he | he
  · rw [he]
    decide
  · rw [List.mem_singleton.mp he]
    decide

theorem by_fifteen {ds : List ℤ} (hc : Completion inputs initial ds)
    (hold : slots (ds.take 15) ∈ ((LiuAllocation.scan true true).2.map Prod.fst).map
      (fun v => v.drop 7)) :
    slots (ds.take 15) = [0,0] := by
  apply (pair_gate (retained 15 1 8 (by decide) (by decide) hc)).mpr
  rw [LiuAllocation.two_rows.2] at hold
  intro h
  rw [h] at hold
  contradiction

/-- Two explicit, distinct full integer witnesses. These are not assertions
about the existence or ordinates of analytic zeros. -/
def witness (j : ℤ) : List ℤ :=
  [0,0,-1,0,1,0,0,-1,1,0,0,0,-1,0,0,1,0,1,0,-1,0,-1,1,0,0,0,j,0,j,0]

theorem witnesses :
    Completion inputs initial (witness (-1)) ∧ Completion inputs initial (witness 1) ∧
    witness (-1) ≠ witness 1 := by decide +kernel

theorem possible_iff (d : List ℤ) :
    (∃ ds, Completion inputs initial ds ∧ slots (ds.take 16) = d) ↔ d = [0,0] := by
  constructor
  · rintro ⟨ds,hc,rfl⟩
    rw [by_sixteen hc]
    rfl
  · rintro rfl
    exact ⟨witness (-1), witnesses.1, rfl⟩

theorem painted {ds : List ℤ} (hc : Completion inputs initial ds) :
    PrimeHorn.InnerPaint.Between.score (slots (ds.take 16)) = 0 := by
  rw [by_sixteen hc]
  norm_num [slots,PrimeHorn.InnerPaint.Between.score,PrimeHorn.InnerPaint.Between.decode]

end LiuJointAllocation

#print axioms LiuJointAllocation.necessary
#print axioms LiuJointAllocation.reaches_prefix
#print axioms LiuJointAllocation.by_fifteen
#print axioms LiuJointAllocation.by_sixteen
#print axioms LiuJointAllocation.coverage
#print axioms LiuJointAllocation.pair_gate
#print axioms LiuJointAllocation.witnesses
#print axioms LiuJointAllocation.possible_iff
#print axioms LiuJointAllocation.painted
