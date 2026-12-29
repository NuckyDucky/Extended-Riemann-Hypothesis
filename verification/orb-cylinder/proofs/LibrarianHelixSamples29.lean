import LibrarianHelixCost29

/-! A kernel-checkable finite certificate for a schedule on a small number of axes. -/
namespace FieldTarget.CylinderThesis.Ellipse.Corners.Census.Faults29
open Finset
variable {d t K q : ℕ} {ps : List ℕ}

def digit6 : Fin 4 → ℕ := ![1,2,3,6]

theorem divisor6 {a : ℕ} (ha : a ∣ 6) : ∃ i, digit6 i = a := by
  have h : ∀ n : Fin 7, n.val ∣ 6 → ∃ i, digit6 i = n.val := by decide +kernel
  exact h ⟨a,Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) ha)⟩ ha

theorem digits_valid (r : Sample d) (h : valid r) :
    (∀ i, ∃ j, digit6 j = r.x i) ∧ (∃ j, digit6 j = r.b) ∧ ∃ j, digit6 j = r.c := by
  unfold valid at h
  rw [productFast_eq] at h
  have hd : weight r.x * r.b * r.c ∣ 6 := dvd_of_eq h
  exact ⟨fun i => divisor6 (dvd_trans (dvd_prod_of_mem r.x (mem_univ i))
    (dvd_of_mul_right_dvd (dvd_of_mul_right_dvd hd))),
    divisor6 (dvd_of_mul_left_dvd (dvd_of_mul_right_dvd hd)),
    divisor6 (dvd_of_mul_left_dvd hd)⟩

def coeff (r : Sample d) : ℤ := (if r.first then 2 else -1) * (2 * (r.b:ℤ) * chi r.c)
def equivalent (a b : Sample d) :=
  (∀ i, a.x i = b.x i) ∧ a.b*a.c = b.b*b.c ∧ coeff a = coeff b
instance (a b : Sample d) : Decidable (equivalent a b) := by
  unfold equivalent
  infer_instance

theorem same_reading {a b : Sample d} (he : equivalent a b) (j : Fin d → ℕ) :
    reading a j = reading b j := by
  have eq (r : Sample d) :
      reading r j = 2 * ((r.b*r.c : ℕ):ℤ) * productFast d (r.x+j) +
        chi (productFast d (r.x+j))*coeff r := by
    simp only [reading,coeff,Nat.cast_mul]
    ring
  rw [eq,eq,funext he.1,he.2.1,he.2.2]

def complete (D : Fin t → Sample d) : Prop :=
  ∀ r, valid r → ∃ i, equivalent r (D i)

def gap (D : Fin t → Sample d) (p : Fin 12 → Fin d → ℕ) (i j : Fin t) :=
  tally 12 (fun l => if reading (D i) (p l) ≠ reading (D j) (p l) then 1 else 0)

def Attained (d q K : ℕ) : Prop :=
  ∃ (t : ℕ) (D : Fin t → Sample d) (p : Fin 12 → Fin d → ℕ), complete D ∧
    (∀ l i, p l i ≤ K) ∧ (∀ i j, i ≠ j → q ≤ gap D p i j)

def BoundedPlan (ps : List ℕ) (q K : ℕ) :=
  ∃ p : Fin 12 → Fin ps.length → ℕ, Distance ps 6 q p ∧ ∀ l i, p l i ≤ K

theorem bounded_of_attained (hi : independent ps) (h : Attained ps.length q K) :
    BoundedPlan ps q K := by
  obtain ⟨t,D,p,hD,hp,hg⟩ := h
  refine ⟨p,distance_card.mpr ?_,hp⟩
  intro f hf g hfg hne
  obtain ⟨a,ha,ea⟩ := complete_trace hi hf
  obtain ⟨b,hb,eb⟩ := complete_trace hi hfg
  obtain ⟨i,hi'⟩ := hD a ha
  obtain ⟨j,hj'⟩ := hD b hb
  have ef (x) : 3*f x = reading (D i) x := (ea x).trans (same_reading hi' x)
  have eg (x) : 3*g x = reading (D j) x := (eb x).trans (same_reading hj' x)
  have hij : i ≠ j := by
    intro he
    subst j
    apply hne
    funext x
    exact mul_left_cancel₀ (by decide : (3:ℤ) ≠ 0) ((ef x).trans (eg x).symm)
  have ht := hg i j hij
  unfold gap at ht
  rw [tally_eq,← card_filter] at ht
  refine ht.trans (card_le_card ?_)
  intro l hl
  refine mem_filter.mpr ⟨mem_univ _,fun he => (mem_filter.mp hl).2 ?_⟩
  rw [← ef,← eg,he]

theorem BoundedPlan.weaken {r : ℕ} (h : BoundedPlan ps q K) (hr : r ≤ q) :
    BoundedPlan ps r K := by
  obtain ⟨p,hp,hk⟩ := h
  exact ⟨p,fun B hb => hp B (hb.trans_le hr),hk⟩

#print axioms divisor6
#print axioms digits_valid
#print axioms same_reading
#print axioms bounded_of_attained
#print axioms BoundedPlan.weaken
end FieldTarget.CylinderThesis.Ellipse.Corners.Census.Faults29
