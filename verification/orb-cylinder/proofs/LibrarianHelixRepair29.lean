import LibrarianHelixRows29

noncomputable section
namespace PrimeOrb.HelixSums29
open Finset FieldTarget.CylinderThesis.Ellipse
variable {d N : ℕ} {ps : List ℕ}

def visit (e : Mask d) (i : Fin d) (n : ℕ) := Function.update (vertex e) i n

theorem visit_bit (e : Mask d) (i : Fin d) (b : Bool) :
    visit e i b.toNat = vertex (Function.update e i b) := by
  funext j
  by_cases h : j = i
  · subst j; simp [visit,vertex]
  · simp [visit,vertex,h]

theorem visit_self {e : Mask d} {i : Fin d} {b : Bool} (h : e i = b) :
    visit e i b.toNat = vertex e := by
  rw [visit_bit, ← h,Function.update_eq_self]

def rest (p : Bool) (t e : Mask d) (i : Fin d) : ℝ :=
  ∏ j ∈ univ.erase i, row p (t j) (vertex e j)

theorem column_visit (p : Bool) (t e : Mask d) (i : Fin d) (n : ℕ) :
    column p t (visit e i n) = row p (t i) n * rest p t e i := by
  unfold column
  rw [← mul_prod_erase univ _ (mem_univ i)]
  unfold visit rest
  rw [Function.update_self]
  apply congrArg (row p (t i) n * ·)
  exact prod_congr rfl fun j hj => by rw [Function.update_of_ne (mem_erase.mp hj).1]

theorem synth_line (p : Bool) (a : Mask d → ℝ) (e : Mask d) (i : Fin d) :
    let F := fun n => synth p a (visit e i n)
    F 2 + F 0 + F 1 = (if p then 0 else 3 * F 1) ∧
    F 3 - F 0 = (if p then 0 else 3 * (F 1 - F 0)) := by
  dsimp only
  constructor
  · have h : (if p then (0:ℝ) else 3*synth p a (visit e i 1)) =
        ∑ t, (if p then (0:ℝ) else 3*(a t*column p t (visit e i 1))) := by
      cases p <;> simp [synth,mul_sum]
    rw [h]
    simp only [synth,← sum_add_distrib]
    apply sum_congr rfl
    intro t _
    simp only [column_visit]
    cases p <;> cases ht : t i <;> norm_num [row] <;> ring
  · have h : (if p then (0:ℝ) else 3*(synth p a (visit e i 1)-synth p a (visit e i 0))) =
        ∑ t, (if p then (0:ℝ) else
          3*(a t*column p t (visit e i 1)-a t*column p t (visit e i 0))) := by
      cases p <;> simp [synth,← sum_sub_distrib,mul_sum]
    rw [h]
    simp only [synth,← sum_sub_distrib]
    apply sum_congr rfl
    intro t _
    simp only [column_visit]
    cases p <;> cases ht : t i <;> norm_num [row] <;> ring

theorem repaired_lines {f : Reading d} (a b : Mask d → ℝ)
    (he : f = synth false a + synth true b) (hz : ∀ e, f (vertex e) = 0)
    (e : Mask d) (i : Fin d) :
    f (visit e i 2) = 3*synth false a (visit e i 1) ∧
    f (visit e i 3) = 3*(synth false a (visit e i 1)-synth false a (visit e i 0)) := by
  have h0 : f (visit e i 0) = 0 := (congrArg f (visit_bit e i false)).trans (hz _)
  have h1 : f (visit e i 1) = 0 := (congrArg f (visit_bit e i true)).trans (hz _)
  obtain ⟨a2,a3⟩ := synth_line false a e i
  obtain ⟨b2,b3⟩ := synth_line true b e i
  simp only [he,Pi.add_apply,Bool.false_eq_true,ite_false,ite_true] at h0 h1 a2 a3 b2 b3 ⊢
  constructor <;> linarith only [h0,h1,a2,a3,b2,b3]

/-- Any selected set bit works. The empty mask uses the first axis. -/
def pick (hd : 0 < d) (e : Mask d) : Fin d :=
  if h : ∃ i, e i = true then Classical.choose h else ⟨0,hd⟩

theorem pick_spec (hd : 0 < d) (e : Mask d) (h : ∃ i, e i = true) :
    e (pick hd e) = true := by
  rw [pick,dif_pos h]
  exact Classical.choose_spec h

def repair (hd : 0 < d) (e : Mask d) :=
  visit e (pick hd e) (if e (pick hd e) then 2 else 3)

theorem full_overlap (e : Mask d) (he : e ∈ overlap d N) (h : ¬ ∃ i, e i = true) :
    ∀ t : Mask d, t ∈ overlap d N := by
  have hs : size e = 0 := by
    unfold size
    rw [filter_eq_empty_iff.mpr (fun i _ hi => h ⟨i,hi⟩),card_empty]
  have hL := (mem_filter.mp (mem_inter.mp he).2).2
  have hk : cost true N ≤ cost false N := by
    have heq : factors false N = N.primeFactorsList := List.filter_eq_self.mpr fun _ _ => rfl
    unfold cost
    rw [heq]
    exact List.length_filter_le _ _
  have hh := changes_true e
  have hcard (p : Bool) (t : Mask d) : (changes p t).card ≤ d :=
    by simpa using card_le_univ (changes p t)
  intro t
  exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,(hcard false t).trans (by omega)⟩,
    mem_filter.mpr ⟨mem_univ _,(hcard true t).trans (by omega)⟩⟩

theorem schedule_zero (hi : independent ps) (hn : 0 < N) (hd : 0 < ps.length)
    {f : Reading ps.length} (hf : f ∈ mixtures ps N)
    (hbin : ∀ e ∈ ends ps.length N, f (vertex e) = 0)
    (hextra : ∀ e ∈ overlap ps.length N, f (repair hd e) = 0) : f = 0 := by
  obtain ⟨a,b,ha,hb,he⟩ := split hi hn hf
  obtain ⟨hz,hc,hba⟩ := collapse a b ha hb he hbin
  have nonempty (e : Mask ps.length) (hm : e ∈ overlap ps.length N)
      (h : ∃ i, e i = true) : synth false a (vertex e) = 0 := by
    have hp := pick_spec hd e h
    have h2 := hextra e hm
    rw [repair,hp,if_pos (rfl : true = true),(repaired_lines a b he hz e (pick hd e)).1] at h2
    have hu : visit e (pick hd e) 1 = vertex e := visit_self hp
    rw [hu] at h2
    linarith only [h2]
  have hzero : a = 0 := by
    apply confined_zero _ _ hc
    intro e hm
    have hz' : synth false a (vertex e) = 0 := by
      by_cases h : ∃ i, e i = true
      · exact nonempty e hm h
      let i := pick hd e
      have hp : e i = false := Bool.eq_false_iff.mpr fun hh => h ⟨i,hh⟩
      have hu : visit e i 0 = vertex e := visit_self hp
      have h1 : synth false a (visit e i 1) = 0 := by
        have ht : visit e i 1 = vertex (Function.update e i true) := visit_bit e i true
        rw [ht]
        exact nonempty _ (full_overlap e hm h _) ⟨i,Function.update_self _ _ _⟩
      have h3 := hextra e hm
      change f (visit e i (if e i then 2 else 3)) = 0 at h3
      rw [hp,if_neg (by decide : ¬false = true),(repaired_lines a b he hz e i).2,
        h1,hu] at h3
      linarith only [h3]
    simpa only [synth,vertex_value] using hz'
  rw [he,hba,hzero]
  funext j
  simp [synth]

theorem schedule (hi : independent ps) (hn : 0 < N) (hd : 0 < ps.length)
    {f g : Reading ps.length} (hf : f ∈ mixtures ps N) (hg : g ∈ mixtures ps N)
    (hbin : ∀ e ∈ ends ps.length N, f (vertex e) = g (vertex e))
    (hextra : ∀ e ∈ overlap ps.length N, f (repair hd e) = g (repair hd e)) :
    f = g := by
  exact sub_eq_zero.mp (schedule_zero hi hn hd ((mixtures ps N).sub_mem hf hg)
    (fun i h => sub_eq_zero.mpr (hbin i h)) (fun i h => sub_eq_zero.mpr (hextra i h)))

#print axioms synth_line
#print axioms repaired_lines
#print axioms full_overlap
#print axioms schedule_zero
#print axioms schedule
end PrimeOrb.HelixSums29
end
