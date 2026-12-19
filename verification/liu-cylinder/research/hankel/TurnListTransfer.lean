import TurnPairTail

/-!
Recover every fixed list from nonnegative translated copies. Times
and labels are unchanged on the original list. A copy in layer a is
shifted by aL and has normalized heights q^a b. The bound at the head
uses the same spacing rule as the target.
-/
noncomputable section
namespace FieldTarget.CylinderThesis.TurnLists
open Finset TurnCells TurnStack TurnSites Filter Topology

variable {ι τ : Type} [Fintype ι]

def address (g : ι → τ) (n : ℕ) (A : Fin n × ι) := g A.2
def time (s : ι → ℝ) (L : ℝ) (n : ℕ) (A : Fin n × ι) := shifted s L A.1 A.2

variable [DecidableEq τ]

def mask (g : ι → τ) (s : ι → ℝ) (β L : ℝ) (n : ℕ) :=
  picked (here (address g n) (time s L n) β) (after (address g n) (time s L n) β) Prod.fst

theorem valid {g : ι → τ} {s b : ι → ℝ} {β T L : ℝ} (hb : 0 < β) (hl : 0 ≤ L)
    (h : fits β T g s b) (n : ℕ)
    (x : ↥(cells (address g n) (time s L n) β) → Option (Fin n)) :
    fits β (T+n*L) (address g n) (time s L n)
      (fun A => b A.2 * mask g s β L n x A) := by
  obtain ⟨hp,hs,hd⟩ := h
  refine ⟨fun A => mul_nonneg (hp _) ?_,?_,?_⟩
  · unfold mask picked mark
    split <;> norm_num
  · intro A
    have he := hs A.2
    have ha : (A.1.val:ℝ) ≤ n := by exact_mod_cast A.1.isLt.le
    unfold time shifted
    exact ⟨add_nonneg he.1 (by positivity),by linarith [mul_le_mul_of_nonneg_right ha hl]⟩
  · intro A B hab ho hA hB
    have hma := right_ne_zero_of_mul hA
    have hmb := right_ne_zero_of_mul hB
    refine TurnSites.separated _ _ _ hb Prod.fst x A B hab ho ?_ hma hmb
    intro _ hk
    have ne : A.2 ≠ B.2 := fun he => hab (Prod.ext hk he)
    simpa only [time,shifted,hk,add_sub_add_right_eq_sub] using
      hd A.2 B.2 ne ho (left_ne_zero_of_mul hA) (left_ne_zero_of_mul hB)

theorem sampled {g : ι → τ} {s b : ι → ℝ} {β T L D : ℝ} {J : Kernel τ}
    (hb : 0 < β) (hl : 0 ≤ L) (h : fits β T g s b) (n : ℕ)
    (cap : Cap J β (T+n*L) D)
    (x : ↥(cells (address g n) (time s L n) β) → Option (Fin n)) :
    form (edge (term J g s b L)) (mask g s β L n x) ≤
      D * cost (fun A => (b A.2)^2) (mask g s β L n x) := by
  have hv := valid hb hl h n x
  let m := mask g s β L n x
  have hm (A : Fin n × ι) : m A ^ 2 = m A := by
    unfold m mask picked mark
    split <;> norm_num
  refine le_trans (le_of_eq ?_) ((cap _ _ _ _ hv).trans (le_of_eq ?_))
  · unfold form pairSum
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    unfold edge term time address
    ring
  · congr 1
    exact sum_congr rfl fun i _ => by rw [mul_pow,show mask g s β L n x i ^ 2 = _ from hm i]

theorem on_list {F : Kernel τ} {g : ι → τ} {s b : ι → ℝ} {β T L q R D : ℝ}
    (hb : 0 < β) (ht : 1 ≤ T) (hl : 0 ≤ L) (hq : 0 < q) (hs : q ≤ 3/8)
    (h : fits β T g s b) (sym : Symmetric F) (bd : Boundary F q L)
    (gap : Gap (filterPair F L q) β)
    (hr : 0 ≤ R) (lin : LinearCap (filterPair F L q) β R)
    {n : ℕ} (hn : 0 < n)
    (hd : 0 ≤ D) (cap : Cap (filterPair F L q) β (T+n*L) D) :
    pairSum F g s b ≤ (4/(1-q)^2)*D*(∑ i, (b i)^2) +
      32*((Fintype.card ι:ℝ)*(∑ i, (b i)^2)*R*(T+L))*(3/4)^n := by
  let J := filterPair F L q
  let u := here (address g n) (time s L n) β
  let v := after (address g n) (time s L n) β
  have htail (a d : ℕ) := blocks_le hb ht hl hr gap (symmetric_filter sym L q)
    lin g s b h.1 h.2.1 a d
  have ht' : 0 < T := by linarith
  rw [← diagonal F g s b L 0]
  refine from_turns (layers F g s b L) hq hs (fun m => by rw [diagonal,diagonal])
    (boundary_sum bd g s b) (by positivity) (by rw [as_blocks];exact htail)
    hn u v (distinct _ _ _) (term J g s b L) (as_blocks F g s b L q)
    (fun i => b i ^ 2) (fun _ => sq_nonneg _) hd ?_ (sampled hb hl h n cap)
  intro A B hnz
  apply far _ _ _ hb
  by_contra! hlow
  rw [abs_sub_comm] at hlow
  have hz := gap (g A.2) (g B.2) _ hlow.le
  exact hnz ((congrArg (fun y => b A.2 * b B.2 / 2 * y) hz).trans (mul_zero _))

#print axioms valid
#print axioms sampled
#print axioms on_list
end FieldTarget.CylinderThesis.TurnLists
