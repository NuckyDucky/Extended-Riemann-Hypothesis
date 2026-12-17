import LiuFullCounts

/-!
Liu p. 138. The terminal predicate below requires every legal digit and all
five final integer inequalities. It does not require any prefix tests.
Prove that the printed pruning rule accepts exactly these assignments.
-/

namespace LiuFiveComplete
open LiuFullCounts

set_option maxRecDepth 32768
set_option maxHeartbeats 10000000

def Valid (rs : List Row) :=
  ∀ r ∈ rs, (r.1 = 1 ∨ r.1 = 2) ∧ r.2.length = 5 ∧ ∀ c ∈ r.2, 0 ≤ c.2

theorem data_valid : Valid rows := by
  unfold Valid
  decide +kernel

def Completion : List Row → State → List ℤ → Prop
  | [], v, [] => v.2.length = 5 ∧ ∀ s ∈ v.2, |s.1| ≤ s.2
  | r :: rs, v, j :: js => j ∈ LiuAllocation.digits r.1 ∧ Completion rs (extend r v j) js
  | _, _, _ => False

theorem full_length {rs : List Row} {v : State} {ds : List ℤ} (h : Completion rs v ds) :
    ds.length = rs.length := by
  induction rs generalizing v ds with
  | nil => cases ds with
    | nil => rfl
    | cons => contradiction
  | cons r rs ih =>
    cases ds with
    | nil => contradiction
    | cons j js =>
      obtain ⟨_,ht⟩ := h
      exact congrArg Nat.succ (ih ht)

private theorem valid_tail {r : Row} {rs : List Row} (h : Valid (r::rs)) :
    Valid rs := fun z hz => h z (List.mem_cons_of_mem _ hz)

theorem width {rs : List Row} (h : Valid rs) : (tailBudget rs).length = 5 := by
  induction rs with
  | nil => simp [tailBudget]
  | cons r rs ih =>
    have ht := ih (valid_tail h)
    unfold tailBudget at *
    simp only [List.foldr_cons,List.length_zipWith,(h r List.mem_cons_self).2.1,ht,min_self]

private theorem step_width {v : State} {r : Row} (hv : v.2.length = 5)
    (hr : r.2.length = 5) (j : ℤ) : (extend r v j).2.length = 5 := by
  simp [extend,List.length_zipWith,hv,hr]

private def fits (cells : List Cell) (t : List ℤ) :=
  (List.zipWith (fun s b => decide (|s.1| ≤ s.2+b)) cells t).all id

private theorem zero_test (s : List Cell) :
    fits s (List.replicate s.length 0) = true ↔ ∀ c ∈ s, |c.1| ≤ c.2 := by
  induction s with
  | nil => simp [fits]
  | cons a s ih =>
    unfold fits at *
    simp [List.replicate_succ,ih]

private theorem terminal {v : State} (hv : v.2.length = 5) :
    keep (tailBudget []) v = true ↔ ∀ c ∈ v.2, |c.1| ≤ c.2 := by
  have h := zero_test v.2
  rw [hv] at h
  exact h

private theorem triangle {s c b j e : ℤ} (hj : |j| ≤ e) {r x : ℤ} (hx : 0 ≤ x)
    (h : |s+j*c| ≤ r+|j| * x+b) :
    |s| ≤ r + (e*(|c|+x)+b) := by
  calc
    |s| = |(s+j*c)-j*c| := by rw [add_sub_cancel_right]
    _ ≤ |s+j*c|+|j*c| := abs_sub _ _
    _ ≤ (r+|j| * x+b)+|j| * |c| := by rw [abs_mul]; exact add_le_add_left h _
    _ = r+(|j| * (|c|+x)+b) := by ring
    _ ≤ _ := by gcongr

private theorem restore {j e : ℤ} (hj : |j| ≤ e)
    {cs ss : List Cell} {bs : List ℤ} (hx : ∀ c ∈ cs, 0 ≤ c.2)
    (h : fits (List.zipWith (fun s c => (s.1+j*c.1,s.2+|j| * c.2)) ss cs) bs = true) :
    fits ss (List.zipWith (fun c b => e*(|c.1|+c.2)+b) cs bs) = true := by
  induction cs generalizing ss bs with
  | nil => simp [fits]
  | cons c cs ih =>
    cases ss with
    | nil => simp [fits]
    | cons s ss =>
      cases bs with
      | nil => simp [fits]
      | cons b bs =>
        simp only [fits,List.zipWith_cons_cons,List.all_cons,Bool.and_eq_true,
          id_eq,decide_eq_true_eq] at h ⊢
        exact ⟨triangle hj (hx _ List.mem_cons_self) h.1,
          ih (fun z hz => hx z (List.mem_cons_of_mem _ hz)) h.2⟩

theorem necessary {rs : List Row} {v : State} {ds : List ℤ}
    (hg : Valid rs) (hc : Completion rs v ds) : keep (tailBudget rs) v = true := by
  induction rs generalizing v ds with
  | nil =>
    cases ds with
    | cons => contradiction
    | nil =>
      obtain ⟨hs,ht⟩ := hc
      exact (terminal hs).mpr ht
  | cons r rs ih =>
    cases ds with
    | nil => contradiction
    | cons j js =>
      obtain ⟨hd,hc'⟩ := hc
      obtain ⟨he,_,hx⟩ := hg _ List.mem_cons_self
      have hj : |j| ≤ r.1 := by
        rcases he with h|h <;> rw [h] at hd ⊢ <;> simp [LiuAllocation.digits] at hd <;>
          rcases hd with h|h
        · subst j; decide
        · subst j; decide
        · subst j; decide
        · rcases h with rfl|rfl <;> decide
      exact restore (ss := v.2) (bs := tailBudget rs) hj hx (ih (valid_tail hg) hc')

def nextStates (r : Row) (rs : List Row) (vs : List State) :=
  (vs.flatMap fun v => (LiuAllocation.digits r.1).map (extend r v)).filter (keep (tailBudget rs))

/-- Stop after n assigned digits. The tail budget still uses every row. -/
def visit : ℕ → List Row → List State → List State
  | 0, _, vs => vs
  | _+1, [], vs => vs
  | n+1, r :: rs, vs => visit n rs (nextStates r rs vs)

theorem visit_all (rs : List Row) (vs : List State) :
    visit rs.length rs vs = (scan rs vs).2 := by
  induction rs generalizing vs with
  | nil => rfl
  | cons r rs ih => exact ih (nextStates r rs vs)

theorem reaches (n : ℕ) {rs : List Row} {v : State} {ds : List ℤ}
    {vs : List State} (hv : v ∈ vs) (hg : Valid rs) (hc : Completion rs v ds) :
    ∃ w ∈ visit n rs vs, w.1 = v.1 ++ ds.take n ∧ Completion (rs.drop n) w (ds.drop n) := by
  induction n generalizing rs v ds vs with
  | zero => exact ⟨v,hv,by simp,by simpa⟩
  | succ n ih =>
    cases rs with
    | nil =>
      cases ds with
      | nil => exact ⟨v,hv,by simp,by simpa⟩
      | cons => contradiction
    | cons r rs =>
      cases ds with
      | nil => contradiction
      | cons j js =>
        obtain ⟨hj,ht⟩ := hc
        have hgr := valid_tail hg
        have hw : extend r v j ∈ nextStates r rs vs :=
          List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨v,hv,List.mem_map_of_mem hj⟩,
            necessary hgr ht⟩
        obtain ⟨w,hw',he,hc'⟩ := ih hw hgr ht
        refine ⟨w,hw',?_,hc'⟩
        rw [he]
        simp [extend]

theorem generated (rs : List Row) {vs : List State} {out : State} (hg : Valid rs)
    (hvs : ∀ v ∈ vs, v.2.length = 5 ∧ keep (tailBudget rs) v = true)
    (h : out ∈ (scan rs vs).2) :
    ∃ v ∈ vs, ∃ ds, out.1 = v.1 ++ ds ∧ Completion rs v ds := by
  induction rs generalizing vs with
  | nil =>
    obtain ⟨hv,ht⟩ := hvs out h
    exact ⟨out,h,[],by simp,hv,(terminal hv).mp ht⟩
  | cons r rs ih =>
    have hw : ∀ w ∈ nextStates r rs vs, w.2.length = 5 ∧ keep (tailBudget rs) w = true := by
      intro w hw
      obtain ⟨hs,ht⟩ := List.mem_filter.mp hw
      obtain ⟨v,hv,hmap⟩ := List.mem_flatMap.mp hs
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp hmap
      exact ⟨step_width (hvs _ hv).1 (hg r List.mem_cons_self).2.1 j,ht⟩
    obtain ⟨w,hw',ds,he,hc⟩ := ih (valid_tail hg) hw h
    obtain ⟨v,hv,hmap⟩ := List.mem_flatMap.mp (List.mem_filter.mp hw').1
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hmap
    refine ⟨v,hv,j::ds,?_,hj,hc⟩
    rw [he]
    simp [extend]

def initial : State := ([],start)

theorem complete_iff (ds : List ℤ) :
    Completion rows initial ds ↔ ds ∈ five := by
  constructor
  · intro hc
    obtain ⟨w,hw,he,_⟩ := reaches rows.length (vs := [initial]) (by simp) data_valid hc
    rw [visit_all] at hw
    rw [← full_length hc,List.take_length] at he
    exact List.mem_map.mpr ⟨w,hw,he⟩
  · intro hd
    obtain ⟨out,hout,rfl⟩ := List.mem_map.mp hd
    have hs : initial.2.length = 5 ∧ keep (tailBudget rows) initial = true := by
      decide +kernel
    obtain ⟨v,hv,ds,he,hc⟩ := generated rows (vs := [initial]) (out := out) data_valid
      (by simpa) hout
    obtain rfl := List.mem_singleton.mp hv
    rw [he]
    exact hc

def first25 : List ℤ := [0,0,-1,0,1,0,0,-1,1,0,0,0,-1,0,0,1,0,1,0,-1,0,-1,1,0,0]

theorem depth25 : (visit 25 rows [initial]).map Prod.fst = [first25] := by
  decide +kernel

theorem forces25 {ds : List ℤ} (hc : Completion rows initial ds) :
    ds.take 25 = first25 := by
  obtain ⟨w,hw,he,_⟩ := reaches 25 (vs := [initial]) (by simp) data_valid hc
  have h := List.mem_map_of_mem (f := Prod.fst) hw
  rw [depth25] at h
  exact he.symm.trans (List.mem_singleton.mp h)

theorem attained_iff (p : List ℤ) :
    (∃ ds, Completion rows initial ds ∧ ds.take 25 = p) ↔ p = first25 := by
  constructor
  · rintro ⟨ds,hc,rfl⟩
    exact forces25 hc
  · rintro rfl
    have hp : 0 < five.toFinset.card := by rw [totals.2.1]; decide
    obtain ⟨ds,hd⟩ := Finset.card_pos.mp hp
    have hc := (complete_iff ds).mpr (List.mem_toFinset.mp hd)
    exact ⟨ds,hc,forces25 hc⟩

theorem complete_to_two {ds : List ℤ} (hc : Completion rows initial ds) :
    LiuJointAllocation.Completion LiuThirty.inputs LiuJointAllocation.initial ds :=
  every_two (subset ((complete_iff ds).mp hc))

theorem exact_count :
    ∃ s : Finset (List ℤ), s.card = 84 ∧ ∀ ds, ds ∈ s ↔ Completion rows initial ds :=
  ⟨five.toFinset,totals.2.1,fun ds => List.mem_toFinset.trans (complete_iff ds).symm⟩

end LiuFiveComplete

#print axioms LiuFiveComplete.necessary
#print axioms LiuFiveComplete.reaches
#print axioms LiuFiveComplete.generated
#print axioms LiuFiveComplete.complete_iff
#print axioms LiuFiveComplete.depth25
#print axioms LiuFiveComplete.forces25
#print axioms LiuFiveComplete.attained_iff
#print axioms LiuFiveComplete.complete_to_two
#print axioms LiuFiveComplete.exact_count
