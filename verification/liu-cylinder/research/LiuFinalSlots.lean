import LiuFiveComplete

/-!
Liu p. 138, after fixing the first 25 entries. The short signed inequality
is an exact classification on this finite alphabet. It is not a replacement
for a Gaussian weight outside these 108 tails.
-/

namespace LiuFinalSlots
open LiuFullCounts LiuFiveComplete

set_option maxRecDepth 32768
set_option maxHeartbeats 10000000

abbrev Triple := ℤ × ℤ × ℤ
abbrev Ending := ℤ × ℤ

def triples : List Triple :=
  [-2,0,2] ×ˢ ([-1,1] ×ˢ [-2,0,2])

def endings : List Ending := [-1,1] ×ˢ [-2,0,2]

def vector (t : Triple) (u : Ending) : List ℤ :=
  first25 ++ [t.1,t.2.1,t.2.2,u.1,u.2]

def accepts (t : Triple) : Bool :=
  decide (|2*t.1 + t.2.1 + t.2.2 + 1| ≤ 4)

def accepted := triples.filter accepts

theorem alphabet :
    triples.length = 18 ∧ endings.length = 6 ∧
    (triples ×ˢ endings).length = 108 ∧ accepted.length = 14 ∧
    (accepted ×ˢ endings).length = 84 ∧
    triples.filter (fun t => !(accepts t)) =
      [(-2,-1,-2),(2,-1,2),(2,1,0),(2,1,2)] := by
  decide +kernel

/-- All terminal tests in p. 138 order, with no intermediate pruning.
An illegal digit or incorrect number of inputs gives none. -/
def readings : List Row → State → List ℤ → Option (List Bool)
  | [], v, [] => some (v.2.map fun s => decide (|s.1| ≤ s.2))
  | r :: rs, v, j :: js =>
    if j ∈ LiuAllocation.digits r.1 then readings rs (extend r v j) js else none
  | _, _, _ => none

theorem readings_iff (rs : List Row) (v : State) (ds : List ℤ) :
    Completion rs v ds ↔ readings rs v ds = some (List.replicate 5 true) := by
  induction rs generalizing v ds with
  | nil =>
    cases ds with
    | nil =>
      simp only [Completion,readings,Option.some.injEq,List.eq_replicate_iff,List.length_map]
      simp
    | cons => simp [Completion,readings]
  | cons r rs ih =>
    cases ds with
    | nil => simp [Completion,readings]
    | cons j js =>
      by_cases h : j ∈ LiuAllocation.digits r.1 <;> simp [Completion,readings,ih,h]

/-- Only column four, (t,w)=(3,0), can fail on these 108 tails. -/
theorem fourth_only : ∀ t ∈ triples, ∀ u ∈ endings,
    readings rows initial (vector t u) = some [true,true,true,accepts t,true] := by
  decide +kernel

/-- Neither of the earlier two enlarged columns cuts any of the 108 tails. -/
theorem earlier : ∀ t ∈ triples, ∀ u ∈ endings,
    LiuJointAllocation.Completion LiuThirty.inputs LiuJointAllocation.initial (vector t u) := by
  decide +kernel

theorem criterion {t : Triple} {u : Ending} (ht : t ∈ triples) (hu : u ∈ endings) :
    Completion rows initial (vector t u) ↔ |2*t.1 + t.2.1 + t.2.2 + 1| ≤ 4 := by
  rw [readings_iff,fourth_only t ht u hu]
  simp [accepts]

/-- The list equality includes order and multiplicity. -/
theorem enumeration : (accepted ×ˢ endings).map (fun p => vector p.1 p.2) = five := by
  decide +kernel

theorem classification (ds : List ℤ) :
    Completion rows initial ds ↔
      ∃ t ∈ accepted, ∃ u ∈ endings, vector t u = ds := by
  rw [complete_iff, ← enumeration, List.mem_map]
  constructor
  · rintro ⟨⟨t,u⟩,h,he⟩
    exact ⟨t,(List.mem_product.mp h).1,u,(List.mem_product.mp h).2,he⟩
  · rintro ⟨t,ht,u,hu,he⟩
    exact ⟨(t,u),List.mem_product.mpr ⟨ht,hu⟩,he⟩

end LiuFinalSlots

#print axioms LiuFinalSlots.alphabet
#print axioms LiuFinalSlots.readings_iff
#print axioms LiuFinalSlots.fourth_only
#print axioms LiuFinalSlots.earlier
#print axioms LiuFinalSlots.criterion
#print axioms LiuFinalSlots.enumeration
#print axioms LiuFinalSlots.classification
