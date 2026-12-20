import HelixAtlas

/-! Three fixed visits leave just one unresolved pair of grids. -/
noncomputable section
namespace FieldTarget.CylinderThesis.Ellipse.Corners.Cube
open Crossing

def move (k : Move) : Fin 3 → ℕ := ![k.1,k.2.1,k.2.2]

theorem move_scale (k : Move) : scale axes (move k) = (multiplier k:ℤ) := by
  change (∏ i : Fin 3, (axes.get i:ℤ)^move k i) = _
  norm_num [multiplier,move,Fin.prod_univ_succ,axes]
  ring

def reading (s : State) (k : Move) : ℕ × ℤ :=
  let (x,y,z,_) := s.1
  (valueAt s.1 k, chi (x+k.1) * chi (y+k.2.1) * chi (z+k.2.2) * s.2)

theorem at_move {s : State} (hs : s ∈ states) {n : ℤ} (hn : carries n s) (k : Move) :
    (mass (multiplier k*n),diff (multiplier k*n)) =
    (((reading s k).1:ℤ),(reading s k).2) := by
  obtain ⟨⟨x,y,z,u⟩,v⟩ := s
  obtain ⟨a,b,c⟩ := k
  obtain ⟨hx,hy,hz,_,_⟩ := row_data (mem_states.mp hs).1
  change 0 < x at hx
  change 0 < y at hy
  change 0 < z at hz
  obtain ⟨m,hf,rfl,hm,hd⟩ := hn
  rw [← move_scale,(after axes_ok hf _ _).1,(after axes_ok hf _ _).2,hm,hd]
  have hw (r j : ℕ) (h : 0 < r) : wave (r-1+j) = chi (r+j) := by
    rw [← chi_succ,show r-1+j+1 = r+j by omega]
  have hht (e : Fin axes.length → ℕ) : height e =
      ((e (0:Fin 3):ℤ)+1)*(e (1:Fin 3)+1)*(e (2:Fin 3)+1) := h3 e
  have hf3 (e : Fin axes.length → ℕ) : factor e =
      wave (e (0:Fin 3))*wave (e (1:Fin 3))*wave (e (2:Fin 3)) := by
    simp [factor,axes,Fin.prod_univ_succ,mul_assoc]
  rw [hht,hf3]
  simp [exponents,move,reading,valueAt,hw _ _ hx,hw _ _ hy,hw _ _ hz,
    Nat.cast_sub hx,Nat.cast_sub hy,Nat.cast_sub hz]
  ring

theorem same_reading {s t : State} (hs : s ∈ states) (ht : t ∈ states)
    {x y : ℤ} (hx : carries x s) (hy : carries y t) (k : Move) :
    pair (multiplier k*x) = pair (multiplier k*y) ↔ reading s k = reading t k := by
  have ha := at_move hs hx k
  have hb := at_move ht hy k
  constructor
  · intro h
    obtain ⟨hm,hd⟩ := same_channels h
    rw [hm,hd,hb] at ha
    simp only [Prod.mk.injEq,Nat.cast_inj] at ha
    exact Prod.ext ha.1.symm ha.2.symm
  · intro h
    rw [h,← hb] at ha
    exact (same_pair _ _ (congrArg Prod.fst ha)).mpr (congrArg Prod.snd ha)

def three (s : State) := (reading s (1,1,0),reading s (1,0,1),reading s (0,1,1))
def lower : State := ((3,3,3,2),-2)
def upper : State := ((3,3,3,2),4)

def reduced := states.filter (· != upper)
def merge (s : State) := if s = upper then lower else s

theorem one_tie :
    lower ∈ reduced ∧ upper ∈ states ∧ three lower = three upper ∧
    reading lower (1,1,1) ≠ reading upper (1,1,1) := by
  refine ⟨?_,?_,rfl,?_⟩ <;> decide +kernel

theorem reduced_size : reduced.length = 139 := by decide +kernel

set_option maxHeartbeats 3500000 in
theorem no_more_ties : (reduced.map three).Nodup := by decide +kernel

theorem merged {s : State} (hs : s ∈ states) :
    merge s ∈ reduced ∧ three (merge s) = three s := by
  by_cases h : s = upper
  · subst s
    simp only [merge,ite_true]
    exact ⟨one_tie.1,one_tie.2.2.1⟩
  · simp [merge,h,reduced,hs]

theorem exact_tie {s t : State} (hs : s ∈ states) (ht : t ∈ states) :
    three s = three t ↔ merge s = merge t := by
  obtain ⟨a,b⟩ := merged hs
  obtain ⟨c,d⟩ := merged ht
  rw [← b,← d]
  exact ⟨List.inj_on_of_nodup_map no_more_ties a c,congrArg three⟩

theorem four_readings {s t : State} (hs : s ∈ states) (ht : t ∈ states)
    (h : three s = three t) (hd : reading s (1,1,1) = reading t (1,1,1)) : s = t := by
  replace h := (exact_tie hs ht).mp h
  have hx := one_tie.2.2.2
  unfold merge at h
  split_ifs at h <;> grind

theorem four_fixed {x y : ℤ} (hx : 0 < x) (hy : 0 < y) (mx : mass x = 108) (my : mass y = 108)
    (a : pair (6*x) = pair (6*y)) (b : pair (58*x) = pair (58*y))
    (c : pair (87*x) = pair (87*y)) (d : pair (174*x) = pair (174*y)) :
    observe axes x = observe axes y := by
  obtain ⟨s,hs,h₁⟩ := classify hx mx
  obtain ⟨t,ht,h₂⟩ := classify hy my
  have h := same_reading hs ht h₁ h₂
  have hm : three s = three t :=
    Prod.ext ((h (1,1,0)).mp a) (Prod.ext ((h (1,0,1)).mp b) ((h (0,1,1)).mp c))
  rw [to_layout h₁,to_layout h₂,four_readings hs ht hm ((h (1,1,1)).mp d)]

#print axioms at_move
#print axioms exact_tie
#print axioms four_fixed
end FieldTarget.CylinderThesis.Ellipse.Corners.Cube
