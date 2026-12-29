import LibrarianHelixCost29

/-! Small dual certificates. Each family charges any allowed row at most b times.
Repeated pairs are intentional and carry integer multiplicities. -/
namespace FieldTarget.CylinderThesis.Ellipse.Corners.Census.Faults29

def sample7 : Fin 2 → TestPair 1 :=
  ![⟨⟨![2],3,1,true⟩,⟨![1],3,2,false⟩,![0]⟩,
    ⟨⟨![3],1,2,true⟩,⟨![3],1,2,false⟩,![1]⟩]

set_option maxHeartbeats 3600000 in
theorem budget7 : Budget 1 2 3 1 := by
  refine ⟨sample7,by decide +kernel,?_⟩
  have ht : ∀ r0 : Fin 4, charge sample7 ![r0.val] ≤ 1 := by
    decide +kernel
  intro j hj
  have he : j = ![j 0] := by
    funext i
    fin_cases i <;> rfl
  rw [he]
  exact ht ⟨j 0,Nat.lt_succ_of_le (hj 0)⟩

theorem need7 {ps : List ℕ} (hi : independent ps) (hd : ps.length = 1)
    {q : ℕ} (hq : 7 ≤ q) {p : Fin 12 → Fin ps.length → ℕ} (h : Distance ps 6 q p) :
    ∃ l i, 4 ≤ p l i := by
  by_contra! hn
  have hb : Budget ps.length 2 3 1 := by rw [hd]; exact budget7
  have ht := cost_bound hi h (fun l i => Nat.le_of_lt_succ (hn l i)) hb
  omega

#print axioms budget7
#print axioms need7

def sample8 : Fin 5 → TestPair 1 :=
  ![⟨⟨![2],3,1,true⟩,⟨![1],3,2,false⟩,![0]⟩,
    ⟨⟨![6],1,1,true⟩,⟨![2],3,1,true⟩,![0]⟩,
    ⟨⟨![2],3,1,true⟩,⟨![1],6,1,true⟩,![0]⟩,
    ⟨⟨![3],1,2,true⟩,⟨![3],1,2,false⟩,![1]⟩,
    ⟨⟨![3],2,1,true⟩,⟨![2],1,3,false⟩,![1]⟩]

set_option maxHeartbeats 3600000 in
theorem budget8 : Budget 1 5 4 3 := by
  refine ⟨sample8,by decide +kernel,?_⟩
  have ht : ∀ r0 : Fin 5, charge sample8 ![r0.val] ≤ 3 := by
    decide +kernel
  intro j hj
  have he : j = ![j 0] := by
    funext i
    fin_cases i <;> rfl
  rw [he]
  exact ht ⟨j 0,Nat.lt_succ_of_le (hj 0)⟩

theorem need8 {ps : List ℕ} (hi : independent ps) (hd : ps.length = 1)
    {q : ℕ} (hq : 8 ≤ q) {p : Fin 12 → Fin ps.length → ℕ} (h : Distance ps 6 q p) :
    ∃ l i, 5 ≤ p l i := by
  by_contra! hn
  have hb : Budget ps.length 5 4 3 := by rw [hd]; exact budget8
  have ht := cost_bound hi h (fun l i => Nat.le_of_lt_succ (hn l i)) hb
  omega

#print axioms budget8
#print axioms need8

def sample5 : Fin 5 → TestPair 2 :=
  ![⟨⟨![1,1],3,2,false⟩,⟨![1,1],1,6,false⟩,![0,0]⟩,
    ⟨⟨![1,2],3,1,true⟩,⟨![1,1],3,2,true⟩,![0,1]⟩,
    ⟨⟨![2,1],3,1,false⟩,⟨![1,2],3,1,false⟩,![0,2]⟩,
    ⟨⟨![2,1],3,1,false⟩,⟨![1,2],3,1,false⟩,![0,2]⟩,
    ⟨⟨![2,1],3,1,true⟩,⟨![1,1],3,2,true⟩,![1,0]⟩]

set_option maxHeartbeats 3600000 in
theorem budget5 : Budget 2 5 2 2 := by
  refine ⟨sample5,by decide +kernel,?_⟩
  have ht : ∀ r0 r1 : Fin 3, charge sample5 ![r0.val,r1.val] ≤ 2 := by
    decide +kernel
  intro j hj
  have he : j = ![j 0,j 1] := by
    funext i
    fin_cases i <;> rfl
  rw [he]
  exact ht ⟨j 0,Nat.lt_succ_of_le (hj 0)⟩ ⟨j 1,Nat.lt_succ_of_le (hj 1)⟩

theorem need5 {ps : List ℕ} (hi : independent ps) (hd : ps.length = 2)
    {q : ℕ} (hq : 5 ≤ q) {p : Fin 12 → Fin ps.length → ℕ} (h : Distance ps 6 q p) :
    ∃ l i, 3 ≤ p l i := by
  by_contra! hn
  have hb : Budget ps.length 5 2 2 := by rw [hd]; exact budget5
  have ht := cost_bound hi h (fun l i => Nat.le_of_lt_succ (hn l i)) hb
  omega

#print axioms budget5
#print axioms need5

def sample4 : Fin 13 → TestPair 4 :=
  ![⟨⟨![3,2,1,1],1,1,false⟩,⟨![3,2,1,1],1,1,true⟩,![1,0,0,0]⟩,
    ⟨⟨![3,1,2,1],1,1,false⟩,⟨![3,1,2,1],1,1,true⟩,![1,0,0,0]⟩,
    ⟨⟨![3,1,1,2],1,1,false⟩,⟨![3,1,1,2],1,1,true⟩,![1,0,0,0]⟩,
    ⟨⟨![2,3,1,1],1,1,false⟩,⟨![2,3,1,1],1,1,true⟩,![0,1,0,0]⟩,
    ⟨⟨![1,3,2,1],1,1,false⟩,⟨![1,3,2,1],1,1,true⟩,![0,1,0,0]⟩,
    ⟨⟨![1,3,1,2],1,1,false⟩,⟨![1,3,1,2],1,1,true⟩,![0,1,0,0]⟩,
    ⟨⟨![2,1,3,1],1,1,false⟩,⟨![2,1,3,1],1,1,true⟩,![0,0,1,0]⟩,
    ⟨⟨![1,2,3,1],1,1,false⟩,⟨![1,2,3,1],1,1,true⟩,![0,0,1,0]⟩,
    ⟨⟨![1,1,3,2],1,1,false⟩,⟨![1,1,3,2],1,1,true⟩,![0,0,1,0]⟩,
    ⟨⟨![2,1,1,3],1,1,false⟩,⟨![2,1,1,3],1,1,true⟩,![0,0,0,1]⟩,
    ⟨⟨![1,2,1,3],1,1,false⟩,⟨![1,2,1,3],1,1,true⟩,![0,0,0,1]⟩,
    ⟨⟨![1,1,2,3],1,1,false⟩,⟨![1,1,2,3],1,1,true⟩,![0,0,0,1]⟩,
    ⟨⟨![1,1,1,1],3,2,true⟩,⟨![1,1,1,2],3,1,true⟩,![0,0,0,1]⟩]

set_option maxHeartbeats 3600000 in
theorem budget4 : Budget 4 13 2 4 := by
  refine ⟨sample4,by decide +kernel,?_⟩
  have ht : ∀ r0 r1 r2 r3 : Fin 3, charge sample4 ![r0.val,r1.val,r2.val,r3.val] ≤ 4 := by
    decide +kernel
  intro j hj
  have he : j = ![j 0,j 1,j 2,j 3] := by
    funext i
    fin_cases i <;> rfl
  rw [he]
  exact ht ⟨j 0,Nat.lt_succ_of_le (hj 0)⟩ ⟨j 1,Nat.lt_succ_of_le (hj 1)⟩ ⟨j 2,Nat.lt_succ_of_le (hj 2)⟩ ⟨j 3,Nat.lt_succ_of_le (hj 3)⟩

theorem need4 {ps : List ℕ} (hi : independent ps) (hd : ps.length = 4)
    {q : ℕ} (hq : 4 ≤ q) {p : Fin 12 → Fin ps.length → ℕ} (h : Distance ps 6 q p) :
    ∃ l i, 3 ≤ p l i := by
  by_contra! hn
  have hb : Budget ps.length 13 2 4 := by rw [hd]; exact budget4
  have ht := cost_bound hi h (fun l i => Nat.le_of_lt_succ (hn l i)) hb
  omega

#print axioms budget4
#print axioms need4

end FieldTarget.CylinderThesis.Ellipse.Corners.Census.Faults29
