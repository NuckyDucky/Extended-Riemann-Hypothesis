import PrimeOrbFlagSplit29
import PrimeOrbUnequal29

/-!
# A periodic obstruction to two numerical strip counts

There are two columns at residues zero and one and one at residue
two, ending with two copies of each of the first two residues. At fixed
m, a threshold minimizes the leading part among arbitrary covers.
-/
namespace PrimeOrb.Periodic
open Finset PrimeOrb.Flags PrimeOrb.Unequal
set_option maxHeartbeats 2600000
set_option maxRecDepth 6700
variable {d k m i w r b h : ℕ}

def v (d : ℕ) (j : Fin (5*d+4)) := 3*j.val/5

theorem legal (j : Fin (5*d+4)) : v d j ≤ 3*d+1 := by unfold v; omega

theorem mirror (j : Fin (5*d+4)) : v d j.rev = 3*d+1-v d j := by
  unfold v
  change 3*((5*d+4)-(j.val+1))/5 = _
  omega

theorem complement (hi : i < 3*d+1) :
    p (v d) (3*d+1) i = q (v d) (3*d+1-(i+1)) := by
  let e : Equiv.Perm (Fin (5*d+4)) := ⟨Fin.rev,Fin.rev,Fin.rev_rev,Fin.rev_rev⟩
  unfold p q
  rw [sum_filter,sum_filter]
  apply Fintype.sum_equiv e
  intro j
  have eq : v d (e j) = 3*d+1-v d j := mirror j
  rw [eq]
  have hj := legal j
  split_ifs <;> first | rfl | omega

theorem row0 (h : 3*k+0 ≤ 3*d+1) : 2*4^(3*k) ≤ q (v d) (3*k+0) := by
  let z0 : Fin (5*d+4) := ⟨5*k+0,by omega⟩
  let z1 : Fin (5*d+4) := ⟨5*k+1,by omega⟩
  have e0 : v d z0 = 3*k+0 := by unfold v; dsimp [z0]; omega
  have e1 : v d z1 = 3*k+0 := by unfold v; dsimp [z1]; omega
  have n0 : z0 ∉ ({z1} : Finset (Fin (5*d+4))) := by simp [z0,z1,Fin.ext_iff] <;> omega
  let S : Finset (Fin (5*d+4)) := {z0,z1}
  have sub : S ⊆ univ.filter (fun j => v d j ≤ 3*k+0) := by
    intro j hj
    simp only [S,mem_insert,mem_singleton] at hj
    rcases hj with rfl|rfl <;> simp only [mem_filter,mem_univ,true_and,e0,e1] <;> omega
  apply le_trans _ (sum_le_sum_of_subset sub (f := fun j => (4:ℕ)^(v d j)))
  unfold S
  rw [sum_insert n0,sum_singleton,e0,e1]
  apply le_of_eq
  ring

theorem row1 (h : 3*k+1 ≤ 3*d+1) : 10*4^(3*k) ≤ q (v d) (3*k+1) := by
  let z0 : Fin (5*d+4) := ⟨5*k+0,by omega⟩
  let z1 : Fin (5*d+4) := ⟨5*k+1,by omega⟩
  let z2 : Fin (5*d+4) := ⟨5*k+2,by omega⟩
  let z3 : Fin (5*d+4) := ⟨5*k+3,by omega⟩
  have e0 : v d z0 = 3*k+0 := by unfold v; dsimp [z0]; omega
  have e1 : v d z1 = 3*k+0 := by unfold v; dsimp [z1]; omega
  have e2 : v d z2 = 3*k+1 := by unfold v; dsimp [z2]; omega
  have e3 : v d z3 = 3*k+1 := by unfold v; dsimp [z3]; omega
  have n0 : z0 ∉ ({z1,z2,z3} : Finset (Fin (5*d+4))) := by simp [z0,z1,z2,z3,Fin.ext_iff] <;> omega
  have n1 : z1 ∉ ({z2,z3} : Finset (Fin (5*d+4))) := by simp [z1,z2,z3,Fin.ext_iff] <;> omega
  have n2 : z2 ∉ ({z3} : Finset (Fin (5*d+4))) := by simp [z2,z3,Fin.ext_iff] <;> omega
  let S : Finset (Fin (5*d+4)) := {z0,z1,z2,z3}
  have sub : S ⊆ univ.filter (fun j => v d j ≤ 3*k+1) := by
    intro j hj
    simp only [S,mem_insert,mem_singleton] at hj
    rcases hj with rfl|rfl|rfl|rfl <;> simp only [mem_filter,mem_univ,true_and,e0,e1,e2,e3] <;> omega
  apply le_trans _ (sum_le_sum_of_subset sub (f := fun j => (4:ℕ)^(v d j)))
  unfold S
  rw [sum_insert n0,sum_insert n1,sum_insert n2,sum_singleton,e0,e1,e2,e3]
  simp only [pow_add,Nat.add_zero]
  apply le_of_eq
  ring

theorem row2 (h : 3*k+2 ≤ 3*d+1) : 26*4^(3*k) ≤ q (v d) (3*k+2) := by
  let z0 : Fin (5*d+4) := ⟨5*k+0,by omega⟩
  let z1 : Fin (5*d+4) := ⟨5*k+1,by omega⟩
  let z2 : Fin (5*d+4) := ⟨5*k+2,by omega⟩
  let z3 : Fin (5*d+4) := ⟨5*k+3,by omega⟩
  let z4 : Fin (5*d+4) := ⟨5*k+4,by omega⟩
  have e0 : v d z0 = 3*k+0 := by unfold v; dsimp [z0]; omega
  have e1 : v d z1 = 3*k+0 := by unfold v; dsimp [z1]; omega
  have e2 : v d z2 = 3*k+1 := by unfold v; dsimp [z2]; omega
  have e3 : v d z3 = 3*k+1 := by unfold v; dsimp [z3]; omega
  have e4 : v d z4 = 3*k+2 := by unfold v; dsimp [z4]; omega
  have n0 : z0 ∉ ({z1,z2,z3,z4} : Finset (Fin (5*d+4))) := by simp [z0,z1,z2,z3,z4,Fin.ext_iff] <;> omega
  have n1 : z1 ∉ ({z2,z3,z4} : Finset (Fin (5*d+4))) := by simp [z1,z2,z3,z4,Fin.ext_iff] <;> omega
  have n2 : z2 ∉ ({z3,z4} : Finset (Fin (5*d+4))) := by simp [z2,z3,z4,Fin.ext_iff] <;> omega
  have n3 : z3 ∉ ({z4} : Finset (Fin (5*d+4))) := by simp [z3,z4,Fin.ext_iff] <;> omega
  let S : Finset (Fin (5*d+4)) := {z0,z1,z2,z3,z4}
  have sub : S ⊆ univ.filter (fun j => v d j ≤ 3*k+2) := by
    intro j hj
    simp only [S,mem_insert,mem_singleton] at hj
    rcases hj with rfl|rfl|rfl|rfl|rfl <;> simp only [mem_filter,mem_univ,true_and,e0,e1,e2,e3,e4] <;> omega
  apply le_trans _ (sum_le_sum_of_subset sub (f := fun j => (4:ℕ)^(v d j)))
  unfold S
  rw [sum_insert n0,sum_insert n1,sum_insert n2,sum_insert n3,sum_singleton,e0,e1,e2,e3,e4]
  simp only [pow_add,Nat.add_zero]
  apply le_of_eq
  ring

theorem product (hi : i < 3*d+1) :
    4^(3*d+1) ≤ q (v d) i * p (v d) (3*d+1) i := by
  rw [complement hi]
  let j := 3*d+1-(i+1)
  let k := i/3
  let l := j/3
  have tie : i+j = 3*d := by unfold j; omega
  have left : 3*k ≤ i ∧ i ≤ 3*k+2 := by unfold k; omega
  have right : 3*l ≤ j ∧ j ≤ 3*l+2 := by unfold l; omega
  change _ ≤ q (v d) i * q (v d) j
  have cases : (i=3*k+0 ∧ j=3*l+0) ∨ (i=3*k+1 ∧ j=3*l+2) ∨
      (i=3*k+2 ∧ j=3*l+1) := by omega
  rcases cases with ⟨a,c⟩|⟨a,c⟩|⟨a,c⟩
  · rw [a,c]
    apply le_trans _ (Nat.mul_le_mul
      (row0 (k := k) (d := d) (by omega)) (row0 (k := l) (d := d) (by omega)))
    rw [show 3*d+1 = 3*k+3*l+1 by omega,pow_succ,pow_add]
    exact le_of_eq (by ring)
  · rw [a,c]
    apply le_trans _ (Nat.mul_le_mul
      (row1 (k := k) (d := d) (by omega)) (row2 (k := l) (d := d) (by omega)))
    rw [show 3*d+1 = 3*k+3*l+4 by omega,pow_add,pow_add]
    linarith only [Nat.zero_le (4^(3*k)*4^(3*l))]
  · rw [a,c]
    apply le_trans _ (Nat.mul_le_mul
      (row2 (k := k) (d := d) (by omega)) (row1 (k := l) (d := d) (by omega)))
    rw [show 3*d+1 = 3*k+3*l+4 by omega,pow_add,pow_add]
    linarith only [Nat.zero_le (4^(3*k)*4^(3*l))]

theorem gap (hi : i ≤ 3*d+1) (hn : m ≤ 2^(3*d+1)) :
    2*2^(3*d+1)*m ≤ q (v d) i + p (v d) (3*d+1) i*m^2 := by
  let N := 2^(3*d+1)
  have eq : N^2 = 4^(3*d+1) := by
    unfold N
    rw [← pow_mul,mul_comm _ 2,pow_mul] <;> rfl
  rcases hi.eq_or_lt with e|lt
  · rw [e]
    have bound : 2*N^2 ≤ q (v d) (3*d+1) := by
      rw [eq,pow_succ]
      linarith only [row1 (d := d) (k := d) le_rfl,Nat.zero_le (4^(3*d))]
    change m ≤ N at hn
    exact (show 2*N*m ≤ 2*N^2 by linarith only [Nat.mul_le_mul_left N hn]).trans
      (bound.trans (Nat.le_add_right ..))
  have hp : N^2 ≤ q (v d) i * p (v d) (3*d+1) i := by rw [eq]; exact product lt
  let P := p (v d) (3*d+1) i
  change N^2 ≤ q (v d) i * P at hp
  have pos : 0 < P := by
    by_contra! h
    rw [show P=0 by omega,mul_zero] at hp
    exact (show 0 < N^2 by unfold N; positivity).not_ge hp
  apply le_of_mul_le_mul_left _ pos
  change P * (2*N*m) ≤ P * (q (v d) i + P*m^2)
  change N^2 ≤ q (v d) i * P at hp
  have sq : 2*N*(P*m) ≤ N^2+(P*m)^2 := by
    have z : 2*(N:ℤ)*(P*m) ≤ (N:ℤ)^2+((P:ℤ)*m)^2 := by
      linarith only [sq_nonneg ((N:ℤ)-P*m)]
    exact_mod_cast z
  linarith only [sq,hp]

/-- A threshold minimizes the leading count over all covers, including overlaps. -/
theorem choose (u : Fin r → ℕ) (hu : ∀ j, u j ≤ w)
    (S T : Finset (Fin r)) (all : ∀ j, j ∈ S ∨ j ∈ T) (hm : 0 < m) :
    ∃ i ≤ w, q u i + p u w i*m^2 ≤ (∑ j ∈ S, 4^(u j)) +
      (∑ j ∈ T, 4^(w-u j))*m^2 := by
  let R := (range (w+1)).filter (fun a => 4^a ≤ 4^(w-a)*m^2)
  have start : 0 ∈ R := by
    rw [mem_filter,mem_range,pow_zero]
    exact ⟨by omega,show 0 < _ by positivity⟩
  obtain ⟨i,hi,max⟩ := exists_max_image R id ⟨0,start⟩
  obtain ⟨iw,good⟩ := mem_filter.mp hi
  have hw : i ≤ w := Nat.le_of_lt_succ (mem_range.mp iw)
  refine ⟨i,hw,?_⟩
  unfold q p
  classical
  have idS : univ.filter (fun j => j ∈ S) = S := by ext; simp
  have idT : univ.filter (fun j => j ∈ T) = T := by ext; simp
  conv => rhs; rw [← idS,← idT]
  simp only [sum_filter,sum_mul,← sum_add_distrib]
  apply sum_le_sum
  intro j _
  have sj := all j
  have low (l : u j ≤ i) : 4^(u j) ≤ 4^(w-u j)*m^2 :=
    (Nat.pow_le_pow_right (by decide) l).trans (good.trans (Nat.mul_le_mul_right _
      (Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_left l w))))
  have high (l : i < u j) : 4^(w-u j)*m^2 ≤ 4^(u j) := by
    by_contra! h
    have mem : u j ∈ R := mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (hu j)),h.le⟩
    exact l.not_ge (max _ mem)
  rcases le_or_gt (u j) i with l|l
  · specialize low l
    rcases sj with hs | ht <;> split_ifs <;> (try simp only [zero_mul]) <;>
      first | contradiction | omega
  · specialize high l
    rcases sj with hs | ht <;> split_ifs <;> (try simp only [zero_mul]) <;>
      first | contradiction | omega

theorem all_covers (S T : Finset (Fin (5*d+4))) (all : ∀ j, j ∈ S ∨ j ∈ T)
    (hm : 0 < m) (hn : m ≤ 2^(3*d+1)) :
    2*2^(3*d+1)*m ≤ (∑ j ∈ S, 4^(v d j)) + (∑ j ∈ T, 4^(3*d+1-v d j))*m^2 := by
  obtain ⟨i,hi,le⟩ := choose (v d) legal S T all hm
  exact (gap hi hn).trans le

theorem obstruction (S T : Finset (Fin (5*d+4))) (all : ∀ j, j ∈ S ∨ j ∈ T)
    (hm : 0 < m) (hn : m ≤ 2^(3*d+1)) (b h : ℕ) :
    let N := 2^(3*d+1)
    let P := ∑ j ∈ T, 4^(3*d+1-v d j)
    let Q := ∑ j ∈ S, 4^(v d j)
    ¬ Standard N m b h P Q ∧ ¬ Weighted N m b h P Q := by
  let N := 2^(3*d+1)
  let P := ∑ j ∈ T, (4:ℕ)^(3*d+1-v d j)
  let Q := ∑ j ∈ S, (4:ℕ)^(v d j)
  have floor : 2*N*m ≤ Q + P*m^2 := all_covers S T all hm hn
  have pos : 0 < N*m := Nat.mul_pos (by unfold N; positivity) hm
  change ¬ Standard N m b h P Q ∧ ¬ Weighted N m b h P Q
  constructor
  · intro e
    unfold Standard at e
    linarith only [e,Nat.mul_le_mul_left (h+b+5) floor,pos,Nat.zero_le (b*N*m),
      Nat.zero_le ((h+b+5)*P*m),Nat.zero_le ((h+b+5)*m*m)]
  · intro e
    unfold Weighted at e
    linarith only [e,Nat.mul_le_mul_left (2*h+b+5) floor,pos,
      Nat.zero_le ((b+3)*Q),Nat.zero_le ((2*h+b+5)*P*m),Nat.zero_le (h*m*m)]

end PrimeOrb.Periodic
#print axioms PrimeOrb.Periodic.legal
#print axioms PrimeOrb.Periodic.mirror
#print axioms PrimeOrb.Periodic.product
#print axioms PrimeOrb.Periodic.choose
#print axioms PrimeOrb.Periodic.all_covers
#print axioms PrimeOrb.Periodic.obstruction
