import PrimeOrbBalance29
import PrimeOrbFans29
import OrbDegree29

/-!
# Balanced projections of one support

The matrices need not have the same entries or even the same field.
Their nonzero entries are two projections of one finite set of words.
Both low ranks together force the alphabet size to be square.
-/
noncomputable section
namespace PrimeOrb.SquareDegree
open Finset Fans Degree29
open scoped Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
variable {I J X F L : Type} [Fintype I] [Fintype J] [Fintype X] [Field F] [Fintype L]

theorem fibre (u : X → I) (v : X → J) (P : I → J → Prop)
    (inj : Function.Injective fun x => (u x,v x))
    (hit : ∀ i j, P i j ↔ ∃ x, u x = i ∧ v x = j) (x : X) :
    (univ.filter fun y => u y = u x).card = (univ.filter (P (u x))).card := by
  refine card_bij (fun y _ => v y) ?_ ?_ ?_
  · intro y hy
    exact mem_filter.mpr ⟨mem_univ _, (hit _ _).mpr ⟨y,(mem_filter.mp hy).2,rfl⟩⟩
  · intro y hy z hz eq
    exact inj (Prod.ext ((mem_filter.mp hy).2.trans (mem_filter.mp hz).2.symm) eq)
  · intro j hj
    obtain ⟨y,hy,he⟩ := (hit _ _).mp (mem_filter.mp hj).2
    exact ⟨y,mem_filter.mpr ⟨mem_univ _,hy⟩,he⟩

theorem project (M : Matrix I J F) (u : X → I) (v : X → J)
    (inj : Function.Injective fun x => (u x,v x))
    (hit : ∀ i j, M i j ≠ 0 ↔ ∃ x, u x = i ∧ v x = j) :
    ∑ x, 1 / (((univ.filter fun y => u y = u x).card : ℚ) *
      ((univ.filter fun y => v y = v x).card : ℚ)) ≤ (M.rank : ℚ) := by
  have left (x : X) : (univ.filter fun y => u y = u x).card = r M (u x) := by
    rw [fibre u v (fun i j => M i j ≠ 0) inj hit x, r]
    exact congrArg Finset.card (by ext j; simp)
  have right (x : X) : (univ.filter fun y => v y = v x).card = c M (v x) := by
    have inj' : Function.Injective (fun y => (v y, u y)) := (Equiv.prodComm I J).injective.comp inj
    have hit' (j : J) (i : I) : M i j ≠ 0 ↔ ∃ y, v y = j ∧ u y = i := by
      simpa only [and_comm] using hit i j
    rw [fibre v u (fun j i => M i j ≠ 0) inj' hit' x, c]
    exact congrArg Finset.card (by ext i; simp)
  simp_rw [left,right]
  refine le_of_eq_of_le ?_ (degree_bound M)
  rw [← Fintype.sum_prod_type']
  refine Fintype.sum_of_injective _ inj _ _ (fun z hz => ?_) (fun x => ?_)
  · apply ite_eq_right
    intro he
    obtain ⟨x,a,b⟩ := (hit _ _).mp he
    exact hz ⟨x,Prod.ext a b⟩
  · exact (ite_eq_left ((hit _ _).mpr ⟨x,rfl,rfl⟩)).symm

def mult (u v : X → L) (x : X) : ℚ := degree u v x

def joint (p q : X → L) := Function.Bijective (fun x => (p x,q x))

omit [Fintype X] [Fintype L] in
theorem joint.swap {p q : X → L} (h : joint p q) : joint q p :=
  (Equiv.prodComm L L).bijective.comp h

theorem cap {p q r s : X → L} (a : joint p q) (b : joint r s) :
    ∑ x, mult p r x * mult p s x ≤ (Fintype.card L : ℚ)^3 := by
  have h : ∑ x, degree p r x * degree p s x ≤ (Fintype.card L)^3 :=
    fan (Equiv.ofBijective _ a) (Equiv.ofBijective _ b)
  unfold mult
  exact_mod_cast h

theorem harmonic {p q r s : X → L} (a : joint p q)
    (M : Matrix (L × L) (L × L) F)
    (hit : ∀ i j, M i j ≠ 0 ↔ ∃ x, (p x,r x) = i ∧ (q x,s x) = j)
    (low : M.rank ≤ Fintype.card L) :
    ∑ x, 1 / (mult p r x * mult q s x) ≤ (Fintype.card L : ℚ) := by
  have inj : Function.Injective fun x => ((p x,r x),(q x,s x)) := by
    intro x y he
    exact a.1 (Prod.ext (congrArg (fun z => z.1.1) he) (congrArg (fun z => z.2.1) he))
  refine le_of_eq_of_le ?_ ((project M (fun x => (p x,r x)) (fun x => (q x,s x)) inj hit).trans
    (show (M.rank : ℚ) ≤ (Fintype.card L : ℚ) by exact_mod_cast low))
  refine sum_congr rfl fun x _ => ?_
  unfold mult degree
  congr 4 <;> first | rfl | (ext y; simp) | exact Subsingleton.elim _ _

omit [Fintype L] in
theorem swap (p q : X → L) : mult p q = mult q p := by
  funext x
  unfold mult
  rw [degree_swap]

theorem square {G : Type} [Field G] {p q r s : X → L} (a : joint p q) (b : joint r s)
    (M : Matrix (L × L) (L × L) F) (N : Matrix (L × L) (L × L) G)
    (hit : ∀ i j, M i j ≠ 0 ↔ ∃ x, (p x,r x) = i ∧ (q x,s x) = j)
    (hit' : ∀ i j, N i j ≠ 0 ↔ ∃ x, (p x,s x) = i ∧ (q x,r x) = j)
    (low : M.rank ≤ Fintype.card L) (low' : N.rank ≤ Fintype.card L) :
    ∀ x, (degree p r x)^2 = Fintype.card L := by
  intro x
  have nn : 0 < (Fintype.card L : ℚ) := by
    have := Fintype.card_pos_iff.mpr (show Nonempty L from ⟨p x⟩)
    positivity
  have card : (Fintype.card X : ℚ) = (Fintype.card L : ℚ)^2 := by
    rw [Fintype.card_congr (Equiv.ofBijective _ a),Fintype.card_prod,Nat.cast_mul,sq]
  have pos (u v : X → L) (y : X) : 0 < mult u v y := by
    unfold mult
    exact_mod_cast degree_pos u v y
  have ad := cap b a
  rw [swap r p,swap r q] at ad
  have bc := cap b.swap a.swap
  rw [swap s q,swap s p] at bc
  have h := Balance.rigid nn card _ _ _ _ (pos p r) (pos q s) (pos p s) (pos q r)
    (harmonic a M hit low) (harmonic a N hit' low') (cap a b)
    (cap a.swap b.swap) ad bc x
  unfold mult at h
  exact_mod_cast h

end PrimeOrb.SquareDegree
end

#print axioms PrimeOrb.SquareDegree.project
#print axioms PrimeOrb.SquareDegree.harmonic
#print axioms PrimeOrb.SquareDegree.square
