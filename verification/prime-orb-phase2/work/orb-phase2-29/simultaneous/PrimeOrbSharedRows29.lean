import PrimeOrbPrivateTest29

/-!
# Counts of original shared inputs

Several columns may use different cuts at the same coordinate. Charge
one incidence for each nonzero reading on a shared off-diagonal input.
The main proof now uses PrivateTest.trace_flip and PrivateTest.valid.
-/
noncomputable section
namespace PrimeOrb.PrivateTest
open FieldTarget FieldTarget.CylinderTest FieldTarget.AxisTables
open OAI.NumberTheory.Transcendence.Tensor.Diagonal.Crossing
open PrimeOrb.PrivateResidue Finset
open scoped Classical
variable {w r : ℕ}

def shared (t : Fin r → Term w) (j : Fin r) : Finset (Quad w) :=
  univ.filter fun z => target z = 0 ∧ read (t j) z ≠ 0 ∧
    ∃ l, l ≠ j ∧ read (t l) z ≠ 0

def incidences (t : Fin r → Term w) := ∑ j, (shared t j).card

private def place (t : Term w) (z : Quad w) : Quad w :=
  if t.v ≤ t.u then z else ((z.1.1,z.2.2),(z.2.1,z.1.2))

private theorem place_inj (t : Term w) : Function.Injective (place t) := by
  have h : Function.Involutive (place t) := by
    intro z
    by_cases ht : t.v ≤ t.u <;> simp [place,ht]
  exact h.injective

theorem edges_le (t : Fin r → Term w) (j : Fin r) :
    edges t j ≤ (shared t j).card := by
  let P := fun z : Quad w => z.1 ≠ z.2 ∧ ¬ allowed (entries (t j)) (modulus t j) z.1 z.2
  have count : edges t j = (univ.filter P).card := by
    rw [edges,arcs_eq]
    conv_rhs => rw [card_filter,Fintype.sum_prod_type,sum_comm]
    simp only [card_filter]
  rw [count]
  apply card_le_card_of_injOn (place (t j)) _ (place_inj _).injOn
  intro z hz
  obtain ⟨off,hn⟩ := (mem_filter.mp hz).2
  let q := place (t j) z
  have tv : target q = 0 := by
    by_cases ht : (t j).v ≤ (t j).u
    · simp [q,place,ht,target,← Prod.ext_iff,off]
    · have no : ¬ (z.1.1 = z.2.1 ∧ z.2.2 = z.1.2) :=
        fun h => off (Prod.ext h.1 h.2.symm)
      simp [q,place,ht,target,no]
  have hv : entries (t j) z.1 z.2 = read (t j) q := by
    by_cases ht : (t j).v ≤ (t j).u <;> simp [entries,q,place,ht]
  unfold allowed at hn
  rw [hv] at hn
  have nz : read (t j) q ≠ 0 := fun ez => hn (by rw [ez];exact dvd_zero _)
  refine mem_filter.mpr ⟨mem_univ _,tv,nz,?_⟩
  by_contra! no
  have hp : q ∈ privateRows t j := mem_filter.mpr ⟨mem_univ _,tv,nz,no⟩
  have dvd : modulus t j ∣ (read (t j) q).natAbs := gcd_dvd hp
  have d : (modulus t j : ℤ) ∣ ((read (t j) q).natAbs : ℤ) := by exact_mod_cast dvd
  exact hn (by simpa using d)

theorem cost_le (t : Term w) : cost t ≤ 2^w := by
  cases t with
  | mk u v h _ _ _ _ _ =>
    change 2 ^ (2 * min u v) ≤ 2 ^ w
    exact Nat.pow_le_pow_right (by decide) (by omega)

theorem cost_even (t : Term w) : cost t ≤ 2^(2*(w/2)) := by
  have := capacity t
  exact Nat.pow_le_pow_right (by decide) (show 2 * min t.u t.v ≤ 2*(w/2) by omega)

theorem sparse_parity (hw : 0 < w) (t : Fin r → Term w) (ht : ∀ j, Binary (t j))
    (small : r * (2^(2*w) + incidences t) < 2^(3*w+w%2)) : Separates 4 t := by
  apply unweighted hw t ht
  have top : (∑ j, cost (t j)) ≤ r * 2^(2*(w/2)) := by
    simpa using (sum_le_sum (s := univ) fun j _ => cost_even (t j))
  have right : (∑ j, edges t j) ≤ incidences t :=
    sum_le_sum fun j _ => edges_le t j
  refine lt_of_le_of_lt (Nat.mul_le_mul top (Nat.add_le_add_left right _)) ?_
  rw [mul_comm r _,mul_assoc]
  have h := Nat.mul_lt_mul_of_pos_left small (Nat.two_pow_pos (2*(w/2)))
  simpa [bound, ← pow_add, ← pow_mul, show 2*(w/2)+(3*w+w%2)=2*w*2 by omega] using h

theorem sparse (hw : 0 < w) (t : Fin r → Term w) (ht : ∀ j, Binary (t j))
    (small : r * (2^(2*w) + incidences t) < 2^(3*w)) : Separates 4 t := by
  exact sparse_parity hw t ht (small.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))

theorem odd_full (hw : w%2 = 1) (t : Fin r → Term w) (ht : ∀ j, Binary (t j))
    (hr : r ≤ 2^w) (he : incidences t < 2^(2*w)) : Separates 4 t := by
  apply sparse_parity (by omega) t ht
  refine lt_of_le_of_lt (Nat.mul_le_mul_right _ hr) ?_
  rw [hw,show 3*w+1=w+(2*w+1) by omega,pow_add,pow_succ']
  exact Nat.mul_lt_mul_of_pos_left (by omega) (Nat.two_pow_pos _)

theorem exponential (hw : 3 ≤ w) (t : Fin r → Term w) (ht : ∀ j, Binary (t j))
    (hr : r ≤ 2^(w/2)) (he : incidences t ≤ 2^(2*w)) : Separates 4 t := by
  apply sparse (by omega) t ht
  refine lt_of_le_of_lt (Nat.mul_le_mul hr (Nat.add_le_add_left he _)) ?_
  rw [← two_mul,← pow_succ',← pow_add]
  exact Nat.pow_lt_pow_right (by decide) (by omega)

theorem coprime_private (t : Fin r → Term w) (ht : ∀ j, Binary (t j))
    (unit : ∀ j, modulus t j = 1) : Separates 2 t := by
  let a : Label w := ⟨0,Nat.two_pow_pos _⟩
  obtain ⟨f,hf,ho,he⟩ := assemble t ht (a,a) 1 (by decide) (by intro j; simp [unit])
  exact ⟨f,fun z => by simpa [bound] using hf z,ho,by simp [he]⟩

theorem tests_iff {C D : ℕ} (hw : 0 < w) (hc : 4 ≤ C) :
    Tests C D w ↔ ∀ r (t : Fin r → Term w), r ≤ 2^(w/D) →
      (∀ j, Binary (t j)) → ¬Room t → Separates C t := by
  refine ⟨fun h r t hr ht _ => h r t hr ht,fun h r t hr ht => ?_⟩
  by_cases small : Room t
  · exact larger (separate hw t ht small) hc
  · exact h r t hr ht small

end PrimeOrb.PrivateTest
end

#print axioms PrimeOrb.PrivateTest.edges_le
#print axioms PrimeOrb.PrivateTest.sparse_parity
#print axioms PrimeOrb.PrivateTest.odd_full
#print axioms PrimeOrb.PrivateTest.sparse
#print axioms PrimeOrb.PrivateTest.exponential
#print axioms PrimeOrb.PrivateTest.coprime_private
#print axioms PrimeOrb.PrivateTest.tests_iff
