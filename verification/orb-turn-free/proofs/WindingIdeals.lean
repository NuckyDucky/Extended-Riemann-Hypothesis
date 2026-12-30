import Mathlib

namespace OrbWinding
open scoped Pointwise

variable {S : Type} [CommRing S]

/-- The equality is valid in any commutative ring, before passing to
the ring of integers or quotienting by units. -/
theorem principalPair {w a b p c : S}
    (hw : w^2 - w + 6 = 0)
    (hp : p = 2*a^2+a*b+3*b^2) (ho : p = 2*c+1) :
    Ideal.span {2,w} * Ideal.span {p,2*a+w*b} = Ideal.span {2*a+w*b} := by
  apply le_antisymm
  · rw [Ideal.span_mul_span, Ideal.span_le, Set.mul_subset_iff]
    intro r hr t ht
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hr ht
    change r*t ∈ Ideal.span {2*a+w*b}
    rw [Ideal.mem_span_singleton']
    rcases hr with hr|hr <;> rcases ht with ht|ht <;> subst r <;> subst t
    · refine ⟨2*a+(1-w)*b, ?_⟩
      linear_combination -b^2*hw - 2*hp
    · exact ⟨2,rfl⟩
    · refine ⟨a*w+3*b, ?_⟩
      linear_combination a*b*hw - w*hp
    · exact ⟨w,rfl⟩
  · rw [Ideal.span_singleton_le_iff_mem]
    let I : Ideal S := Ideal.span {2,w}
    let P : Ideal S := Ideal.span {p,2*a+w*b}
    have ht : (2:S) ∈ I := Ideal.subset_span (by simp)
    have hu : 2*a+w*b ∈ I := Ideal.mem_span_pair.mpr ⟨a,b,by ring⟩
    have hv : 2*a+w*b ∈ P := Ideal.subset_span (by simp)
    have hq : p ∈ P := Ideal.subset_span (by simp)
    have sub := (I*P).sub_mem (Ideal.mul_mem_mul hu hq)
      ((I*P).mul_mem_left c (Ideal.mul_mem_mul ht hv))
    convert sub using 1
    linear_combination -(2*a+w*b)*ho

theorem oddPair (w : S) (hw : w^2 - w + 6 = 0) (a b : ℤ) {p : ℕ}
    (hp : (p:ℤ) = 2*a^2+a*b+3*b^2) (ho : Odd p) :
    Ideal.span {2,w} * Ideal.span {(p:S),2*(a:S)+w*b} = Ideal.span {2*(a:S)+w*b} := by
  obtain ⟨c,hc⟩ := ho
  apply principalPair (c := (c:S)) hw
  · have h := congrArg (fun z : ℤ => (z:S)) hp
    simpa using h
  · rw [hc]
    push_cast
    ring

theorem normWitness {p : ℕ} [Fact p.Prime] (hodd : Odd p) (a b : ℤ)
    (hp : (p:ℤ) = 2*a^2+a*b+3*b^2) : (b : ZMod p) ≠ 0 := by
  intro eb
  have h : (0 : ZMod p) = 2*(a:ZMod p)^2 + a*b + 3*b^2 := by
    simpa using congrArg (fun z : ℤ => (z : ZMod p)) hp
  have h2 : (2:ZMod p) ≠ 0 := by
    have hne := (Fact.out : p.Prime).two_le
    have hp2 : 2 < p := by
      obtain ⟨m,he⟩ := hodd
      omega
    have : (2:ℕ) = (2:ZMod p).val := by
      rw [show (2:ZMod p) = ((2:ℕ) : ZMod p) by norm_num, ZMod.val_natCast,
        Nat.mod_eq_of_lt hp2]
    intro hu
    rw [hu,ZMod.val_zero] at this
    omega
  rw [eb] at h
  have ea : (a : ZMod p) = 0 := by
    simp [h2,eq_comm] at h
    exact h
  obtain ⟨u,hu⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp ea
  obtain ⟨v,hv⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd b p).mp eb
  rw [hu,hv] at hp
  have hpos : 0 < (p:ℤ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have one : (1:ℤ) = p*(2*u^2+u*v+3*v^2) := by
    apply mul_left_cancel₀ hpos.ne'
    linear_combination hp
  have dvd : (p:ℤ) ∣ 1 := ⟨_,one⟩
  have ht : (p:ℤ) ≤ 1 := Int.le_of_dvd (by decide) dvd
  exact (not_le_of_gt (Fact.out : p.Prime).one_lt) (by exact_mod_cast ht)

#print axioms principalPair
#print axioms oddPair
#print axioms normWitness

end OrbWinding
