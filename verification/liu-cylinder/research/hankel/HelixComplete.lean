import HelixWeave
import HelixProjection

/-!
There are no other nonzero angular positions, even when the initial
integer varies. The two equal-count examples supply all eighteen.
-/
noncomputable section
namespace FieldTarget.CylinderThesis.Ellipse.Spin.Weave
open FieldTarget.Spire

theorem strip (n : ℤ) (hn : n ≠ 0) :
    ∃ (m : ℤ) (i j : ℕ), ¬2 ∣ m ∧ ¬3 ∣ m ∧ n = 2^i*(3^j*m) := by
  by_cases h₂ : 2 ∣ n
  · obtain ⟨k,hk⟩ := h₂
    obtain ⟨m,i,j,a,b,e⟩ := strip k (by omega)
    refine ⟨m,i+1,j,a,b,?_⟩
    rw [hk,e,pow_succ',mul_assoc]
  by_cases h₃ : 3 ∣ n
  · obtain ⟨k,hk⟩ := h₃
    obtain ⟨m,i,j,a,b,e⟩ := strip k (by omega)
    refine ⟨m,i,j+1,a,b,?_⟩
    rw [hk,e,pow_succ' (3:ℤ)]
    ring
  exact ⟨n,0,0,h₂,h₃,by simp⟩
termination_by n.natAbs
decreasing_by all_goals omega

theorem origin : read 0 = 0 := by
  have h := (at_two 0).1
  simp only [mul_zero] at h
  have he : diff 0 = 0 := by omega
  apply Quaternion.ext <;> simp [read,encode,d,he]

theorem frame_shift {m : ℤ} (h₂ : ¬ 2 ∣ m) (h₃ : ¬ 3 ∣ m) (i j : ℕ) :
    let w := read (2^i*(3^j*m))
    u w = (node (i+1) (j+1)).1 * (4*(d m:ℂ)) ∧
    v w = (node (i+1) (j+1)).2 * (4*(d m:ℂ)) := by
  dsimp only [node,phase]
  rw [(phase_grid m i j).1,(phase_grid m i j).2,(first_frame h₂ h₃).1,
    (first_frame h₂ h₃).2,show i+1+2*(j+1) = i+2*j+3 by omega,
    pow_add clockwise (i+2*j) 3,
    clockwise_cube,mul_one,show i+1+(j+1) = i+j+2 by omega,pow_add clockwise (i+j) 2,clockwise_sq]
  exact ⟨rfl,by ring⟩

abbrev Index := Bool × Fin 3 × Fin 3
def address : Index → ℂ × ℂ
  | (false,i,j) => node i j
  | (true,i,j) => -node i j

theorem address_injective : Function.Injective address := by
  rintro ⟨b,i,j⟩ ⟨c,k,l⟩ h
  have ht (e : node i j = node k l) : i = k ∧ j = l := by
    obtain ⟨ha,hb⟩ := (distinct ..).mp e
    rw [Nat.mod_eq_of_lt i.isLt,Nat.mod_eq_of_lt k.isLt] at ha
    rw [Nat.mod_eq_of_lt j.isLt,Nat.mod_eq_of_lt l.isLt] at hb
    exact ⟨Fin.ext ha,Fin.ext hb⟩
  cases b <;> cases c <;> simp only [address,neg_inj] at h
  · rw [(ht h).1,(ht h).2]
  · exact (no_shared_node _ _ _ _ h).elim
  · exact (no_shared_node _ _ _ _ h.symm).elim
  · rw [(ht h).1,(ht h).2]

theorem eighteen : (Finset.univ.image address).card = 18 := by
  rw [Finset.card_image_of_injective _ address_injective,Finset.card_univ]
  simp [Index]

theorem representative (b : Bool) (i j : Fin 3) :
    address (b,i,j) = if b then sample 468 8 i j else sample 2124 16 i j := by
  cases b <;> simp only [address,Bool.false_eq_true,↓reduceIte,(samples _ _).1,(samples _ _).2]

/-- Every nonzero arithmetic observation has one of these directions
after division by a positive real number. -/
theorem complete (n : ℤ) (hn : read n ≠ 0) :
    ∃ (a : Index) (r : ℝ), 0 < r ∧
      (u (read n)/(r:ℂ),v (read n)/(r:ℂ)) = address a := by
  have h₀ : n ≠ 0 := by rintro rfl; exact hn origin
  obtain ⟨m,i,j,h₂,h₃,rfl⟩ := strip n h₀
  obtain ⟨hu,hv⟩ := frame_shift h₂ h₃ i j
  let k : Fin 3 := ⟨(i+1)%3,Nat.mod_lt _ (by decide)⟩
  let l : Fin 3 := ⟨(j+1)%3,Nat.mod_lt _ (by decide)⟩
  have he : node k l = node (i+1) (j+1) := (distinct ..).mpr (by simp [k,l])
  rcases lt_trichotomy (d m) 0 with h|h|h
  · refine ⟨(true,k,l),-4*d m,by nlinarith,?_⟩
    have hm : (d m:ℂ) ≠ 0 := by exact_mod_cast h.ne
    rw [address,he,hu,hv]
    push_cast
    apply Prod.ext <;> simp only [Prod.fst_neg,Prod.snd_neg] <;> field_simp
  · have hne := (both_ne_zero hn).1
    rw [hu,h] at hne
    simp at hne
  · refine ⟨(false,k,l),4*d m,by nlinarith,?_⟩
    have hm : (d m:ℂ) ≠ 0 := by exact_mod_cast h.ne'
    rw [address,he,hu,hv]
    push_cast
    apply Prod.ext <;> dsimp <;> field_simp

#print axioms strip
#print axioms frame_shift
#print axioms address_injective
#print axioms eighteen
#print axioms representative
#print axioms complete
end FieldTarget.CylinderThesis.Ellipse.Spin.Weave
