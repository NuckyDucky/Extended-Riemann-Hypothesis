import PrimeOrbUnequalBox29

/-!
# Six smaller signed-list heights

The two tensor orientations and placement are adapted from PrimeOrbTwo29
and PrimeOrbFlags29. Four-site format from OpenAI math,
Tensor/Diagonal/PatchCrossing at
0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
-/
noncomputable section
namespace PrimeOrb.Unequal
open Finset FieldTarget FieldTarget.AxisTables FieldTarget.CylinderTest
open OAI.NumberTheory.Transcendence.Tensor.Diagonal.Crossing
open PrimeOrb.Flags FieldTarget.CylinderShop
attribute [local instance 2000] instDecidableEqFin
set_option linter.concreteInstances false
set_option maxHeartbeats 2400000
set_option maxRecDepth 7500
variable {w b h m l r : ℕ} {P Q : Type}

def Both (w m b h p q : ℕ) : Prop :=
  (b+2)*(p*m+m) ≤ b*2^w ∧ Weighted (2^w) m b h p q

theorem both_mono {p q p' q' : ℕ} (hp : p ≤ p') (hq : q ≤ q')
    (hr : Both w m b h p' q') : Both w m b h p q := by
  constructor
  · apply le_trans _ hr.1
    gcongr
  · apply lt_of_le_of_lt _ hr.2
    gcongr

theorem paired (t : Fin r → Term w) (ht : ∀ j, Binary (t j))
    (S T : Finset (Fin r)) (all : ∀ j, j ∈ S ∨ j ∈ T)
    (hw : 0 < w) (hn : 2*m ≤ 2^w) (hb : 0 < b)
    (hr : Both w m b h (ports T (fun j => (t j).u)) (ports S (fun j => (t j).v))) :
    Separates (h+b+1) t := by
  let P := Channels T (fun j => (t j).u)
  let Q := Channels S (fun j => (t j).v)
  let A : P → Form w := fun i a d =>
    top (CylinderShop.flip (t i.1)) a d i.2.1 i.2.2
  let B : P → Form w := fun i a c =>
    bottom (CylinderShop.flip (t i.1)) c a i.2.2 i.2.1
  let U : Q → Form w := fun i a u => top (t i.1) a u i.2.1 i.2.2
  have hA : ∀ i a d, |A i a d| ≤ 2^w := fun i _ _ => small_top (flip_binary (ht i.1)) _ _ _ _
  have hB : ∀ i a c, |B i a c| ≤ 2^w := fun i _ _ => small_bottom (flip_binary (ht i.1)) _ _ _ _
  have hU : ∀ i a u, |U i a u| ≤ 2^w := fun i _ _ => small_top (ht i.1) _ _ _ _
  rw [← channels,← channels] at hr
  obtain ⟨F,z,height,nz,kill,vanish⟩ := strips A B U hw hn hb hA hB hU hr.1 hr.2
  apply singleton t F z height nz
  intro j
  rcases all j with s|s
  · simp only [trace_split,mul_sum]
    rw [sum_comm]
    apply sum_eq_zero
    intro k _
    simp_rw [← mul_assoc]
    rw [← sum_mul]
    have zero := kill ⟨⟨j,s⟩,k⟩
    change (∑ p, F p * top (t j) p.1 p.2 k.1 k.2) = 0 at zero
    rw [zero,zero_mul]
  · simp_rw [← flip_eq (t j) _ _ z.1 z.2,trace_split,mul_sum]
    rw [sum_comm]
    exact sum_eq_zero fun k _ => vanish ⟨⟨j,s⟩,k⟩

theorem pad (t : Fin r → Term w) (ht : ∀ j, Binary (t j))
    (v : Fin r → ℕ) (hv : ∀ j, (t j).v ≤ v j) (hu : ∀ j, (t j).u+v j ≤ w)
    (hw : 0 < w) (hb : 0 < b) (hr : UnequalFit.Fits v w b h) : Separates (h+b+1) t := by
  obtain ⟨i,m,_,hn,hr⟩ := hr
  let S := univ.filter (fun j => v j ≤ i)
  let T := univ.filter (fun j => i < v j)
  have all (j) : j ∈ S ∨ j ∈ T := by simpa only [S,T,mem_filter,mem_univ,true_and] using le_or_gt (v j) i
  apply paired t ht S T all hw hn hb
  apply both_mono (p' := p v w i) (q' := q v i) _ _ hr
  · apply sum_le_sum
    intro j _
    exact Nat.pow_le_pow_right (by decide) (Nat.le_sub_of_add_le (hu j))
  · exact sum_le_sum fun j _ => Nat.pow_le_pow_right (by decide) (hv j)

theorem orient_choice (t : Fin r → Term w) (ht : ∀ j, Binary (t j))
    (v : Fin r → ℕ) (hv : ∀ j, (t j).v ≤ v j) (hu : ∀ j, (t j).u+v j ≤ w)
    (hw : 0 < w) (hb : 0 < b)
    (hr : UnequalFit.Fits v w b h ∨ UnequalFit.Fits (fun j => w-v j) w b h) : Separates (h+b+1) t := by
  rcases hr with hr|hr
  · exact pad t ht v hv hu hw hb hr
  · apply Rectangle.reverse_cut
    apply pad _ (fun j => CylinderShop.flip_binary (ht j)) _ _ _ hw hb hr
    · exact fun j => Nat.le_sub_of_add_le (hu j)
    · intro j
      change (t j).v+(w-v j) ≤ w
      have := hv j
      have := hu j
      omega

theorem assemble (t : Fin r → Term w) (ht : ∀ j, Binary (t j))
    (hw : 0 < w) (hb : 0 < b)
    (hr : ∀ v : Fin r → ℕ, (∀ j, v j ≤ w) →
      UnequalFit.Fits v w b h ∨ UnequalFit.Fits (fun j => w-v j) w b h) : Separates (h+b+1) t := by
  let v := fun j => (t j).v
  have low : ∀ j, v j ≤ w := fun j => (Nat.le_add_left _ _).trans (t j).width
  exact orient_choice t ht v (fun _ => le_rfl) (fun j => (t j).width) hw hb (hr v low)

theorem height37 (t : Fin r → Term w) (ht : ∀ j, Binary (t j))
    (hr : 2*r+25 ≤ 3*w) : Separates 37 t := by
  apply assemble t ht (by omega) (b := 5) (h := 31) (by decide)
  exact fun v hv => (UnequalFit.height37 v hv hr)

theorem height27 (t : Fin r → Term w) (ht : ∀ j, Binary (t j))
    (hr : 2*r+52 ≤ 3*w) : Separates 27 t := by
  apply assemble t ht (by omega) (b := 4) (h := 22) (by decide)
  exact fun v hv => (UnequalFit.height27 v hv hr)

theorem height7286 (t : Fin r → Term w) (ht : ∀ j, Binary (t j))
    (hr : 5*r+97 ≤ 8*w) : Separates 7286 t := by
  apply assemble t ht (by omega) (b := 38) (h := 7247) (by decide)
  exact fun v hv => (UnequalFit.height7286 v hv hr)

theorem height749 (t : Fin r → Term w) (ht : ∀ j, Binary (t j))
    (hr : 5*r+161 ≤ 8*w) : Separates 749 t := by
  apply assemble t ht (by omega) (b := 19) (h := 729) (by decide)
  exact fun v hv => (UnequalFit.height749 v hv hr)

theorem height65132 (t : Fin r → Term w) (ht : ∀ j, Binary (t j))
    (hr : 11*r+361 ≤ 18*w) : Separates 65132 t := by
  apply assemble t ht (by omega) (b := 96) (h := 65035) (by decide)
  exact fun v hv => (UnequalFit.height65132 v hv hr)

theorem height22775 (t : Fin r → Term w) (ht : ∀ j, Binary (t j))
    (hr : 11*r+451 ≤ 18*w) : Separates 22775 t := by
  apply assemble t ht (by omega) (b := 66) (h := 22708) (by decide)
  exact fun v hv => (UnequalFit.height22775 v hv hr)

end PrimeOrb.Unequal
end
#print axioms PrimeOrb.Unequal.height37
#print axioms PrimeOrb.Unequal.height27
#print axioms PrimeOrb.Unequal.height7286
#print axioms PrimeOrb.Unequal.height749
#print axioms PrimeOrb.Unequal.height65132
#print axioms PrimeOrb.Unequal.height22775


