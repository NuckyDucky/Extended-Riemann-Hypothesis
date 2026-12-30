import PrimeOrbFlagSelect29

/-!
# Two integral flags on the actual signed four-site tensors

The two-flag principle is motivated by §11.1 of Bulgaru, Rank Costs of
the Tensor Swap and Its Secant Loci (HexagonMath 2612.00814v3). Here the
two kernels have controlled integer height. The four-site format is from
OpenAI math, Tensor/Diagonal/PatchCrossing at
0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
-/
noncomputable section
namespace PrimeOrb.Flags
open Finset FieldTarget FieldTarget.AxisTables FieldTarget.CylinderTest
open OAI.NumberTheory.Transcendence.Tensor.Diagonal.Crossing
open PrimeOrb.Ordered (Steps earlier tri card_steps twice_tri)
attribute [local instance 2000] instDecidableEqFin
set_option linter.concreteInstances false
set_option maxHeartbeats 1900000
set_option maxRecDepth 7500
variable {w b h m l r : ℕ} {P Q : Type}


open FieldTarget.CylinderShop

theorem small_bottom {t : Term w} (ht : Binary t) (a u : Label w) (i j : Label t.v) :
    |bottom t a u i j| ≤ 2^w := by
  rw [bottom,Matrix.mul_apply]
  apply (abs_sum_le_sum_abs ..).trans
  calc
    _ ≤ ∑ _ : Label t.u, (1:ℤ) := by
      refine sum_le_sum fun k _ => ?_
      rw [abs_mul]
      exact (mul_le_mul (ht.2.2.2 u k i) (ht.2.2.1 a k j)
        (abs_nonneg _) zero_le_one).trans (by norm_num)
    _ = 2^t.u := by simp [Label]
    _ ≤ _ := pow_le_pow_right₀ (by decide) ((Nat.le_add_right _ _).trans t.width)

theorem singleton {C : ℕ} (t : Fin r → Term w)
    (F : Pair w → ℤ) (z : Pair w) (height : ∀ p, |F p| ≤ 2^(C*w)) (nz : F z ≠ 0)
    (kill : ∀ j, ∑ p, F p * (t j).contract p.1 p.2 z.1 z.2 = 0) : Separates C t := by
  let l (p : Pair w) : Quad w := (p,z)
  have hl : Function.Injective l := fun _ _ e => congrArg Prod.fst e
  obtain ⟨g,hg,pair⟩ := Rectangle.place (by positivity) l hl F height
  refine ⟨g,hg,fun j => (pair (read (t j))).trans (kill j),?_⟩
  rw [pair]
  have eq (p : Pair w) : target (l p) = if p = z then 1 else 0 := by
    by_cases e : p.1 = z.1 ∧ p.2 = z.2 <;> simp only [l,target,Prod.ext_iff,e,if_true,if_false]
  simpa only [eq,mul_ite,mul_zero,mul_one,sum_ite_eq',mem_univ,ite_true] using nz

abbrev Channels (S : Finset (Fin r)) (v : Fin r → ℕ) :=
  (j : ↥S) × Pair (v j.val)

def ports (S : Finset (Fin r)) (v : Fin r → ℕ) := ∑ j ∈ S, (4:ℕ)^(v j)

theorem channels (S : Finset (Fin r)) (v : Fin r → ℕ) :
    Fintype.card (Channels S v) = ports S v := by
  simp only [Channels,Fintype.card_sigma,card_pair,ports]
  rw [← sum_attach S (fun j => 4^(v j))]
  apply sum_congr
  · rfl
  · intro j _
    rw [pow_mul]
    rfl

/-- The two exact inequalities used by the two integral boxes.
The split can be chosen for the entire list after seeing all the entries. -/
def Room (w m b h p q : ℕ) : Prop :=
  (b+2)*(p*m+m) ≤ b*2^w ∧ (h+b+5)*(q+p*m*(m+1)+m*m) ≤ h*(2*2^w*m)

theorem room_mono {p q p' q' : ℕ} (hp : p ≤ p') (hq : q ≤ q')
    (hr : Room w m b h p' q') : Room w m b h p q := by
  constructor
  · apply le_trans _ hr.1
    gcongr
  · apply le_trans _ hr.2
    gcongr

theorem cuts (t : Fin r → Term w) (ht : ∀ j, Binary (t j))
    (S T : Finset (Fin r)) (all : ∀ j, j ∈ S ∨ j ∈ T)
    (hw : 0 < w) (hm : 0 < m) (hn : m ≤ 2^w) (hb : 0 < b) (hh : 0 < h)
    (hr : Room w m b h (ports T (fun j => (t j).u)) (ports S (fun j => (t j).v))) :
    Separates (h+b+2) t := by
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
  obtain ⟨F,z,height,nz,kill,vanish⟩ := two A B U hw hm hn hb hh hA hB hU hr.1 hr.2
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

end PrimeOrb.Flags
end
#print axioms PrimeOrb.Flags.small_bottom
#print axioms PrimeOrb.Flags.singleton
#print axioms PrimeOrb.Flags.cuts
