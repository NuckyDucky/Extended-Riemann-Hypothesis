import PrimeOrbFibres29

/-!
Fixed-frame rank reduction. Select actual original indices using their
projected coefficients. Rational span is used only to restore vanishing.
The selection argument follows Fibres.choose_rows. The final contraction
uses the same paired-channel order as Fibres.by_rank.
-/
noncomputable section
namespace PrimeOrb.PostMask29
open PrimeOrb.Flags PrimeOrb.Fibres
open Finset FieldTarget FieldTarget.AxisTables FieldTarget.CylinderTest
open OAI.NumberTheory.Transcendence.Tensor.Diagonal.Crossing
open PrimeOrb.Ordered (Steps earlier tri card_steps twice_tri)
attribute [local instance 2000] instDecidableEqFin
set_option linter.concreteInstances false
set_option maxHeartbeats 1900000
set_option maxRecDepth 7500
variable {w b h m l r : ℕ} {P Q : Type}



variable {n : ℕ}

def rows (d : Fin m → Label w) (x : Columns w m) (U : Q → Form w) (i : Q) :
    Data w m := coeff d x (U i)

/-- The basis consists of actual original indices, possibly none. -/
theorem select_rows {I J : Type} [Fintype I] [Fintype J] (M : J → I → ℤ) :
    ∃ (K : Type) (_ : Fintype K) (a : K → J), Function.Injective a ∧
      Fintype.card K = rank M ∧ Restores M (fun k => M (a k)) := by
  classical
  let v : J → I → ℚ := fun j i => M j i
  obtain ⟨K,a,inj,sp,li⟩ := exists_linearIndependent' ℚ v
  let _ : Fintype K := Fintype.ofInjective a inj
  have card : Fintype.card K = rank M := by
    rw [← finrank_span_eq_card li,sp]
    rfl
  refine ⟨K,inferInstance,a,inj,card,?_⟩
  intro f kill j
  have zero (k : K) : ∑ i, f i * M (a k) i = 0 := kill k
  have h : v j ∈ Submodule.span ℚ (Set.range (v ∘ a)) := by
    rw [sp]
    exact Submodule.subset_span (Set.mem_range_self j)
  have hh : ∑ i, (f i : ℚ) * v j i = 0 := by
    refine Submodule.span_induction
      (p := fun x _ => ∑ i, (f i : ℚ) * x i = 0) ?_ ?_ ?_ ?_ h
    · rintro _ ⟨k,rfl⟩
      change ∑ i, (f i : ℚ) * (M (a k) i : ℚ) = 0
      exact_mod_cast zero k
    · simp
    · intro x y _ _ hx hy
      simp only [Pi.add_apply,mul_add,sum_add_distrib,hx,hy,zero_add]
    · intro c x _ hx
      simp only [Pi.smul_apply,smul_eq_mul]
      simp_rw [mul_left_comm (↑(f _) : ℚ) c]
      rw [← mul_sum,hx,mul_zero]
  dsimp only [v] at hh
  exact_mod_cast hh


theorem make [Fintype P] [Fintype Q] (A B : P → Form w) (U : Q → Form w)
    (d c : Fin m → Label w) (x : Columns w m)
    (hw : 0 < w) (hm : 0 < m) (hn : m ≤ 2^w) (hh : 0 < h)
    (hA : ∀ i a u, |A i a u| ≤ 2^w) (hB : ∀ i a u, |B i a u| ≤ 2^w)
    (hU : ∀ i a u, |U i a u| ≤ 2^w) (hx : ∀ j a, |x j a| ≤ 2^(b*w))
    (room : (h+b+5)*(rank (rows d x U)+Fintype.card P*m*(m+1)+m*m) ≤ h*(2*2^w*m)) :
    ∃ z, Good A B U d c x z h := by
  obtain ⟨K,inst,a,_,card,restore⟩ := select_rows (rows d x U)
  rw [← card] at room
  obtain ⟨z,hz⟩ := Flags.make A B (fun k => U (a k)) d c x hw hm hn hh
    hA hB (fun k => hU (a k)) hx room
  refine ⟨z,hz.bound,hz.active,?_,hz.ordY,hz.ordG,hz.cross⟩
  intro i
  rw [Flags.eval]
  refine restore z ?_ i
  intro k
  have hk := hz.kill k
  rw [Flags.eval] at hk
  exact hk

/-- Reduce A and B at the selected letters, restoring both before pairing. -/
theorem fixed [Fintype P] [Fintype Q] (A B : P → Form w) (U : Q → Form w)
    (hw : 0 < w) (hm : 0 < m) (hn : m ≤ 2^w) (hh : 0 < h)
    (hA : ∀ i a u, |A i a u| ≤ 2^w) (hB : ∀ i a u, |B i a u| ≤ 2^w)
    (hU : ∀ i a u, |U i a u| ≤ 2^w)
    (d c : Fin m → Label w) (x : Columns w m) (hd : Function.Injective d)
    (hx : Frame A d x c b)
    (ra : ∀ k, rank (atLetter A (d k)) ≤ n)
    (rb : ∀ k, rank (atLetter B (c k)) ≤ n)
    (room : (h+b+5)*(rank (rows d x U)+n*m*(m+1)+m*m) ≤ h*(2*2^w*m)) :
    ∃ (F : Pair w → ℤ) (q : Pair w), (∀ p, |F p| ≤ 2^((h+b+2)*w)) ∧ F q ≠ 0 ∧
      (∀ i, ∑ p, F p * U i p.1 p.2 = 0) ∧ Vanish A B F q := by
  obtain ⟨A',a,a'⟩ := letters A hA n
  obtain ⟨B',u,u'⟩ := letters B hB n
  obtain ⟨z,hz⟩ := PostMask29.make A' B' U d c x hw hm hn hh a u hU hx.bound
    (by simpa only [Fintype.card_fin] using room)
  have hg : Good A B U d c x z h :=
    ⟨hz.bound,hz.active,hz.kill,
      fun j k le => a' _ (ra k) (Y z j) (hz.ordY j k le),
      fun j k le => u' _ (rb k) (G z j) (hz.ordG j k le),hz.cross⟩
  obtain ⟨q,hq,hkill⟩ := chooseOutput hd hx hg
  exact ⟨mask d x z,q,bound_mask d x z hw hn hx.bound hg.bound,hq,hg.kill,hkill⟩

open FieldTarget.CylinderShop

theorem by_rank (t : Fin r → Term w) (ht : ∀ j, Binary (t j))
    (S T : Finset (Fin r)) (all : ∀ j, j ∈ S ∨ j ∈ T)
    (hw : 0 < w) (hm : 0 < m) (hn : m ≤ 2^w) (hh : 0 < h)
    (d c : Fin m → Label w) (x : Columns w m) (hd : Function.Injective d)
    (hx : Frame (left t T) d x c b)
    (ra : ∀ k, rank (atLetter (left t T) (d k)) ≤ n)
    (rb : ∀ k, rank (atLetter (right t T) (c k)) ≤ n)
    (room : (h+b+5)*(rank (rows d x (ordinary t S))+n*m*(m+1)+m*m) ≤ h*(2*2^w*m)) :
    Separates (h+b+2) t := by
  obtain ⟨F,z,height,nz,kill,vanish⟩ := fixed (left t T) (right t T) (ordinary t S)
    hw hm hn hh (fun i _ _ => small_top (flip_binary (ht i.1)) _ _ _ _)
    (fun i _ _ => small_bottom (flip_binary (ht i.1)) _ _ _ _)
    (fun i _ _ => small_top (ht i.1) _ _ _ _) d c x hd hx ra rb room
  apply Flags.singleton t F z height nz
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



#print axioms select_rows
#print axioms make
#print axioms fixed
#print axioms by_rank
end PrimeOrb.PostMask29
end
