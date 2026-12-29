import PrimeOrbResponseRect29

/-!
# A full-width signed example without a two-point collision

For every split of every column, the first three readings are a common
factor times AB, A, B. All remaining readings depend on the first letter.
Two labels suffice in each direction. The four chosen points lie on the
crossed diagonal. Hence the target is one on all four.
-/
noncomputable section
namespace PrimeOrb.ResponseArea.Example
open Finset FieldTarget FieldTarget.CylinderTest FieldTarget.AxisTables
open OAI.NumberTheory.Transcendence.Tensor.Diagonal.Crossing
open PrimeOrb.Triangle
open scoped Classical
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000
variable {w : ℕ}

def left (i : Fin (w+2)) (a : Label w) : ℤ :=
  if i.val = 2 then 1 else if a.val = i.val - 1 then -1 else 1

def right (i : Fin (w+2)) (b : Label w) : ℤ :=
  if i.val = 0 ∨ i.val = 2 then (if b.val = 0 then -1 else 1) else 1

variable (u v : Fin (w+2) → ℕ) (full : ∀ i, u i + v i = w)

def family (u v : Fin (w+2) → ℕ) (full : ∀ i, u i + v i = w) (i : Fin (w+2)) : Term w :=
  ⟨u i,v i,(full i).le,fun a _ _ => left i a,fun b _ _ => right i b,
    fun _ _ _ => 1,fun _ _ _ => 1,0⟩

theorem faces (i : Fin (w+2)) :
    Binary (family u v full i) ∧ (family u v full i).u + (family u v full i).v = w ∧
    (∀ a k l, |(family u v full i).t₁ a k l| = 1) ∧
    (∀ a k l, |(family u v full i).t₂ a k l| = 1) ∧
    (∀ a k l, |(family u v full i).t₃ a k l| = 1) ∧
    (∀ a k l, |(family u v full i).t₄ a k l| = 1) := by
  have h₁ (a : Label w) : |left i a| = 1 := by
    unfold left
    split_ifs <;> norm_num
  have h₂ (b : Label w) : |right i b| = 1 := by
    unfold right
    split_ifs <;> norm_num
  exact ⟨⟨fun a _ _ => (h₁ a).le,fun b _ _ => (h₂ b).le,fun _ _ _ => by change |(1:ℤ)| ≤ 1; simp,
    fun _ _ _ => by change |(1:ℤ)| ≤ 1; simp⟩,full i,fun a _ _ => h₁ a,fun b _ _ => h₂ b,
    fun _ _ _ => abs_one,fun _ _ _ => abs_one⟩

theorem value (i : Fin (w+2)) (x : Quad w) :
    read (family u v full i) x = 2^(2*w) * (left i x.1.1 * right i x.1.2) := by
  unfold CylinderTest.read Term.contract
  change (∑ _ : Label (u i), ∑ _ : Label (u i), ∑ _ : Label (v i), ∑ _ : Label (v i),
    left i x.1.1 * right i x.1.2 * 1 * 1) = _
  simp only [mul_one,sum_const,card_univ,Label,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_pow,Nat.cast_ofNat]
  have eq : (2:ℤ)^(2*w) = 2^(u i)*2^(u i)*2^(v i)*2^(v i) := by
    rw [← pow_add, ← pow_add, ← pow_add]
    congr 1
    have := full i
    omega
  rw [eq]
  ring

/-- Knowing the other readings determines the omitted one on each point.
This holds even if the two target readings are different. -/
theorem no_pair (hw : 3 ≤ w) (x y : Quad w)
    (off : ∀ i : Fin (w+2), i ≠ 0 →
      read (family u v full i) x = read (family u v full i) y) :
    read (family u v full 0) x = read (family u v full 0) y := by
  let a : Fin (w+2) := ⟨1,by omega⟩
  let b : Fin (w+2) := ⟨2,by omega⟩
  have ha := off a (by intro h; have := congrArg Fin.val h; simp [a] at this)
  have hb := off b (by intro h; have := congrArg Fin.val h; simp [b] at this)
  have nz : (2:ℤ)^(2*w) ≠ 0 := by positivity
  rw [value,value] at ha hb ⊢
  have h₁ := mul_left_cancel₀ nz ha
  have h₂ := mul_left_cancel₀ nz hb
  apply congrArg (fun z : ℤ => 2^(2*w) * z)
  apply congrArg₂ (fun m n : ℤ => m*n)
  · simpa [left,right,a] using h₁
  · simpa [left,right,b] using h₂

def diag (x y : Label w) : Quad w := ((x,y),(x,y))

theorem witness (hw : 3 ≤ w) :
    (∃ f g, masks 33 (family u v full) 0 f ∧ masks 33 (family u v full) 0 g ∧
      det (family u v full 0) f g ≠ 0 ∧
      4 * (2:ℝ)^(2*w) ≤ |area (family u v full 0) f g|) ∧
    Separates 40 (family u v full) := by
  let x : Label w := ⟨0,by positivity⟩
  let y : Label w := ⟨1,one_lt_pow₀ (by decide : 1 < (2:ℕ)) (by omega)⟩
  let d := delta (diag x x) (diag x y) (diag y x) (diag y y)
  have h₀ : d target = 0 := by simp [d,delta,diag,target]
  have off (i : Fin (w+2)) (hi : i ≠ 0) : d (read (family u v full i)) = 0 := by
    have hn : i.val ≠ 0 := fun h => hi (Fin.ext h)
    by_cases he : i.val = 2
    · simp [d,delta,diag,value,left,he]
    · simp [d,delta,diag,value,right,hn,he]
  have h : d (read (family u v full 0)) = 4 * 2^(2*w) := by
    norm_num [d,delta,diag,value,left,right,x,y]
    ring
  have ne : d (read (family u v full 0)) ≠ 0 := h.trans_ne (by positivity)
  obtain ⟨⟨f,g,hf,hg,_,_,nz,le⟩,hs⟩ := rectangle hw (family u v full)
    (fun i => (faces u v full i).1) 0 _ _ _ _ h₀ off ne
  refine ⟨⟨f,g,hf,hg,nz,?_⟩,hs⟩
  change |(d (read (family u v full 0)) : ℝ)| ≤ _ at le
  rw [h,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,Int.cast_ofNat,abs_of_nonneg (by positivity)] at le
  exact le

#print axioms faces
#print axioms no_pair
#print axioms witness
end PrimeOrb.ResponseArea.Example
end

