import PrimeOrbPencilArea29
import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# Integer direction forced by a single cylinder

The ideal of a fixed left marking's coordinates absorbs every integral
matrix output. This cancels the denominator without increasing the height.
-/
noncomputable section
namespace PrimeOrb.Pencil
open Finset FieldTarget FieldTarget.CylinderTest FieldTarget.AxisTables
open OAI.NumberTheory.Transcendence.Tensor.Diagonal.Crossing
open PrimeOrb.Triangle PrimeOrb.Rectangle PrimeOrb.ResponseArea
open scoped Classical
set_option maxHeartbeats 1700000
set_option maxRecDepth 5500
variable {w r k : ℕ}


theorem divides {I : Type} [Fintype I] (F : I → ℤ) (M : I → I → ℤ)
    (a b : ℤ) (nz : ∃ i, F i ≠ 0) (eq : ∀ q, a * (∑ i, F i * M i q) = b * F q) :
    a ∣ b := by
  let J : Ideal ℤ := Ideal.span (Set.range F)
  let d := Submodule.IsPrincipal.generator J
  have mem (q : I) : F q ∈ J := Ideal.subset_span ⟨q,rfl⟩
  have dn : d ≠ 0 := by
    obtain ⟨i,hi⟩ := nz
    have h : d ∣ F i := (Submodule.IsPrincipal.mem_iff_generator_dvd J).mp (mem i)
    intro z
    rw [z,zero_dvd_iff] at h
    exact hi h
  have prop (x : ℤ) (hx : x ∈ J) : a*d ∣ b*x := by
    change x ∈ Submodule.span ℤ (Set.range F) at hx
    induction hx using Submodule.span_induction with
    | mem x h =>
      obtain ⟨q,rfl⟩ := h
      rw [← eq]
      apply mul_dvd_mul_left
      refine (Submodule.IsPrincipal.mem_iff_generator_dvd J).mp ?_
      exact J.sum_mem (fun i _ => J.mul_mem_right _ (mem i))
    | zero => simp
    | add x y _ _ ih jh => rw [mul_add]; exact dvd_add ih jh
    | smul z x _ ih =>
      rw [smul_eq_mul,mul_left_comm]
      exact dvd_mul_of_dvd_right ih _
  obtain ⟨c,hc⟩ := prop d (Submodule.IsPrincipal.generator_mem J)
  exact ⟨c,mul_right_cancel₀ dn (by rw [hc]; ring)⟩

def Funded (t : Fin (r+1) → Term w) (p : Fin (r+1)) (k : ℕ) : Prop :=
  bill t p k ≤ (14*w)*2^(w+k)

def restrict (z : Term w) (e : Label k → Label w) (x q : Rect w k) : ℤ :=
  read z (includeRow e x, includeRow e q)

theorem strip (hw : 0 < w) (t : Fin (r+1) → Term w) (ht : ∀ i, Binary (t i))
    (p : Fin (r+1)) {e : Label k → Label w} (he : Function.Injective e)
    (pay : Funded t p k) :
    ∃ F : Rect w k → ℤ, (∃ i, F i ≠ 0) ∧ (∀ i, |F i| ≤ 2^(14*w)) ∧
    (∀ j, j ≠ p → ∀ q, ∑ i, F i * restrict (t j) e i q = 0) ∧
    ∀ q, ∃ f, Short t p f ∧ pairing f target = F q ∧
      pairing f (read (t p)) = ∑ i, F i * restrict (t p) e i q := by
  have size : Fintype.card (Rect w k) = 2^(w+k) := by simp [Rect,Label,pow_add]
  obtain ⟨F,hF,kill,nz⟩ := Rectangle.left hw e (id : Rect w k → _) Function.injective_id
    (by rw [size]; positivity) (fun i => t (p.succAbove i)) (fun _ => bits (ht _))
    (by omega : 0 < 14*w) (H := 2^(14*w)) (Nat.le_succ _) (by rw [size]; exact pay)
  have small (i : Rect w k) : |F i| ≤ 2^(14*w) := by
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using hF i
  have off (j : Fin (r+1)) (h : j ≠ p) (q : Rect w k) :
      ∑ i, F i * restrict (t j) e i q = 0 := by
    obtain ⟨l,rfl⟩ := Fin.exists_succAbove_eq h
    exact kill l q
  refine ⟨F,nz,small,off,fun q => ?_⟩
  let loc := fun i => (includeRow e i, includeRow e q)
  have inj : Function.Injective loc := fun _ _ h => includeRow_inj he (congrArg Prod.fst h)
  obtain ⟨f,hf,eq⟩ := Rectangle.place (Int.natCast_nonneg _) loc inj F hF
  refine ⟨f,⟨⟨fun x => ?_,fun j h => (eq _).trans (off j h q)⟩,?_⟩,?_,eq _⟩
  · simpa only [Nat.cast_pow,Nat.cast_ofNat] using hf x
  · unfold pairing
    rw [eq]
    apply (abs_sum_le_sum_abs ..).trans
    calc
      _ ≤ ∑ _ : Rect w k, (2:ℤ)^(14*w) * 2^(2*w) := by
        refine sum_le_sum fun i _ => ?_
        rw [abs_mul]
        exact mul_le_mul (small i) (CylinderTest.read_bound _ (ht p) _) (abs_nonneg _) (by positivity)
      _ ≤ 2^(2*w) * ((2:ℤ)^(14*w) * 2^(2*w)) := by
        rw [sum_const,card_univ,nsmul_eq_mul]
        have le := Fintype.card_le_of_injective (includeRow e) (includeRow_inj he)
        rw [card_pair] at le
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast le) (by positivity)
      _ = _ := by rw [← pow_add,← pow_add,show 2*w+(14*w+2*w) = 18*w by omega]
  · unfold pairing
    rw [eq]
    simp only [loc,target,← Prod.ext_iff,(includeRow_inj he).eq_iff,mul_ite,
      mul_one,mul_zero,sum_ite_eq',mem_univ,ite_true]

def Law (t : Fin (r+1) → Term w) (p : Fin (r+1)) (n : ℤ) : Prop :=
  ∀ f, Short t p f → pairing f (read (t p)) = n * pairing f target

theorem integer_law (hw : 0 < w) (t : Fin (r+1) → Term w) (ht : ∀ i, Binary (t i))
    (p : Fin (r+1)) {e : Label k → Label w} (he : Function.Injective e)
    (pay : Funded t p k) (flat : ¬ Turn t p) :
    ∃ n : ℤ, Law t p n ∧ ¬ Available t p 1 (-n) := by
  obtain ⟨F,⟨x,nx⟩,_,_,place⟩ := strip hw t ht p he pay
  obtain ⟨f,hf,bx,ax⟩ := place x
  let A := pairing f target
  let B := pairing f (read (t p))
  have an : A ≠ 0 := bx.trans_ne nx
  have same (g) (hg : Short t p g) :
      A * pairing g (read (t p)) = B * pairing g target := by
    rw [mul_comm A]
    by_contra ne
    exact flat (positive t p hf hg ((polarized _ _ _).mpr (sub_ne_zero.mpr ne)))
  obtain ⟨n,eq⟩ := divides F (restrict (t p) e) A B ⟨x,nx⟩ (fun q => by
    obtain ⟨g,hg,q1,q2⟩ := place q
    rw [← q2,← q1]
    exact same g hg)
  have law : Law t p n := by
    intro g hg
    apply mul_left_cancel₀ an
    rw [same g hg,eq,mul_assoc]
  refine ⟨n,law,?_⟩
  rintro ⟨l,a,ha,h⟩
  obtain ⟨g,hg,no⟩ := escape hw t ht p ha _ _ h
  rw [law g hg,one_mul,neg_mul,add_neg_cancel] at no
  exact no rfl

/-- The same integer must be an eigenvalue on every funded restriction.
The vector on each cut kills every other contraction on that cut. -/
theorem everywhere (hw : 0 < w) (t : Fin (r+1) → Term w) (ht : ∀ i, Binary (t i))
    (p : Fin (r+1)) {n : ℤ} (law : Law t p n)
    {e : Label k → Label w} (he : Function.Injective e) (pay : Funded t p k) :
    ∃ F : Rect w k → ℤ, (∃ i, F i ≠ 0) ∧ (∀ i, |F i| ≤ 2^(14*w)) ∧
    (∀ j, j ≠ p → ∀ q, ∑ i, F i * restrict (t j) e i q = 0) ∧
    (∀ q, ∑ i, F i * restrict (t p) e i q = n * F q) := by
  obtain ⟨F,nz,sm,off,place⟩ := strip hw t ht p he pay
  refine ⟨F,nz,sm,off,fun q => ?_⟩
  obtain ⟨g,hg,b,a⟩ := place q
  rw [← a,← b,law g hg]

theorem magnitude (hw : 0 < w) (t : Fin (r+1) → Term w) (ht : ∀ i, Binary (t i))
    (p : Fin (r+1)) {n : ℤ} (law : Law t p n)
    {e : Label k → Label w} (he : Function.Injective e) (pay : Funded t p k) :
    |n| ≤ 2^(3*w+k) := by
  obtain ⟨F,⟨x,nx⟩,_,_,eq⟩ := everywhere hw t ht p law he pay
  obtain ⟨q,_,largest⟩ := exists_max_image univ (fun y => |F y|) ⟨x,mem_univ _⟩
  have pos : 0 < |F q| := (abs_pos.mpr nx).trans_le (largest x (mem_univ _))
  apply le_of_mul_le_mul_right _ pos
  rw [← abs_mul,← eq]
  apply (abs_sum_le_sum_abs ..).trans
  calc
    _ ≤ ∑ _ : Rect w k, |F q| * 2^(2*w) := by
      refine sum_le_sum fun i _ => ?_
      rw [abs_mul]
      exact mul_le_mul (largest _ (mem_univ _)) (CylinderTest.read_bound _ (ht p) _) (abs_nonneg _)
        (abs_nonneg _)
    _ = _ := by
      rw [sum_const,card_univ,nsmul_eq_mul,
        show Fintype.card (Rect w k) = 2^(w+k) by simp [Rect,Label,pow_add],
        Nat.cast_pow,Nat.cast_ofNat,show 3*w+k = w+k+2*w by omega,pow_add (2:ℤ) (w+k)]
      ring

theorem obstruction (hw : 0 < w) (t : Fin (r+1) → Term w) (ht : ∀ i, Binary (t i))
    (p : Fin (r+1)) {e : Label k → Label w} (he : Function.Injective e)
    (pay : Funded t p k) (bad : ¬ Separates 33 t) :
    ∃ n : ℤ, n ≠ 0 ∧ |n| ≤ 2^(3*w+k) ∧ Law t p n ∧ ¬ Available t p 1 (-n) := by
  obtain ⟨n,law,fail⟩ := integer_law hw t ht p he pay (fun h => bad (separate33 hw t p h))
  refine ⟨n,?_,magnitude hw t ht p law he pay,law,fail⟩
  rintro rfl
  obtain ⟨f,⟨i,nz⟩,_,_,all⟩ := strip hw t ht p he pay
  obtain ⟨g,hg,h,_⟩ := all i
  apply bad
  refine larger (C := 14) ⟨g,hg.1.1,fun j => ?_,h.trans_ne nz⟩ (by decide)
  by_cases hj : j = p
  · subst j
    change pairing g _ = 0
    rw [law g hg,zero_mul]
  · exact hg.1.2 j hj

end PrimeOrb.Pencil
end
#print axioms PrimeOrb.Pencil.divides
#print axioms PrimeOrb.Pencil.integer_law
#print axioms PrimeOrb.Pencil.everywhere
#print axioms PrimeOrb.Pencil.magnitude
#print axioms PrimeOrb.Pencil.obstruction
