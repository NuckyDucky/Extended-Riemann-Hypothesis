import CylinderWire
import Mathlib.Tactic

/- Exact prices of equality with integer polynomial processing.
The two inputs may vary independently throughout the alphabet. -/
noncomputable section
namespace CylinderBand.TracePrice29
open Twelve Finset
open scoped Classical
variable {I J K L : Type*} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

def Expansion (m : I → J → ℝ) (f : I → ℝ) :=
  ∃ a : J → ℤ, ∀ x, f x = ∑ j, (a j : ℝ) * m x j

def Closed (m : I → J → ℝ) :=
  ∀ j k, Expansion m (fun x => m x j * m x k)

def tensor (m : I → J → ℝ) (n : K → L → ℝ) (x : I × K) (j : J × L) :=
  m x.1 j.1 * n x.2 j.2

def writer (m : I → J → ℝ) (x : K → I) (j : K → J) := ∏ i, m (x i) (j i)

theorem product_sum {ι κ : Type*} [Fintype ι] [Fintype κ]
    (a c : ι → ℝ) (b d : κ → ℝ) :
    (∑ i, a i * c i) * (∑ j, b j * d j) =
    ∑ p : ι × κ, (a p.1 * b p.2) * (c p.1 * d p.2) := by
  rw [Fintype.sum_prod_type,Finset.sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  exact sum_congr rfl fun j _ => by ring

theorem tensor_closed {m : I → J → ℝ} {n : K → L → ℝ}
    (hm : Closed m) (hn : Closed n) : Closed (tensor m n) := by
  intro j k
  obtain ⟨a,ha⟩ := hm j.1 k.1
  obtain ⟨b,hb⟩ := hn j.2 k.2
  refine ⟨fun i => a i.1 * b i.2,fun x => ?_⟩
  simp only [tensor,Int.cast_mul]
  dsimp only at ha hb
  rw [mul_mul_mul_comm,ha,hb,product_sum]

theorem writer_closed [DecidableEq K] {m : I → J → ℝ} (hm : Closed m) :
    Closed (writer (K := K) m) := by
  intro j k
  choose a ha using (fun i => hm (j i) (k i))
  refine ⟨fun b => ∏ i, a i (b i),fun x => ?_⟩
  simp only [writer,Int.cast_prod,← Finset.prod_mul_distrib,ha]
  exact Fintype.prod_sum (fun i b => (a i b : ℝ) * m (x i) b)

theorem sum_mem {m : I → J → ℝ} (f : K → I → ℝ)
    (h : ∀ i, Expansion m (f i)) : Expansion m (fun x => ∑ i, f i x) := by
  choose a ha using h
  refine ⟨fun j => ∑ i, a i j,fun x => ?_⟩
  simp only [Int.cast_sum,Finset.sum_mul,ha]
  exact Finset.sum_comm

theorem scale_mem {m : I → J → ℝ} {f : I → ℝ}
    (h : Expansion m f) (k : ℤ) : Expansion m (fun x => (k:ℝ) * f x) := by
  obtain ⟨a,ha⟩ := h
  refine ⟨fun j => k * a j,fun x => ?_⟩
  simp only [ha,Finset.mul_sum,Int.cast_mul,mul_assoc]

theorem mul_mem {m : I → J → ℝ} (hm : Closed m) {f g : I → ℝ}
    (hf : Expansion m f) (hg : Expansion m g) :
    Expansion m (fun x => f x * g x) := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := hg
  have eq : (fun x => f x * g x) =
      (fun x => ∑ p : J × J, ((a p.1 * b p.2 : ℤ) : ℝ) * (m x p.1 * m x p.2)) := by
    funext x
    simp only [ha,hb,Int.cast_mul,product_sum]
  rw [eq]
  exact sum_mem (fun p : J × J => fun x =>
    ((a p.1 * b p.2 : ℤ) : ℝ) * (m x p.1 * m x p.2))
    (fun p => scale_mem (hm p.1 p.2) (a p.1 * b p.2))

inductive Read (m : I → J → ℝ) : (I → ℝ) → Prop where
  | scalar (a : ℤ) : Read m (fun _ => a)
  | coord (j : J) : Read m (fun x => m x j)
  | add {f g} : Read m f → Read m g → Read m (fun x => f x + g x)
  | mul {f g} : Read m f → Read m g → Read m (fun x => f x * g x)

theorem reduce {m : I → J → ℝ} (hm : Closed m) (j₀ : J) (h₀ : ∀ x, m x j₀ = 1)
    {f : I → ℝ} (hf : Read m f) : Expansion m f := by
  classical
  induction hf with
  | scalar a => exact ⟨fun j => if j = j₀ then a else 0,fun x => by simp [h₀]⟩
  | coord k => exact ⟨fun j => if j = k then 1 else 0,fun x => by simp⟩
  | add _ _ h g =>
    obtain ⟨a,ha⟩ := h
    obtain ⟨b,hb⟩ := g
    exact ⟨fun j => a j + b j,fun x => by
      simp only [ha,hb,Int.cast_add,add_mul,Finset.sum_add_distrib]⟩
  | mul _ _ h g => exact mul_mem hm h g

def Probe (m : I → J → ℝ) (u : I → ℝ) (a : J → ℤ) :=
  ∀ j, ∑ x, u x * m x j = (a j : ℝ)

theorem tensor_probe {m : I → J → ℝ} {n : K → L → ℝ}
    {u : I → ℝ} {v : K → ℝ} {a : J → ℤ} {b : L → ℤ}
    (h : Probe m u a) (g : Probe n v b) :
    Probe (tensor m n) (fun p => u p.1 * v p.2) (fun p => a p.1 * b p.2) := by
  intro j
  simpa only [tensor,Int.cast_mul,h j.1,g j.2] using
    (product_sum u (fun i => m i j.1) v (fun i => n i j.2)).symm

theorem writer_probe [DecidableEq K] {m : I → J → ℝ} {u : I → ℝ} {a : J → ℤ}
    (h : Probe m u a) :
    Probe (writer (K := K) m) (fun p => ∏ i, u (p i)) (fun p => ∏ i, a (p i)) := by
  intro j
  simp only [writer,← Finset.prod_mul_distrib,Int.cast_prod]
  rw [← Fintype.prod_sum (fun i x => u x * m x (j i))]
  simp only [h _]

theorem extractor {m : I → J → ℝ} {u : I → ℝ} {a : J → ℤ}
    (h : Probe m u a) {f : I → ℝ} (hf : Expansion m f) :
    ∃ z : ℤ, ∑ x, u x * f x = (z:ℝ) := by
  obtain ⟨b,hb⟩ := hf
  refine ⟨∑ j, b j * a j,?_⟩
  simp only [hb,Finset.mul_sum,Int.cast_sum,Int.cast_mul]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [← h j,Finset.mul_sum]
  exact sum_congr rfl fun i _ => by ring

def Test (m : I → J → ℝ) (D : ℤ) :=
  ∃ (u v : I → ℝ) (a b : J → ℤ), Probe m u a ∧ Probe m v b ∧
    (D:ℝ) * (∑ x, u x * v x) = 1

theorem tensor_test {m : I → J → ℝ} {n : K → L → ℝ} {D E : ℤ}
    (h : Test m D) (g : Test n E) : Test (tensor m n) (D*E) := by
  obtain ⟨u,v,a,b,hu,hv,he⟩ := h
  obtain ⟨w,z,c,d,hw,hz,hf⟩ := g
  refine ⟨_,_,_,_,tensor_probe hu hw,tensor_probe hv hz,?_⟩
  rw [← product_sum u v w z,Int.cast_mul,mul_mul_mul_comm,he,hf,one_mul]

theorem writer_test [DecidableEq K] {m : I → J → ℝ} {D : ℤ} (h : Test m D) :
    Test (writer (K := K) m) (D^Fintype.card K) := by
  obtain ⟨u,v,a,b,hu,hv,he⟩ := h
  refine ⟨_,_,_,_,writer_probe hu,writer_probe hv,?_⟩
  simp only [← Finset.prod_mul_distrib,Int.cast_pow]
  rw [← Fintype.prod_sum (fun _ : K => fun x => u x * v x)]
  simp only [Finset.prod_const,Finset.card_univ,← mul_pow,he,one_pow]

variable [DecidableEq I]

theorem necessary {m : I → J → ℝ} {D : ℤ}
    (h : Test m D) (hm : Closed m) (j₀ : J) (h₀ : ∀ x, m x j₀ = 1) (c : ℤ)
    (hr : Read (tensor m m) (fun p => if p.1 = p.2 then (c:ℝ) else 0)) :
    D ∣ c := by
  obtain ⟨u,v,a,b,hu,hv,he⟩ := h
  have hx := reduce (tensor_closed hm hm) (j₀,j₀) (by simp [tensor,h₀]) hr
  obtain ⟨z,hz⟩ := extractor (tensor_probe hu hv) hx
  have hz' : (∑ x, u x * v x) * c = (z:ℝ) := by
    simpa [Fintype.sum_prod_type,Finset.sum_mul] using hz
  refine ⟨z,?_⟩
  have eq : (c:ℝ) = (D:ℝ)*z := by rw [← hz',← mul_assoc,he,one_mul]
  exact_mod_cast eq

def Attain (m : I → J → ℝ) (D : ℤ) :=
  Expansion (tensor m m) (fun p => if p.1 = p.2 then (D:ℝ) else 0)

theorem tensor_attain [DecidableEq K] {m : I → J → ℝ} {n : K → L → ℝ} {D E : ℤ}
    (h : Attain m D) (g : Attain n E) : Attain (tensor m n) (D*E) := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := g
  refine ⟨fun p => a (p.1.1,p.2.1) * b (p.1.2,p.2.2),fun p => ?_⟩
  obtain ⟨⟨x,y⟩,⟨z,w⟩⟩ := p
  have step : (if (x,y) = (z,w) then ((D*E:ℤ):ℝ) else 0) =
      (if x = z then (D:ℝ) else 0) * (if y = w then (E:ℝ) else 0) := by
    by_cases h₁ : x = z <;> by_cases h₂ : y = w <;> simp [h₁,h₂]
  have hax : (if x = z then (D:ℝ) else 0) = ∑ j, (a j:ℝ)*tensor m m (x,z) j := ha (x,z)
  have hby : (if y = w then (E:ℝ) else 0) = ∑ j, (b j:ℝ)*tensor n n (y,w) j := hb (y,w)
  dsimp only
  rw [step,hax,hby,product_sum]
  let e : ((J × J) × L × L) ≃ ((J × L) × J × L) :=
    ⟨fun i => ((i.1.1,i.2.1),(i.1.2,i.2.2)),
     fun i => ((i.1.1,i.2.1),(i.1.2,i.2.2)),fun _ => rfl,fun _ => rfl⟩
  refine Fintype.sum_equiv e _ _ fun i => ?_
  simp only [tensor,e,Equiv.coe_fn_mk,Int.cast_mul]
  ring

theorem writer_attain [DecidableEq K] {m : I → J → ℝ} {D : ℤ} (h : Attain m D) :
    Attain (writer (K := K) m) (D^Fintype.card K) := by
  obtain ⟨a,ha⟩ := h
  refine ⟨fun p => ∏ i, a (p.1 i,p.2 i),fun p => ?_⟩
  obtain ⟨x,y⟩ := p
  have step : (if x = y then ((D^Fintype.card K:ℤ):ℝ) else 0) =
      ∏ i, if x i = y i then (D:ℝ) else 0 := by
    by_cases h : x = y
    · simp [h]
    rw [if_neg h]
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)).symm
  dsimp only
  rw [step]
  have hl : ∀ i, (if x i = y i then (D:ℝ) else 0) =
      ∑ j, (a j:ℝ)*tensor m m (x i,y i) j := fun i => ha (x i,y i)
  simp_rw [hl]
  rw [Fintype.prod_sum]
  let e : (K → J × J) ≃ ((K → J) × (K → J)) :=
    ⟨fun i => (fun k => (i k).1,fun k => (i k).2),
     fun i k => (i.1 k,i.2 k),fun _ => rfl,fun _ => rfl⟩
  refine Fintype.sum_equiv e _ _ fun i => ?_
  simp only [tensor,writer,e,Equiv.coe_fn_mk,Int.cast_prod,Finset.prod_mul_distrib]

theorem q_closed : Closed Q := by
  let c : Fin 4 → Fin 4 → Fin 4 :=
    ![![0,1,2,3],![1,0,3,2],![2,3,0,1],![3,2,1,0]]
  intro j k
  refine ⟨fun i => if i = c j k then
      (if j = 0 ∨ k = 0 ∨ j = k then 1 else -1) else 0,?_⟩
  intro x
  simp only [apply_ite Int.cast,Int.cast_zero,ite_mul,zero_mul,Finset.sum_ite_eq',
    Finset.mem_univ,if_true]
  fin_cases j <;> fin_cases k <;> fin_cases x <;> norm_num [Q,c]

theorem a_closed : Closed A := by
  let c : Fin 3 → Fin 3 → Fin 3 :=
    ![![0,1,2],![1,0,2],![2,2,0]]
  intro j k
  refine ⟨fun i => if j = 2 ∧ k = 2 then ![1,1,-1] i else
    if i = c j k then 1 else 0,fun x => ?_⟩
  fin_cases j <;> fin_cases k <;> fin_cases x <;>
    norm_num [A,c,Fin.sum_univ_succ]

theorem q_test : Test Q 4 := by
  let u : Fin 4 → ℝ := fun _ => 1/4
  let a : Fin 4 → ℤ := ![1,0,0,0]
  have h : Probe Q u a := by
    intro j
    fin_cases j <;> norm_num [Q,a,u,Fin.sum_univ_succ]
  exact ⟨u,u,a,a,h,h,by norm_num [u,Fin.sum_univ_succ]⟩

theorem a_test : Test A 18 := by
  refine ⟨![1/6,3/6,2/6],![-2/6,0,2/6],![1,0,0],![0,0,1],?_,?_,?_⟩
  · intro j
    fin_cases j <;> norm_num [A,Fin.sum_univ_succ]
  · intro j
    fin_cases j <;> norm_num [A,Fin.sum_univ_succ]
  · norm_num [Fin.sum_univ_succ]

theorem q_attain : Attain Q 4 := by
  refine ⟨fun p => if p.1 = p.2 then 1 else 0,fun p => ?_⟩
  obtain ⟨x,y⟩ := p
  have h := congrArg (fun T : Matrix (Fin 4) (Fin 4) ℝ => T x y) q_gram
  simpa [Fintype.sum_prod_type,tensor,Matrix.mul_apply,Matrix.diagonal] using h.symm

theorem a_attain : Attain A 18 := by
  let B : Matrix (Fin 3) (Fin 3) ℤ := !![7,-2,1; -2,7,1; 1,1,4]
  refine ⟨fun p => B p.1 p.2,fun p => ?_⟩
  obtain ⟨x,y⟩ := p
  fin_cases x <;> fin_cases y <;>
    norm_num [tensor,A,B,Fintype.sum_prod_type,Fin.sum_univ_succ]

theorem raw_closed : Closed M := tensor_closed q_closed a_closed
theorem raw_test : Test M 72 := by
  rw [show (72:ℤ) = 4*18 by decide]
  exact tensor_test q_test a_test
theorem raw_attain : Attain M 72 := by
  rw [show (72:ℤ) = 4*18 by decide]
  exact tensor_attain q_attain a_attain

open FieldTarget.CylinderWire

theorem full_lower (w : ℕ) (c : ℤ)
    (h : Read (tensor (row (w := w)) row) (fun p => if p.1 = p.2 then (c:ℝ) else 0)) :
    (72:ℤ)^w ∣ c := by
  have h₀ (x : Idx) : M x (0,0) = 1 := by
    obtain ⟨i,j⟩ := x
    fin_cases i <;> fin_cases j <;> norm_num [M,Matrix.kroneckerMap_apply,Q,A]
  have t := writer_test (K := Fin w) raw_test
  rw [Fintype.card_fin] at t
  exact necessary t (writer_closed raw_closed) (fun _ => (0,0))
    (fun x => by simp [writer,h₀]) c h

theorem full_upper (w : ℕ) : Attain (row (w := w)) ((72:ℤ)^w) := by
  have t := writer_attain (K := Fin w) raw_attain
  rw [Fintype.card_fin] at t
  exact t

#print axioms raw_closed
#print axioms raw_test
#print axioms raw_attain
#print axioms full_lower
#print axioms full_upper
end CylinderBand.TracePrice29

namespace CylinderBand.TracePrice29
open Twelve Finset FieldTarget.CylinderWire

def pairSign (x : Fin 2) (j : Idx) : ℝ := M ((x.castLE (by decide)),2) j

theorem pair_value (x : Fin 2) (j : Idx) : pairSign x j = 1 ∨ pairSign x j = -1 := by
  obtain ⟨r,h⟩ := j
  fin_cases x <;> fin_cases r <;> fin_cases h <;>
    norm_num [pairSign,M,Matrix.kroneckerMap_apply,A,Q,Fin.castLE]

theorem pair_zero (x : Fin 2) : pairSign x (0,0) = 1 := by
  fin_cases x <;> norm_num [pairSign,M,Matrix.kroneckerMap_apply,A,Q,Fin.castLE]

theorem pair_one (x : Fin 2) : pairSign x (1,0) = if x = 0 then 1 else -1 := by
  fin_cases x <;> norm_num [pairSign,M,Matrix.kroneckerMap_apply,A,Q,Fin.castLE]

theorem pair_closed : Closed pairSign := by
  intro i j
  have hp (x : Fin 2) :
      pairSign x i * pairSign x j = 1 ∨ pairSign x i * pairSign x j = -1 := by
    rcases pair_value x i with hi|hi <;> rcases pair_value x j with hj|hj <;> simp [hi,hj]
  have hc (k : Idx) (b : ℤ)
      (h : ∀ x, pairSign x i * pairSign x j = (b:ℝ) * pairSign x k) :
      Expansion pairSign (fun x => pairSign x i * pairSign x j) :=
    ⟨fun t => if t = k then b else 0,fun x => by simp [h]⟩
  rcases hp 0 with h|h <;> rcases hp 1 with g|g
  · apply hc (0,0) 1
    intro x
    fin_cases x <;> norm_num [pair_zero,h,g]
  · apply hc (1,0) 1
    intro x
    fin_cases x <;> norm_num [pair_one,h,g]
  · apply hc (1,0) (-1)
    intro x
    fin_cases x <;> norm_num [pair_one,h,g]
  · apply hc (0,0) (-1)
    intro x
    fin_cases x <;> norm_num [pair_zero,h,g]

theorem pair_test : Test pairSign 2 := by
  let a : Idx → ℤ := fun p => ![1,0,1,0] p.1
  let u : Fin 2 → ℝ := fun _ => 1/2
  have h : Probe pairSign u a := by
    rintro ⟨r,j⟩
    fin_cases r <;> fin_cases j <;>
      norm_num [u,a,pairSign,M,Matrix.kroneckerMap_apply,A,Q,Fin.castLE,Fin.sum_univ_succ]
  exact ⟨u,u,a,a,h,h,by norm_num [u,Fin.sum_univ_succ]⟩

theorem pair_attain : Attain pairSign 2 := by
  let j : Idx := (0,0)
  let k : Idx := (1,0)
  refine ⟨fun p => (if p = (j,j) then 1 else 0) + (if p = (k,k) then 1 else 0),?_⟩
  rintro ⟨x,y⟩
  simp [Int.cast_add,add_mul,Finset.sum_add_distrib,tensor,j,k,pair_zero,pair_one]
  fin_cases x <;> fin_cases y <;> norm_num

theorem binary_lower (w : ℕ) (c : ℤ)
    (h : Read (tensor (writer (K := Fin w) pairSign) (writer pairSign))
       (fun p => if p.1 = p.2 then (c:ℝ) else 0)) :
    (2:ℤ)^w ∣ c := by
  have t := writer_test (K := Fin w) pair_test
  rw [Fintype.card_fin] at t
  exact necessary t (writer_closed pair_closed) (fun _ => (0,0))
    (fun x => by simp [writer,pair_zero]) c h

theorem binary_upper (w : ℕ) : Attain (writer (K := Fin w) pairSign) ((2:ℤ)^w) := by
  have t := writer_attain (K := Fin w) pair_attain
  rw [Fintype.card_fin] at t
  exact t

#print axioms pair_closed
#print axioms binary_lower
#print axioms binary_upper
end CylinderBand.TracePrice29
