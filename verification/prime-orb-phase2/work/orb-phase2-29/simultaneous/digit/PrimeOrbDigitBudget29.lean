import PrimeOrbWidthBudget29

/-!
# Simultaneous digit lifting for any finite index type

Adapted from the local Prime Orb comparison/OrbDigits.lean. The digit
faces carry the same two internal dimensions. AxisTables.capacity
extracts legality by eliminating the original constructor.
-/
noncomputable section
namespace PrimeOrb.DigitBudget
open Finset Filter FieldTarget FieldTarget.CylinderTest FieldTarget.AxisTables
open OAI.NumberTheory.Transcendence.Tensor.Diagonal Crossing
open scoped Classical
set_option maxHeartbeats 1450000
set_option maxRecDepth 6000

variable {n w C D B : ℕ}

def power (j : Fin n) : ℤ := 2^j.val

theorem write (n : ℕ) (a : ℤ) (ha : |a| < 2^n) :
    ∃ f : Fin n → ℤ, (∀ j, |f j| ≤ 1) ∧ a = ∑ j, power j * f j := by
  induction n generalizing a with
  | zero =>
    refine ⟨fun _ => 0,fun _ => by simp,?_⟩
    simp only [pow_zero] at ha
    rw [Fintype.sum_empty]
    have := abs_lt.mp ha
    omega
  | succ n ih =>
    rw [pow_succ] at ha
    have bounds := abs_lt.mp ha
    have dec : ∃ b c : ℤ, |b| < 2^n ∧ |c| ≤ 1 ∧ a = c+2*b := by
      by_cases h : 0 ≤ a
      · exact ⟨a/2,a%2,by rw [abs_lt]; constructor <;> omega,by rw [abs_le]; constructor <;> omega,by omega⟩
      · exact ⟨-((-a)/2),-((-a)%2),by rw [abs_lt]; constructor <;> omega,by rw [abs_le]; constructor <;> omega,by omega⟩
    obtain ⟨b,c,hb,hc,h⟩ := dec
    obtain ⟨f,hf,bits⟩ := ih b hb
    refine ⟨Fin.cons c f,?_,?_⟩
    · intro j
      cases j using Fin.cases with
      | zero => simpa using hc
      | succ i => simpa using hf i
    · rw [Fin.sum_univ_succ, h, bits,mul_sum]
      simp [power, pow_succ',mul_assoc]

def digit (j : Fin n) (a : ℤ) : ℤ :=
  if h : |a| < 2^n then (write n a h).choose j else 0

theorem unit (j : Fin n) (a : ℤ) : |digit j a| ≤ 1 := by
  unfold digit
  split
  next h => exact (write _ _ h).choose_spec.1 _
  next => simp

theorem value {a : ℤ} (ha : |a| < 2^n) : a = ∑ j : Fin n, power j * digit j a := by
  simpa only [digit,dite_eq_left ha] using (write n a ha).choose_spec.2

abbrev Indices (n : ℕ) := Fin n × Fin n × Fin n × Fin n

def scalar (i : Indices n) := power i.1 * power i.2.1 * power i.2.2.1 * power i.2.2.2

def face {u v : ℕ} (j : Fin n) (T : Table w u v) : Table w u v :=
  fun x i y => digit j (T x i y)

def piece (t : Term w) (i : Indices n) : Term w :=
  ⟨t.u,t.v,AxisTables.capacity t,face i.1 t.t₁,face i.2.1 t.t₂,face i.2.2.1 t.t₃,face i.2.2.2 t.t₄,0⟩

theorem binary (t : Term w) (i : Indices n) : Binary (piece t i) :=
  ⟨fun _ _ _ => unit _ _,fun _ _ _ => unit _ _,fun _ _ _ => unit _ _,fun _ _ _ => unit _ _⟩

theorem four {a b c d : ℤ} (ha : |a| < 2^n) (hb : |b| < 2^n)
    (hc : |c| < 2^n) (hd : |d| < 2^n) :
    a*b*c*d = ∑ s : Indices n, scalar s *
      (digit s.1 a * digit s.2.1 b * digit s.2.2.1 c * digit s.2.2.2 d) := by
  refine (congrArg₂ (· * ·) (congrArg₂ (· * ·) (congrArg₂ (· * ·)
    (value ha) (value hb)) (value hc)) (value hd)).trans ?_
  conv => lhs; rw [show ∀ x y z u : ℤ, x*y*z*u = u*z*y*x from fun x y z u => by ring]
  simp only [Fintype.sum_prod_type,scalar,sum_mul,mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ =>
    sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
  ring

theorem expand (t : Term w) (ht : t.Small B) (x : Quad w) :
    CylinderTest.read t x = ∑ s : Indices (B*w+1), scalar s * CylinderTest.read (piece t s) x := by
  let L := Label t.u × Label t.u × Label t.v × Label t.v
  let W (s : Indices (B*w+1)) (p : L) := scalar s *
    (digit s.1 (t.t₁ x.1.1 p.1 p.2.2.2) *
     digit s.2.1 (t.t₂ x.1.2 p.1 p.2.2.1) *
     digit s.2.2.1 (t.t₃ x.2.1 p.2.1 p.2.2.1) *
     digit s.2.2.2 (t.t₄ x.2.2 p.2.1 p.2.2.2))
  calc
    _ = ∑ p, ∑ s, W s p := by
      unfold CylinderTest.read Term.contract
      rw [Fintype.sum_prod_type]
      refine sum_congr rfl fun i _ => ?_
      rw [Fintype.sum_prod_type]
      refine sum_congr rfl fun k _ => ?_
      rw [Fintype.sum_prod_type]
      refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
      have lt : (2:ℤ)^(B*w) < 2^(B*w+1) := pow_lt_pow_right₀ (by norm_num) (by omega)
      exact four ((ht.2.1 _ _ _).trans_lt lt) ((ht.2.2.1 _ _ _).trans_lt lt)
        ((ht.2.2.2.1 _ _ _).trans_lt lt) ((ht.2.2.2.2 _ _ _).trans_lt lt)
    _ = ∑ s, ∑ p, W s p := sum_comm
    _ = _ := by
      refine sum_congr rfl fun s _ => ?_
      simp only [CylinderTest.read,Term.contract,L,Fintype.sum_prod_type,mul_sum,W,face,piece]
      rfl

theorem recover (t : Term w) (ht : t.Small B) (f : Quad w → ℤ)
    (h : ∀ s : Indices (B*w+1), ∑ x, f x * CylinderTest.read (piece t s) x = 0) :
    ∑ x, f x * CylinderTest.read t x = 0 := by
  simp_rw [expand t ht, mul_sum]
  rw [sum_comm]
  refine sum_eq_zero fun s _ => ?_
  simp_rw [mul_left_comm (f _) (scalar s)]
  rw [← mul_sum,h,mul_zero]

theorem lift {I : Type} [Fintype I] (tests : Tests C D w) (t : I → Term w)
    (ht : ∀ i, (t i).Small B) (bound : Fintype.card I * (B*w+1)^4 ≤ 2^(w/D)) :
    ∃ f : Quad w → ℤ, (∀ x, |f x| ≤ 2^(C*w)) ∧
      (∀ i, ∑ x, f x * CylinderTest.read (t i) x = 0) ∧ ∑ x, f x * target x ≠ 0 := by
  let J := I × Indices (B*w+1)
  let σ := (Fintype.equivFin J).symm
  have cap : Fintype.card J ≤ 2^(w/D) := by
    simpa only [J,Indices,Fintype.card_prod,Fintype.card_fin,show ∀ s : ℕ,
      s^4 = s*(s*(s*s)) from fun s => by ring] using bound
  obtain ⟨f,box,z,ne⟩ := tests _ (fun j => piece (t (σ j).1) (σ j).2)
    cap (fun _ => binary _ _)
  refine ⟨f,box,fun i => recover (t i) (ht i) f ?_,ne⟩
  intro s
  obtain ⟨j,eq⟩ := σ.surjective (i,s)
  have p := z j
  dsimp only at p
  rw [eq] at p
  exact p

end PrimeOrb.DigitBudget
end
#print axioms PrimeOrb.DigitBudget.write
#print axioms PrimeOrb.DigitBudget.four
#print axioms PrimeOrb.DigitBudget.expand
#print axioms PrimeOrb.DigitBudget.recover
#print axioms PrimeOrb.DigitBudget.lift
