import PrimeOrbRounding29
import PrimeOrbNear29
import Mathlib.Combinatorics.Hall.Basic
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.PatchStraighten

-- verification/liu-cylinder/research/prime-orb/comparison/OrbParity.lean


/-!
# The closed error bound for the integer crossing test

At the endpoint the total error can reach one. If it did,
all entries of the separating test would saturate their box.
Its diagonal sum would then be even. This keeps the integer
argument valid at the endpoint, including the unit box.
-/
noncomputable section
namespace PrimeOrb.Parity
open Finset Filter FieldTarget FieldTarget.CylinderTest FieldTarget.AxisTables
open OAI.NumberTheory.Transcendence.Tensor.Diagonal.Crossing
open scoped Classical
set_option maxHeartbeats 1350000
set_option maxRecDepth 5000

theorem closed {I J : Type} [Fintype I] [Fintype J] (Y : I → ℤ)
    (W : J → I → ℤ) (f : I → ℤ) (b : J → ℝ) (Q : ℤ)
    (hY : ∀ i, |Y i| ≤ 1) (hw : ∑ i, |f i| ≤ Q)
    (hs : |∑ i, f i * Y i| < Q) (evenQ : 2 ∣ Q)
    (par : ∑ i, |f i| = Q → 2 ∣ ∑ i, f i * Y i)
    (kill : ∀ j, ∑ i, f i * W j i = 0)
    (approx : ∀ i, ∃ z : ℤ, |(Y i : ℝ) - ∑ j, b j * (W j i : ℝ) - Q * (z : ℝ)|
      ≤ (Q : ℝ)⁻¹) : ∑ i, f i * Y i = 0 := by
  by_cases sat : ∑ i, |f i| = Q
  case neg => exact detect Y W f b Q hY (lt_of_le_of_ne hw sat) kill approx
  choose z hz using approx
  have hQ : 0 < Q := lt_of_le_of_lt (abs_nonneg _) hs
  have hQ' : (0:ℝ) < Q := by exact_mod_cast hQ
  let s := ∑ i, f i * Y i
  let t := ∑ i, f i * z i
  have vanish : (∑ i, (f i:ℝ) * (∑ j, b j * (W j i : ℝ))) = 0 := by
    simp_rw [mul_sum]
    rw [sum_comm]
    apply sum_eq_zero
    intro j _
    simp_rw [mul_left_comm (↑(f _) : ℝ) (b j)]
    rw [← mul_sum]
    have h : (∑ i, (f i:ℝ) * (W j i:ℝ)) = 0 := by exact_mod_cast kill j
    rw [h,mul_zero]
  let err (i : I) := (Y i:ℝ) - ∑ j, b j * (W j i:ℝ) - Q * (z i:ℝ)
  have eq : ((s - Q*t : ℤ) : ℝ) = ∑ i, (f i:ℝ) * err i := by
    simp only [err,mul_sub,sum_sub_distrib,vanish,sub_zero]
    simp only [s,t,Int.cast_sub,Int.cast_mul,Int.cast_sum,mul_sum]
    apply congrArg (fun u => (∑ i, (f i:ℝ) * (Y i:ℝ)) - u)
    exact sum_congr rfl fun i _ => mul_left_comm _ _ _
  have small : |((s - Q*t : ℤ) : ℝ)| ≤ 1 := by
    rw [eq]
    apply le_trans (abs_sum_le_sum_abs ..)
    calc
      _ ≤ ∑ i, |(f i:ℝ)| * (Q:ℝ)⁻¹ := by
        apply sum_le_sum
        intro i _
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hz i) (abs_nonneg _)
      _ ≤ 1 := by
        rw [← sum_mul, mul_inv_le_iff₀ hQ', one_mul]
        exact_mod_cast hw
  have le : |s - Q*t| ≤ 1 := by exact_mod_cast small
  have parD : 2 ∣ s - Q*t := dvd_sub (par sat) (dvd_mul_of_dvd_left evenQ _)
  have both := abs_le.mp le
  have eqz : s - Q*t = 0 := by omega
  by_contra ne
  have nt : t ≠ 0 := by
    intro e
    apply ne
    change s = 0
    simpa only [e,mul_zero,sub_zero] using eqz
  have lo : Q ≤ |s| := by
    rw [sub_eq_zero.mp eqz,abs_mul,abs_of_pos hQ]
    simpa using mul_le_mul_of_nonneg_left (Int.one_le_abs nt) hQ.le
  exact (not_lt_of_ge lo) hs

variable {w C D : ℕ}

theorem target_mass (w : ℕ) : ∑ x : Quad w, target x = (2:ℤ)^(2*w) := by
  rw [Fintype.sum_prod_type]
  have row (a : Pair w) : ∑ b : Pair w, target (a,b) = 1 := by
    simp [target, ← Prod.ext_iff]
  simp_rw [row]
  rw [sum_const, card_univ,card_pair,nsmul_eq_mul,mul_one]
  norm_cast

theorem sharp {ι : Type} [Fintype ι] (hw : 0 < w)
    (f : Quad w → ℤ) (hf : ∀ x, |f x| ≤ 2^(C*w))
    (W : ι → Quad w → ℤ) (b : ι → ℝ)
    (kill : ∀ j, ∑ x, f x * W j x = 0)
    (app : ∀ x, ∃ z : ℤ, |(target x:ℝ) - ∑ j, b j * (W j x:ℝ) -
      2^((C+4)*w) * (z:ℝ)| ≤ (2^((C+4)*w):ℝ)⁻¹) :
    ∑ x, f x * target x = 0 := by
  have Q : (∑ _x : Quad w, (2:ℤ)^(C*w)) = 2^((C+4)*w) := by
    rw [sum_const,card_univ,card_quad,nsmul_eq_mul]
    push_cast
    rw [← pow_add,add_mul,add_comm]
  have lt : (2:ℤ)^(C*w) * (∑ x : Quad w, target x) < 2^((C+4)*w) := by
    rw [target_mass,← pow_add,add_mul]
    exact pow_lt_pow_right₀ (by norm_num) (by omega)
  refine closed target W f b (2^((C+4)*w)) ?_ ((sum_le_sum (fun x _ => hf x)).trans_eq Q)
    ?_ (dvd_pow_self _ (by positivity)) ?_ kill (by push_cast; exact app)
  · intro x
    unfold target
    split <;> norm_num
  · refine lt_of_le_of_lt (abs_sum_le_sum_abs ..) (lt_of_le_of_lt ?_ lt)
    rw [mul_sum]
    apply sum_le_sum
    intro x _
    have pos : 0 ≤ target x := by unfold target; split <;> norm_num
    rw [abs_mul,abs_of_nonneg pos]
    exact mul_le_mul_of_nonneg_right (hf x) pos
  · intro sat
    have full (x : Quad w) : |f x| = 2^(C*w) :=
      (sum_eq_sum_iff_of_le (fun i _ => hf i)).mp (sat.trans Q.symm) x (mem_univ _)
    have par : 2 ∣ (2:ℤ)^(C*w) * ∑ x : Quad w, target x := by
      rw [target_mass]
      exact dvd_mul_of_dvd_right (dvd_pow_self _ (by positivity)) _
    have diff : 2 ∣ (2:ℤ)^(C*w) * (∑ x : Quad w, target x) - (∑ x, f x * target x) := by
      rw [mul_sum,←sum_sub_distrib]
      apply Finset.dvd_sum
      intro x _
      rw [← sub_mul]
      apply dvd_mul_of_dvd_left
      have h := full x
      by_cases p : 0 ≤ f x
      · rw [abs_of_nonneg p] at h
        rw [h,sub_self]
        exact dvd_zero _
      · rw [abs_of_neg (lt_of_not_ge p)] at h
        refine ⟨-f x,?_⟩
        omega
    simpa using dvd_sub par diff

theorem blocks_four (hw : 0 < w) (htest : Tests C D w) : ¬ RootedPrice.Fit (C+4) D w := by
  rintro ⟨l,code,inj,r,t,c,hr,ht,_,ok⟩
  obtain ⟨f,hf,hz,ne⟩ := htest r t hr ht
  let E : ℝ := 2 ^ (-((((C+4)+9)*w : ℕ) : ℤ))
  refine ne (sharp hw f hf (fun j => CylinderTest.read (t j)) (fun j => E * (c j:ℝ)) hz ?_)
  · rintro ⟨⟨a,b⟩,d,g⟩
    obtain ⟨z,h⟩ := ok a b d g
    refine ⟨z,?_⟩
    simpa only [CylinderWire.crossing_eq,inj.eq_iff,CylinderTest.read,target,Int.cast_ite,Int.cast_one,
      Int.cast_zero,Int.cast_pow,Int.cast_ofNat,Int.cast_mul,CylinderShop.around,E,mul_assoc] using h

end PrimeOrb.Parity
end
#print axioms PrimeOrb.Parity.closed
#print axioms PrimeOrb.Parity.target_mass
#print axioms PrimeOrb.Parity.sharp
#print axioms PrimeOrb.Parity.blocks_four


-- verification/liu-cylinder/research/prime-orb/comparison/OrbDigits.lean



/-!
# Splitting each of the four integer faces into signed digits

I keep every port and hidden width. The rearrangement of the contraction
follows CylinderBoolean. The face expansion here handles a whole box
of integers and the real linear coefficients are unrestricted.
-/
noncomputable section
namespace PrimeOrb.Digits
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
  ⟨t.u,t.v,t.width,face i.1 t.t₁,face i.2.1 t.t₂,face i.2.2.1 t.t₃,face i.2.2.2 t.t₄,0⟩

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

theorem lift {r : ℕ} (tests : Tests C D w) (t : Fin r → Term w)
    (ht : ∀ i, (t i).Small B) (bound : r * (B*w+1)^4 ≤ 2^(w/D)) : Separates C t := by
  let I := Fin r × Indices (B*w+1)
  let σ := (Fintype.equivFin I).symm
  have cap : Fintype.card I ≤ 2^(w/D) := by
    simpa only [I,Indices,Fintype.card_prod,Fintype.card_fin,show ∀ s : ℕ,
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

end PrimeOrb.Digits
end
#print axioms PrimeOrb.Digits.write
#print axioms PrimeOrb.Digits.four
#print axioms PrimeOrb.Digits.expand
#print axioms PrimeOrb.Digits.recover
#print axioms PrimeOrb.Digits.lift


-- verification/liu-cylinder/research/prime-orb/comparison/OrbEquivalence.lean


/-!
# Equivalence of the three four-site obstructions

Each face has only linearly many binary positions, even after
the hypothetical rule chooses its height constant. A slightly
smaller exponential count pays for all four expansions.
-/
noncomputable section
namespace PrimeOrb.Digits
open Finset Filter FieldTarget FieldTarget.CylinderTest FieldTarget.AxisTables
open OAI.NumberTheory.Transcendence.Tensor.Diagonal Crossing
open scoped Classical
set_option maxHeartbeats 1450000
set_option maxRecDepth 6000

variable {C B D w r : ℕ}

theorem count (hD : 0 < D) (B : ℕ) :
    ∀ᶠ w : ℕ in atTop, 2^(w/(D+1)) * (B*w+1)^4 ≤ 2^(w/D) := by
  let L := 4*D*(D+1)
  have hL : 0 < L := by unfold L; positivity
  filter_upwards [Patch.eventually_exp B 1 L hL] with w hb
  have e : 4*D*(w/L) ≤ w/(D+1) := by
    apply (Nat.le_div_iff_mul_le (by omega : 0 < D+1)).mpr
    rw [mul_right_comm]
    exact Nat.mul_div_le w L
  have u := Nat.mul_div_le w (D+1)
  calc
    _ ≤ 2^(w/(D+1)) * (2^(w/L))^4 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hb _)
    _ ≤ _ := by
      rw [← pow_mul,← pow_add]
      apply Nat.pow_le_pow_right (by decide)
      apply (Nat.le_div_iff_mul_le hD).mpr
      nlinarith only [e,u]

/-- Arbitrary real coefficients and all legal mixed widths. -/
theorem no_offer (hw : 0 < w) (tests : Tests C D w)
    (t : Fin r → Term w) (ht : ∀ i, (t i).Small B)
    (bound : r * (B*w+1)^4 ≤ 2^(w/D)) (b : Fin r → ℝ) :
    ¬ ∀ x : Quad w, ∃ z : ℤ, |(target x:ℝ) - ∑ j, b j * (CylinderTest.read (t j) x:ℝ) -
      2^((C+4)*w) * (z:ℝ)| ≤ (2^((C+4)*w):ℝ)⁻¹ := by
  intro h
  obtain ⟨f,hf,hz,ne⟩ := lift tests t ht bound
  exact ne (Parity.sharp hw f hf (fun j => CylinderTest.read (t j)) b hz h)

theorem no_crossing (sep : Separation) : NoCrossing := by
  obtain ⟨C,D,hD,h⟩ := sep
  constructor
  intro rule
  obtain ⟨B,late⟩ := rule (C+4) (D+1) (by omega)
  obtain ⟨w,ok,hw,cost,pack⟩ :=
    (h.and_eventually ((eventually_gt_atTop 0).and ((count hD B).and late))).exists
  obtain ⟨r,t,hr,ht,offer⟩ := pack
  apply no_offer hw ok t ht ((Nat.mul_le_mul_right _ hr).trans cost) (fun j => (2:ℝ)^(t j).e)
  rintro ⟨⟨a,b⟩,c,d⟩
  by_cases hh : a = c ∧ b = d <;> simpa [target,CylinderTest.read,hh] using offer a b c d

theorem equiv : Separation ↔ NoCrossing :=
  ⟨no_crossing,fun nc => of_block (RootedPrice.obstruction nc)⟩

theorem fit_equiv : RootedPrice.Obstruction ↔ NoCrossing :=
  equivalence.symm.trans equiv

end PrimeOrb.Digits
end
#print axioms PrimeOrb.Digits.count
#print axioms PrimeOrb.Digits.no_offer
#print axioms PrimeOrb.Digits.no_crossing
#print axioms PrimeOrb.Digits.equiv
#print axioms PrimeOrb.Digits.fit_equiv


-- verification/liu-cylinder/research/prime-orb/comparison/OrbErasure.lean


/-!
# Sparse errors in an approximate crossing

One legal column per deleted cell forces a short separating test
to vanish there. The same parity argument then sees only good cells.
-/
noncomputable section
namespace PrimeOrb.Erasure
open Finset Filter FieldTarget FieldTarget.CylinderTest FieldTarget.AxisTables
open OAI.NumberTheory.Transcendence.Tensor.Diagonal.Crossing
open scoped Classical
set_option maxHeartbeats 1450000
set_option maxRecDepth 6000

variable {C B D w r : ℕ}

def cell (a : Quad w) : Term w :=
  ⟨0,0,Nat.zero_le _,fun x _ _ => if x=a.1.1 then 1 else 0,
    fun x _ _ => if x=a.1.2 then 1 else 0,fun x _ _ => if x=a.2.1 then 1 else 0,
    fun x _ _ => if x=a.2.2 then 1 else 0,0⟩

theorem signs (a : Quad w) : Binary (cell a) := by
  simp only [Binary,cell]
  refine ⟨?_,?_,?_,?_⟩ <;> intro x i j <;> split <;> norm_num

theorem delta (x a : Quad w) : read (cell a) x = if x = a then 1 else 0 := by
  simp [CylinderTest.read,cell,Term.contract,Prod.ext_iff,mul_ite,ite_and]
  split_ifs <;> rfl

/-- No polynomial cost on erased entries. -/
theorem avoid {ι : Type} [Fintype ι] (tests : Tests C D w) (t : ι → Term w)
    (ht : ∀ i, Binary (t i)) (S : Finset (Quad w))
    (bound : Fintype.card ι + S.card ≤ 2^(w/D)) :
    ∃ f : Quad w → ℤ, (∀ x, |f x| ≤ 2^(C*w)) ∧
      (∀ j, ∑ x, f x * read (t j) x = 0) ∧
      (∀ x ∈ S, f x = 0) ∧ ∑ x, f x * target x ≠ 0 := by
  let I := ι ⊕ ↥S
  let σ := (Fintype.equivFin I).symm
  let u : I → Term w := Sum.elim t (fun a => cell a.val)
  have hu (k : I) : Binary (u k) := by
    cases k with
    | inl j => exact ht j
    | inr a => exact signs _
  have cap : Fintype.card I ≤ 2^(w/D) := by simpa [I] using bound
  obtain ⟨f,box,z,ne⟩ := tests _ (fun j => u (σ j)) cap (fun _ => hu _)
  have kill (a : I) : ∑ x, f x * read (u a) x = 0 := by
    obtain ⟨j,eq⟩ := σ.surjective a
    rw [← eq]
    exact z j
  refine ⟨f,box,fun j => kill (.inl j),?_,ne⟩
  intro x hx
  have h : ∑ y, f y * read (cell x) y = 0 := kill (.inr ⟨x,hx⟩)
  simpa [delta,mul_ite] using h

theorem lift (tests : Tests C D w) (t : Fin r → Term w)
    (ht : ∀ i, (t i).Small B) (S : Finset (Quad w))
    (bound : r * (B*w+1)^4 + S.card ≤ 2^(w/D)) :
    ∃ f : Quad w → ℤ, (∀ x, |f x| ≤ 2^(C*w)) ∧
      (∀ j, ∑ x, f x * read (t j) x = 0) ∧
      (∀ x ∈ S, f x = 0) ∧ ∑ x, f x * target x ≠ 0 := by
  let I := Fin r × Digits.Indices (B*w+1)
  have cap : Fintype.card I + S.card ≤ 2^(w/D) := by
    simpa only [I,Digits.Indices,Fintype.card_prod,Fintype.card_fin,show ∀ s : ℕ,
      s^4 = s*(s*(s*s)) from fun s => by ring] using bound
  obtain ⟨f,box,z,hS,ne⟩ := avoid tests (fun i : I => Digits.piece (t i.1) i.2)
    (fun _ => Digits.binary _ _) S cap
  exact ⟨f,box,fun j => Digits.recover (t j) (ht j) f (fun i => z (j,i)),hS,ne⟩

def good (A : ℕ) (t : Fin r → Term w) (b : Fin r → ℝ) (x : Quad w) : Prop :=
  ∃ z : ℤ, |(target x:ℝ) - ∑ j, b j * (read (t j) x:ℝ) -
    2^(A*w) * (z:ℝ)| ≤ (2^(A*w):ℝ)⁻¹

theorem reject (hw : 0 < w) (t : Fin r → Term w) (b : Fin r → ℝ)
    (S : Finset (Quad w)) (f : Quad w → ℤ) (hf : ∀ x, |f x| ≤ 2^(C*w))
    (hz : ∀ j, ∑ x, f x * read (t j) x = 0) (hS : ∀ x ∈ S, f x = 0)
    (ne : ∑ x, f x * target x ≠ 0) : ¬ ∀ x ∉ S, good (C+4) t b x := by
  intro h
  let W : Option (Fin r) → Quad w → ℤ
    | none => fun x => if x ∈ S then target x else 0
    | some i => fun x => if x ∈ S then 0 else read (t i) x
  let β : Option (Fin r) → ℝ := fun o => Option.elim o 1 b
  apply ne
  apply Parity.sharp hw f hf W β
  · intro j
    cases j with
    | none =>
      apply sum_eq_zero
      intro x _
      by_cases hx : x ∈ S
      · rw [hS x hx,zero_mul]
      · simp [W,hx]
    | some j =>
      rw [← hz j]
      apply sum_congr rfl
      intro x _
      by_cases hx : x ∈ S
      · rw [hS x hx,zero_mul,zero_mul]
      · simp [W,hx]
  · intro x
    rw [Fintype.sum_option]
    by_cases hx : x ∈ S
    · refine ⟨0,?_⟩
      simp [W,β,hx]
    · simpa [W,β,hx,good] using h x hx

theorem no_offer (hw : 0 < w) (tests : Tests C D w)
    (t : Fin r → Term w) (ht : ∀ i, (t i).Small B)
    (S : Finset (Quad w)) (bound : r * (B*w+1)^4 + S.card ≤ 2^(w/D))
    (b : Fin r → ℝ) : ¬ ∀ x ∉ S, good (C+4) t b x := by
  intro h
  obtain ⟨f,hf,hz,hS,ne⟩ := lift tests t ht S bound
  exact reject hw t b S f hf hz hS ne h

def errors (A : ℕ) (t : Fin r → Term w) (b : Fin r → ℝ) : Finset (Quad w) :=
  univ.filter fun x => ¬ good A t b x

theorem hamming (hw : 0 < w) (tests : Tests C D w)
    (t : Fin r → Term w) (ht : ∀ i, (t i).Small B) (b : Fin r → ℝ) :
    2^(w/D) < r * (B*w+1)^4 + (errors (C+4) t b).card := by
  by_contra! h
  apply no_offer hw tests t ht _ h b
  simp [errors]

/-- At each selected width the same exponential cap can be allowed
both for the number of columns and for the number of erasures. -/
theorem robust (sep : Separation) :
    ∃ A E : ℕ, 0 < E ∧ ∀ B : ℕ, ∃ᶠ w : ℕ in atTop,
      ∀ r : ℕ, r ≤ 2^(w/E) → ∀ t : Fin r → Term w, (∀ i, (t i).Small B) →
        ∀ b : Fin r → ℝ, 2^(w/E) < (errors A t b).card := by
  obtain ⟨C,D,hD,h⟩ := sep
  refine ⟨C+4,D+1,by omega,fun B => ?_⟩
  apply (h.and_eventually ((eventually_gt_atTop 0).and (Digits.count hD (B+1)))).mono
  rintro w ⟨ok,hw,cost⟩ r hr t ht b
  have gap : (B*w+1)^4 + 1 ≤ ((B+1)*w+1)^4 :=
    Nat.pow_lt_pow_left (by nlinarith) (by decide)
  by_contra! small
  apply (hamming hw ok t ht b).not_ge
  calc
    _ ≤ 2^(w/(D+1)) * (B*w+1)^4 + 2^(w/(D+1)) :=
      Nat.add_le_add (Nat.mul_le_mul_right _ hr) small
    _ = 2^(w/(D+1)) * ((B*w+1)^4 + 1) := by ring
    _ ≤ _ := (Nat.mul_le_mul_left _ gap).trans cost

end PrimeOrb.Erasure
end
#print axioms PrimeOrb.Erasure.delta
#print axioms PrimeOrb.Erasure.avoid
#print axioms PrimeOrb.Erasure.lift
#print axioms PrimeOrb.Erasure.reject
#print axioms PrimeOrb.Erasure.no_offer
#print axioms PrimeOrb.Erasure.hamming
#print axioms PrimeOrb.Erasure.robust


-- verification/liu-cylinder/research/prime-orb/comparison/OrbTile.lean


/-!
# A separator on a prescribed rectangle

Use one restricted copy per pair of tags. Calls to the separator
are simultaneous. Once a tag detects the target, transport just
that portion of the witness, with the original height bound.
The transport generalizes CylinderRectangle.place to a partial map.
-/
noncomputable section
namespace PrimeOrb.Tile
open Finset FieldTarget FieldTarget.CylinderTest FieldTarget.AxisTables
open OAI.NumberTheory.Transcendence.Tensor.Diagonal.Crossing
open scoped Classical
set_option maxHeartbeats 1900000
set_option maxRecDepth 6000

variable {C D w k l : ℕ}

structure Code (w k : ℕ) where
  tag : Label w → Fin k
  val : Label w → Label w
  inj : ∀ ⦃x y⦄, tag x = tag y → val x = val y → x = y

theorem encode (A : Finset (Label w)) (h : 2^w ≤ k*A.card) :
    ∃ a : Code w k, ∀ x, a.val x ∈ A := by
  have n : Fintype.card (Label w) ≤ Fintype.card (Fin k × ↥A) := by
    simpa [Label] using h
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le n
  refine ⟨⟨fun x => (e x).1,fun x => (e x).2.val,?_⟩,fun x => (e x).2.property⟩
  intro x y ht hv
  exact e.injective (Prod.ext ht (Subtype.ext hv))

variable (a : Code w k) (b : Code w l)

abbrev Index (k l : ℕ) := Fin k × Fin l

def tag (p : Pair w) : Index k l := (a.tag p.1,b.tag p.2)
def val (p : Pair w) : Pair w := (a.val p.1,b.val p.2)
def dest (x : Quad w) : Quad w := (val a b x.1,val a b x.2)
def onTile (i : Index k l) (x : Quad w) : Prop := tag a b x.1 = i ∧ tag a b x.2 = i

theorem same {p q : Pair w} (h : tag a b p = tag a b q) :
    val a b p = val a b q ↔ p = q := by
  constructor
  · intro e
    exact Prod.ext (a.inj (congrArg Prod.fst h) (congrArg Prod.fst e))
      (b.inj (congrArg Prod.snd h) (congrArg Prod.snd e))
  · rintro rfl; rfl

theorem inject {i : Index k l} {x y : Quad w}
    (hx : onTile a b i x) (hy : onTile a b i y) (e : dest a b x = dest a b y) : x = y :=
  Prod.ext ((same a b (hx.1.trans hy.1.symm)).mp (congrArg Prod.fst e))
    ((same a b (hx.2.trans hy.2.symm)).mp (congrArg Prod.snd e))

theorem diagonal (x : Quad w) : target x =
    ∑ i, if onTile a b i x then target (dest a b x) else 0 := by
  have test (y : Quad w) : target y = if y.1 = y.2 then 1 else 0 := by
    simp [target,Prod.ext_iff]
  by_cases h : tag a b x.1 = tag a b x.2
  · simp [onTile,← h,test,dest,same a b h]
  · have n : x.1 ≠ x.2 := fun e => h (congrArg (tag a b) e)
    have z (i) : ¬ onTile a b i x := fun p => h (p.1.trans p.2.symm)
    simp [z,test,n]

def restrict (t : Term w) (i : Index k l) : Term w :=
  ⟨t.u,t.v,t.width,
    fun x p q => if a.tag x = i.1 then t.t₁ (a.val x) p q else 0,
    fun x p q => if b.tag x = i.2 then t.t₂ (b.val x) p q else 0,
    fun x p q => if a.tag x = i.1 then t.t₃ (a.val x) p q else 0,
    fun x p q => if b.tag x = i.2 then t.t₄ (b.val x) p q else 0,t.e⟩

theorem signed (t : Term w) (ht : Binary t) (i : Index k l) :
    Binary (restrict a b t i) := by
  rcases ht with ⟨h₁,h₂,h₃,h₄⟩
  simp only [Binary,restrict]
  refine ⟨?_,?_,?_,?_⟩ <;> intro x p q <;> split <;>
    first | apply h₁ | apply h₂ | apply h₃ | apply h₄ | norm_num

theorem column (t : Term w) (i : Index k l) (x : Quad w) :
    read (restrict a b t i) x = if onTile a b i x then read t (dest a b x) else 0 := by
  by_cases h₁ : a.tag x.1.1 = i.1
  · by_cases h₂ : b.tag x.1.2 = i.2
    · by_cases h₃ : a.tag x.2.1 = i.1
      · by_cases h₄ : b.tag x.2.2 = i.2 <;>
          simp [CylinderTest.read,restrict,Term.contract,onTile,tag,dest,val,Prod.ext_iff,h₁,h₂,h₃,h₄]
        rfl
      · simp [CylinderTest.read,restrict,Term.contract,onTile,tag,Prod.ext_iff,h₃]
    · simp [CylinderTest.read,restrict,Term.contract,onTile,tag,Prod.ext_iff,h₂]
  · simp [CylinderTest.read,restrict,Term.contract,onTile,tag,Prod.ext_iff,h₁]

def send (i : Index k l) (f : Quad w → ℤ) (y : Quad w) : ℤ :=
  ∑ x, if onTile a b i x ∧ dest a b x = y then f x else 0

theorem height (i : Index k l) (f : Quad w → ℤ) (hf : ∀ x, |f x| ≤ 2^(C*w))
    (y : Quad w) : |send a b i f y| ≤ 2^(C*w) := by
  unfold send
  by_cases h : ∃ x, onTile a b i x ∧ dest a b x = y
  · obtain ⟨x,hx,rfl⟩ := h
    rw [sum_eq_single x]
    · simpa [hx] using hf x
    · intro z _ ne
      exact ite_eq_right fun p => ne (inject a b p.1 hx p.2)
    · simp
  · push Not at h
    have z (x) : ¬ (onTile a b i x ∧ dest a b x = y) := fun p => h x p.1 p.2
    simp [z]

theorem pair (i : Index k l) (f Y : Quad w → ℤ) :
    ∑ y, send a b i f y * Y y =
      ∑ x, f x * (if onTile a b i x then Y (dest a b x) else 0) := by
  simp only [send,sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  by_cases h : onTile a b i x <;> simp [h]

def inside (A B : Finset (Label w)) (x : Quad w) : Prop :=
  x.1.1 ∈ A ∧ x.1.2 ∈ B ∧ x.2.1 ∈ A ∧ x.2.2 ∈ B

theorem rectangle {ι : Type} [Fintype ι] (tests : Tests C D w)
    (A B : Finset (Label w)) (ha : 2^w ≤ k*A.card) (hb : 2^w ≤ l*B.card)
    (t : ι → Term w) (ht : ∀ j, Binary (t j))
    (cap : Fintype.card ι * (k*l) ≤ 2^(w/D)) :
    ∃ g : Quad w → ℤ, (∀ x, |g x| ≤ 2^(C*w)) ∧
      (∀ j, ∑ x, g x * read (t j) x = 0) ∧
      (∀ x, ¬ inside A B x → g x = 0) ∧ ∑ x, g x * target x ≠ 0 := by
  obtain ⟨a,va⟩ := encode A ha
  obtain ⟨b,vb⟩ := encode B hb
  let J := ι × Index k l
  have bound : Fintype.card J + (∅ : Finset (Quad w)).card ≤ 2^(w/D) := by
    simpa [J,Index] using cap
  obtain ⟨f,hf,hz,_,ne⟩ := Erasure.avoid tests
    (fun j : J => restrict a b (t j.1) j.2) (fun j => signed a b _ (ht j.1) _) ∅ bound
  have pos : ∃ i, ∑ x, send a b i f x * target x ≠ 0 := by
    by_contra! h
    apply ne
    calc
      _ = ∑ i, ∑ x, send a b i f x * target x := by
        simp_rw [pair]
        rw [sum_comm]
        apply sum_congr rfl
        intro x _
        rw [← mul_sum,← diagonal]
      _ = 0 := sum_eq_zero fun i _ => h i
  obtain ⟨i,hi⟩ := pos
  refine ⟨send a b i f,height a b i f hf,?_,?_,hi⟩
  · intro j
    rw [pair]
    simpa only [column] using hz (j,i)
  · intro y hy
    apply sum_eq_zero
    intro x _
    apply ite_eq_right
    rintro ⟨_,rfl⟩
    exact hy ⟨va _,vb _,va _,vb _⟩

end PrimeOrb.Tile
end
#print axioms PrimeOrb.Tile.encode
#print axioms PrimeOrb.Tile.diagonal
#print axioms PrimeOrb.Tile.column
#print axioms PrimeOrb.Tile.height
#print axioms PrimeOrb.Tile.pair
#print axioms PrimeOrb.Tile.rectangle


-- verification/liu-cylinder/research/prime-orb/comparison/OrbRowCover.lean


/-!
# Erasing adjacent rows of the four-site cylinder

Partition the first alphabet into k equal parts. One part meets
at most half the second alphabet among the missing rows.
All opposite letters use the same two surviving alphabets.
-/
noncomputable section
namespace PrimeOrb.Rows
open Finset FieldTarget FieldTarget.CylinderTest FieldTarget.AxisTables
open OAI.NumberTheory.Transcendence.Tensor.Diagonal.Crossing
open scoped Classical
set_option maxHeartbeats 1500000
set_option maxRecDepth 6000

variable {C B D w k n r : ℕ}

theorem clean (eq : 2^w = k*n) (S : Finset (Pair w)) (small : 2*S.card ≤ k*2^w) :
    ∃ A F : Finset (Label w), 2^w ≤ k*A.card ∧ 2^w ≤ 2*F.card ∧
      ∀ x ∈ S, ¬ (x.1 ∈ A ∧ x.2 ∈ F) := by
  have hk : 0 < k := Nat.pos_of_mul_pos_right (eq ▸ (show 0 < (2:ℕ)^w by positivity) : 0 < k*n)
  let : NeZero k := ⟨hk.ne'⟩
  let e : Label w ≃ Fin k × Fin n := Fintype.equivOfCardEq (by simpa [Label] using eq)
  let c (x : Pair w) := (e x.1).1
  let rows (i) := S.filter (fun x => c x = i)
  have total : S.card = ∑ i, (rows i).card :=
    Finset.card_eq_sum_card_fiberwise (f := c) (fun _ _ => mem_univ _)
  have good : ∃ i, 2 * (rows i).card ≤ 2^w := by
    by_contra! bad
    have h : ∑ _i : Fin k, (2:ℕ)^w < ∑ i, 2*(rows i).card :=
      sum_lt_sum_of_nonempty univ_nonempty (fun i _ => bad i)
    rw [← mul_sum,← total,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at h
    exact h.not_ge small
  obtain ⟨i,hi⟩ := good
  let g (j : Fin n) := e.symm (i,j)
  let A := univ.image g
  let ban := (rows i).image Prod.snd
  have ca : A.card = n := by
    have ig : Function.Injective g := by
      intro x y h
      exact congrArg Prod.snd (e.symm.injective h)
    rw [show A = univ.image g from rfl,card_image_of_injective _ ig,card_univ,Fintype.card_fin]
  refine ⟨A,banᶜ,by rw [ca,← eq],?_,?_⟩
  · have p : ban.card ≤ (rows i).card := card_image_le
    rw [Finset.card_compl, show Fintype.card (Label w) = 2^w by simp [Label]]
    omega
  · rintro x hx ⟨ha,hb⟩
    obtain ⟨j,_,he⟩ := mem_image.mp ha
    have hr : x ∈ rows i := mem_filter.mpr ⟨hx,by simp [c,← he,g]⟩
    exact (mem_compl.mp hb) (mem_image_of_mem Prod.snd hr)

theorem survive (tests : Tests C D w) (eq : 2^w = k*n)
    (S : Finset (Pair w)) (small : 2*S.card ≤ k*2^w)
    (t : Fin r → Term w) (ht : ∀ j, (t j).Small B)
    (bound : r * (B*w+1)^4 * (k*2) ≤ 2^(w/D)) :
    ∃ f : Quad w → ℤ, (∀ x, |f x| ≤ 2^(C*w)) ∧
      (∀ j, ∑ x, f x * read (t j) x = 0) ∧
      (∀ x : Quad w, x.1 ∈ S ∨ x.2 ∈ S → f x = 0) ∧ ∑ x, f x * target x ≠ 0 := by
  obtain ⟨A,F,ha,hb,away⟩ := clean eq S small
  let I := Fin r × Digits.Indices (B*w+1)
  have cap : Fintype.card I * (k*2) ≤ 2^(w/D) := by
    simpa only [I,Digits.Indices,Fintype.card_prod,Fintype.card_fin,show ∀ s : ℕ,
      s^4 = s*(s*(s*s)) from fun s => by ring] using bound
  obtain ⟨f,box,z,off,ne⟩ := Tile.rectangle tests A F ha hb
    (fun i : I => Digits.piece (t i.1) i.2) (fun _ => Digits.binary _ _) cap
  refine ⟨f,box,fun j => Digits.recover (t j) (ht j) f (fun i => z (j,i)),?_,ne⟩
  intro x hx
  apply off
  rintro ⟨u,v,y,z'⟩
  exact hx.elim (fun e => away _ e ⟨u,v⟩) (fun e => away _ e ⟨y,z'⟩)

/-- The same erasure set may simultaneously remove rows and columns. -/
theorem many (hw : 0 < w) (tests : Tests C D w) (eq : 2^w = k*n)
    (t : Fin r → Term w) (ht : ∀ j, (t j).Small B)
    (bound : r * (B*w+1)^4 * (k*2) ≤ 2^(w/D))
    (b : Fin r → ℝ) (S : Finset (Pair w))
    (cover : ∀ x ∈ Erasure.errors (C+4) t b, x.1 ∈ S ∨ x.2 ∈ S) :
    k*2^w < 2*S.card := by
  by_contra! h
  obtain ⟨f,hf,z,o,ne⟩ := survive tests eq S h t ht bound
  refine Erasure.reject hw t b (Erasure.errors (C+4) t b) f hf z
    (fun x hx => o x (cover x hx)) ne ?_
  simp [Erasure.errors]

theorem first (hw : 0 < w) (tests : Tests C D w) (eq : 2^w = k*n)
    (t : Fin r → Term w) (ht : ∀ j, (t j).Small B)
    (bound : r * (B*w+1)^4 * (k*2) ≤ 2^(w/D)) (b : Fin r → ℝ) :
    k*2^w < 2*((Erasure.errors (C+4) t b).image Prod.fst).card :=
  many hw tests eq t ht bound b _ (fun _ hx => Or.inl (mem_image_of_mem Prod.fst hx))

end PrimeOrb.Rows
end
#print axioms PrimeOrb.Rows.clean
#print axioms PrimeOrb.Rows.survive
#print axioms PrimeOrb.Rows.many
#print axioms PrimeOrb.Rows.first


-- verification/liu-cylinder/research/prime-orb/comparison/OrbMatching.lean



/-!
# A matching of bad entries

Hall's theorem keeps the full bound on the number of distinct rows
and makes the columns distinct at the same time.
-/
noncomputable section
namespace PrimeOrb.Rows
open Finset Filter FieldTarget FieldTarget.CylinderTest
open OAI.NumberTheory.Transcendence.Tensor.Diagonal.Crossing
open scoped Classical
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000

theorem hall {α : Type} [Fintype α] (X : Finset (α × α)) (h : ℕ)
    (cover : ∀ S : Finset α, (∀ x ∈ X, x.1 ∈ S ∨ x.2 ∈ S) → h < 2*S.card) :
    ∃ M : Finset (α × α), M ⊆ X ∧ h < 2*M.card ∧
      Set.InjOn Prod.fst (M : Set (α × α)) ∧ Set.InjOn Prod.snd (M : Set (α × α)) := by
  let d := Fintype.card α - (h/2+1)
  have top := cover univ (fun _ _ => Or.inl (mem_univ _))
  rw [card_univ] at top
  let rel (x : α) : α ⊕ Fin d → Prop := Sum.elim (fun y => (x,y) ∈ X) (fun _ => True)
  have cond : ∀ A : Finset α, A.card ≤ (univ.filter fun y => ∃ x ∈ A, rel x y).card := by
    intro A
    by_cases ha : A.Nonempty
    · let N := univ.filter (fun y => ∃ x ∈ A, (x,y) ∈ X)
      have c := cover (Aᶜ ∪ N) (by
        intro x hx
        by_cases l : x.1 ∈ A
        · exact Or.inr (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,x.1,l,hx⟩))
        · exact Or.inl (mem_union_left _ (mem_compl.mpr l)))
      have u := card_union_le Aᶜ N
      rw [card_compl] at u
      have sub : N.disjSum (univ : Finset (Fin d)) ⊆
          (univ.filter fun y => ∃ x ∈ A, rel x y) := by
        intro z hz
        apply mem_filter.mpr
        refine ⟨mem_univ _,?_⟩
        cases z with
        | inl y => exact (mem_filter.mp (inl_mem_disjSum.mp hz)).2
        | inr i =>
          obtain ⟨x,hx⟩ := ha
          exact ⟨x,hx,True.intro⟩
      apply le_trans _ (card_le_card sub)
      rw [card_disjSum,card_univ,Fintype.card_fin]
      have := A.card_le_univ
      unfold d
      omega
    · simp [not_nonempty_iff_eq_empty.mp ha]
  obtain ⟨f,inj,edge⟩ := (Fintype.all_card_le_filter_rel_iff_exists_injective rel).mp cond
  let M := univ.filter (fun x : α × α => f x.1 = Sum.inl x.2)
  have sub : univ.image f ⊆ (M.image Prod.snd).disjSum (univ : Finset (Fin d)) := by
    intro z hz
    obtain ⟨x,_,rfl⟩ := mem_image.mp hz
    cases eq : f x with
    | inl y =>
      exact inl_mem_disjSum.mpr (mem_image.mpr ⟨(x,y),mem_filter.mpr ⟨mem_univ _,eq⟩,rfl⟩)
    | inr i => exact inr_mem_disjSum.mpr (mem_univ _)
  have big := card_le_card sub
  rw [card_image_of_injective _ inj,card_univ,card_disjSum,card_univ,Fintype.card_fin] at big
  have img : (M.image Prod.snd).card ≤ M.card := card_image_le
  have m {x : α × α} (hx : x ∈ M) : f x.1 = Sum.inl x.2 := (mem_filter.mp hx).2
  refine ⟨M,?_,by unfold d at big; omega,?_,?_⟩
  · intro x hx
    have e := edge x.1
    rw [m hx] at e
    exact e
  · intro x hx y hy eq
    exact Prod.ext eq (Sum.inl.inj ((m hx).symm.trans ((congrArg f eq).trans (m hy))))
  · intro x hx y hy eq
    exact Prod.ext (inj ((m hx).trans ((congrArg Sum.inl eq).trans (m hy).symm))) eq

variable {C B D w k n r : ℕ}

theorem matching (hw : 0 < w) (tests : Tests C D w) (eq : 2^w = k*n)
    (t : Fin r → Term w) (ht : ∀ j, (t j).Small B)
    (bound : r * (B*w+1)^4 * (k*2) ≤ 2^(w/D)) (b : Fin r → ℝ) :
    ∃ M : Finset (Quad w), M ⊆ Erasure.errors (C+4) t b ∧ k*2^w < 2*M.card ∧
      Set.InjOn Prod.fst (M : Set (Quad w)) ∧ Set.InjOn Prod.snd (M : Set (Quad w)) :=
  hall _ _ (many hw tests eq t ht bound b)

/-- One exponential allowance for the list and the same factor again
on top of the alphabet size in the number of disjoint errors. -/
theorem frequent (s : Separation) :
    ∃ A E : ℕ, 0 < E ∧ ∀ B : ℕ, ∃ᶠ w : ℕ in atTop,
      ∀ r : ℕ, r ≤ 2^(w/E) → ∀ t : Fin r → Term w, (∀ j, (t j).Small B) →
        ∀ b : Fin r → ℝ, ∃ M : Finset (Quad w), M ⊆ Erasure.errors A t b ∧
          2^(w/E)*2^w < 2*M.card ∧ Set.InjOn Prod.fst (M : Set (Quad w)) ∧ Set.InjOn Prod.snd (M : Set (Quad w)) := by
  obtain ⟨C,D,hd,f⟩ := s
  let E := (D+1)*2
  refine ⟨C+4,E,by unfold E; omega,fun B => ?_⟩
  apply (f.and_eventually ((eventually_gt_atTop 0).and (Digits.count hd (2*B+1)))).mono
  rintro w ⟨ok,hw,cost⟩ r hr t ht b
  have eq : 2^w = 2^(w/E) * (2:ℕ)^(w-w/E) := by
    rw [← pow_add,Nat.add_sub_of_le (Nat.div_le_self ..)]
  apply matching hw ok eq t ht _ b
  have twice : 2^(w/E)*2^(w/E) ≤ (2:ℕ)^(w/(D+1)) := by
    rw [← pow_add]
    apply Nat.pow_le_pow_right (by decide)
    unfold E
    rw [← Nat.div_div_eq_div_mul]
    omega
  have gap : (B*w+1)^4 * 2 ≤ ((2*B+1)*w+1)^4 := by
    have e : 2*(B*w+1) ≤ (2*B+1)*w+1 := by nlinarith
    apply le_trans _ (Nat.pow_le_pow_left e 4)
    rw [mul_pow]
    omega
  calc
    _ = r * 2^(w/E) * ((B*w+1)^4 * 2) := by ring
    _ ≤ _ := (Nat.mul_le_mul ((Nat.mul_le_mul_right _ hr).trans twice) gap).trans cost

end PrimeOrb.Rows
end
#print axioms PrimeOrb.Rows.hall
#print axioms PrimeOrb.Rows.matching
#print axioms PrimeOrb.Rows.frequent


namespace Orb30
open Finset FieldTarget FieldTarget.CylinderTest FieldTarget.AxisTables
open OAI.NumberTheory.Transcendence.Tensor.Diagonal.Crossing
open scoped Classical
/-- The real multipliers do not use the auxiliary integer exponent. -/
theorem face_matching {C D B w r k n : ℕ} (hw : 0 < w) (tests : Tests C D w)
    (eq : 2^w = k*n) (t : Fin r → Term w)
    (ht : ∀ j, (∀ x i a, |(t j).t₁ x i a| ≤ 2^(B*w)) ∧
      (∀ x i a, |(t j).t₂ x i a| ≤ 2^(B*w)) ∧
      (∀ x i a, |(t j).t₃ x i a| ≤ 2^(B*w)) ∧
      (∀ x i a, |(t j).t₄ x i a| ≤ 2^(B*w)))
    (bound : r*(B*w+1)^4*(k*2) ≤ 2^(w/D)) (b : Fin r → ℝ) :
    ∃ M : Finset (Quad w), M ⊆ PrimeOrb.Erasure.errors (C+4) t b ∧ k*2^w < 2*M.card ∧
      Set.InjOn Prod.fst (M : Set (Quad w)) ∧ Set.InjOn Prod.snd (M : Set (Quad w)) := by
  let u := fun j => { t j with e := 0 }
  have hu (j : Fin r) : (u j).Small B := by
    refine ⟨?_,(ht j)⟩
    change |(0:ℤ)| ≤ _
    rw [abs_zero]
    positivity
  exact PrimeOrb.Rows.matching hw tests eq u hu bound b
#print axioms face_matching
#print axioms PrimeOrb.Digits.equiv
end Orb30


namespace Orb30
open Finset FieldTarget FieldTarget.CylinderTest FieldTarget.AxisTables PrimeOrb
open OAI.NumberTheory.Transcendence.Tensor.Diagonal.Crossing
open scoped Classical
variable {w : ℕ}

noncomputable def swapped (w : ℕ) : Term w :=
  ⟨0,w,by omega, fun a _ t => if a=t then 1 else 0,
    fun b _ s => if b=s then 1 else 0, fun c _ s => if c=s then 1 else 0,
    fun d _ t => if d=t then 1 else 0,0⟩
noncomputable def adjacent (w : ℕ) : Term w :=
  ⟨w,0,by omega, fun a i _ => if a=i then 1 else 0,
    fun b i _ => if b=i then 1 else 0, fun c j _ => if c=j then 1 else 0,
    fun d j _ => if d=j then 1 else 0,0⟩

theorem binary_two (w : ℕ) : Binary (swapped w) ∧ Binary (adjacent w) := by
  constructor <;> refine ⟨?_,?_,?_,?_⟩ <;> intro x i j <;>
    dsimp only [swapped,adjacent] <;> split <;> norm_num

theorem first_perm (x y : Pair w) :
    CylinderTest.read (swapped w) (x,y) = if x.swap = y then 1 else 0 := by
  obtain ⟨a,b⟩ := x
  obtain ⟨c,d⟩ := y
  change (∑ _i : Fin 1, ∑ _j : Fin 1, ∑ s : Label w, ∑ t : Label w,
    (if a=t then (1:ℤ) else 0) * (if b=s then 1 else 0) *
      (if c=s then 1 else 0) * (if d=t then 1 else 0)) = _
  rw [Fintype.sum_unique,Fintype.sum_unique]
  rw [sum_eq_single b]
  · rw [sum_eq_single a]
    · by_cases h : b=c <;> by_cases g : a=d <;> simp [h,g,Prod.ext_iff,eq_comm]
    · intro t _ h; simp [Ne.symm h]
    · simp
  · intro s _ h; simp [Ne.symm h]
  · simp

theorem second_perm (x y : Pair w) :
    CylinderTest.read (adjacent w) ((x.1,y.1),(y.2,x.2)) = if x = y then 1 else 0 := by
  obtain ⟨a,d⟩ := x
  obtain ⟨b,c⟩ := y
  change (∑ i : Label w, ∑ j : Label w, ∑ _s : Fin 1, ∑ _t : Fin 1,
    (if a=i then (1:ℤ) else 0) * (if b=i then 1 else 0) *
      (if c=j then 1 else 0) * (if d=j then 1 else 0)) = _
  simp only [Fintype.sum_unique]
  rw [sum_eq_single a]
  · rw [sum_eq_single d]
    · by_cases h : a=b <;> by_cases g : d=c <;> simp [h,g,Prod.ext_iff,eq_comm]
    · intro j _ h; simp [Ne.symm h]
    · simp
  · intro i _ h; simp [Ne.symm h]
  · simp

theorem twocol (hw : 1 ≤ w) :
    ∃ x : Quad w, CylinderTest.read (swapped w) x = 0 ∧
      CylinderTest.read (adjacent w) x = 0 ∧ target x = 1 := by
  let a : Label w := ⟨1,Nat.one_lt_two_pow (by omega : w ≠ 0)⟩
  have ne : (0 : Label w) ≠ a := fun h => (by decide : (0:ℕ) ≠ 1) (congrArg Fin.val h)
  refine ⟨((0,a),(0,a)),?_,?_,by simp [target]⟩
  · rw [first_perm]; simp [ne,Ne.symm ne]
  · exact (second_perm ((0,a) : Pair w) ((a,0) : Pair w)).trans (by simp [ne])

/-- Sparse displacements cost one legal column for each occupied coordinate. -/
theorem sparse_displacement {r R : ℕ} (t : Fin r → Term w) (ht : ∀ j, Binary (t j))
    (F : (Quad w → ℝ) → ℝ)
    (h : ∀ (J : Type) [Fintype J] (W : J → Term w), Fintype.card J ≤ R →
      (∀ j, Binary (W j)) → ∀ c : J → ℝ, F (fun i => ∑ j, c j * CylinderTest.read (W j) i) = 0)
    (hr : r ≤ R) (c : Fin r → ℝ) (s : Finset (Quad w)) (hs : s.card < R-r+1)
    (x : Quad w → ℝ) (hx : ∀ i ∉ s, x i = 0) :
    F (fun i => (∑ j, c j * CylinderTest.read (t j) i) + x i) = 0 := by
  let J := Fin r ⊕ ↥s
  let W : J → Term w := Sum.elim t fun i => Erasure.cell i.val
  have hW (j : J) : Binary (W j) := by
    cases j with
    | inl i => exact ht i
    | inr i => exact Erasure.signs _
  have card : Fintype.card J ≤ R := by simp only [J,Fintype.card_sum,Fintype.card_fin,Fintype.card_coe]; omega
  refine Eq.trans (congrArg F ?_) (h J W card hW (Sum.elim c (fun j => x j.val)))
  funext i
  rw [Fintype.sum_sum_type]
  simp only [W,Sum.elim_inl,Sum.elim_inr,Erasure.delta,Int.cast_ite,Int.cast_one,Int.cast_zero,
    mul_ite,mul_one,mul_zero]
  by_cases hi : i ∈ s
  · rw [sum_eq_single (⟨i,hi⟩ : ↥s)]
    · simp
    · intro j _ hj
      exact ite_eq_right (fun h => hj (Subtype.ext h.symm))
    · simp
  · rw [hx i hi, sum_eq_zero (s:=univ) (f:=fun j : ↥s => if i = j.val then x j.val else 0)]
    intro j _
    have neq : i ≠ j.val := fun h => hi (h.symm ▸ j.property)
    simp [neq]

#print axioms binary_two
#print axioms first_perm
#print axioms second_perm
#print axioms twocol
#print axioms sparse_displacement
end Orb30


-- §9.4. Preserve the common exponent in PrimeOrbRounding29.lean:65.
namespace PrimeOrb.Grid
open Finset Filter FieldTarget FieldTarget.CylinderTest FieldTarget.AxisTables
open OAI.NumberTheory.Transcendence.Tensor.Diagonal.Crossing
open scoped Classical
set_option maxHeartbeats 1200000
variable {w A D : ℕ}
theorem commonExponent (hw : 5 ≤ w) (h : ¬ Tests (2*A+1) D w) :
    ∃ (r : ℕ) (t : Fin r → Term w),
      r ≤ 2 ^ (w / D) ∧ (∀ i, (t i).Small (2*A+7)) ∧
      (∀ i, (t i).e = -(((A+7)*w : ℕ) : ℤ)) ∧
      ∀ a b d f : Label w, ∃ z : ℤ,
        |(if a = d ∧ b = f then (1:ℝ) else 0)
          - (∑ i, (2:ℝ)^(t i).e * ↑((t i).contract a b d f))
          - 2^(A*w)*z| ≤ (2^(A*w):ℝ)⁻¹ := by
  unfold Tests at h
  push Not at h
  obtain ⟨r,t,hr,ht,bad⟩ := h
  obtain ⟨c,hc,ok⟩ := dyadic A w 1 (narrow hw) (card_quad w) (fun j => CylinderTest.read (t j))
    target (fun j => read_small (ht j)) (fun f hf hz => by
      by_contra ne
      exact bad ⟨f,hf,hz,ne⟩)
  let e := -(((A+7)*w : ℕ):ℤ)
  refine ⟨r,fun i => scale_by_budget (t i) (c i) e,hr,
    fun i => small_scaled (A := A) (P := 7) (ht i) (hc i),fun _ => rfl,?_⟩
  intro a b d g
  obtain ⟨z,hz⟩ := ok ((a,b),(d,g))
  refine ⟨z,?_⟩
  have hh (i : Fin r) : (scale_by_budget (t i) (c i) e).contract a b d g =
      c i * CylinderTest.read (t i) ((a,b),(d,g)) := by
    simp only [CylinderTest.read,Term.contract,scale_by_budget,mul_sum,mul_assoc]
    rfl
  have he (i : Fin r) : (scale_by_budget (t i) (c i) e).e = -(((A+(6+1))*w : ℕ):ℤ) := rfl
  simp only [hh,he]
  by_cases same : a = d ∧ b = g
  · simpa only [target,ite_eq_left same,Int.cast_one] using hz
  · simpa only [target,ite_eq_right same,Int.cast_zero] using hz


#print axioms commonExponent
end PrimeOrb.Grid


