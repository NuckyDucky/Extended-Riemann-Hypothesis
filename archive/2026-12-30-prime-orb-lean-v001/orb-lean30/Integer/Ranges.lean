import PrimeOrbEnergy29
import PrimeOrbShort29
import PrimeOrbFlagHeight29

-- ..\..\orb-phase2-29\simultaneous\unequal\PrimeOrbUnequal29.lean

/-!
# Pigeonhole with one alphabet size per coordinate

Adapt the interval argument of PrimeOrb.Box.box. The input alphabet
has cardinality N^(a i), while the k-th output has at most N^(r k)
possibilities. The exponents need not be equal.
-/
noncomputable section
namespace PrimeOrb.Unequal
open Finset
set_option maxHeartbeats 1700000

variable {I K : Type} [Fintype I] [Fintype K] {N b h m p q : ℕ}

theorem alphabets (W : K → I → ℤ) (a : I → ℕ) (r : K → ℕ)
    (hn : 1 < N) (size : ∀ k, ∑ i, (N:ℤ)^(a i) * |W k i| ≤ (N:ℤ)^(r k))
    (room : ∑ k, r k < ∑ i, a i) :
    ∃ z : I → ℤ, (∀ i, |z i| ≤ (N:ℤ)^(a i)) ∧
      (∀ k, ∑ i, z i * W k i = 0) ∧ ∃ i, z i ≠ 0 := by
  classical
  let X := ∀ i, Fin (N^(a i))
  let val (x : X) (k : K) := ∑ i, ((x i).val : ℤ) * W k i
  let low (k : K) := ∑ i, ((N:ℤ)^(a i) - 1) * min (W k i) 0
  have limit (x : X) (i) : ((x i).val:ℤ) < (N:ℤ)^(a i) := by
    exact_mod_cast (x i).isLt
  have bound (x : X) (k : K) : 0 ≤ val x k - low k ∧ val x k - low k < (N:ℤ)^(r k) := by
    unfold val low
    rw [← sum_sub_distrib]
    have point (i : I) :
        0 ≤ ((x i).val : ℤ)*W k i - ((N:ℤ)^(a i)-1)*min (W k i) 0 ∧
        ((x i).val : ℤ)*W k i - ((N:ℤ)^(a i)-1)*min (W k i) 0 + |W k i| ≤
          (N:ℤ)^(a i)*|W k i| := by
      have hi := limit x i
      have lo : 0 ≤ ((x i).val : ℤ) := by positivity
      rcases le_total 0 (W k i) with e|e
      · rw [min_eq_right e,abs_of_nonneg e,mul_zero,sub_zero]
        exact ⟨mul_nonneg lo e,by
          rw [← add_one_mul]
          exact mul_le_mul_of_nonneg_right (by omega) e⟩
      · rw [min_eq_left e,abs_of_nonpos e]
        constructor
        · exact sub_nonneg.mpr (mul_le_mul_of_nonpos_right (by omega) e)
        · linarith only [mul_nonpos_of_nonneg_of_nonpos lo e]
    refine ⟨sum_nonneg fun i _ => (point i).1,?_⟩
    by_cases ne : ∃ i, W k i ≠ 0
    · obtain ⟨j,hj⟩ := ne
      refine lt_of_lt_of_le ?_ (size k)
      exact sum_lt_sum (fun i _ => le_trans (le_add_of_nonneg_right (abs_nonneg _)) (point i).2)
        ⟨j,mem_univ _,lt_of_lt_of_le (lt_add_of_pos_right _ (abs_pos.mpr hj)) (point j).2⟩
    · push Not at ne
      simp only [ne,mul_zero,min_self,sub_self,sum_const_zero]
      positivity
  let code (x : X) (k : K) : Fin (N^(r k)) :=
    ⟨(val x k-low k).toNat,by
      have e := (bound x k).2
      have eq := Int.toNat_of_nonneg (bound x k).1
      rw [← eq] at e
      exact_mod_cast e⟩
  have small : Fintype.card (∀ k, Fin (N^(r k))) < Fintype.card X := by
    simp only [X,Fintype.card_pi,Fintype.card_fin,prod_pow_eq_pow_sum]
    exact Nat.pow_lt_pow_right hn room
  obtain ⟨x,y,ne,e⟩ := Fintype.exists_ne_map_eq_of_card_lt code small
  refine ⟨fun i => ((x i).val : ℤ) - (y i).val,?_,?_,?_⟩
  · intro i
    have := limit x i
    have := limit y i
    dsimp only
    rw [abs_le]
    constructor <;> omega
  · intro k
    have h := congrArg (fun z : Fin (N^(r k)) => (z.val:ℤ)) (congrFun e k)
    dsimp only [code] at h
    rw [Int.toNat_of_nonneg (bound x k).1,Int.toNat_of_nonneg (bound y k).1] at h
    simp only [sub_mul,sum_sub_distrib]
    exact sub_eq_zero.mpr (show val x k = val y k by omega)
  · by_contra! h
    exact ne (funext fun i => Fin.ext (by have := h i; omega))

def Standard (N m b h p q : ℕ) : Prop :=
  (h+b+5)*(q+p*m*(m+1)+m*m) ≤ h*(2*N*m)

def Weighted (N m b h p q : ℕ) : Prop :=
  2*(h+b+4)*q + (2*h+b+5)*p*m*(m+1)+2*h*m*m < 2*(2*h+b+1)*N*m

theorem same_height (hm : 0 < m) (hn : 0 < N) (old : Standard N m b h p q) :
    Weighted N m b h p q := by
  unfold Standard at old
  unfold Weighted
  linarith only [old,Nat.mul_pos hn hm,Nat.zero_le q,Nat.zero_le (p*m*(m+1)),
    Nat.zero_le (b*p*m*(m+1)),Nat.zero_le (m*m),Nat.zero_le (b*m*m),Nat.zero_le (b*N*m)]

theorem threshold (hm : 0 < m) (first : (b+2)*(p*m+m) ≤ b*N)
    (new : Weighted N m b h p q) : Standard N m b ((b+5)*(h+b+4)) p q := by
  have light : p*m+m ≤ N := by
    apply le_of_mul_le_mul_left _ (show 0 < b+2 by omega)
    exact first.trans (Nat.mul_le_mul_right N (by omega))
  have edges : p*m*(m+1)+2*m*m ≤ 2*N*m := by
    linarith only [Nat.mul_le_mul_left (p*m) (show m+1 ≤ 2*m by omega),
      Nat.mul_le_mul_right m light]
  unfold Weighted at new
  have room : (h+b+4)*(q+p*m*(m+1)+m*m) + 3*N*m ≤ (h+b+4)*(2*N*m) := by
    linarith only [new,Nat.mul_le_mul_left (b+4) edges,Nat.zero_le (p*m*(m+1))]
  have fit : q+p*m*(m+1)+m*m ≤ 2*N*m := by
    apply le_of_mul_le_mul_left _ (show 0 < h+b+4 by omega)
    exact (Nat.le_add_right _ _).trans room
  unfold Standard
  linarith only [Nat.mul_le_mul_left (b+5) room,Nat.mul_le_mul_left (b+5) fit,
    Nat.zero_le ((b+5)*N*m)]

end PrimeOrb.Unequal
end
#print axioms PrimeOrb.Unequal.alphabets
#print axioms PrimeOrb.Unequal.same_height
#print axioms PrimeOrb.Unequal.threshold

-- ..\..\orb-phase2-29\simultaneous\unequal\PrimeOrbUnequalFit29.lean

/-!
# Exact per-phase arithmetic for different alphabets

Reuse the same choices of k, e, u and b in PrimeOrbFlagHeight29.
Keep all three contributions to the second count separate.
-/
namespace PrimeOrb.UnequalFit
open Finset PrimeOrb.Flags PrimeOrb.Unequal
set_option maxHeartbeats 4500000
set_option maxRecDepth 7500

variable {w r b h i u e L R U V n P Q x : ℕ} {v : Fin r → ℕ}

def Fits (v : Fin r → ℕ) (w b h : ℕ) : Prop :=
  ∃ i m : ℕ, 0 < m ∧ 2*m ≤ 2^w ∧
    (b+2)*(p v w i*m+m) ≤ b*2^w ∧
    Weighted (2^w) m b h (p v w i) (q v i)

def Safe (U V b h L R : ℕ) : Prop :=
  ∃ k : ℕ, 0 < k ∧ 2*k ≤ U*V ∧
    (b+2)*(k*(V*R+4000)) ≤ b*(4000*U*V) ∧
    2*(h+b+4)*(4*L*U*U*V)+(2*h+b+5)*(k*(k+1)*R*V)+2*h*(4000*k*k) <
      2*(2*h+b+1)*k*(4000*U*V)

theorem boxes (hp : 0 < x) (hu : 0 < U) (hv : 0 < V) (hn : U*V*x ≤ n)
    (hl : 1000*Q ≤ L*U*n*x) (hr : 1000*4*U*x*P ≤ R*n)
    (ok : Safe U V b h L R) :
    ∃ m : ℕ, 0 < m ∧ 2*m ≤ n ∧ (b+2)*(P*m+m) ≤ b*n ∧
      Weighted n m b h P Q := by
  obtain ⟨k,hk,len,one,two⟩ := ok
  let D := 4000*U*V
  let Z := k*(V*R+4000)
  have hd : 0 < D := by unfold D; positivity
  have small : D*(P*(k*x)+k*x) ≤ Z*n := by
    unfold D Z
    linarith only [Nat.mul_le_mul_left (k*V) hr,Nat.mul_le_mul_left (4000*k) hn]
  have low : D*Q ≤ 4*L*U*U*V*n*x := by
    unfold D
    linarith only [Nat.mul_le_mul_left (4*U*V) hl]
  have high : D*(P*(k*x)*(k*x+1)) ≤ k*(k+1)*R*V*n*x := by
    unfold D
    have hx : n ≤ n*x := Nat.le_mul_of_pos_right n hp
    linarith only [Nat.mul_le_mul_left (k*V*(k*x+1)) hr,Nat.mul_le_mul_left (k*R*V) hx]
  have cross : D*(k*x)*(k*x) ≤ 4000*k*k*n*x := by
    unfold D
    linarith only [Nat.mul_le_mul_left (4000*k*k*x) hn]
  refine ⟨k*x,Nat.mul_pos hk hp,?_,?_,?_⟩
  · rw [← mul_assoc]
    exact (Nat.mul_le_mul_right _ len).trans hn
  · apply le_of_mul_le_mul_left _ hd
    simp only [D,Z] at small ⊢
    linarith only [Nat.mul_le_mul_left (b+2) small,Nat.mul_le_mul_right n one]
  · unfold Weighted
    apply lt_of_mul_lt_mul_left _ hd.le
    have hi := Nat.mul_lt_mul_of_pos_right two (Nat.mul_pos
      (lt_of_lt_of_le (Nat.mul_pos (Nat.mul_pos hu hv) hp) hn) hp)
    unfold D at low high cross ⊢
    linarith only [hi,Nat.mul_le_mul_left (2*(h+b+4)) low,
      Nat.mul_le_mul_left (2*h+b+5) high,Nat.mul_le_mul_left (2*h) cross]

theorem read_cost (low : w+u ≤ 2*i) (high : i+e+1 ≤ w)
    (l : 1000 * q v i ≤ L * 4^i) (r : 1000 * p v w i ≤ R * 4^(w-(i+1)))
    (ok : Safe (2^u) (4^(e+1)) b h L R) : Fits v w b h := by
  obtain ⟨x,hp,hn,hl,hr⟩ := Flags.normalize low high l r
  exact ⟨i,boxes hp (by positivity) (by positivity) hn hl hr ok⟩

theorem halves (hv : ∀ j, v j ≤ w) (hw : 5 ≤ w)
    (choose : ∀ a, a < 6 → a%2 = 1 →
      Safe (2^u) (4^(e+1)) b h (Halves.factor a) (Halves.factor (6-a)))
    (gap : Window v w 2 6 e u) : Fits v w b h := by
  obtain ⟨S,i,a,g,o,lo,hi⟩ := gap
  have lt := g.lt
  have ha : a = 1 ∨ a = 3 ∨ a = 5 := by omega
  have hb : 6-a = 1 ∨ 6-a = 3 ∨ 6-a = 5 := by omega
  have l := left_cost g (by decide) (by decide) (Halves.rate g.left ha) hw (by omega)
  have r := right_cost g (by decide) (by decide) (Halves.rate g.right hb) hw (by omega) hv
  exact read_cost lo hi l r (choose a lt o)

theorem eighths (hv : ∀ j, v j ≤ w) (hw : 5 ≤ w)
    (choose : ∀ a, a < 16 → a%2 = 1 →
      Safe (2^u) (4^(e+1)) b h (Eighths.factor a) (Eighths.factor (16-a)))
    (gap : Window v w 5 16 e u) : Fits v w b h := by
  obtain ⟨S,i,a,g,o,lo,hi⟩ := gap
  have lt := g.lt
  have ha : a = 1 ∨ a = 3 ∨ a = 5 ∨ a = 7 ∨ a = 9 ∨ a = 11 ∨ a = 13 ∨ a = 15 := by omega
  have hb : 16-a = 1 ∨ 16-a = 3 ∨ 16-a = 5 ∨ 16-a = 7 ∨ 16-a = 9 ∨ 16-a = 11 ∨
      16-a = 13 ∨ 16-a = 15 := by omega
  have l := left_cost g (by decide) (by decide) (Eighths.rate g.left ha) hw (by omega)
  have r := right_cost g (by decide) (by decide) (Eighths.rate g.right hb) hw (by omega) hv
  exact read_cost lo hi l r (choose a lt o)

open PrimeOrb.Eighteenths (bucket)

theorem eighteenths (hv : ∀ j, v j ≤ w) (hw : 6 ≤ w)
    (choose : ∀ a, a < 36 → a%2 = 1 →
      Safe (2^u) (4^(e+1)) b h (Eighteenths.factor (bucket a))
        (Eighteenths.factor (bucket (36-a))))
    (gap : Window v w 11 36 e u) : Fits v w b h := by
  obtain ⟨S,i,a,g,o,lo,hi⟩ := gap
  have lt := g.lt
  have pos := g.pos
  have ha : a ≤ 35 := by omega
  have hb : 36-a ≤ 35 := by omega
  have l := leftSix g (by decide) (by decide) (Eighteenths.ceiling ha)
    (Eighteenths.rate g.left ha) hw (by omega)
  have r := rightSix g (by decide) (by decide) (Eighteenths.ceiling hb)
    (Eighteenths.rate g.right hb) hw (by omega) hv
  exact read_cost lo hi l r (choose a lt o)

theorem table37 (a : ℕ) (ha : a < 6) (ho : a%2 = 1) :
    Safe (2^3) (4^(2+1)) 5 31 (Halves.factor a) (Halves.factor (6-a)) := by
  have cases : a = 1 ∨ a = 3 ∨ a = 5 := by omega
  rcases cases with rfl|rfl|rfl
  · exact ⟨8,by decide,by decide,by decide,by decide⟩
  · exact ⟨13,by decide,by decide,by decide,by decide⟩
  · exact ⟨24,by decide,by decide,by decide,by decide⟩

theorem height37 (v : Fin r → ℕ) (hv : ∀ j, v j ≤ w) (hr : 2*r+25 ≤ 3*w) :
    Fits v w 5 31 ∨ Fits (fun j => w-v j) w 5 31 := by
  rcases orient (A := 2) (B := 6) (e := 2) (u := 3) (by decide) v hv (by omega) with g|g
  · exact Or.inl (halves hv (by omega) table37 g)
  · exact Or.inr (halves (fun _ => Nat.sub_le ..) (by omega) table37 g)

theorem table27 (a : ℕ) (ha : a < 6) (ho : a%2 = 1) :
    Safe (2^8) (4^(4+1)) 4 22 (Halves.factor a) (Halves.factor (6-a)) := by
  have cases : a = 1 ∨ a = 3 ∨ a = 5 := by omega
  rcases cases with rfl|rfl|rfl
  · exact ⟨262,by decide,by decide,by decide,by decide⟩
  · exact ⟨410,by decide,by decide,by decide,by decide⟩
  · exact ⟨781,by decide,by decide,by decide,by decide⟩

theorem height27 (v : Fin r → ℕ) (hv : ∀ j, v j ≤ w) (hr : 2*r+52 ≤ 3*w) :
    Fits v w 4 22 ∨ Fits (fun j => w-v j) w 4 22 := by
  rcases orient (A := 2) (B := 6) (e := 4) (u := 8) (by decide) v hv (by omega) with g|g
  · exact Or.inl (halves hv (by omega) table27 g)
  · exact Or.inr (halves (fun _ => Nat.sub_le ..) (by omega) table27 g)

theorem table7286 (a : ℕ) (ha : a < 16) (ho : a%2 = 1) :
    Safe (2^5) (4^(3+1)) 38 7247 (Eighths.factor a) (Eighths.factor (16-a)) := by
  have cases : a = 1 ∨ a = 3 ∨ a = 5 ∨ a = 7 ∨ a = 9 ∨ a = 11 ∨ a = 13 ∨ a = 15 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨33,by decide,by decide,by decide,by decide⟩
  · exact ⟨46,by decide,by decide,by decide,by decide⟩
  · exact ⟨50,by decide,by decide,by decide,by decide⟩
  · exact ⟨60,by decide,by decide,by decide,by decide⟩
  · exact ⟨67,by decide,by decide,by decide,by decide⟩
  · exact ⟨74,by decide,by decide,by decide,by decide⟩
  · exact ⟨82,by decide,by decide,by decide,by decide⟩
  · exact ⟨123,by decide,by decide,by decide,by decide⟩

theorem height7286 (v : Fin r → ℕ) (hv : ∀ j, v j ≤ w) (hr : 5*r+97 ≤ 8*w) :
    Fits v w 38 7247 ∨ Fits (fun j => w-v j) w 38 7247 := by
  rcases orient (A := 5) (B := 16) (e := 3) (u := 5) (by decide) v hv (by omega) with g|g
  · exact Or.inl (eighths hv (by omega) table7286 g)
  · exact Or.inr (eighths (fun _ => Nat.sub_le ..) (by omega) table7286 g)

theorem table749 (a : ℕ) (ha : a < 16) (ho : a%2 = 1) :
    Safe (2^9) (4^(5+1)) 19 729 (Eighths.factor a) (Eighths.factor (16-a)) := by
  have cases : a = 1 ∨ a = 3 ∨ a = 5 ∨ a = 7 ∨ a = 9 ∨ a = 11 ∨ a = 13 ∨ a = 15 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨527,by decide,by decide,by decide,by decide⟩
  · exact ⟨711,by decide,by decide,by decide,by decide⟩
  · exact ⟨766,by decide,by decide,by decide,by decide⟩
  · exact ⟨970,by decide,by decide,by decide,by decide⟩
  · exact ⟨1080,by decide,by decide,by decide,by decide⟩
  · exact ⟨1153,by decide,by decide,by decide,by decide⟩
  · exact ⟨1266,by decide,by decide,by decide,by decide⟩
  · exact ⟨1988,by decide,by decide,by decide,by decide⟩

theorem height749 (v : Fin r → ℕ) (hv : ∀ j, v j ≤ w) (hr : 5*r+161 ≤ 8*w) :
    Fits v w 19 729 ∨ Fits (fun j => w-v j) w 19 729 := by
  rcases orient (A := 5) (B := 16) (e := 5) (u := 9) (by decide) v hv (by omega) with g|g
  · exact Or.inl (eighths hv (by omega) table749 g)
  · exact Or.inr (eighths (fun _ => Nat.sub_le ..) (by omega) table749 g)

theorem table65132 (a : ℕ) (ha : a < 36) (ho : a%2 = 1) :
    Safe (2^9) (4^(5+1)) 96 65035 (Eighteenths.factor (bucket a)) (Eighteenths.factor (bucket (36-a))) := by
  rcases Eighteenths.pair ha ho with ⟨l,r⟩|⟨l,r⟩|⟨l,r⟩|⟨l,r⟩|⟨l,r⟩|⟨l,r⟩|⟨l,r⟩ <;> rw [l,r]
  · exact ⟨570,by decide,by decide,by decide,by decide⟩
  · exact ⟨814,by decide,by decide,by decide,by decide⟩
  · exact ⟨830,by decide,by decide,by decide,by decide⟩
  · exact ⟨1024,by decide,by decide,by decide,by decide⟩
  · exact ⟨1214,by decide,by decide,by decide,by decide⟩
  · exact ⟨1240,by decide,by decide,by decide,by decide⟩
  · exact ⟨1839,by decide,by decide,by decide,by decide⟩

theorem height65132 (v : Fin r → ℕ) (hv : ∀ j, v j ≤ w) (hr : 11*r+361 ≤ 18*w) :
    Fits v w 96 65035 ∨ Fits (fun j => w-v j) w 96 65035 := by
  rcases orient36 (e := 5) (u := 9) v hv (by omega) with g|g
  · exact Or.inl (eighteenths hv (by omega) table65132 g)
  · exact Or.inr (eighteenths (fun _ => Nat.sub_le ..) (by omega) table65132 g)

theorem table22775 (a : ℕ) (ha : a < 36) (ho : a%2 = 1) :
    Safe (2^12) (4^(6+1)) 66 22708 (Eighteenths.factor (bucket a)) (Eighteenths.factor (bucket (36-a))) := by
  rcases Eighteenths.pair ha ho with ⟨l,r⟩|⟨l,r⟩|⟨l,r⟩|⟨l,r⟩|⟨l,r⟩|⟨l,r⟩|⟨l,r⟩ <;> rw [l,r]
  · exact ⟨4560,by decide,by decide,by decide,by decide⟩
  · exact ⟨6461,by decide,by decide,by decide,by decide⟩
  · exact ⟨6581,by decide,by decide,by decide,by decide⟩
  · exact ⟨8191,by decide,by decide,by decide,by decide⟩
  · exact ⟨9630,by decide,by decide,by decide,by decide⟩
  · exact ⟨9838,by decide,by decide,by decide,by decide⟩
  · exact ⟨14715,by decide,by decide,by decide,by decide⟩

theorem height22775 (v : Fin r → ℕ) (hv : ∀ j, v j ≤ w) (hr : 11*r+451 ≤ 18*w) :
    Fits v w 66 22708 ∨ Fits (fun j => w-v j) w 66 22708 := by
  rcases orient36 (e := 6) (u := 12) v hv (by omega) with g|g
  · exact Or.inl (eighteenths hv (by omega) table22775 g)
  · exact Or.inr (eighteenths (fun _ => Nat.sub_le ..) (by omega) table22775 g)

end PrimeOrb.UnequalFit
#print axioms PrimeOrb.UnequalFit.boxes
#print axioms PrimeOrb.UnequalFit.height37
#print axioms PrimeOrb.UnequalFit.height27
#print axioms PrimeOrb.UnequalFit.height7286
#print axioms PrimeOrb.UnequalFit.height749
#print axioms PrimeOrb.UnequalFit.height65132
#print axioms PrimeOrb.UnequalFit.height22775



-- ..\..\orb-phase2-29\simultaneous\unequal\PrimeOrbUnequalBox29.lean

/-!
# Separate alphabet sizes for the two strips

Adapt the same equations and pivot selection as PrimeOrbFlagBox29 and
PrimeOrbFlagSelect29. Only the integer count and mask bound change.
-/
noncomputable section
namespace PrimeOrb.Unequal
open Finset FieldTarget FieldTarget.AxisTables FieldTarget.CylinderTest
open OAI.NumberTheory.Transcendence.Tensor.Diagonal.Crossing
open PrimeOrb.Ordered (Steps earlier tri card_steps twice_tri)
open PrimeOrb.Flags
attribute [local instance 2000] instDecidableEqFin
set_option linter.concreteInstances false
set_option maxHeartbeats 3200000
set_option maxRecDepth 7800
variable {w b h m l r : ℕ} {P Q : Type}

def letters (b h : ℕ) : Var w m → ℕ := Sum.elim (fun _ => h+b+1) (fun _ => h)

def charge (b h : ℕ) : Eqs P Q m → ℕ :=
  Sum.elim (fun _ => h+b+4)
    (Sum.elim (fun _ => h+b+3) (Sum.elim (fun _ => h+2) (fun _ => h)))

def cost (b h : ℕ) (W : Data w m) : ℤ :=
  ∑ v, ((2:ℤ)^w)^(letters b h v) * |W v|

theorem row_cost (j : Fin m) (W : Label w → ℤ) (R : ℤ) :
    (∑ t, R * |row j W t|) = R * ∑ a, |W a| := by
  rw [Fintype.sum_prod_type,sum_comm,mul_sum]
  refine sum_congr rfl fun a _ => ?_
  simp [row,apply_ite abs]

theorem first_cost (j : Fin m) (W : Label w → ℤ) :
    cost b h (firstRow j W) = ((2:ℤ)^w)^(h+b+1) * ∑ a, |W a| := by
  rw [cost,Fintype.sum_sum_type]
  simp only [letters,firstRow,Sum.elim_inl,Sum.elim_inr,abs_zero,mul_zero,sum_const_zero,
    add_zero,row_cost]

theorem second_cost (j : Fin m) (W : Label w → ℤ) :
    cost b h (secondRow j W) = ((2:ℤ)^w)^h * ∑ a, |W a| := by
  rw [cost,Fintype.sum_sum_type]
  simp only [letters,secondRow,Sum.elim_inl,Sum.elim_inr,abs_zero,mul_zero,sum_const_zero,
    zero_add,row_cost]

theorem row_bound (W : Label w → ℤ) (hm : ∀ a, |W a| ≤ 2^w) :
    ∑ a, |W a| ≤ ((2:ℤ)^w)^2 := by
  refine (sum_le_sum (s := univ) (fun a _ => hm a)).trans ?_
  simp [Label,sq]

theorem coeff_cost (d : Fin m → Label w) (x : Columns w m) (U : Form w)
    (hn : 2*m ≤ 2^w) (hx : ∀ j a, |x j a| ≤ 2^(b*w))
    (hU : ∀ a u, |U a u| ≤ 2^w) :
    cost b h (coeff d x U) ≤ ((2:ℤ)^w)^(h+b+4) := by
  let N := (2:ℤ)^w
  have pos : 0 < N := by unfold N; positivity
  have elem (v : Var w m) : N^(letters b h v) * |coeff d x U v| ≤ N^(h+b+2) := by
    rcases v with v|v
    · change N^(h+b+1)*|U v.2 (d v.1)| ≤ _
      rw [show h+b+2 = h+b+1+1 by omega,pow_succ]
      exact mul_le_mul_of_nonneg_left (hU _ _) (by positivity)
    · change N^h * |coeff d x U (Sum.inr v)| ≤ _
      have z := bound_coeff d x U hx hU (Sum.inr v)
      rw [mul_comm (b+2) w,pow_mul] at z
      rw [show h+b+2 = h+(b+2) by omega,pow_add N h (b+2)]
      exact mul_le_mul_of_nonneg_left z (by positivity)
  have count : (Fintype.card (Var w m):ℤ) ≤ N^2 := by
    unfold N
    rw [slots]
    exact_mod_cast (show 2*2^w*m ≤ ((2:ℕ)^w)^2 by
      linarith only [Nat.mul_le_mul_left (2^w) hn])
  refine (sum_le_sum (s := univ) (fun v _ => elem v)).trans ?_
  rw [sum_const,card_univ,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right count (show 0 ≤ N^(h+b+2) by positivity)).trans ?_
  change N^2 * N^(h+b+2) ≤ N^(h+b+4)
  rw [← pow_add,show 2+(h+b+2) = h+b+4 by omega]

theorem room [Fintype P] [Fintype Q]
    (cond : Weighted (2^w) m b h (Fintype.card P) (Fintype.card Q)) :
    (∑ k : Eqs P Q m, charge b h k) < ∑ i : Var w m, letters b h i := by
  simp only [Eqs,Var,Fintype.sum_sum_type,charge,letters,Sum.elim_inl,Sum.elim_inr,sum_const,card_univ,
    Fintype.card_prod,Fintype.card_fin,Label,card_steps,smul_eq_mul]
  unfold Weighted at cond
  linarith only [cond,congrArg (fun t : ℕ => (2*h+b+5)*Fintype.card P*t) (twice_tri m)]

theorem build [Fintype P] [Fintype Q] (A B : P → Form w) (U : Q → Form w)
    (d c : Fin m → Label w) (x : Columns w m)
    (hw : 0 < w) (hn : 2*m ≤ 2^w)
    (hA : ∀ i a u, |A i a u| ≤ 2^w) (hB : ∀ i a u, |B i a u| ≤ 2^w)
    (hU : ∀ i a u, |U i a u| ≤ 2^w) (hx : ∀ j a, |x j a| ≤ 2^(b*w))
    (cond : Weighted (2^w) m b h (Fintype.card P) (Fintype.card Q)) :
    ∃ z, Good A B U d c x z (h+b+1) ∧ (∀ j u, |G z j u| ≤ 2^(h*w)) := by
  let W : Eqs P Q m → Data w m := Sum.elim (fun i => coeff d x (U i))
    (Sum.elim (fun t => firstRow (earlier t.1) (fun a => A t.2 a (d t.1.1)))
      (Sum.elim (fun t => secondRow (earlier t.1) (fun a => B t.2 a (c t.1.1)))
        (fun t => secondRow t.1 (fun a => if a = d t.2 then 1 else 0))))
  let N := (2:ℤ)^w
  have pos : 0 < N := by unfold N; positivity
  have charge_bound (k : Eqs P Q m) :
      cost b h (W k) ≤ N^(charge b h k) := by
    rcases k with i|t|t|t <;> dsimp only [W,charge,Sum.elim_inl,Sum.elim_inr]
    · exact coeff_cost d x _ hn hx (hU i)
    · rw [first_cost]
      refine (mul_le_mul_of_nonneg_left
        (row_bound _ (fun a => hA t.2 a (d t.1.1))) (by positivity)).trans ?_
      change N^(h+b+1) * N^2 ≤ N^(h+b+3)
      rw [← pow_add,show h+b+1+2 = h+b+3 by omega]
    · rw [second_cost]
      refine (mul_le_mul_of_nonneg_left
        (row_bound _ (fun a => hB t.2 a (c t.1.1))) (by positivity)).trans ?_
      change N^h * N^2 ≤ N^(h+2)
      rw [← pow_add]
    · rw [second_cost]
      simp [apply_ite abs,N]
  have high : 1 < (2:ℕ)^w := Nat.one_lt_two_pow hw.ne'
  obtain ⟨z,hz,ker,act⟩ := alphabets W (letters b h) (charge b h) high
    (fun k => by simpa only [Nat.cast_pow,Nat.cast_ofNat,cost,N] using charge_bound k)
    (room cond)
  have bits (v : Var w m) : |z v| ≤ 2^(letters b h v*w) := by
    rw [mul_comm _ w,pow_mul]
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using hz v
  refine ⟨z,⟨?_,act,?_,?_,?_,?_⟩,fun j a => bits (.inr (j,a))⟩
  · intro v
    apply (bits v).trans
    apply pow_le_pow_right₀ (by decide)
    apply Nat.mul_le_mul_right
    cases v <;> simp [letters] <;> omega
  · intro i
    rw [eval]
    exact ker (.inl i)
  · intro j k hj i
    let t : Steps m := ⟨k,⟨j.val,Nat.lt_succ_of_le hj⟩⟩
    rw [← eval_first z j (fun a => A i a (d k))]
    exact ker (.inr (.inl (t,i)))
  · intro j k hj i
    let t : Steps m := ⟨k,⟨j.val,Nat.lt_succ_of_le hj⟩⟩
    rw [← eval_second z j (fun a => B i a (c k))]
    exact ker (.inr (.inr (.inl (t,i))))
  · intro j k
    have eq := ker (.inr (.inr (.inr (j,k))))
    change (∑ v, z v * secondRow j (fun a => if a = d k then 1 else 0) v) = 0 at eq
    rw [eval_second] at eq
    simpa [mul_ite] using eq

theorem mask_bound {d c : Fin m → Label w} {x : Columns w m} {z : Data w m}
    {A B : P → Form w} {U : Q → Form w}
    (hd : Function.Injective d) (hn : m ≤ 2^w)
    (hx : Frame A d x c b) (hz : Good A B U d c x z (h+b+1))
    (hg : ∀ j u, |G z j u| ≤ 2^(h*w)) :
    ∀ p, |mask d x z p| ≤ 2^((h+b+1)*w) := by
  rintro ⟨a,u⟩
  by_cases yes : ∃ j, d j = u
  · obtain ⟨j,rfl⟩ := yes
    simpa only [mask,hd.eq_iff,sum_ite_eq',mem_univ,ite_true,hz.cross,
      mul_zero,sum_const_zero,add_zero] using
      (show |Y z j a| ≤ 2^((h+b+1)*w) from hz.bound (.inl (j,a)))
  · push Not at yes
    simp only [mask,yes,if_false,sum_const_zero,zero_add]
    apply (abs_sum_le_sum_abs ..).trans
    calc
      _ ≤ ∑ _ : Fin m, (2:ℤ)^(b*w)*2^(h*w) := by
        apply sum_le_sum
        intro j _
        rw [abs_mul]
        exact mul_le_mul (hx.bound j a) (hg j u) (abs_nonneg _) (by positivity)
      _ ≤ (2:ℤ)^w * (2^(b*w)*2^(h*w)) := by
        rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hn) (by positivity)
      _ = _ := by rw [← pow_add,← pow_add,show w+(b*w+h*w) = (h+b+1)*w by ring]

theorem strips [Fintype P] [Fintype Q] (A B : P → Form w) (U : Q → Form w)
    (hw : 0 < w) (hn : 2*m ≤ 2^w) (hb : 0 < b)
    (hA : ∀ i a u, |A i a u| ≤ 2^w) (hB : ∀ i a u, |B i a u| ≤ 2^w)
    (hU : ∀ i a u, |U i a u| ≤ 2^w)
    (space : (b+2)*(Fintype.card P*m+m) ≤ b*2^w)
    (cond : Weighted (2^w) m b h (Fintype.card P) (Fintype.card Q)) :
    ∃ (F : Pair w → ℤ) (q : Pair w), (∀ p, |F p| ≤ 2^((h+b+1)*w)) ∧ F q ≠ 0 ∧
      (∀ i, ∑ p, F p * U i p.1 p.2 = 0) ∧ Vanish A B F q := by
  have len : m ≤ 2^w := by omega
  let d : Fin m → Label w := Fin.castLE len
  have hd : Function.Injective d := fun _ _ eq => Fin.ext (congrArg (fun a : Label w => a.val) eq)
  obtain ⟨x,c,hx⟩ := frame A d hw hb hA space m le_rfl
  obtain ⟨z,hz,hg⟩ := build A B U d c x hw hn hA hB hU hx.bound cond
  obtain ⟨q,hq,hkill⟩ := chooseOutput hd hx hz
  exact ⟨mask d x z,q,mask_bound hd len hx hz hg,hq,hz.kill,hkill⟩

end PrimeOrb.Unequal
end
#print axioms PrimeOrb.Unequal.build
#print axioms PrimeOrb.Unequal.mask_bound
#print axioms PrimeOrb.Unequal.strips

-- ..\..\orb-phase2-29\simultaneous\unequal\PrimeOrbUnequalHeight29.lean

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



-- ..\..\orb-phase2-29\schedules\Packing.lean

/-!
# Choosing the common compression scale after the widths

The two compression calls use disjoint portions of a geometrically increasing
sequence. Neither sequence has to hit prescribed slots. The intermediate
entries pay for the integral choice of scale and the record count of the first
compression. They need no patch. Counting every thirteenth occupied dyadic
interval gives a density estimate on intervals of integer tests.
-/

noncomputable section
namespace PrimeOrb.Schedules
open Filter OAI.NumberTheory.Transcendence.Tensor.Diagonal
open Grammar Grammar.Params PrimeOrb.Schedule
open scoped Classical
set_option linter.concreteInstances false
set_option exponentiation.threshold 6200
set_option maxHeartbeats 2200000
set_option maxRecDepth 7000

variable {d R g K j a N : ℕ} {W : ℕ → ℕ} {s : Scale} {p : Params}

/-- No patch assumption enters the geometric growth estimate. -/
theorem skip (grow : ∀ i < N, 4096 * W i ≤ W (i+1))
    (i l : ℕ) (hi : i+l ≤ N) : 2^(12*l) * W i ≤ W (i+l) := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [Nat.mul_succ, pow_add, mul_comm _ (2^12), mul_assoc]
    exact (Nat.mul_le_mul_left 4096 (ih (by omega))).trans (grow (i+l) hi)

theorem ordered (grow : ∀ i < N, 4096 * W i ≤ W (i+1))
    {i j : ℕ} (h : i ≤ j) (hj : j ≤ N) : W i ≤ W j := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le h
  exact (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))).trans (skip grow i l hj)

/-- Choose an integer scale after seeing the positions of the successful calls.
The gap g may be fixed independently of R. -/
theorem split_scale (hr : 0 < R) (hd : 0 < d) (hg : 1001 ≤ g) (gr : g ≤ R)
    (lo : 2^(1000*(d*R)) ≤ W 0) (hi : W (2*R+g) ≤ 2^(1001*(d*R)))
    (grow : ∀ i < 2*R+g, 4096 * W i ≤ W (i+1)) :
    ∃ T v, d*R ≤ T ∧ T ≤ 2*d*R ∧ W R ≤ 2^v ∧ g+v ≤ 1000*T ∧
      2^(1000*T+1) ≤ W (R+g) := by
  let j := Nat.log 2 (W R)
  have left := lo.trans (ordered grow (show 0 ≤ R by omega) (by omega))
  have right := (ordered grow (show R ≤ 2*R+g by omega) le_rfl).trans hi
  have pos : 0 < W R := (Nat.pow_pos (by decide : 0 < 2)).trans_le left
  have lower : 1000*(d*R) ≤ j := Nat.le_log_of_pow_le (by decide) left
  have base : 2^j ≤ W R := Nat.pow_log_le_self 2 pos.ne'
  have upper := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (base.trans right)
  have dr : R ≤ d*R := Nat.le_mul_of_pos_left R hd
  let T := (j+g)/1000+1
  have coarse : j+g+1 ≤ 1000*T ∧ 1000*T ≤ j+g+1000 := by unfold T; omega
  refine ⟨T,j+1,by omega,?_,(Nat.lt_pow_succ_log_self (by decide : 1 < 2) (W R)).le,
    by omega,?_⟩
  · rw [mul_assoc]; omega
  · calc
      2^(1000*T+1) ≤ 2^(12*g+j) := Nat.pow_le_pow_right (by decide) (by omega)
      _ = 2^(12*g) * 2^j := pow_add _ _ _
      _ ≤ 2^(12*g) * W R := Nat.mul_le_mul_left _ base
      _ ≤ W (R+g) := skip grow _ _ (by omega)

/-- The pointwise contradiction needs just these two paths at one scale. -/
theorem collide {e : ℕ} {X Y : ℕ → ℕ} (sep : Separators p e)
    (pa : Flex.Path p Two.size Two.volumeA e s R (s.B 100) (s.B 1000/4) X)
    (pb : Flex.Path p Two.size Recut.recutIndex e s R (s.B 1000+10) (s.B (10000+100)) Y) :
    False := by
  let : HasPanelCert := @HasPanelCert.assemblyStep HasNames.assemblyStep
  let : HasOpenLift := HasOpenLift.assemblyStep
  let : SparseGenus := SparseGenus.assemblyStep
  have pos : 0 < s.arity := (Nat.mul_pos s.L_pos s.n_pos).trans_le (Nat.le_add_left ..)
  apply Slots.pointwise s
  · intro q small
    obtain ⟨c,hc⟩ := pa.compress (S := fun _ : Unit => q) 900 (Nat.div_le_self _ _)
      (fun r _ => sep (area Two.size s r)) (fun _ => pos) (fun _ => small)
    exact ⟨c,hc ()⟩
  · intro S small
    obtain ⟨c,_⟩ := pb.compress (S := S) 10000 le_rfl
      (fun r _ => sep (area Two.size s r)) Recut.terminals_pos small
    exact ⟨c⟩

/-- The two blocks are [0,R) and [R+g,2R+g). The other samples are spacers. -/
def Blocked (p : Params) (d R g : ℕ) : Prop :=
  ∀ W : ℕ → ℕ, 2^(1000*(d*R)) ≤ W 0 → W (2*R+g) ≤ 2^(1001*(d*R)) →
    (∀ i < 2*R+g, 4096 * W i ≤ W (i+1)) →
    ¬ ((∀ i < R, p.CanPatch (W i)) ∧ (∀ i < R, p.CanPatch (W (R+g+i))))

theorem packing (d : ℕ) (hd : 0 < d) (a : ℕ) (ha : 0 < a)
    (formula : a = 2^((Two.size+1)*(2*d))) :
    ∃ K, ∃ hk : 0 < K, ∃ g, ∀ M, ∀ᶠ R : ℕ in atTop,
      Blocked (parameters a ha K M hk) d R g := by
  obtain ⟨K,e,hK,sep⟩ := @HasSeparator.scheme HasSeparator.assemblyStep (12*a)
  let g := 1001 + 4*(K+4)
  refine ⟨K,hK,g,fun M => ?_⟩
  let p := parameters a ha K M hK
  obtain ⟨U,hu⟩ := eventually_atTop.mp (every_scale.and (eventually_comap.mp (Slots.ready p e)))
  filter_upwards [eventually_ge_atTop U,eventually_ge_atTop g] with R hR gr
  intro W lo hi grow calls
  have hg : 1001 ≤ g := Nat.le_add_right _ _
  have hr : 0 < R := by omega
  obtain ⟨T,v,tl,tu,sv,av,bv⟩ := split_scale hr hd hg gr lo hi grow
  have dr : R ≤ d*R := Nat.le_mul_of_pos_left R hd
  obtain ⟨⟨s,hs⟩,h⟩ := hu T (by omega)
  have bd := h s hs
  subst T
  have shrink : 1 < p.a := by
    change 1 < a
    rw [formula]
    exact Nat.one_lt_two_pow (Nat.mul_pos (Nat.succ_pos _) (by omega)).ne'
  have stock : s.B Two.size ≤ p.a^R := by
    change s.B Two.size ≤ a^R
    rw [s.B_eq,formula,← pow_mul,mul_assoc]
    exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul (Nat.le_succ _) tu)
  have late : 4*(p.K+4) ≤ 2^g :=
    (show 4*(K+4) ≤ g by unfold g; omega).trans Nat.lt_two_pow_self.le
  have low (i) (h : i ≤ 2*R+g) : s.B 1 ≤ W i := by
    rw [s.B_one]
    rw [mul_assoc] at tu
    exact (Nat.pow_le_pow_right (by decide) (by omega)).trans
      (lo.trans (ordered grow (Nat.zero_le _) h))
  have high (i) (h : i ≤ 2*R+g) : W i ≤ width 1005 s s.T := by
    refine (ordered grow h le_rfl).trans (hi.trans (le_trans ?_ (start_width 1005 s s.T)))
    rw [s.B_eq]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have ia : s.B Two.size * 2^(s.B 100) ≤ 2^(W 0) := by
    rw [s.B_eq Two.size,← pow_add]
    have x := bd.left
    rw [s.B_eq Two.size, ← pow_add, s.B_eq 101] at x
    rw [mul_assoc] at tu
    apply Nat.pow_le_pow_right (by decide)
    exact ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp x).trans
      ((Nat.pow_le_pow_right (by decide) (by omega)).trans lo)
  have ib : s.B Two.size * 2^(s.B 1000+10) ≤ 2^(W (R+g+0)) := by
    rw [s.B_eq Two.size,← pow_add]
    have y := bd.right.trans (s.B_mono (by decide : 1 ≤ 1000))
    have t := s.T_pos
    rw [Nat.add_mul] at y
    apply Nat.pow_le_pow_right (by decide)
    apply le_trans _ bv
    rw [pow_succ,← s.B_eq]
    omega
  have fa : (p.K+1)*W R + 3 ≤ s.B 1000/4 := by
    apply Slots.finish late sv
    rw [s.B_eq]
    exact Nat.div_le_div_right (Nat.pow_le_pow_right (by decide) av)
  have fb : (p.K+1)*W (R+g+R) + 3 ≤ s.B (10000+100) := by
    rw [show R+g+R = 2*R+g by omega]
    apply Slots.finish late hi
    rw [s.B_eq]
    exact (Nat.div_le_self _ _).trans (Nat.pow_le_pow_right (by decide) (by omega))
  refine collide (p := p) (s := s) (R := R) (X := W) (Y := fun i => W (R+g+i))
    (e := e) sep ?_ ?_
  · exact ⟨bd.first,hr,by omega,shrink,stock,ia,fun i h => low i (by omega),
      fun i h => high i (by omega),fun i h => grow i (by omega),calls.1,fa⟩
  · exact ⟨bd.second,hr,by omega,shrink,stock,ib,fun i h => low _ (by omega),
      fun i h => high _ (by omega),fun i h => grow _ (by omega),calls.2,fb⟩

end PrimeOrb.Schedules
end
#print axioms PrimeOrb.Schedules.packing

-- ..\..\orb-phase2-29\schedules\Density.lean

/-!
# Quantitative concentration of the missing patch argument

Count the integer exponents k for which even one test in [2^k,2^(k+n)] fails.
The offset e comes from the doubling of the patch variable and the fixed divisor.
-/
noncomputable section
namespace PrimeOrb.Schedules
open Filter FieldTarget.CylinderTest OAI.NumberTheory.Transcendence.Tensor.Diagonal
open Grammar Grammar.Params PrimeOrb.Schedule PrimeOrb.Descent
open scoped Classical
set_option linter.concreteInstances false
set_option exponentiation.threshold 6200
set_option maxHeartbeats 2200000
set_option maxRecDepth 7000

variable {d R g n e J k t N : ℕ} {p : Params}

theorem spacing {f : ℕ → ℕ} (inc : ∀ i j, i < j → j < N → f i < f j)
    (i l : ℕ) (hi : i+l < N) : f i + l ≤ f (i+l) := by
  induction l with
  | zero => simp
  | succ l ih =>
    exact Nat.succ_le_of_lt ((ih (by omega)).trans_lt (inc (i+l) (i+l+1) (by omega) hi))

/-- If a patch is usable somewhere in each selected interval, there can
be at most (n+13)(2R+g) selected exponents. The intervals may overlap. -/
theorem count (stop : Blocked p d R g) (n e : ℕ) (S : Finset ℕ)
    (occupied : ∀ k ∈ S, 1000*(d*R) ≤ k+e ∧ k+e+n+1 ≤ 1001*(d*R) ∧
      ∃ w, 2^(k+e) ≤ w ∧ w ≤ 2^(k+e+n+1) ∧ p.CanPatch w) :
    S.card ≤ (n+13)*(2*R+g) := by
  by_contra! many
  let index (i : ℕ) := if h : i < S.card then S.orderEmbOfFin rfl ⟨i,h⟩ else 0
  have mem (i) (hi : i < S.card) : index i ∈ S := by
    simp only [index, dite_eq_left hi]
    exact S.orderEmbOfFin_mem _ _
  have inc (i j) (lt : i < j) (hj : j < S.card) : index i < index j := by
    simp only [index, dite_eq_left hj, dite_eq_left (lt.trans hj)]
    exact (S.orderEmbOfFin rfl).strictMono (show (⟨i,lt.trans hj⟩ : Fin S.card) < ⟨j,hj⟩ from lt)
  have take (k : ℕ) : ∃ w, k ∈ S → 2^(k+e) ≤ w ∧ w ≤ 2^(k+e+n+1) ∧ p.CanPatch w := by
    by_cases h : k ∈ S
    · obtain ⟨w,hw⟩ := (occupied k h).2.2
      exact ⟨w,fun _ => hw⟩
    · exact ⟨0,fun q => (h q).elim⟩
  choose f hf using take
  let a (i : ℕ) := index ((n+13)*i)
  let W (i : ℕ) := f (a i)
  have bound (i) (hi : i ≤ 2*R+g) : (n+13)*i < S.card :=
    (Nat.mul_le_mul_left _ hi).trans_lt many
  have avail (i) (hi : i ≤ 2*R+g) : a i ∈ S := mem _ (bound i hi)
  have data (i) (hi : i ≤ 2*R+g) :
      2^(a i+e) ≤ W i ∧ W i ≤ 2^(a i+e+n+1) ∧ p.CanPatch (W i) := hf _ (avail i hi)
  apply stop W
  · exact (Nat.pow_le_pow_right (by decide) (occupied _ (avail 0 (by omega))).1).trans
      (data 0 (by omega)).1
  · exact (data _ le_rfl).2.1.trans (Nat.pow_le_pow_right (by decide)
      (occupied _ (avail _ le_rfl)).2.1)
  · intro i hi
    have h : a i + (n+13) ≤ a (i+1) := by
      unfold a
      rw [Nat.mul_succ]
      apply spacing inc
      rw [← Nat.mul_succ]
      exact bound _ hi
    calc
      4096 * W i ≤ 2^12 * 2^(a i+e+n+1) := Nat.mul_le_mul_left _ (data i hi.le).2.1
      _ = 2^(12+(a i+e+n+1)) := (pow_add _ _ _).symm
      _ ≤ 2^(a (i+1)+e) := Nat.pow_le_pow_right (by decide) (by omega)
      _ ≤ W (i+1) := (data _ hi).1
  · exact ⟨fun i hi => (data i (by omega)).2.2,fun i hi => (data _ (by omega)).2.2⟩

/-- Choosing W = ceil(tJ/2) costs precisely the shift floor(log₂ J) - 1
and at most one extra exponent in the covering interval. -/
theorem recenter (hj : 2 ≤ J) (he : e = Nat.log 2 J - 1)
    (lo : 2^k ≤ t) (hi : t ≤ 2^(k+n)) :
    2^(k+e) ≤ (t*J+1)/2 ∧ (t*J+1)/2 ≤ 2^(k+e+n+1) := by
  have hpos := Nat.log_pos (by decide : 1 < 2) hj
  have shift : Nat.log 2 J = e+1 := by omega
  have lower : 2^(k+e)*2 ≤ t*J := by
    rw [← pow_succ, Nat.add_assoc, ← shift, pow_add]
    exact Nat.mul_le_mul lo (Nat.pow_log_le_self 2 (by omega))
  have upper : t*J < 2^(k+e+n+1)*2 := by
    have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) J
    rw [← pow_succ, show k+e+n+1+1 = k+n+(Nat.log 2 J).succ by omega, pow_add]
    exact (Nat.mul_le_mul_right _ hi).trans_lt (Nat.mul_lt_mul_of_pos_left h
      (Nat.pow_pos (by decide)))
  omega

def exceptions (C D d R e n : ℕ) : Finset ℕ :=
  (Finset.Ico (1000*(d*R)-e) (1001*(d*R)-e-n)).filter
    (fun k => ∃ t, 2^k ≤ t ∧ t ≤ 2^(k+n) ∧ ¬ Tests C D t)

/-- The constants precede R and n. There are dR-n candidate exponents once
R is large. Each exponent outside the exceptional set supplies every integer
test width from 2^k through 2^(k+n), including the two endpoints. -/
theorem density (d : ℕ) (hd : 0 < d) :
    ∃ C D e g : ℕ, 0 < D ∧ ∀ᶠ R : ℕ in atTop, ∀ n : ℕ,
      (exceptions C D d R e n).card ≤ (n+13)*(2*R+g) := by
  obtain ⟨a,ha,eq⟩ := choose_parameter ((Two.size+1)*(2*d))
  obtain ⟨K,hK,g,h⟩ := packing d hd a ha eq
  let M := 12000*K+3
  let p := parameters a ha K M hK
  let J := divisor K
  let e := Nat.log 2 J - 1
  have hj : 2 ≤ J := by
    have hv : 0 < 4*K := by omega
    exact Nat.succ_le_succ (Nat.mul_pos hv hv)
  obtain ⟨C,D,hD,atWidth⟩ := failed_patch_by_energy K p.L p.H
  obtain ⟨u,hu⟩ := eventually_atTop.mp atWidth
  refine ⟨C,D,e,g,hD,?_⟩
  filter_upwards [h M,eventually_ge_atTop u] with R stop late
  intro n
  refine count stop n e _ ?_
  intro k hk
  obtain ⟨mem,t,lo,hi,bad⟩ := Finset.mem_filter.mp hk
  obtain ⟨left,right⟩ := Finset.mem_Ico.mp mem
  have lower : 1000*(d*R) ≤ k+e := by omega
  have upper : k+e+n+1 ≤ 1001*(d*R) := by omega
  obtain ⟨l,r⟩ := recenter (e := e) hj rfl lo hi
  refine ⟨lower,upper,(t*J+1)/2,l,r,?_⟩
  by_contra no
  have enough : u ≤ 2*((t*J+1)/2) := by
    have size : k+e < 2^(k+e) := Nat.lt_two_pow_self
    have dr : R ≤ d*R := Nat.le_mul_of_pos_left R hd
    omega
  have yes : Tests C D (2*((t*J+1)/2)/J) := hu _ enough no
  rw [Bands.exact_index hj] at yes
  exact bad yes

end PrimeOrb.Schedules
end
#print axioms PrimeOrb.Schedules.count
#print axioms PrimeOrb.Schedules.recenter
#print axioms PrimeOrb.Schedules.density



-- ..\..\orb-phase2-29\schedules\Grids.lean

/-!
# Simultaneous test intervals at prescribed powers of one base

Choose a finite set of positive integer exponents. A density estimate at
several integral dilations of the same R leaves one common exponent k.
-/
noncomputable section
namespace PrimeOrb.Schedules
open Filter FieldTarget.CylinderTest
open scoped Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 7000

/-- All simultaneous families within the stated budget use the same C,D.
The threshold on R may depend on the family and n. -/
theorem grids (d : ℕ) (hd : 0 < d) :
    ∃ C D : ℕ, 0 < D ∧ ∀ (A : Finset ℕ) (n : ℕ), (∀ a ∈ A, 0 < a) →
      2*(n+13)*(∑ a ∈ A, a) < d → ∀ᶠ R : ℕ in atTop,
      ∃ k, 1000*(d*R) ≤ k ∧ k < 1001*(d*R) ∧
        ∀ a ∈ A, ∀ t : ℕ, 2^(a*k) ≤ t → t ≤ 2^(a*k+n) → Tests C D t := by
  obtain ⟨C,D,e,g,hD,h⟩ := density d hd
  obtain ⟨u,hu⟩ := eventually_atTop.mp h
  refine ⟨C,D,hD,?_⟩
  intro A n pos room
  filter_upwards [eventually_ge_atTop u,eventually_gt_atTop (A.card*((n+13)*g) + e + n)]
    with R late paid
  let I := Finset.Ico (1000*(d*R)) (1001*(d*R)-e-n)
  let E (a : ℕ) := exceptions C D d (a*R) e n
  let bad (a : ℕ) := I.filter (fun k => a*k ∈ E a)
  have bound (a) (ha : a ∈ A) :
      (bad a).card ≤ (2*(n+13)*R)*a + (n+13)*g := by
    apply le_trans (b := (E a).card)
    · apply Finset.card_le_card_of_injOn (fun k => a*k)
      · exact fun k hk => (Finset.mem_filter.mp hk).2
      · exact fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left (pos a ha) h
    · exact (hu (a*R) (late.trans (Nat.le_mul_of_pos_left R (pos a ha))) n).trans_eq (by ring)
  have fee : (A.biUnion bad).card ≤ 2*(n+13)*(∑ a ∈ A, a)*R + A.card*((n+13)*g) := by
    refine Finset.card_biUnion_le.trans ((Finset.sum_le_sum bound).trans_eq ?_)
    rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,smul_eq_mul]
    ring
  have cheap : (A.biUnion bad).card < I.card := by
    have spare := Nat.mul_le_mul_right R room
    rw [Nat.succ_mul] at spare
    unfold I
    rw [Nat.card_Ico]
    omega
  obtain ⟨k,hk,ok⟩ := Finset.exists_mem_notMem_of_card_lt_card cheap
  obtain ⟨lo,hi⟩ := Finset.mem_Ico.mp hk
  refine ⟨k,lo,by omega,?_⟩
  intro a ha t lt ht
  by_contra fail
  apply ok
  refine Finset.mem_biUnion.mpr ⟨a,ha,Finset.mem_filter.mpr ⟨hk,?_⟩⟩
  refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨?_,?_⟩,t,lt,ht,fail⟩
  · have l := Nat.mul_le_mul_left a lo
    rw [show a*(1000*(d*R)) = 1000*(d*(a*R)) by ring] at l
    omega
  · have s := Nat.mul_lt_mul_of_pos_left
      (show k+e+n < 1001*(d*R) by omega) (pos a ha)
    rw [show a*(1001*(d*R)) = 1001*(d*(a*R)) by ring, Nat.mul_add,Nat.mul_add] at s
    have := Nat.le_mul_of_pos_left e (pos a ha)
    have := Nat.le_mul_of_pos_left n (pos a ha)
    omega

/-- The family A may be arbitrary and finite. The constants now follow A,n. -/
theorem simultaneous_powers (A : Finset ℕ) (n : ℕ) (ha : ∀ a ∈ A, 0 < a) :
    ∃ C D : ℕ, 0 < D ∧ ∃ᶠ k : ℕ in atTop,
      ∀ a ∈ A, ∀ t : ℕ, 2^(a*k) ≤ t → t ≤ 2^(a*k+n) → Tests C D t := by
  let d := 2*(n+13)*(∑ a ∈ A, a)+1
  have hd : 0 < d := Nat.succ_pos _
  obtain ⟨C,D,hD,h⟩ := grids d hd
  refine ⟨C,D,hD,?_⟩
  intro deny
  obtain ⟨m,hm⟩ := eventually_atTop.mp deny
  obtain ⟨R,⟨k,l,_,ok⟩,late⟩ :=
    ((h A n ha (Nat.lt_succ_self _)).and (eventually_ge_atTop m)).exists
  have := Nat.le_mul_of_pos_left R hd
  exact hm k (by omega) ok

end PrimeOrb.Schedules
end
#print axioms PrimeOrb.Schedules.grids
#print axioms PrimeOrb.Schedules.simultaneous_powers
#print axioms PrimeOrb.Unequal.orient_choice

noncomputable section
namespace Orb30.Strips
open Finset FieldTarget FieldTarget.AxisTables FieldTarget.CylinderTest PrimeOrb PrimeOrb.Flags
open OAI.NumberTheory.Transcendence.Tensor.Diagonal.Crossing
open scoped Classical
variable {P Q : Type} {w b h m H : ℕ}

def Test (H : ℕ) (A B : P → Form w) (U V : Q → Form w) : Prop :=
  ∃ f : Quad w → ℤ, (∀ x, |f x| ≤ (2^w)^H) ∧
    (∀ i, ∑ x, f x * (U i x.1.1 x.1.2 * V i x.2.1 x.2.2) = 0) ∧
    (∀ i, ∑ x, f x * (A i x.1.1 x.2.2 * B i x.1.2 x.2.1) = 0) ∧
    ∑ x, f x * target x ≠ 0

/-- Lift the mask to the four-site alphabet, with arbitrary right factors. -/
theorem embed (A B : P → Form w) (U V : Q → Form w)
    (mask : ∃ (F : Pair w → ℤ) (q : Pair w), (∀ p, |F p| ≤ 2^(H*w)) ∧ F q ≠ 0 ∧
      (∀ i, ∑ p, F p * U i p.1 p.2 = 0) ∧ Vanish A B F q) :
    Test H A B U V := by
  obtain ⟨F,q,height,nz,kill,vanish⟩ := mask
  let l (p : Pair w) : Quad w := (p,q)
  have hl : Function.Injective l := fun _ _ e => congrArg Prod.fst e
  obtain ⟨g,hg,pair⟩ := Rectangle.place (by positivity) l hl F height
  refine ⟨g,fun x => by rw [← pow_mul,Nat.mul_comm w H]; exact hg x,?_,?_,?_⟩
  · intro i
    rw [pair]
    simp only [l,← mul_assoc,← sum_mul,kill i,zero_mul]
  · intro i; rw [pair]; exact vanish i
  · rw [pair]
    have eq (p : Pair w) : target (l p) = if p = q then 1 else 0 := by
      by_cases e : p.1 = q.1 ∧ p.2 = q.2 <;> simp only [l,target,Prod.ext_iff,e,if_true,if_false]
    simpa only [eq,mul_ite,mul_zero,mul_one,sum_ite_eq',mem_univ,ite_true] using nz

variable [Fintype P] [Fintype Q] (A B : P → Form w) (U V : Q → Form w)
    (hw : 0 < w) (hb : 0 < b)
    (hA : ∀ i a u, |A i a u| ≤ 2^w) (hB : ∀ i a u, |B i a u| ≤ 2^w)
    (hU : ∀ i a u, |U i a u| ≤ 2^w)
    (space : (b+2)*(Fintype.card P*m+m) ≤ b*2^w)
include hw hb hA hB hU space

theorem unequal (hn : 2*m ≤ 2^w)
    (room : 2*(h+b+4)*Fintype.card Q + (2*h+b+5)*Fintype.card P*m*(m+1)+2*h*m*m <
      2*(2*h+b+1)*2^w*m) :
    Test (h+b+1) A B U V :=
  embed A B U V (Unequal.strips A B U hw hn hb hA hB hU space room)

theorem equal (hm : 0 < m) (hn : m ≤ 2^w) (hh : 0 < h)
    (room : (h+b+5)*(Fintype.card Q+Fintype.card P*m*(m+1)+m*m) ≤ h*(2*2^w*m)) :
    Test (h+b+2) A B U V :=
  embed A B U V (Flags.two A B U hw hm hn hb hh hA hB hU space room)

#print axioms embed
#print axioms unequal
#print axioms equal
end Orb30.Strips
end

