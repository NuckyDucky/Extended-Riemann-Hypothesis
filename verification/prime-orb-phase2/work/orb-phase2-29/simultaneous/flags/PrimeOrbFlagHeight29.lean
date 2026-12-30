import PrimeOrbHalves29
import PrimeOrbEighteenths29

/-!
# Direct height choices for two integer strips

Keep the left and right constants phase by phase. The selected strip
length is k times the integer x = 2^(2i-w-u). This file uses the same
gap proofs and the original height inequalities.
-/
namespace PrimeOrb.LowHeight
open Finset PrimeOrb.Flags
set_option maxHeartbeats 4200000
set_option maxRecDepth 7500

variable {w r b h i u e L R U V n P Q x : ℕ} {v : Fin r → ℕ}

def Fits (v : Fin r → ℕ) (w b h : ℕ) : Prop :=
  ∃ i m : ℕ, 0 < m ∧ m ≤ 2^w ∧
    (b+2)*(p v w i*m+m) ≤ b*2^w ∧
    (h+b+5)*(q v i+p v w i*m*(m+1)+m*m) ≤ h*(2*2^w*m)

def Safe (U V b h L R : ℕ) : Prop :=
  ∃ k : ℕ, 0 < k ∧
    (b+2)*(k*(V*R+4000)) ≤ b*(4000*U*V) ∧
    (h+b+5)*(4*L*U*U*V + k*(k*(V*R+4000)) + k*R*V) ≤
      2*h*(4000*U*V)*k

theorem boxes (hp : 0 < x) (hu : 0 < U) (hv : 0 < V) (hn : U*V*x ≤ n)
    (hl : 1000*Q ≤ L*U*n*x) (hr : 1000*4*U*x*P ≤ R*n)
    (ok : Safe U V b h L R) :
    ∃ m : ℕ, 0 < m ∧ m ≤ n ∧ (b+2)*(P*m+m) ≤ b*n ∧
      (h+b+5)*(Q+P*m*(m+1)+m*m) ≤ h*(2*n*m) := by
  obtain ⟨k,hk,one,two⟩ := ok
  let D := 4000*U*V
  let Z := k*(V*R+4000)
  let Y := 4*L*U*U*V+k*Z+k*R*V
  have hd : 0 < D := by unfold D; positivity
  have small : D*(P*(k*x)+k*x) ≤ Z*n := by
    unfold D Z
    linarith only [Nat.mul_le_mul_left (k*V) hr,Nat.mul_le_mul_left (4000*k) hn]
  have big : D*(Q+P*(k*x)*(k*x+1)+k*x*(k*x)) ≤ Y*n*x := by
    have hx : n ≤ n*x := Nat.le_mul_of_pos_right n hp
    unfold Y
    simp only [D,Z] at small ⊢
    linarith only [Nat.mul_le_mul_left (4*U*V) hl,Nat.mul_le_mul_right (k*x) small,
      Nat.mul_le_mul_left (k*V) hr,Nat.mul_le_mul_left (k*R*V) hx]
  have cost : (b+2)*(P*(k*x)+k*x) ≤ b*n := by
    apply le_of_mul_le_mul_left _ hd
    simp only [D,Z] at small ⊢
    linarith only [Nat.mul_le_mul_left (b+2) small,Nat.mul_le_mul_right n one]
  refine ⟨k*x,Nat.mul_pos hk hp,?_,cost,?_⟩
  · apply le_of_mul_le_mul_left _ (show 0 < b+2 by omega)
    exact (Nat.mul_le_mul_left _ (Nat.le_add_left _ _)).trans
      (cost.trans (Nat.mul_le_mul_right _ (by omega)))
  · apply le_of_mul_le_mul_left _ hd
    unfold Y at big
    simp only [D,Z] at big ⊢
    linarith only [Nat.mul_le_mul_left (h+b+5) big,Nat.mul_le_mul_right (n*x) two]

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

theorem table86 (a : ℕ) (ha : a < 6) (ho : a%2 = 1) :
    Safe (2^3) (4^(2+1)) 5 79 (Halves.factor a) (Halves.factor (6-a)) := by
  have cases : a = 1 ∨ a = 3 ∨ a = 5 := by omega
  rcases cases with rfl|rfl|rfl
  · exact ⟨8,by decide,by decide,by decide⟩
  · exact ⟨13,by decide,by decide,by decide⟩
  · exact ⟨24,by decide,by decide,by decide⟩

theorem height86 (v : Fin r → ℕ) (hv : ∀ j, v j ≤ w) (hr : 2*r+25 ≤ 3*w) :
    Fits v w 5 79 ∨ Fits (fun j => w-v j) w 5 79 := by
  rcases orient (A := 2) (B := 6) (e := 2) (u := 3) (by decide) v hv (by omega) with g|g
  · exact Or.inl (halves hv (by omega) table86 g)
  · exact Or.inr (halves (fun _ => Nat.sub_le ..) (by omega) table86 g)

theorem table58 (a : ℕ) (ha : a < 6) (ho : a%2 = 1) :
    Safe (2^8) (4^(4+1)) 4 52 (Halves.factor a) (Halves.factor (6-a)) := by
  have cases : a = 1 ∨ a = 3 ∨ a = 5 := by omega
  rcases cases with rfl|rfl|rfl
  · exact ⟨262,by decide,by decide,by decide⟩
  · exact ⟨410,by decide,by decide,by decide⟩
  · exact ⟨781,by decide,by decide,by decide⟩

theorem height58 (v : Fin r → ℕ) (hv : ∀ j, v j ≤ w) (hr : 2*r+52 ≤ 3*w) :
    Fits v w 4 52 ∨ Fits (fun j => w-v j) w 4 52 := by
  rcases orient (A := 2) (B := 6) (e := 4) (u := 8) (by decide) v hv (by omega) with g|g
  · exact Or.inl (halves hv (by omega) table58 g)
  · exact Or.inr (halves (fun _ => Nat.sub_le ..) (by omega) table58 g)

theorem table25060 (a : ℕ) (ha : a < 16) (ho : a%2 = 1) :
    Safe (2^5) (4^(3+1)) 38 25020 (Eighths.factor a) (Eighths.factor (16-a)) := by
  have cases : a = 1 ∨ a = 3 ∨ a = 5 ∨ a = 7 ∨ a = 9 ∨ a = 11 ∨ a = 13 ∨ a = 15 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨33,by decide,by decide,by decide⟩
  · exact ⟨46,by decide,by decide,by decide⟩
  · exact ⟨50,by decide,by decide,by decide⟩
  · exact ⟨60,by decide,by decide,by decide⟩
  · exact ⟨67,by decide,by decide,by decide⟩
  · exact ⟨74,by decide,by decide,by decide⟩
  · exact ⟨82,by decide,by decide,by decide⟩
  · exact ⟨123,by decide,by decide,by decide⟩

theorem height25060 (v : Fin r → ℕ) (hv : ∀ j, v j ≤ w) (hr : 5*r+97 ≤ 8*w) :
    Fits v w 38 25020 ∨ Fits (fun j => w-v j) w 38 25020 := by
  rcases orient (A := 5) (B := 16) (e := 3) (u := 5) (by decide) v hv (by omega) with g|g
  · exact Or.inl (eighths hv (by omega) table25060 g)
  · exact Or.inr (eighths (fun _ => Nat.sub_le ..) (by omega) table25060 g)

theorem table2246 (a : ℕ) (ha : a < 16) (ho : a%2 = 1) :
    Safe (2^9) (4^(5+1)) 19 2225 (Eighths.factor a) (Eighths.factor (16-a)) := by
  have cases : a = 1 ∨ a = 3 ∨ a = 5 ∨ a = 7 ∨ a = 9 ∨ a = 11 ∨ a = 13 ∨ a = 15 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨527,by decide,by decide,by decide⟩
  · exact ⟨711,by decide,by decide,by decide⟩
  · exact ⟨766,by decide,by decide,by decide⟩
  · exact ⟨970,by decide,by decide,by decide⟩
  · exact ⟨1080,by decide,by decide,by decide⟩
  · exact ⟨1153,by decide,by decide,by decide⟩
  · exact ⟨1266,by decide,by decide,by decide⟩
  · exact ⟨1988,by decide,by decide,by decide⟩

theorem height2246 (v : Fin r → ℕ) (hv : ∀ j, v j ≤ w) (hr : 5*r+161 ≤ 8*w) :
    Fits v w 19 2225 ∨ Fits (fun j => w-v j) w 19 2225 := by
  rcases orient (A := 5) (B := 16) (e := 5) (u := 9) (by decide) v hv (by omega) with g|g
  · exact Or.inl (eighths hv (by omega) table2246 g)
  · exact Or.inr (eighths (fun _ => Nat.sub_le ..) (by omega) table2246 g)

theorem table241705 (a : ℕ) (ha : a < 36) (ho : a%2 = 1) :
    Safe (2^9) (4^(5+1)) 96 241607 (Eighteenths.factor (bucket a)) (Eighteenths.factor (bucket (36-a))) := by
  rcases Eighteenths.pair ha ho with ⟨l,r⟩|⟨l,r⟩|⟨l,r⟩|⟨l,r⟩|⟨l,r⟩|⟨l,r⟩|⟨l,r⟩ <;> rw [l,r]
  · exact ⟨570,by decide,by decide,by decide⟩
  · exact ⟨814,by decide,by decide,by decide⟩
  · exact ⟨830,by decide,by decide,by decide⟩
  · exact ⟨1024,by decide,by decide,by decide⟩
  · exact ⟨1214,by decide,by decide,by decide⟩
  · exact ⟨1240,by decide,by decide,by decide⟩
  · exact ⟨1839,by decide,by decide,by decide⟩

theorem height241705 (v : Fin r → ℕ) (hv : ∀ j, v j ≤ w) (hr : 11*r+361 ≤ 18*w) :
    Fits v w 96 241607 ∨ Fits (fun j => w-v j) w 96 241607 := by
  rcases orient36 (e := 5) (u := 9) v hv (by omega) with g|g
  · exact Or.inl (eighteenths hv (by omega) table241705 g)
  · exact Or.inr (eighteenths (fun _ => Nat.sub_le ..) (by omega) table241705 g)

theorem table81866 (a : ℕ) (ha : a < 36) (ho : a%2 = 1) :
    Safe (2^12) (4^(6+1)) 66 81798 (Eighteenths.factor (bucket a)) (Eighteenths.factor (bucket (36-a))) := by
  rcases Eighteenths.pair ha ho with ⟨l,r⟩|⟨l,r⟩|⟨l,r⟩|⟨l,r⟩|⟨l,r⟩|⟨l,r⟩|⟨l,r⟩ <;> rw [l,r]
  · exact ⟨4560,by decide,by decide,by decide⟩
  · exact ⟨6461,by decide,by decide,by decide⟩
  · exact ⟨6581,by decide,by decide,by decide⟩
  · exact ⟨8191,by decide,by decide,by decide⟩
  · exact ⟨9630,by decide,by decide,by decide⟩
  · exact ⟨9838,by decide,by decide,by decide⟩
  · exact ⟨14715,by decide,by decide,by decide⟩

theorem height81866 (v : Fin r → ℕ) (hv : ∀ j, v j ≤ w) (hr : 11*r+451 ≤ 18*w) :
    Fits v w 66 81798 ∨ Fits (fun j => w-v j) w 66 81798 := by
  rcases orient36 (e := 6) (u := 12) v hv (by omega) with g|g
  · exact Or.inl (eighteenths hv (by omega) table81866 g)
  · exact Or.inr (eighteenths (fun _ => Nat.sub_le ..) (by omega) table81866 g)

end PrimeOrb.LowHeight
#print axioms PrimeOrb.LowHeight.boxes
#print axioms PrimeOrb.LowHeight.height86
#print axioms PrimeOrb.LowHeight.height58
#print axioms PrimeOrb.LowHeight.height25060
#print axioms PrimeOrb.LowHeight.height2246
#print axioms PrimeOrb.LowHeight.height241705
#print axioms PrimeOrb.LowHeight.height81866
