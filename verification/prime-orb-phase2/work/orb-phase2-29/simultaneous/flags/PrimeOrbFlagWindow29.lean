import PrimeOrbFlagSplit29

/-!
# Orienting the gap and clearing the powers of two

The gap has a lower bound on the exponent 2i-w and an upper
bound i+e+1 ≤ w. The two comparisons use peaks with tilts
B*e+1 and B*(e+u+1)+1, respectively.
-/
namespace PrimeOrb.Flags
open Finset
set_option maxHeartbeats 2000000
set_option maxRecDepth 6500

variable {r w A B e u i L R : ℕ} {v : Fin r → ℕ}

def Window (v : Fin r → ℕ) (w A B e u : ℕ) : Prop :=
  ∃ S i a, Split v S A B i a ∧ a%2=1 ∧ w+u ≤ 2*i ∧ i+e+1 ≤ w

theorem tilt (A B : ℕ) (params : (A=2 ∧ B=6) ∨ (A=5 ∧ B=16))
    (v : Fin r → ℕ) (c : ℕ) :
    ∃ S i a, Peak v A B (B*c+1) S ∧
      2*A*S.card + (B*c+1) = B*i+a ∧ a%2=1 ∧ Split v S A B i a := by
  obtain ⟨S,p⟩ := peak v A B (B*c+1)
  let z := 2*A*S.card + (B*c+1)
  let i := z/B
  let a := z%B
  have h : z = B*i+a ∧ a%2 = 1 ∧ 0 < a ∧ a < B := by
    unfold i a z
    rcases params with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega
  exact ⟨S,i,a,p,h.1,h.2.1,split_at p h.1 h.2.2.1 h.2.2.2⟩

theorem orient (params : (A=2 ∧ B=6) ∨ (A=5 ∧ B=16))
    (v : Fin r → ℕ) (hv : ∀ j, v j ≤ w)
    (hr : 2*A*r+B*(2*e+u+1)+2 ≤ B*w) :
    Window v w A B e u ∨ Window (fun j => w-v j) w A B e u := by
  obtain ⟨S,i,a,p,eq1,o,h⟩ := tilt A B params v e
  obtain ⟨T,k,c,q,eq2,o',g⟩ := tilt A B params v (e+u+1)
  have m := monotone p q (by rcases params with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega)
  have size : T.card ≤ r := (card_le_univ T).trans_eq (Fintype.card_fin r)
  have al := h.lt
  have cl := g.lt
  have ok : e ≤ i ∧ i+u+1 ≤ k ∧ k+e+1 ≤ w ∧ (B-a)%2 = 1 := by
    rcases params with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega
  by_cases top : w+u ≤ 2*k
  · exact Or.inl ⟨T,k,c,g,o',top,ok.2.2.1⟩
  exact Or.inr ⟨_,_,_,reverse h (by omega) hv,ok.2.2.2,by omega,by omega⟩

theorem normalize (hw : w+u ≤ 2*i) (hi : i+e+1 ≤ w)
    (l : 1000 * q v i ≤ L * 4^i) (h : 1000 * p v w i ≤ R * 4^(w-(i+1))) :
    ∃ x : ℕ, 0 < x ∧ 2^u*4^(e+1)*x ≤ 2^w ∧
      1000*q v i ≤ L*2^u*2^w*x ∧ 1000*4*2^u*x*p v w i ≤ R*2^w := by
  let x := 2^(2*i-w-u)
  have left : 4^i = 2^u*2^w*x := by
    unfold x
    rw [show 4 = 2^2 by decide, ← pow_mul, ← pow_add, ← pow_add]
    congr 1
    omega
  have right : 4*2^u*x*4^(w-(i+1)) = 2^w := by
    unfold x
    rw [show 4 = 2^2 by decide, ← pow_mul, ← pow_add, ← pow_add, ← pow_add]
    congr 1
    omega
  have top : 2^u*4^(e+1)*x ≤ 2^w := by
    unfold x
    rw [show 4 = 2^2 by decide, ← pow_mul, ← pow_add, ← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  refine ⟨x,by unfold x; positivity,top,?_,?_⟩
  · rw [left] at l
    exact l.trans_eq (by ring)
  calc
    _ = (4*2^u*x)*(1000*p v w i) := by ring
    _ ≤ (4*2^u*x)*(R*4^(w-(i+1))) := Nat.mul_le_mul_left _ h
    _ = R*(4*2^u*x*4^(w-(i+1))) := by ring
    _ = _ := by rw [right]

end PrimeOrb.Flags
#print axioms PrimeOrb.Flags.orient
#print axioms PrimeOrb.Flags.normalize
