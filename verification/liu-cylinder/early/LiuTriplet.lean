import LiuBetween

/-! The integer model of the cubic trace in Liu §§15,16,23.
The trace energy is the Eisenstein norm in the basis (1,ω).
All orientation measurements use the original cylinder marks. -/
noncomputable section
namespace PrimeHorn.InnerPaint.Triplet
open Between

def paint (a b c : ℤ) : Quaternion ℤ :=
  (a : Quaternion ℤ)*marks 0 + (b : Quaternion ℤ)*marks 1 + (c : Quaternion ℤ)*marks 2

def sq (p : Quaternion ℤ) := p.re^2 + p.imI^2 + p.imJ^2 + p.imK^2
def energy (a b c : ℤ) := a^2+b^2+c^2-a*b-b*c-c*a

theorem coordinates (a b c : ℤ) : paint a b c = ⟨0,a-c,b-a,b-c⟩ := by
  change (a : Quaternion ℤ)*⟨0,1,-1,0⟩ + (b : Quaternion ℤ)*⟨0,0,1,1⟩ +
    (c : Quaternion ℤ)*⟨0,-1,0,-1⟩ = _
  apply Quaternion.ext <;> simp <;> ring

theorem old_reading (a b c : ℤ) : 36*paint a b c = weighted (c-a) (b-a) := by
  rw [coordinates,decode]
  rw [show (36 : Quaternion ℤ) = ⟨36,0,0,0⟩ by rfl]
  apply Quaternion.ext <;> simp
  ring

theorem cubic (a b c : ℤ) :
    sq (paint a b c) = 2*energy a b c ∧
    sq (paint a b c) = 3*(a^2+b^2+c^2)-(a+b+c)^2 ∧
    (b+2*c)%3 = (paint a b c).imK%3 := by
  rw [coordinates]
  refine ⟨?_,?_,?_⟩
  · unfold sq energy
    dsimp
    ring
  · unfold sq
    dsimp
    ring
  · change _ = (b-c)%3
    omega

theorem order_iff (a b c : ℤ) :
    fwd (paint a b c) = rev (paint a b c) ↔ a=b ∧ b=c := by
  rw [invisible_iff,coordinates]
  change (a-c=b-a ∧ b-c= -(a-c)) ↔ _
  omega

theorem order_energy (a b c : ℤ) :
    sq (fwd (paint a b c) - rev (paint a b c)) = 7776*energy a b c := by
  rw [difference,coordinates]
  unfold sq energy
  dsimp
  ring

def read3 (n : ℤ) (p : Quaternion ℤ) :=
  (n+p.imI-p.imJ, n+p.imI+2*p.imJ, n-2*p.imI-p.imJ)
theorem recover (a b c : ℤ) :
    read3 (a+b+c) (paint a b c) = (3*a,3*b,3*c) := by
  rw [coordinates]
  unfold read3
  dsimp
  simp only [Prod.mk.injEq]
  exact ⟨by ring,by ring,by ring⟩

theorem same_iff (a b c d e f : ℤ) :
    paint a b c = paint d e f ↔ a-d=b-e ∧ b-e=c-f := by
  rw [coordinates,coordinates]
  constructor
  · intro h
    have x := congrArg (fun z : Quaternion ℤ => z.imI) h
    have y := congrArg (fun z : Quaternion ℤ => z.imJ) h
    change a-c=d-f at x
    change b-a=e-d at y
    omega
  · intro h
    apply Quaternion.ext <;> dsimp <;> omega

private theorem small (a b c : ℤ) (h : energy a b c = 1) :
    -1 ≤ a-c ∧ a-c ≤ 1 ∧ -1 ≤ b-a ∧ b-a ≤ 1 ∧ -1 ≤ b-c ∧ b-c ≤ 1 := by
  have aux (x : ℤ) (hx : x^2 ≤ 2) : -1 ≤ x ∧ x ≤ 1 := by
    constructor
    · by_contra! hn
      have ht : x ≤ -2 := by omega
      nlinarith
    · by_contra! hn
      have ht : 2 ≤ x := by omega
      nlinarith
  have he : (a-c)^2+(b-a)^2+(b-c)^2=2 := by unfold energy at h; nlinarith
  have A := aux (a-c) (by nlinarith [sq_nonneg (b-a), sq_nonneg (b-c)])
  have B := aux (b-a) (by nlinarith [sq_nonneg (a-c), sq_nonneg (b-c)])
  have C := aux (b-c) (by nlinarith [sq_nonneg (a-c), sq_nonneg (b-a)])
  exact ⟨A.1,A.2,B.1,B.2,C⟩

/-- Minimal cubic norm, same dimension and determinant force equal spectra. -/
theorem rigidity (a b c d e f : ℤ) (h : energy a b c = 1) (h' : energy d e f = 1)
    (hn : a+b+c=d+e+f) (hd : (b+2*c)%3=(e+2*f)%3) : a=d ∧ b=e ∧ c=f := by
  have A := small a b c h
  have B := small d e f h'
  have k : b-c=e-f := by omega
  omega

/-- Plus/minus pairs at the three cube roots, using the *full* readings. -/
theorem sixth (a b c d e f : ℤ) :
    let x := read3 ((a+d)+(b+e)+(c+f)) (paint (a+d) (b+e) (c+f))
    let y := read3 ((a-d)+(b-e)+(c-f)) (paint (a-d) (b-e) (c-f))
    (x.1+y.1,x.2.1+y.2.1,x.2.2+y.2.2,x.1-y.1,x.2.1-y.2.1,x.2.2-y.2.2) =
    (6*a,6*b,6*c,6*d,6*e,6*f) := by
  simp only [recover]
  simp only [Prod.mk.injEq]
  exact ⟨by ring,by ring,by ring,by ring,by ring,by ring⟩

/-- Two balanced blocks and the determinant leave exactly two spectra.
The second, 211011011, is a counterexample to a two-test shortcut. -/
theorem two_tests (a b c d e f g h i : ℤ) (ha : 0 ≤ a) (hd : 0 ≤ d) (hg : 0 ≤ g)
    (h0 : a+d+g=2) (h1 : b+e+h=3) (h2 : c+f+i=3)
    (det : (b+2*c+3*d+4*e+5*f+6*g+7*h+8*i)%9=0) :
    (fwd (paint b e h) = rev (paint b e h) ∧ fwd (paint c f i) = rev (paint c f i)) ↔
    ((a=0 ∧ d=1 ∧ g=1) ∨ (a=2 ∧ d=0 ∧ g=0)) ∧ b=1 ∧ c=1 ∧ e=1 ∧ f=1 ∧ h=1 ∧ i=1 := by
  rw [order_iff,order_iff]
  have hz : g=0 ∨ g=1 ∨ g=2 := by omega
  rcases hz with h | h | h <;> omega

/-- Reinsert the deleted root in the first block. No determinant needed. -/
theorem ninth (a b c d e f g h i : ℤ)
    (h0 : a+d+g=2) (h1 : b+e+h=3) (h2 : c+f+i=3) :
    (fwd (paint (a+1) d g) = rev (paint (a+1) d g) ∧
     fwd (paint b e h) = rev (paint b e h) ∧ fwd (paint c f i) = rev (paint c f i)) ↔
    a=0 ∧ b=1 ∧ c=1 ∧ d=1 ∧ e=1 ∧ f=1 ∧ g=1 ∧ h=1 ∧ i=1 := by
  rw [order_iff,order_iff,order_iff]
  omega

theorem ninth_sum (a b c d e f g h i : ℤ)
    (h0 : a+d+g=2) (h1 : b+e+h=3) (h2 : c+f+i=3) :
    9*(a^2+b^2+c^2+d^2+e^2+f^2+g^2+h^2+i^2-8) =
    3*(sq (paint a d g) + sq (paint b e h) + sq (paint c f i)-2) := by
  rw [(cubic a d g).2.1,(cubic b e h).2.1,(cubic c f i).2.1,h0,h1,h2]
  ring

end PrimeHorn.InnerPaint.Triplet
end
open PrimeHorn.InnerPaint.Triplet
#print axioms old_reading
#print axioms cubic
#print axioms order_iff
#print axioms order_energy
#print axioms recover
#print axioms same_iff
#print axioms rigidity
#print axioms sixth
#print axioms two_tests
#print axioms ninth
#print axioms ninth_sum
