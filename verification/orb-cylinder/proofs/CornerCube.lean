import LiuTriplet

/-! Ordered products of the existing three corners. A face stores x and y.
Its last coordinate is -x-y. The proofs apply over both ℤ and ℝ. -/
noncomputable section
namespace FieldTarget.CornerCube
open PrimeHorn.InnerPaint

variable {R : Type*} [CommRing R]
abbrev Face (R : Type*) := R × R
def turn (p : Face R) : Face R := (p.2, -p.1-p.2)
def corner : Quaternion R := ⟨0,1,-1,0⟩
def paint (p : Face R) : Quaternion R := ⟨0,2*p.1+p.2,p.2-p.1,p.1+2*p.2⟩
def cube (p : Face R) : Quaternion R := (paint p * corner)^3
def sq (q : Quaternion R) : R := q.re^2 + q.imI^2 + q.imJ^2 + q.imK^2
def dist2 (p q : Face R) : R :=
  (p.1-q.1)^2 + (p.2-q.2)^2 + (p.1+p.2-q.1-q.2)^2

theorem old_mark (x y : ℤ) :
    cube (x,y) = (Triplet.paint x y (-x-y) * marks 0)^3 := by
  rw [Triplet.coordinates]
  have h : paint (x,y) = ⟨0,x-(-x-y),y-x,y-(-x-y)⟩ := by
    apply Quaternion.ext <;> simp [paint] <;> ring
  rw [cube, h]
  rfl

theorem aligned (p : Face R) :
    paint p * corner = ⟨-3*p.1,p.1+2*p.2,p.1+2*p.2,-(p.1+2*p.2)⟩ := by
  apply Quaternion.ext <;> simp [paint,corner] <;> ring

theorem axis_cube (a b : R) :
    (⟨a,b,b,-b⟩ : Quaternion R)^3 =
    ⟨a^3-9*a*b^2,3*a^2*b-3*b^3,3*a^2*b-3*b^3,-(3*a^2*b-3*b^3)⟩ := by
  apply Quaternion.ext <;> simp [pow_succ] <;> ring

def signed (p : Face R) : R := -36*(p.1^3 + p.2^3 + (-p.1-p.2)^3)
def orientation (p : Face R) : R :=
  12*(p.1+2*p.2)*(p.1-p.2)*(2*p.1+p.2)

theorem read (p : Face R) :
    cube p = ⟨signed p,orientation p,orientation p,-orientation p⟩ := by
  rw [cube,aligned,axis_cube]
  apply Quaternion.ext <;> simp [signed,orientation] <;> ring


/-- No quaternion sensor is needed. Two cyclic offsets suffice in each case. -/
def pair (p q : Face R) :=
  p.1*q.1 + p.2*q.2 + (-p.1-p.2)*(-q.1-q.2)
def triple (p q : Face R) :=
  p.1^2*q.1 + p.2^2*q.2 + (-p.1-p.2)^2*(-q.1-q.2)

theorem pair_read (p q : Face R) :
    paint p * paint q =
    ⟨-3 * pair p q, -pair p q - 2 * pair p (turn q),
     -pair p q - 2 * pair p (turn q), pair p q + 2 * pair p (turn q)⟩ := by
  apply Quaternion.ext <;> simp [paint,pair,turn] <;> ring

theorem triple_read (p : Face R) :
    cube p =
    ⟨-36*triple p p,12*(triple p p + 2*triple p (turn p)),
      12*(triple p p + 2*triple p (turn p)),-12*(triple p p + 2*triple p (turn p))⟩ := by
  rw [read]
  apply Quaternion.ext <;> simp [signed,orientation,triple,turn] <;> ring

/-- A reflection fixes the scalar data but negates the orientation. -/
theorem reflected_collision :
    (cube ((1,0) : Face ℤ)).re = (cube ((1,-1) : Face ℤ)).re ∧
    pair ((1,0) : Face ℤ) (1,0) = pair ((1,-1) : Face ℤ) (1,-1) ∧
    (cube ((1,0) : Face ℤ)).imI = 24 ∧
    (cube ((1,-1) : Face ℤ)).imI = -24 := by
  norm_num [read,signed,orientation,pair]

theorem rotate_cube (p : Face R) : cube (turn p) = cube p := by
  rw [read, read p]
  apply Quaternion.ext <;> simp [signed,orientation,turn] <;> ring

theorem rotate_pair (p q : Face R) : paint (turn p) * paint (turn q) = paint p * paint q := by
  apply Quaternion.ext <;> simp [paint,turn] <;> ring

set_option maxHeartbeats 950000 in
/-- An exact metric certificate. The right side tests all three cyclic alignments. -/
theorem orbit_product (p q : Face R) :
    sq (cube p - cube q) =
      216 * dist2 p q * dist2 p (turn q) * dist2 p (turn (turn q)) := by
  rw [read,read q]
  simp [sq,dist2,turn,signed,orientation]
  ring

theorem pair_product (p q a : Face R) :
    sq (paint p * paint a - paint q * paint a) = 9 * dist2 p q * dist2 a 0 := by
  simp [sq,dist2,paint]
  ring

variable [LinearOrder R] [IsStrictOrderedRing R]

theorem dist_zero (p q : Face R) : dist2 p q = 0 ↔ p = q := by
  constructor
  · intro h
    unfold dist2 at h
    apply Prod.ext
    · nlinarith [sq_nonneg (p.2-q.2), sq_nonneg (p.1+p.2-q.1-q.2)]
    · nlinarith [sq_nonneg (p.1-q.1), sq_nonneg (p.1+p.2-q.1-q.2)]
  · rintro rfl
    unfold dist2
    ring

theorem orbit (p q : Face R) :
    cube p = cube q ↔ p = q ∨ p = turn q ∨ p = turn (turn q) := by
  constructor
  · intro h
    have he := orbit_product p q
    rw [h,sub_self] at he
    have h0 : sq (0 : Quaternion R) = 0 := by simp [sq]
    rw [h0] at he
    simpa [mul_eq_zero,dist_zero,or_assoc] using he.symm
  · rintro (rfl | rfl | rfl) <;> simp [rotate_cube]

theorem cancel {p q a : Face R} (ha : a ≠ 0)
    (h : paint p * paint a = paint q * paint a) : p = q := by
  have he := pair_product p q a
  rw [h,sub_self] at he
  have h0 : sq (0 : Quaternion R) = 0 := by simp [sq]
  rw [h0] at he
  simpa [mul_eq_zero,dist_zero,ha] using he.symm

/-- One anchor cube and the ordered products to that anchor leave precisely a
single simultaneous cyclic shift. There is no assumption on any other face. -/
theorem synchronise {ι : Type*} (p q : ι → Face R) (a : ι) (ha : p a ≠ 0) :
    (cube (p a) = cube (q a) ∧
     ∀ i, i ≠ a → paint (p i) * paint (p a) = paint (q i) * paint (q a)) ↔
    (∀ i, p i = q i) ∨ (∀ i, p i = turn (q i)) ∨ (∀ i, p i = turn (turn (q i))) := by
  constructor
  · rintro ⟨hc, hp⟩
    rcases (orbit _ _).mp hc with h | h | h
    · left
      intro i
      by_cases hi : i = a
      · exact hi.symm ▸ h
      apply cancel ha
      rw [hp i hi,h]
    · right; left
      intro i
      by_cases hi : i = a
      · exact hi.symm ▸ h
      apply cancel ha
      rw [hp i hi,h,rotate_pair]
    · right; right
      intro i
      by_cases hi : i = a
      · exact hi.symm ▸ h
      apply cancel ha
      rw [hp i hi,h,rotate_pair,rotate_pair]
  · rintro (h | h | h) <;> simp only [h,rotate_cube,rotate_pair,implies_true,and_self]


/-- With a shared nonzero anchor, two real scalars per triangle suffice. -/
theorem by_offsets {ι : Type*} (p q : ι → Face R) (a : ι) (ha : p a ≠ 0)
    (h₀ : triple (p a) (p a) = triple (q a) (q a))
    (h₁ : triple (p a) (turn (p a)) = triple (q a) (turn (q a)))
    (hp : ∀ i, i ≠ a → pair (p i) (p a) = pair (q i) (q a) ∧
                         pair (p i) (turn (p a)) = pair (q i) (turn (q a))) :
    (∀ i, p i = q i) ∨ (∀ i, p i = turn (q i)) ∨ (∀ i, p i = turn (turn (q i))) := by
  apply (synchronise p q a ha).mp
  constructor
  · rw [triple_read, triple_read (q a), h₀, h₁]
  · intro i hi
    rw [pair_read, pair_read (q i), (hp i hi).1, (hp i hi).2]


section Phase
/-- Either mark can be read without knowing the other. -/
def first (p : Face R) := p.1
def contrast (p : Face R) := p.1 + 2*p.2

/-- The least squared separation is at least 3/14 of the squared norm. -/
def Gap (v : Face R → R) (p : Face R) : Prop :=
  3 * dist2 p 0 ≤ 14 * (v p - v (turn p))^2 ∧
  3 * dist2 p 0 ≤ 14 * (v (turn p) - v (turn (turn p)))^2 ∧
  3 * dist2 p 0 ≤ 14 * (v (turn (turn p)) - v p)^2

private theorem incident (a b : R) :
    3*(a^2+b^2+(-a-b)^2) ≤ 5*(3*a)^2 + 9*(a-b)^2 := by
  linarith [sq_nonneg (4*a-b)]

private theorem opposite (a b : R) :
    3*(a^2+b^2+(-a-b)^2) ≤ 5*(3*(-a-b))^2 + 9*(a-b)^2 := by
  linarith [sq_nonneg (a+b),sq_nonneg a,sq_nonneg b]

private theorem two_channels (a b c : R) (hs : a+b+c = 0)
    (h : 14*(a-b)^2 < 3*(a^2+b^2+c^2)) :
    3*(a^2+b^2+c^2) ≤ 14*(3*a)^2 ∧
    3*(a^2+b^2+c^2) ≤ 14*(3*b)^2 ∧
    3*(a^2+b^2+c^2) ≤ 14*(3*c)^2 := by
  have hc : c = -a-b := by linarith
  subst c
  exact ⟨by linarith [incident a b], by linarith [incident b a],
    by linarith [opposite a b]⟩

theorem phase_gap (p : Face R) : Gap first p ∨ Gap contrast p := by
  obtain ⟨x,y⟩ := p
  by_cases h : Gap first (x,y)
  · exact Or.inl h
  right
  simp only [Gap,dist2,Prod.fst_zero,Prod.snd_zero,first,turn,contrast,sub_zero] at h ⊢
  push +distrib Not at h
  have hall :
      3*(x^2+y^2+(-x-y)^2) ≤ 14*(3*x)^2 ∧
      3*(x^2+y^2+(-x-y)^2) ≤ 14*(3*y)^2 ∧
      3*(x^2+y^2+(-x-y)^2) ≤ 14*(3*(-x-y))^2 := by
    rcases h with h | h | h
    · exact two_channels x y (-x-y) (by ring) (by linarith)
    · obtain ⟨ha,hb,hc⟩ := two_channels y (-x-y) x (by ring) (by linarith)
      exact ⟨by linarith, by linarith, by linarith⟩
    · obtain ⟨ha,hb,hc⟩ := two_channels (-x-y) x y (by ring) (by linarith)
      exact ⟨by linarith, by linarith, by linarith⟩
  obtain ⟨ha,hb,hc⟩ := hall
  exact ⟨by linarith, by linarith, by linarith⟩

theorem phase_sharp :
    let p : Face ℤ := (-5,1)
    3 * dist2 p 0 = 14 * (first (turn p) - first (turn (turn p)))^2 ∧
    3 * dist2 p 0 = 14 * (contrast (turn (turn p)) - contrast p)^2 := by
  norm_num [dist2,first,contrast,turn]

theorem absolute {ι : Type*} (p q : ι → Face R) (a : ι) (ha : p a ≠ 0)
    (hc : cube (p a) = cube (q a))
    (hp : ∀ i, i ≠ a → paint (p i) * paint (p a) = paint (q i) * paint (q a))
    (v : Face R → R) (hv : Gap v (p a)) (hm : v (p a) = v (q a)) :
    p = q := by
  have hpos : 0 < dist2 (p a) 0 :=
    lt_of_le_of_ne (by unfold dist2; positivity) (Ne.symm (mt (dist_zero _ _).mp ha))
  have hid (r : Face R) : turn (turn (turn r)) = r := by
    apply Prod.ext <;> simp [turn] <;> ring
  rcases (synchronise p q a ha).mp ⟨hc,hp⟩ with h | h | h
  · exact funext h
  · have hbad := hv.2.2
    rw [hm,h a,hid] at hbad
    rw [h a] at hpos
    linarith
  · have hbad := hv.1
    rw [hm,h a,hid] at hbad
    rw [h a] at hpos
    linarith
end Phase

end FieldTarget.CornerCube
#print axioms FieldTarget.CornerCube.old_mark
#print axioms FieldTarget.CornerCube.orbit_product
#print axioms FieldTarget.CornerCube.synchronise
#print axioms FieldTarget.CornerCube.by_offsets
#print axioms FieldTarget.CornerCube.phase_gap
#print axioms FieldTarget.CornerCube.absolute
