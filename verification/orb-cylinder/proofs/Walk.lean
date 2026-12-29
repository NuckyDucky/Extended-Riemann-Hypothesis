import PrimeOrbQuaternionProduct29

/-!
Cyclic observation of the original ordered Hamilton rectangle polynomial.
The starting point is varied, never the samples, weights or calibrations.
-/
noncomputable section
namespace OrbWalk
open PrimeOrb.QuaternionScan
open FieldTarget.Spire FieldTarget.Spire.Block
open FieldTarget.CylinderThesis.Triad (s s_pos)
open Finset
set_option maxHeartbeats 950000

def bracket (u v : H) : H := u*v - v*u

structure Start (p : P) (n : ℕ) : Prop where
  order : n = 2 ∨ n = 3
  zero : p.coeff 0 = 1
  one : p.coeff 1 = 0
  scalar : n = 3 → ∀ u : H, p.coeff 2 * u = u * p.coeff 2

variable {p q : P} {n : ℕ}

/-- The relation is automatic when p = edge z * a and q = a * edge z. -/
theorem edge_step (z : H) (h : p * edge z = edge z * q) (m : ℕ) :
    p.coeff (m+1) - q.coeff (m+1) = z * q.coeff m - p.coeff m * z := by
  have e := congrArg (fun r : P => r.coeff (m+1)) h
  simp only [edge, mul_add, add_mul, mul_one, one_mul, ← mul_assoc p,
    mul_assoc (Polynomial.C z), Polynomial.coeff_add,
    Polynomial.coeff_mul_X, Polynomial.coeff_mul_C, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_mul] at e
  exact sub_eq_sub_iff_add_eq_add.mpr (e.trans (add_comm _ _))

theorem edge_cut (z : H) (h : p * edge z = edge z * q) (hp : Start p n) :
    Start q n ∧ q.coeff n = p.coeff n ∧
    p.coeff (n+1) - q.coeff (n+1) = bracket z (p.coeff n) := by
  have e := congrArg (fun r : P => r.coeff 0) h
  simp [edge, Polynomial.mul_coeff_zero, hp.zero] at e
  have e0 : q.coeff 0 = 1 := e.symm
  have e1 := edge_step z h 0
  simp [e0,hp.zero,hp.one] at e1
  have e2 := edge_step z h 1
  norm_num [hp.one,e1] at e2
  replace e2 := sub_eq_zero.mp e2
  have en : q.coeff n = p.coeff n := by
    rcases hp.order with rfl | rfl
    · exact e2.symm
    · have e3 := edge_step z h 2
      rw [← e2, hp.scalar rfl, sub_self] at e3
      exact (sub_eq_zero.mp e3).symm
  refine ⟨⟨hp.order,e0,e1,fun h3 u => ?_⟩,en,?_⟩
  · rw [← e2,hp.scalar h3]
  · rw [edge_step z h,en,bracket]

def tileQ (x y : ℝ) := ink (x^2+y^2) (x*|y|) (x*y)

theorem flat (x y : ℝ) : Closed (square x y) (x^2+y^2) (x*|y|) (x*y) := by
  exact Second.jet_inj.mp ((low_square x y).trans (tile_eq x y))

theorem join3 (hp : p.coeff 0 = 1) (hp' : p.coeff 1 = 0)
    (hq : q.coeff 0 = 1) (hq' : q.coeff 1 = 0) :
    (p*q).coeff 3 = p.coeff 3 + q.coeff 3 := by
  rw [coeff_product]
  norm_num [chronological,sum_range_succ,hp,hp',hq,hq',add_comm]

/-- The shift across a whole rectangle uses two more degrees. -/
theorem tile_cut (x y : ℝ) {r : P} (hr : r.coeff 0 = 1) (hr' : r.coeff 1 = 0)
    (hp : Start (square x y * r) n) :
    (square x y * r).coeff (n+2) - (r * square x y).coeff (n+2) =
      bracket (tileQ x y) ((square x y * r).coeff n) := by
  obtain ⟨ha,hb,hc⟩ := flat x y
  have h2 : (square x y * r).coeff 2 = (square x y).coeff 2 + r.coeff 2 := by
    rw [coeff_product]
    norm_num [chronological,sum_range_succ,hr,hr',ha,hb,add_comm]
  change (square x y).coeff 2 = tileQ x y at hc
  rcases hp.order with rfl | rfl
  · rw [h2,← hc,coeff_product,coeff_product]
    norm_num [chronological,sum_range_succ,hr,hr',ha,hb,bracket,add_mul,mul_add]
    abel
  · have hc3 := hp.scalar rfl ((square x y).coeff 3)
    rw [h2,add_mul,mul_add] at hc3
    rw [join3 ha hb hr hr',← hc,coeff_product,coeff_product]
    norm_num [chronological,sum_range_succ,hr,hr',ha,hb,bracket,add_mul,mul_add]
    have he : (square x y).coeff 3 * r.coeff 2 =
        (square x y).coeff 2 * (square x y).coeff 3 +
        r.coeff 2 * (square x y).coeff 3 -
        (square x y).coeff 3 * (square x y).coeff 2 := by rw [hc3]; abel
    rw [he]
    abel

theorem right_succ (p : P) (z : H) (m : ℕ) :
    (p * edge z).coeff (m+1) = p.coeff (m+1) + p.coeff m * z := by
  rw [edge,mul_add,mul_one,←mul_assoc,Polynomial.coeff_add,Polynomial.coeff_mul_X,
    Polynomial.coeff_mul_C]

theorem cubic_K (x y : ℝ) : ((square x y).coeff 3).imK = -(x^2*|y|) := by
  unfold square
  simp only [right_succ]
  norm_num [edge,Polynomial.coeff_add,Polynomial.coeff_C_mul_X,Polynomial.coeff_one,
    Polynomial.coeff_X]
  simp [base,side]
  ring

def radius (u : H) : ℝ := u.imJ^2 + u.imK^2

theorem recover_x (u : H) (x : ℝ) :
    u.imJ * (bracket (base x) u).imK - u.imK * (bracket (base x) u).imJ =
      2 * x * radius u := by
  simp [base,bracket,radius]
  ring

theorem recover_y (u : H) (x y : ℝ) :
    2*x*u.imK*(bracket (side y) u).imI - u.imJ*(bracket (tileQ x y) u).imI =
      2*x*s*y*radius u := by
  simp [side,bracket,tileQ,ink,radius]
  ring

variable {ι : Type} (x y : ι → ℝ)
theorem total_K (is : List ι) :
    ((orderedProduct x y is).coeff 3).imK =
      - (is.map (fun i => (x i)^2 * |y i|)).sum := by
  induction is with
  | nil =>
    change ((1 : P).coeff 3).imK = -(0 : ℝ)
    rw [Polynomial.coeff_one]
    norm_num
  | cons i is ih =>
    change ((square (x i) (y i) * orderedProduct x y is).coeff 3).imK = _
    obtain ⟨ha,hb,_⟩ := flat (x i) (y i)
    obtain ⟨hc,hd,_⟩ := closed_ordered x y is
    rw [join3 ha hb hc hd]
    simp [cubic_K,ih,add_comm]

theorem positive {is : List ι} (h : ∃ i ∈ is, x i ≠ 0 ∧ y i ≠ 0) :
    0 < (is.map (fun i => (x i)^2 * |y i|)).sum := by
  obtain ⟨i,hi,hx,hy⟩ := h
  refine lt_of_lt_of_le (show 0 < x i ^ 2 * |y i| by positivity) (List.single_le_sum ?_ _ ?_)
  · intro b hb
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hb
    positivity
  · exact List.mem_map.mpr ⟨i,hi,rfl⟩

theorem choose_degree (is : List ι) (h : ∃ i ∈ is, x i ≠ 0 ∧ y i ≠ 0) :
    ∃ n : ℕ, Start (orderedProduct x y is) n ∧ 0 < radius ((orderedProduct x y is).coeff n) := by
  obtain ⟨ha,hb,hc⟩ := closed_ordered x y is
  by_cases h2 : 0 < radius ((orderedProduct x y is).coeff 2)
  · exact ⟨2,⟨Or.inl rfl, ha, hb, by simp⟩, h2⟩
  refine ⟨3, ⟨Or.inr rfl, ha, hb, ?_⟩, ?_⟩
  · intro _ v
    have hj : ((orderedProduct x y is).coeff 2).imJ = 0 := by
      by_contra hj
      apply h2
      unfold radius
      positivity
    have hk : ((orderedProduct x y is).coeff 2).imK = 0 := by
      by_contra hk
      apply h2
      unfold radius
      positivity
    have hi : ((orderedProduct x y is).coeff 2).imI = 0 := by rw [hc]; rfl
    apply Quaternion.ext <;> simp [hi,hj,hk] <;> ring
  · have h3 := positive x y h
    unfold radius
    rw [total_K]
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_neg (neg_neg_of_pos h3))



/-- The products seen from four marked points on the same cyclic list. -/
structure Turns where
  start : P
  afterA : P
  afterC : P
  next : P

def turns (a b : ℝ) (r : P) : Turns :=
  let A := edge (base a)
  let C := edge (side b)
  let t := edge (-base a) * edge (-side b) * r
  ⟨square a b * r, C * t * A, t * A * C, r * square a b⟩

def dx (u v : H) := (u.imJ*v.imK - u.imK*v.imJ) / (2 * radius u)
def dy (u w z : H) (a : ℝ) := (2*a*u.imK*w.imI - u.imJ*z.imI) / (2*a*s*radius u)

def read (b : Turns) (d : ℕ) : ℝ × ℝ :=
  let u := b.start.coeff d
  let a := dx u (b.start.coeff (d+1) - b.afterA.coeff (d+1))
  (a, dy u (b.afterA.coeff (d+1) - b.afterC.coeff (d+1))
    (b.start.coeff (d+2) - b.next.coeff (d+2)) a)

theorem decode (a b : ℝ) (r : P) (hr : r.coeff 0 = 1) (hr' : r.coeff 1 = 0)
    (ha : a ≠ 0) (hp : Start (square a b * r) n)
    (hv : 0 < radius ((square a b * r).coeff n)) : read (turns a b r) n = (a,b) := by
  have eA : (square a b * r) * edge (base a) = edge (base a) * (turns a b r).afterA := by
    simp [turns,square,mul_assoc]
  have eC : (turns a b r).afterA * edge (side b) = edge (side b) * (turns a b r).afterC := by
    simp [turns,mul_assoc]
  obtain ⟨hq,hq',e1⟩ := edge_cut _ eA hp
  obtain ⟨_,_,e2⟩ := edge_cut _ eC hq
  rw [hq'] at e2
  have e3 := tile_cut a b hr hr' hp
  simp only [read, show (turns a b r).start = square a b * r from rfl,
    show (turns a b r).next = r * square a b from rfl,e1,e2,e3]
  have hdx : ∀ u, 0 < radius u → dx u (bracket (base a) u) = a := by
    intro u hu
    rw [dx,recover_x,div_eq_iff (by positivity)]
    ring
  rw [hdx _ hv]
  refine Prod.ext rfl ?_
  change dy _ _ _ _ = b
  rw [dy,recover_y,div_eq_iff (by have := s_pos; positivity)]
  ring

/-- One cut of an actual sampled walk. For all rectangle starts, rotate is accordingly. -/
theorem localize (j : ι) (is : List ι) (hj : x j ≠ 0)
    (h : ∃ i ∈ j :: is, x i ≠ 0 ∧ y i ≠ 0) :
    ∃ d : ℕ, Start (orderedProduct x y (j :: is)) d ∧
      0 < radius ((orderedProduct x y (j :: is)).coeff d) ∧
      read (turns (x j) (y j) (orderedProduct x y is)) d = (x j,y j) := by
  obtain ⟨d,hp,hv⟩ := choose_degree x y (j :: is) h
  obtain ⟨hr,hr',_⟩ := closed_ordered x y is
  exact ⟨d,hp,hv,decode _ _ _ hr hr' hj hp hv⟩

end OrbWalk
end
#print axioms OrbWalk.edge_cut
#print axioms OrbWalk.tile_cut
#print axioms OrbWalk.cubic_K
#print axioms OrbWalk.choose_degree
#print axioms OrbWalk.decode
#print axioms OrbWalk.localize
