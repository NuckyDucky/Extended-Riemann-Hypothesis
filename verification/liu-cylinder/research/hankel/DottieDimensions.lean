import DottieTriad

/-!
The two ordered Hamilton slots become copies of the same radial map in
different frames. The radial formula also defines a map for an arbitrary
real transverse space. It needs no multiplication of transverse vectors.
-/
noncomputable section
namespace FieldTarget.Spire.Radial
open Real Set SuperZeta.Dottie

structure State (V : Type*) where
  x : ℝ
  y : ℝ
  t : V

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

def rad (sq : V → ℝ) (z : State V) := √(z.x^2 + sq z.t)
def mult (Y : ℝ) (sq : V → ℝ) (z : State V) :=
  Y * exp z.y * (sin (rad sq z) / rad sq z)

def T (Y : ℝ) (sq : V → ℝ) (z : State V) : State V :=
  ⟨Y * exp z.y * cos (rad sq z), mult Y sq z * z.x, mult Y sq z • z.t⟩

def pair (Y : ℝ) (sq : V → ℝ) (z : State V × State V) :=
  (T Y sq z.2, T Y sq z.1)

def diag (a : ℝ) (v : V) : State V := ⟨a,a,v⟩

theorem diagonal {r : ℝ} (hr : 0 < r) (hs : sin r ≠ 0)
    (sq : V → ℝ) (v : V) (hv : sq v = r^2 - rise r ^2) :
    T (level r) sq (diag (rise r) v) = diag (rise r) v := by
  have h : rad sq (diag (rise r) v) = r := by
    simp only [rad,diag,hv]
    rw [show rise r ^ 2 + (r^2-rise r ^ 2) = r^2 by ring, Real.sqrt_sq hr.le]
  have hy : level r * exp (rise r) = r / sin r := by
    rw [level,mul_assoc,Real.exp_neg,inv_mul_cancel₀ (Real.exp_pos _).ne',mul_one]
  have hm : mult (level r) sq (diag (rise r) v) = 1 := by
    rw [mult,h]
    change level r * exp (rise r) * _ = _
    rw [hy]
    field_simp
  rw [T,h,hm,one_smul,one_mul]
  simp only [diag,hy]
  rfl

theorem fold_sphere {d : ℝ} (hd : d ∈ Ioo 0 (π/2)) (he : d = cos d) :
    ∃ r ∈ Ioo (π/4) (π/2), level r = height d ∧ 0 < r^2 - rise r ^ 2 ∧
      ∀ (sq : V → ℝ) (v : V), sq v = r^2 - rise r ^ 2 →
        let z := diag (rise r) v
        pair (height d) sq (z,z) = (z,z) := by
  obtain ⟨r,hr,hY⟩ := angle_exists hd he
  refine ⟨r,hr,hY,radius_pos hr,?_⟩
  intro sq v hv
  have hp : 0 < r := by linarith [hr.1,Real.pi_pos]
  have hs := Real.sin_pos_of_pos_of_lt_pi hp (by linarith [hr.2,Real.pi_pos])
  simp only [← hY,pair,diagonal hp hs.ne' sq v hv]

theorem two_steps (Y : ℝ) (sq : V → ℝ) (z : State V × State V) :
    (pair Y sq (pair Y sq z)).1.t = (mult Y sq (T Y sq z.1) * mult Y sq z.1) • z.1.t ∧
    (pair Y sq (pair Y sq z)).2.t = (mult Y sq (T Y sq z.2) * mult Y sq z.2) • z.2.t := by
  simp only [pair,T,smul_smul,and_self]

theorem product_one (Y : ℝ) (sq : V → ℝ) {z : State V × State V}
    (hf : pair Y sq z = z) (ht : z.1.t ≠ 0) :
    mult Y sq z.2 * mult Y sq z.1 = 1 := by
  have h₁ : mult Y sq z.2 • z.2.t = z.1.t := congrArg (fun p => p.1.t) hf
  have h₂ : mult Y sq z.1 • z.1.t = z.2.t := congrArg (fun p => p.2.t) hf
  have h : (mult Y sq z.2 * mult Y sq z.1 - 1) • z.1.t = 0 := by
    rw [sub_smul,one_smul,mul_smul,h₂,h₁,sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp h).resolve_right ht)

def xy (v : ℝ × ℝ) := v.1^2 + v.2^2
def left (Y : ℝ) (p : H) : State (ℝ × ℝ) :=
  ⟨Y*p.re, Y*p.imI, (Y*p.imJ,Y*p.imK)⟩
def right (Y : ℝ) (q : H) : State (ℝ × ℝ) :=
  ⟨Y*q.re, -(Y*q.imI), (-(Y*q.imK),Y*q.imJ)⟩
def frame (Y : ℝ) (z : H × H) := (left Y z.1,right Y z.2)

theorem left_exp (Y : ℝ) (q : H) :
    left Y (NormedSpace.exp (param Y * q)) = T Y xy (right Y q) := by
  have hr : ‖(param Y * q).im‖ = rad xy (right Y q) := by
    rw [← Real.sqrt_sq (norm_nonneg _),sq,← Quaternion.normSq_eq_norm_mul_self]
    simp [Quaternion.normSq_def',param,rad,xy,right]
    ring_nf
  rw [Quaternion.exp_eq,← Real.exp_eq_exp_ℝ,T,mult,← hr]
  simp [left,right,param]
  exact ⟨by ring,by ring,by ring,by ring⟩

theorem right_exp (Y : ℝ) (p : H) :
    right Y (NormedSpace.exp (-param Y * p)) = T Y xy (left Y p) := by
  have hr : ‖(-param Y * p).im‖ = rad xy (left Y p) := by
    rw [← Real.sqrt_sq (norm_nonneg _),sq,← Quaternion.normSq_eq_norm_mul_self]
    simp [Quaternion.normSq_def',param,rad,xy,left]
    ring_nf
  rw [Quaternion.exp_eq,← Real.exp_eq_exp_ℝ,T,mult,← hr]
  simp [left,right,param]
  exact ⟨by ring,by ring,by ring,by ring⟩

theorem hamilton (Y : ℝ) (z : H × H) :
    frame Y (step (param Y) z) = pair Y xy (frame Y z) :=
  Prod.ext (left_exp Y z.2) (right_exp Y z.1)

theorem hamilton_iter (Y : ℝ) (z : H × H) (n : ℕ) :
    frame Y ((step (param Y))^[n] z) = (pair Y xy)^[n] (frame Y z) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply',hamilton,ih,Function.iterate_succ_apply']

theorem frame_injective {Y : ℝ} (h : Y ≠ 0) : Function.Injective (frame Y) := by
  rintro ⟨p,q⟩ ⟨u,v⟩ he
  simp [frame,left,right,h] at he
  exact Prod.ext (Quaternion.ext _ _ he.1.1 he.1.2.1 he.1.2.2.1 he.1.2.2.2)
    (Quaternion.ext _ _ he.2.1 he.2.2.1 he.2.2.2.2 he.2.2.2.1)

theorem old_ring {Y : ℝ} (h : Y ≠ 0) (a b c : ℝ) :
    frame Y (point Y a b c) = (diag a (b,c),diag a (b,c)) := by
  simp [frame,left,right,point,first,second,diag,h]

def unframe (Y : ℝ) (a b : State (ℝ × ℝ)) : H × H :=
  (Y⁻¹ • (⟨a.x,a.y,a.t.1,a.t.2⟩ : H),Y⁻¹ • (⟨b.x,-b.y,b.t.2,-b.t.1⟩ : H))

theorem right_inverse {Y : ℝ} (hy : Y ≠ 0) (a b : State (ℝ × ℝ)) :
    frame Y (unframe Y a b) = (a,b) := by
  simp [frame,unframe,left,right,hy]

theorem realize {Y : ℝ} (hy : Y ≠ 0) (a b : State (ℝ × ℝ))
    (hf : pair Y xy (a,b) = (a,b)) :
    step (param Y) (unframe Y a b) = unframe Y a b := by
  apply frame_injective hy
  rw [hamilton,right_inverse hy,hf]

section Map
variable {U : Type*} [AddCommGroup U] [Module ℝ U]

def mapState (F : V →ₗ[ℝ] U) (z : State V) : State U := ⟨z.x,z.y,F z.t⟩

theorem map_T (Y : ℝ) (p : V → ℝ) (q : U → ℝ) (F : V →ₗ[ℝ] U)
    (h : ∀ u, q (F u) = p u) (z : State V) :
    mapState F (T Y p z) = T Y q (mapState F z) := by
  simp [mapState,T,mult,rad,h]

theorem map_pair_iter (Y : ℝ) (p : V → ℝ) (q : U → ℝ) (F : V →ₗ[ℝ] U)
    (h : ∀ u, q (F u) = p u) (z : State V × State V) (n : ℕ) :
    Prod.map (mapState F) (mapState F) ((pair Y p)^[n] z) =
    (pair Y q)^[n] (Prod.map (mapState F) (mapState F) z) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',← ih]
    exact Prod.ext (map_T _ _ _ _ h _) (map_T _ _ _ _ h _)
end Map

#print axioms map_pair_iter
#print axioms realize
#print axioms fold_sphere
#print axioms product_one
#print axioms hamilton_iter
#print axioms frame_injective
#print axioms old_ring
end FieldTarget.Spire.Radial
