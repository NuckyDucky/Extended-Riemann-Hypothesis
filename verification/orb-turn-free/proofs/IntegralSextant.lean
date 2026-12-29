import Lean
namespace OrbIntegral
structure V where
  a : Int
  b : Int
  c : Int
  d : Int
  e : Int
  f : Int

def sub (u v : V) : V := ⟨u.a-v.a,u.b-v.b,u.c-v.c,u.d-v.d,u.e-v.e,u.f-v.f⟩
def scale (m : Int) (v : V) : V := ⟨m*v.a,m*v.b,m*v.c,m*v.d,m*v.e,m*v.f⟩

-- K is the actual signed area matrix on each consecutive pair.
def K (v : V) : V :=
  ⟨3*v.a+8*v.b,-4*v.a-3*v.b,3*v.c+8*v.d,-4*v.c-3*v.d,3*v.e+8*v.f,-4*v.e-3*v.f⟩
def T (v : V) : V :=
  ⟨(-3)*v.a + (-4)*v.b + (6)*v.c + (-3)*v.e,
   (2)*v.a + (6)*v.d + (-3)*v.f,
   (3)*v.a + (3)*v.c + (8)*v.d,
   (3)*v.b + (-4)*v.c + (-3)*v.d,
   (-3)*v.c + (-4)*v.f,
   (-3)*v.d + (2)*v.e + (3)*v.f⟩
def U (v : V) : V :=
  ⟨(-5)*v.a + (-4)*v.b + (-3)*v.c + (-8)*v.d + (-3)*v.e + (-8)*v.f,
   (2)*v.a + (-2)*v.b + (4)*v.c + (3)*v.d + (4)*v.e + (3)*v.f,
   (-4)*v.b + (3)*v.c + (3)*v.e,
   (2)*v.a + (3)*v.b + (3)*v.d + (3)*v.f,
   (3)*v.a + (3)*v.c + (4)*v.d + (4)*v.e + (4)*v.f,
   (3)*v.b + (-2)*v.c + (-2)*v.e + (1)*v.f⟩
def F (v : V) : V :=
  ⟨(-2)*v.a + (4)*v.b + (-3)*v.c + (-6)*v.e + (-4)*v.f,
   (-2)*v.a + (-5)*v.b + (-3)*v.d + (2)*v.e + (-3)*v.f,
   (-3)*v.a + (-4)*v.b + (-1)*v.c + (-4)*v.d + (-4)*v.f,
   (2)*v.a + (2)*v.c + (2)*v.d + (2)*v.e + (3)*v.f,
   (-4)*v.b + (2)*v.c + (3)*v.e,
   (2)*v.a + (3)*v.b + (2)*v.d + (3)*v.f⟩
def L (v : V) : V :=
  ⟨(6)*v.b + (-2)*v.c + (3)*v.d + (-6)*v.e + (-1)*v.f,
   (3)*v.a + (3)*v.c + (2)*v.d + (4)*v.e + (6)*v.f,
   (2)*v.a + (1)*v.b + (2)*v.c + (1)*v.d + (2)*v.e + (5)*v.f,
   (-1)*v.a + (-2)*v.b + (-1)*v.c + (-2)*v.d + (1)*v.e + (-2)*v.f,
   (2)*v.a + (-1)*v.b + (2)*v.c + (1)*v.d + (4)*v.e + (4)*v.f,
   (-2)*v.a + (-2)*v.b + (-1)*v.c + (-2)*v.d + (-1)*v.e + (-4)*v.f⟩
def X (v : V) := sub (U (U v)) (U v)
set_option maxHeartbeats 1500000

theorem quarter (v : V) : K (K v) = scale (-23) v := by
  simp only [scale, K, V.mk.injEq]
  omega

theorem charge (v : V) : sub (T (T (T v))) (scale 3 (T v)) = K v := by
  simp only [sub, scale, K, T, V.mk.injEq]
  omega

theorem divide_three (v : V) : sub (scale 4 v) (T (T v)) = scale 3 (U v) := by
  simp only [sub, scale, T, U, V.mk.injEq]
  omega

theorem root_sq (v : V) : X (X v) = U v := by
  simp only [sub, U, X, V.mk.injEq]
  omega

theorem plastic (v : V) : sub (X (U v)) (X v) = v := by
  cases v
  simp only [sub, U, X, V.mk.injEq]
  omega

theorem triple (v : V) : F (F (F v)) = scale (-1) v := by
  simp only [scale, F, V.mk.injEq]
  omega

theorem mirror (v : V) : L (L v) = v := by
  cases v
  simp only [L, V.mk.injEq]
  omega

theorem reverse_turn (v : V) : L (F (L v)) = scale (-1) (F (F v)) := by
  simp only [scale, F, L, V.mk.injEq]
  omega

theorem reverse_root (v : V) : L (T (L v)) = scale (-1) (T v) := by
  simp only [scale, T, L, V.mk.injEq]
  omega

theorem reverse_area (v : V) : L (K (L v)) = scale (-1) (K v) := by
  simp only [scale, K, L, V.mk.injEq]
  omega

theorem preserve_area (v : V) : F (K v) = K (F v) := by
  simp only [K, F, V.mk.injEq]
  omega

#print axioms quarter
#print axioms charge
#print axioms divide_three
#print axioms root_sq
#print axioms plastic
#print axioms triple
#print axioms mirror
#print axioms reverse_turn
#print axioms reverse_root
#print axioms reverse_area
#print axioms preserve_area
end OrbIntegral

