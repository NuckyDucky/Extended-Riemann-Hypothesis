import FormalTargets.ZilberPinkConjecture
import FormalTargets.ZilberPinkHeights

set_option autoImplicit false
noncomputable section
namespace FormalTargetResearch

def lieLatticeEquiv (n : ℕ) : ZilberPinkConjecture.PureShimura.LieLattice n ≃ ZilberPinkHeights.PureShimura.LieLattice n where
  toFun C := { c := C.c, alt := C.alt, jac := C.jac }
  invFun C := { c := C.c, alt := C.alt, jac := C.jac }
  left_inv := by intro C; cases C; rfl
  right_inv := by intro C; cases C; rfl

#print axioms lieLatticeEquiv
theorem lie_lattice_period_points {n : ℕ} (L : ZilberPinkConjecture.PureShimura.LieLattice n) :
    ZilberPinkHeights.PureShimura.periodPoints (lieLatticeEquiv n L) = ZilberPinkConjecture.PureShimura.periodPoints L := by rfl

#print axioms lie_lattice_period_points

def mixedDatumEquiv (n : ℕ) : ZilberPinkConjecture.MixedShimura.Datum n ≃ ZilberPinkHeights.MixedShimura.Datum n where
  toFun C := { L := lieLatticeEquiv n C.L, w := C.w, u := C.u, deg := C.deg, cen := C.cen, low := C.low }
  invFun C := { L := (lieLatticeEquiv n).symm C.L, w := C.w, u := C.u, deg := C.deg, cen := C.cen, low := C.low }
  left_inv := by intro C; cases C with | mk L w u deg cen low => cases L; rfl
  right_inv := by intro C; cases C with | mk L w u deg cen low => cases L; rfl

#print axioms mixedDatumEquiv

end FormalTargetResearch
