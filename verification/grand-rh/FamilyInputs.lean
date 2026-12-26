import GenericPower
import Characters
import Cylinder

/-! Arithmetic inputs of the common cylinder for classical zeta, every
Dirichlet character, and the local trace of a supplied Delta tower. -/

noncomputable section
namespace GrandRH.FamilyInputs
open PrimeSupport Disk
open scoped LSeries.notation

def rankOne (b : ℕ → ℂ) (h : b 1 = 1)
    (hm : ∀ x y, b (x*y) = b x*b y) : Multiplicative :=
  ⟨toArithmeticFunction b, ArithmeticFunction.IsMultiplicative.iff_ne_zero.mpr
    ⟨by simp [toArithmeticFunction,h],fun {x y} hx hy _ => by
      simp [toArithmeticFunction,hx,hy,hm]⟩⟩

theorem complete (b : ℕ → ℂ) (h : b 1 = 1) (hm : ∀ x y, b (x*y) = b x*b y) (n : ℕ) :
    channel (rankOne b h hm).val n = b n * ArithmeticFunction.vonMangoldt n := by
  let a := (rankOne b h hm).val
  let v := toArithmeticFunction (fun i => b i * (ArithmeticFunction.vonMangoldt i : ℂ))
  have he : a*v = logSeq a := by
    ext k
    rcases eq_or_ne k 0 with hk|hk
    · simp [hk]
    rw [ArithmeticFunction.mul_apply,
      Nat.sum_divisorsAntidiagonal' (fun i j => a i * v j)]
    calc
      _ = ∑ i ∈ k.divisors, b k * (ArithmeticFunction.vonMangoldt i : ℂ) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have hd := (Nat.mem_divisors.mp hi).1
        have hn := Nat.pos_of_mem_divisors hi
        have ht := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hk) hd) hn
        have eq : b (k/i)*b i = b k := by rw [← hm,Nat.div_mul_cancel hd]
        change (if k/i = 0 then 0 else b (k/i)) *
          (if i = 0 then 0 else b i * (ArithmeticFunction.vonMangoldt i : ℂ)) = _
        rw [ite_eq_right ht.ne', ite_eq_right hn.ne', ← mul_assoc, eq]
      _ = logSeq a k := by
        rw [← Finset.mul_sum, ← Complex.ofReal_sum, ArithmeticFunction.vonMangoldt_sum,
          Complex.natCast_log]
        change _ = Complex.log k * a k
        simp [a,rankOne,toArithmeticFunction,hk,mul_comm]
  rw [← unique (rankOne b h hm).property.1 he]
  rcases eq_or_ne n 0 with hn|hn <;> simp [v,toArithmeticFunction,hn]

def zeta : Multiplicative := rankOne (fun _ => 1) rfl (by simp)
variable {N : ℕ}
def dir (χ : DirichletCharacter ℂ N) : Multiplicative :=
  rankOne (fun n => χ n) (by simp) (by simp)

theorem zeta_value (n : ℕ) :
    unpack (coordinates zeta) n = ArithmeticFunction.vonMangoldt n := by
  change unpack (pack zeta.val) n = _
  rw [unpack_pack]
  simp [zeta,complete]

theorem dir_value (χ : DirichletCharacter ℂ N) (n : ℕ) :
    unpack (coordinates (dir χ)) n = χ n * ArithmeticFunction.vonMangoldt n := by
  change unpack (pack (dir χ).val) n = _
  rw [unpack_pack]
  exact complete _ _ _ n

theorem dir_power (χ : DirichletCharacter ℂ N) (p : Nat.Primes) (k : ℕ) :
    coordinates (dir χ) (p,k) = (χ p.val)^(k+1) * Complex.log p := by
  rw [← unpack_pp (coordinates (dir χ)) p k, dir_value,
    ArithmeticFunction.vonMangoldt_apply_pow (Nat.succ_ne_zero k),
    ArithmeticFunction.vonMangoldt_apply_prime p.property, Complex.natCast_log,
    Nat.cast_pow, map_pow]

/-- The price paid on the full prime-power data. The correction is either
zero or the pulled-back pole term before multiplication by the derivative. -/
def paid (x : PrimeSupport.Cylinder) (w : ℂ → ℂ) :=
  Disk.Bounded (Disk.coeff (fun z => (w (φ z)-LSeries (unpack x) (φ z))*deriv φ z))

theorem riemann : RiemannHypothesis ↔ paid (coordinates zeta) (fun s => (s-1)⁻¹) := by
  have h : ⇑(unpack (coordinates zeta)) =
      fun n => (ArithmeticFunction.vonMangoldt n : ℂ) := funext zeta_value
  rw [paid,h]
  exact Disk.riemann_iff

theorem characters :
    DirichletRH ↔ paid (coordinates zeta) (fun s => (s-1)⁻¹) ∧
      ∀ (n : ℕ) [NeZero n] (χ : DirichletCharacter ℂ n),
        χ.IsPrimitive → χ ≠ 1 → paid (coordinates (dir χ)) 0 := by
  rw [← riemann,Disk.riemann_iff,Disk.dirichlet_iff]
  have he {n : ℕ} [NeZero n] (χ : DirichletCharacter ℂ n) :
      Disk.Bounded (Disk.coeff (characterGerm χ)) = paid (coordinates (dir χ)) 0 := by
    have h : ⇑(unpack (coordinates (dir χ))) = ↗χ * ↗ArithmeticFunction.vonMangoldt :=
      funext (dir_value χ)
    rw [paid,h]
    simp only [Pi.zero_apply,zero_sub]
    rfl
  exact and_congr_right fun _ => forall_congr' fun _ => forall_congr' fun _ =>
    forall_congr' fun χ => forall_congr' fun _ => forall_congr' fun _ => (he χ).to_iff

theorem delta_local (D : GrandRH.DeltaTower) (p : Nat.Primes) (j k : ℕ)
    (a : Multiplicative)
    (euler : EulerFactor.localA a.val p *
       (∏ r ∈ Finset.range (j+1), EulerFactor.factor (D.α p ^ (j-r) * (D.α p)⁻¹ ^ r)) = 1) :
    coordinates a (p,k) = Complex.log p *
       (_root_.DeltaTower.g (D.α p ^ (k+1) + (D.α p ^ (k+1))⁻¹).re (j+1) : ℂ) := by
  rw [GrandRH.Cylinder.power_trace D p (k+1) j]
  exact EulerFactor.power_read _ _ a.property.1 p.property euler k

#print axioms complete
#print axioms zeta_value
#print axioms dir_value
#print axioms dir_power
#print axioms riemann
#print axioms characters
#print axioms delta_local
end GrandRH.FamilyInputs
