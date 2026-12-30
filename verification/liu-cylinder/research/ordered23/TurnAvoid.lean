import TurnDepth
/-! Short shifts for simultaneous protection. The linear avoidance argument
of Pair23.avoid is replaced by a quadratic bound. Reduction follows the
cross multiplication in Pair23.cross and Residual23.unit_den. -/
namespace Plane23.Patch23
open Finset

def shifted (u v : ℤ) (i : ℕ) := D (u - (i+1:ℤ)) v

theorem avoid (u v : ℤ) (S : Finset ℕ)
    (hs : ∀ p ∈ S, Nat.Prime p ∧ 2*S.card < p) :
    ∃ i < 2*S.card+1, ∀ p ∈ S, ¬ (p:ℤ) ∣ shifted u v i := by
  let T := range (2*S.card+1)
  let bad := fun p : ℕ => T.filter fun i => (p:ℤ) ∣ shifted u v i
  have bound (p) (hp : p ∈ S) : (bad p).card ≤ 2 := by
    let : Fact p.Prime := ⟨(hs p hp).1⟩
    have inj {i j} (a : i ∈ bad p) (b : j ∈ bad p)
        (e : (i:ZMod p) = j) : i = j := by
      have small {t} (h : t ∈ bad p) : t < p :=
        lt_of_le_of_lt (Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp h).1)) (hs p hp).2
      have z := congrArg ZMod.val e
      rwa [ZMod.val_natCast_of_lt (small a),ZMod.val_natCast_of_lt (small b)] at z
    have tie {i j} (a : i ∈ bad p) (b : j ∈ bad p) (ne : i ≠ j) :
        (i:ZMod p)+j+2-2*u+v = 0 := by
      have zero {k} (h : k ∈ bad p) := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
        (mem_filter.mp h).2
      have f := zero a
      have g := zero b
      simp only [shifted,form] at f g
      push_cast at f g
      apply (mul_eq_zero.mp (show ((i:ZMod p)-j)*(i+j+2-2*u+v) = 0 by
        linear_combination f-g)).resolve_left
      exact fun h => ne (inj a b (sub_eq_zero.mp h))
    by_contra! h
    obtain ⟨i,j,k,a,b,c,ij,ik,jk⟩ := two_lt_card_iff.mp h
    apply jk
    apply inj b c
    linear_combination tie a b ij - tie a c ik
  have size : (S.biUnion bad).card < T.card := by
    refine lt_of_le_of_lt (card_biUnion_le_card_mul S bad 2 bound) ?_
    unfold T
    rw [card_range,mul_comm]
    exact Nat.lt_succ_self _
  obtain ⟨i,hi,ok⟩ := exists_mem_notMem_of_card_lt_card size
  exact ⟨i,mem_range.mp hi,fun p hp d => ok (mem_biUnion.mpr ⟨p,hp,mem_filter.mpr ⟨hi,d⟩⟩)⟩

theorem reduced {p : ℕ} (hp : Nat.Prime p) {a b : ℤ} (unit : ¬ (p:ℤ) ∣ b)
    {q : ℚ} (eq : q = (a:ℚ)/b) :
    ¬ (p:ℤ) ∣ (q.den:ℤ) ∧ ∀ e : ℕ, (p:ℤ)^e ∣ q.num ↔ (p:ℤ)^e ∣ a := by
  have nz : b ≠ 0 := fun h => unit (h ▸ dvd_zero _)
  have z := q.num_div_den.trans eq
  rw [div_eq_div_iff (by exact_mod_cast q.den_ne_zero)
    (by exact_mod_cast nz),mul_comm (a:ℚ)] at z
  have cross : q.num * b = (q.den:ℤ) * a := by exact_mod_cast z
  have prime := Nat.prime_iff_prime_int.mp hp
  have cb := prime.coprime_iff_not_dvd.mpr unit
  have nd : ¬ (p:ℤ) ∣ (q.den:ℤ) := by
    intro h
    have f := cb.dvd_of_dvd_mul_right (cross.symm ▸ dvd_mul_of_dvd_left h a :
      (p:ℤ) ∣ q.num*b)
    have g := Nat.dvd_gcd (Int.natCast_dvd.mp f) (by exact_mod_cast h : p ∣ q.den)
    rw [q.reduced.gcd_eq_one] at g
    exact hp.not_dvd_one g
  refine ⟨nd,fun e => ?_⟩
  have cd := prime.coprime_iff_not_dvd.mpr nd
  constructor
  · intro h
    apply (cd.pow_left).dvd_of_dvd_mul_left
    rw [← cross]
    exact dvd_mul_of_dvd_left h _
  · intro h
    apply (cb.pow_left).dvd_of_dvd_mul_right
    rw [cross]
    exact dvd_mul_of_dvd_right h _

#print axioms avoid
#print axioms reduced
end Plane23.Patch23
