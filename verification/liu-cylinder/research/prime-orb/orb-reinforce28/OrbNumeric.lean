module

public import OAI.NumberTheory.Transcendence.Tensor.Diagonal.SeparatorGraded
public import OrbFuel
public import OAI.NumberTheory.Transcendence.Tensor.Diagonal.DSLArithmetic

/-!
## One arithmetic grade for the separator

Numeric.assemblyStep is the compatibility statement in OpenAI math,
Transcendence/Tensor/Diagonal/SeparatorNumeric, revision
0a7d702ba75db81ba09de7600adeefcd637588c1 (Apache-2.0).
The implementation below calibrates the actual digit operations before
enlarging to the old grade. The multiplier uses its own bit length.
-/

@[expose] public section
noncomputable section
open OAI.NumberTheory.Transcendence.Tensor.Diagonal
open OAI.NumberTheory.Transcendence.Tensor.Diagonal.Graded
open PrimeOrb.Fuel

namespace PrimeOrb.Arithmetic
variable {σ : Type} {S : Source σ} {n : ℕ} {x y : σ → ℕ}

theorem step (b : Budget) (n : ℕ) : cap (b.fuel n) ≤ b.fuel (n+1) :=
  (cubic.mpr (by have := b.big n; omega)).trans (b.pow' n (by decide))

theorem pos (b : Budget) (n : ℕ) : 1 ≤ b.fuel n := by
  have := b.big n
  omega

theorem space (b : Budget) (n : ℕ) : 2*b.fuel n ≤ b.fuel (n+1) :=
  (cover (pos b n)).2.2.2.2.trans (step b n)

theorem small (b : Budget) {k : ℕ} (h : k ≤ 2^b.fuel 0) :
    (Codec.fin k).Fast b.w (cap (b.fuel 0)) := by
  have hk := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr h
  exact (Codec.fast_fin k).mono
    ((Nat.mul_le_mul_right 3 (Nat.add_le_add_right hk 3)).trans (cover (pos b 0)).2.2.2.1)

theorem read {k : ℕ} {f : σ → Fin k} (h : Access S n (Codec.fin k) f) :
    Amount S n (fun s => (f s).val) := by
  have fit : k ≤ 2^S.b.fuel n := (Nat.clog_le_iff_le_pow (by decide)).mp
    (by simpa only [Codec.len_fin] using h.len)
  exact ⟨fun s => ((f s).isLt.trans_le fit).le,h.easy.fin_val⟩

theorem short_scale (h : Amount S n x) (k : ℕ) :
    let F := S.b.fuel n
    (∀ s, k*x s ≤ 2^(F+Nat.clog 2 k)) ∧
      NDigits S.b.w S.inputs (bill F k) (fun s => k*x s) := by
  intro F
  have limit (s) : k*x s ≤ 2^(F+Nat.clog 2 k) := by
    rw [add_comm F,pow_add]
    exact Nat.mul_le_mul (Nat.le_pow_clog (by decide) k) (h.bound s)
  have inp : NDigits S.b.w S.inputs F x := h.digits
  exact ⟨limit,(NDigits.const (k:=0) k).mul inp _ limit⟩

theorem plus (h : Amount S n x) (g : Amount S n y) :
    Amount S (n+1) (fun s => x s + y s) := by
  let F := S.b.fuel n
  have lim (s) : x s + y s ≤ 2^(F+1) := by
    rw [pow_succ,mul_two]
    exact Nat.add_le_add (h.bound s) (g.bound s)
  have f := pos S.b n
  have fits : F+1 ≤ S.b.fuel (n+1) := le_trans (by unfold F; omega) (space S.b n)
  have a : NDigits S.b.w S.inputs F x := h.digits
  have b : NDigits S.b.w S.inputs F y := g.digits
  exact ⟨fun s => (lim s).trans (Nat.pow_le_pow_right (by decide) fits),
    (a.add b _ lim).mono ((cover f).1.trans (step S.b n))⟩

theorem times (h : Amount S n x) {k : ℕ} (hk : k ≤ 2^S.b.fuel 0) :
    Amount S (n+1) (fun s => k*x s) := by
  have h' := hk.trans (Nat.pow_le_pow_right (by decide) (S.b.base n))
  have r := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr h'
  have width : S.b.fuel n + Nat.clog 2 k ≤ S.b.fuel (n+1) :=
    le_trans (by omega) (space S.b n)
  obtain ⟨fit,calcDigits⟩ := short_scale h k
  exact ⟨fun s => (fit s).trans (Nat.pow_le_pow_right (by decide) width),
    calcDigits.mono ((charged h').trans (step S.b n))⟩

theorem compare (h : Amount S n x) (g : Amount S n y) :
    let u := cap (S.b.fuel n)
    Test S.b.w S.inputs u (fun s => x s < y s) ∧
    Test S.b.w S.inputs u (fun s => x s ≤ y s) ∧
    Test S.b.w S.inputs u (fun s => x s = y s) := by
  have a : NDigits S.b.w S.inputs (S.b.fuel n) x := h.digits
  have b : NDigits S.b.w S.inputs (S.b.fuel n) y := g.digits
  obtain ⟨_,cmp,eq,_,_⟩ := cover (pos S.b n)
  exact ⟨(a.lt b _ h.bound g.bound).mono (Nat.le_of_succ_le cmp),
    (a.le b _ h.bound g.bound).mono cmp,(a.eq b _ h.bound g.bound).mono eq⟩

end PrimeOrb.Arithmetic

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Graded

theorem Numeric.assemblyStep : Numeric where
  fin b _ hk := ⟨(PrimeOrb.Arithmetic.small b hk).mono (PrimeOrb.Arithmetic.step b 0)⟩
  val h := PrimeOrb.Arithmetic.read h
  add h g := PrimeOrb.Arithmetic.plus h g
  scale {_ _ _ _} h {_} hk := PrimeOrb.Arithmetic.times h hk
  lt {_ S n _ _} h g := ⟨(PrimeOrb.Arithmetic.compare h g).1.mono (PrimeOrb.Arithmetic.step S.b n)⟩
  le {_ S n _ _} h g := ⟨(PrimeOrb.Arithmetic.compare h g).2.1.mono (PrimeOrb.Arithmetic.step S.b n)⟩
  eq {_ S n _ _} h g := ⟨(PrimeOrb.Arithmetic.compare h g).2.2.mono (PrimeOrb.Arithmetic.step S.b n)⟩

#print axioms PrimeOrb.Arithmetic.short_scale
#print axioms PrimeOrb.Arithmetic.compare
#print axioms PrimeOrb.Arithmetic.step
#print axioms Numeric.assemblyStep
end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Graded
