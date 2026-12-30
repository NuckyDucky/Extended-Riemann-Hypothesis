import OrbCylinders

/-! ## Retain two thirds, including words shorter than a block -/
noncomputable section
namespace OrbArithmetic.Cylinders
open OrbDelay OrbDelay.Cyclic OrbDelay.SignCount Signed Real
open scoped Classical
set_option maxRecDepth 5000
set_option maxHeartbeats 800000
set_option linter.concreteInstances false
variable {d r n : ℕ}
variable (P R : Type) [Field P] [Field R]
  [IsAlgClosed P] [IsAlgClosed R] [CharP P 277] [CharP R 139]

def missed (d r : ℕ) := 3^d * (r / 3^(d+1))

theorem lost (d r : ℕ) : 3 * missed d r + r % 3^(d+1) = r := by
  rw [missed,← mul_assoc,← pow_succ',Nat.div_add_mod]

theorem first_fiber (e : Packing d r) (t : Choices d r n)
    (x : Fin n → (Slots d r → RingVec (d+1)) × Tail d r) :
    Nat.card {w : Words r n // first P R e t w = x} ≤ 2^(missed d r*n) := by
  have embed (a : RingVec (d+1)) :
      Nonempty ({b : Block d // one b = a} ↪ Fin (2^(3^d))) := by
    apply Function.Embedding.nonempty_of_card_le
    simpa only [Nat.card_eq_fintype_card,Fintype.card_fin] using (single (d := d) (x := a))
  let b (a : RingVec (d+1)) := Classical.choice (embed a)
  have coords (w : {w : Words r n // first P R e t w = x}) (i : Fin n) :
      (report e w.val i,(e (w.val i)).2) = x i :=
    (first_eq P R e t w.val i).symm.trans (congrFun w.property i)
  let f : {w : Words r n // first P R e t w = x} →
      (Fin n → Slots d r → Fin (2^(3^d))) :=
    fun w i j => b ((x i).1 j) ⟨(e (w.val i)).1 j,congrFun (congrArg Prod.fst (coords w i)) j⟩
  have inj : Function.Injective f := by
    intro v w h
    apply Subtype.ext
    funext i
    apply e.injective
    have ht := congrArg Prod.snd ((coords v i).trans (coords w i).symm)
    refine Prod.ext ?_ ht
    funext j
    have eq := congrFun (congrFun h i) j
    exact congrArg Subtype.val ((b ((x i).1 j)).injective eq)
  have h := Nat.card_le_card_of_injective f inj
  simpa only [missed,Slots,Nat.card_eq_fintype_card,Fintype.card_fun,Fintype.card_fin,
    ← pow_mul] using h

theorem two_thirds (d r n : ℕ) :
    log ((2^(missed d r*n):ℕ):ℝ) ≤ n * (1-(2:ℝ)/3) * r * log 2 := by
  rw [Nat.cast_pow,Nat.cast_ofNat,log_pow,Nat.cast_mul]
  have hs : 3 * (missed d r:ℝ) ≤ r := by
    exact_mod_cast (Nat.le.intro (lost d r))
  have hlog : 0 < log 2 := log_pos (by norm_num)
  linear_combination (n:ℝ) * log 2 / 3 * hs

theorem singleton {α β : Type} {f : α → β} (hf : Function.Injective f) (x : β) :
    Nat.card {a : α // f a = x} ≤ 1 := by
  let u : {a : α // f a = x} → Unit := fun _ => ()
  have hu : Function.Injective u := fun a b _ => Subtype.ext (hf (a.property.trans b.property.symm))
  simpa using Nat.card_le_card_of_injective u hu

#print axioms first_fiber
#print axioms two_thirds
end OrbArithmetic.Cylinders
