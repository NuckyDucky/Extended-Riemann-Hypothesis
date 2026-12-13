import RecoveryJoint
import RootedPrice

/-!
# Price the joint matrix units

Split a w-bit label into a Taylor index and a turn word. The exact
target is the trace of two of the resulting joint matrix units.
The competitors, denominator and both tolerances are unchanged.
Uses the rectangular terms of OpenAI math, Apache-2.0,
0a7d702ba75db81ba09de7600adeefcd637588c1.
-/
noncomputable section
open OAI.NumberTheory.Transcendence Tensor Schanuel.TensorPrice
open WireGeometry Diagonal Crossing Filter
open scoped Classical Pointwise

namespace FieldTarget.RecoveryPrice
open AxisTables Recovery

def degree (w : ℕ) := 2^(w/2) - 1
def length (w : ℕ) := w - w/2

theorem size (w : ℕ) : degree w + 1 = 2^(w/2) :=
  Nat.sub_add_cancel (show 1 ≤ 2^(w/2) by exact Nat.one_le_pow _ _ (by decide))

def splitIndex (w : ℕ) : Label w ≃ Fin (degree w + 1) × Label (length w) :=
  Fintype.equivOfCardEq (by
    simp only [Label,Fintype.card_prod,Fintype.card_fin,size,← pow_add]
    unfold length
    congr 1
    omega)

def splitCode (w : ℕ) (a : Label w) : Joint.Slot (degree w) (length w) :=
  ((splitIndex w a).1, CylinderWire.encode (splitIndex w a).2)

theorem split_injective (w : ℕ) : Function.Injective (splitCode w) := by
  intro a b h
  apply (splitIndex w).injective
  have first := congrArg Prod.fst h
  have second := congrArg Prod.snd h
  exact Prod.ext first (CylinderWire.encode_injective second)

def Fit (A D w : ℕ) : Prop :=
  ∃ (k l : ℕ) (code : Label w → Joint.Slot k l), Function.Injective code ∧
    ∃ (r : ℕ) (t : Fin r → Term w) (c : Fin r → ℤ),
      r ≤ 2 ^ (w / D) ∧
      (∀ i, Binary (t i)) ∧
      (∀ i, |c i| ≤ 2 ^ ((2*A+9)*w)) ∧
      ∀ a b d f : Label w, ∃ z : ℤ,
        |Joint.crossing (code a) (code b) (code d) (code f)
          - (∑ i, (2:ℝ)^(-(((A+9)*w : ℕ):ℤ)) *
            ↑(c i * (CylinderShop.top (t i) a b * CylinderShop.bottom (t i) d f).trace))
          - 2^(A*w)*z| ≤ (2^(A*w):ℝ)⁻¹

def Obstruction : Prop :=
  ∃ A D : ℕ, 0 < D ∧ ∃ᶠ w : ℕ in atTop, ¬ Fit A D w

variable {A D w : ℕ}

/-- The particular split with independent factors supplies the reverse direction. -/
theorem join (h : RootedPrice.Fit A D w) : Fit A D w := by
  obtain ⟨l,g,inj,r,t,c,hr,ht,hc,ok⟩ := h
  refine ⟨degree w,length w,splitCode w,split_injective w,r,t,c,hr,ht,hc,?_⟩
  intro a b d f
  obtain ⟨z,hz⟩ := ok a b d f
  refine ⟨z,?_⟩
  simp only [Joint.crossing_eq,(split_injective w).eq_iff]
  simpa only [CylinderWire.crossing_eq,inj.eq_iff] using hz

/-- Every injective choice, including codes using both factors, gives the same test. -/
theorem forget (h : Fit A D w) : RootedPrice.Fit A D w := by
  obtain ⟨k,l,g,inj,r,t,c,hr,ht,hc,ok⟩ := h
  refine ⟨w,CylinderWire.encode,CylinderWire.encode_injective,r,t,c,hr,ht,hc,?_⟩
  intro a b d f
  obtain ⟨z,hz⟩ := ok a b d f
  refine ⟨z,?_⟩
  rw [CylinderWire.binary]
  by_cases same : a = d ∧ b = f <;>
    simpa only [Joint.crossing_eq,inj.eq_iff,same,ite_true,ite_false] using hz

theorem transfer (h : Obstruction) : RootedPrice.Obstruction := by
  obtain ⟨A,D,hD,late⟩ := h
  exact ⟨A,D,hD,late.mono fun _ hn => mt join hn⟩

theorem equivalence : Obstruction ↔ RootedPrice.Obstruction := by
  refine ⟨transfer,?_⟩
  rintro ⟨A,D,hD,late⟩
  exact ⟨A,D,hD,late.mono fun _ hn => mt forget hn⟩

end FieldTarget.RecoveryPrice
end

#print axioms FieldTarget.RecoveryPrice.size
#print axioms FieldTarget.RecoveryPrice.split_injective
#print axioms FieldTarget.RecoveryPrice.join
#print axioms FieldTarget.RecoveryPrice.forget
#print axioms FieldTarget.RecoveryPrice.transfer
#print axioms FieldTarget.RecoveryPrice.equivalence
