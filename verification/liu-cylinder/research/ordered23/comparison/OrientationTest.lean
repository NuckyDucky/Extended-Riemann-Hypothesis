import OrientationGain
/- One low at the final site. Use the actual charge and output count
of OpenAI math Comparison/Gain. No spectral admissibility assumed
in the price identity. -/
noncomputable section
namespace Orbit23
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.ExtendedRiemannHypothesis.Activation
open OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High
open NumberField Primes OAI.NumberTheory.Transcendence.Tensor
open scoped Classical

open Filter Real FieldTarget AggregateReceiver SuperZetaResearch.Discriminant23SplitMass
local notation "K" => Discriminant23GaloisField
variable {Q : DigitPrime K} {P : ScaleParams} {s : Scale Q.q P} {C : ℕ}
    {L ι : Type} [Finite L] [Nonempty L] [Fintype ι] {n : ℕ}
    {V : View Plane L} {lows : ι → Low Q L} {y : Fin n → L → 𝓞 K}
    {A : Type} [Field A] [IsAlgClosed A] (H : ColdPrice A) (i : K →+* A)
    (pf : H.ProductFormulaAt i) (J : ColdPrice (ZMod Q.q))
    (red : Extraction.IsReduction (H.global i) Q.res J)


variable {D : Type} [Finite D] [Nonempty D]
  (G : ColdPrice K) (S : Finset Plane)

abbrev Grid (q : ℕ) (D : Type) := ZMod q × D

theorem colocated (a : Low Q (Grid Q.q D))
    (cell : a.cell = Cell.hull S) (site : a.dest = finalSite)
    (z : Fin n → Grid Q.q D → 𝓞 K)
    (dec : ∀ e f, a.res e = a.res f → (∀ j, z j e = z j f) → e = f) :
    gain G J (View.copies S id) (fun _ : Unit => a) z =
      gapWidth a * log (Nat.card D) / n := by
  let U := View.copies S (id : Grid Q.q D → Grid Q.q D)
  have eq : U.withFinal (fun _ : Unit => a) z = View.copies (insert finalSite S) id := by
    apply View.ext
    intro t e f
    change ((t ∈ S → e = f) ∧ (∀ _ : Unit, t = a.dest → a.res e = a.res f)) ∧
      (t = finalSite → (fun j => z j e) = (fun j => z j f)) ↔
      (t ∈ insert finalSite S → e = f)
    rw [Finset.mem_insert,site]
    constructor
    · rintro ⟨⟨h,k⟩,u⟩ (ht|ht)
      · exact dec e f (k () ht) (congrFun (u ht))
      exact h ht
    · intro h
      exact ⟨⟨fun ht => h (.inr ht),fun _ ht => congrArg a.res (h (.inl ht))⟩,
        fun ht => funext fun j => congrArg (z j) (h (.inl ht))⟩
  have join : Cell.hull (insert finalSite S) = Cell.hull S ⊔ Cell.seg finalSite := by
    rw [Cell.hull_eq_sup, Finset.sup_insert, ← Cell.hull_eq_sup, sup_comm]
  have size : Nat.card (Grid Q.q D) = Q.q * Nat.card D := by
    rw [Grid,Nat.card_prod,Nat.card_eq_fintype_card,ZMod.card]
  have dpos : (Nat.card D : ℝ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  have qpos : (Q.q : ℝ) ≠ 0 := by exact_mod_cast Q.q_pos.ne'
  unfold U at eq
  rw [gain,eq,J.center_copies_width,G.center_copies_width,join,size,Nat.cast_mul,
      Real.log_mul qpos dpos]
  simp only [charge,Fintype.sum_unique,Low.charge_eq,gapWidth,cell,site]
  ring

theorem ordered_gain (a : Low Q (Grid Q.q Bool)) {d : 𝓞 K}
    (hx : a.x = pack Q d)
    (cell : a.cell = Cell.hull S) (site : a.dest = finalSite) :
    gain G J (View.copies S id) (fun _ : Unit => a)
      (fun (_ : Fin 1) e => Plane23.Signed.sign9 (𝓞 K) e.2) =
      gapWidth a * log 2 := by
  rw [colocated J G S a cell site]
  · simp [Nat.card_eq_fintype_card]
  intro e f h k
  simp only [Low.res,hx,Function.comp_apply,residue] at h
  exact Prod.ext h (Plane23.Signed.sign_injective (by norm_num : (18:𝓞 K) ≠ 0) (k 0))

/-- At zero source width a compatible price and a successful tag would
turn this single packed low into an actual fixed-margin witness. -/
theorem ordered_witness (a : Low Q (Grid Q.q Bool)) {d : 𝓞 K}
    (hx : a.x = pack Q d) (cell : a.cell = 0) (site : a.dest = finalSite)
    (adm : Admissible Q s C (View.copies ∅ id) (fun _ : Unit => a)
      (fun (_ : Fin 1) e => Plane23.Signed.sign9 (𝓞 K) e.2)) (hp : OnePrice) :
    Above Q C s (log 2 / 100) := by
  obtain ⟨A,hA,ha,H,i,hf⟩ := hp
  obtain ⟨J,hJ⟩ := hf.exists_reduction Q.res (ZMod.ringHom_surjective Q.res)
  refine ⟨A,hA,ha,H,i,J,hf,hJ,Grid Q.q Bool,inferInstance,inferInstance,Unit,
    inferInstance,1,inferInstance,_,_,_,adm,?_⟩
  rw [ordered_gain J (H.restrict i) ∅ a hx (by simpa using cell) site]
  rw [gapWidth,cell,site,Cell.width_zero,sup_eq_right.mpr (Cell.zero_le _),Cell.width_seg,finalSite,
    norm_smul,norm_axis]
  norm_num
  linarith

#print axioms ordered_witness
#print axioms colocated
#print axioms ordered_gain
end Orbit23
