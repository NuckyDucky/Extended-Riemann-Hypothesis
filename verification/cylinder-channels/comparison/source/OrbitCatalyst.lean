import OrbitResidueBox

/-!
# One fixed enlargement with exactly m copies

A radius R covers all products of a scalar and an output. The two
catalyst radii are 2R and 3R. A comparison of residue classes bounds
the enlargement cost by degree times log 3 for every m. The amplifier
needs just m copies. The scalar list has the least cardinality allowed
by the strict interpolation inequality.

Uses the Box and width interfaces of OpenAI math,
0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
-/
namespace FieldTarget.OrbitCatalyst
open Real NumberField Filter
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Activation.Extraction
variable (K : Type) [Field K] [NumberField K]

noncomputable def fee (w : ℝ) := 1 + (Module.finrank ℚ K : ℝ) * (w + log 3)

private theorem table (h : ℝ) : ∃ S : Finset (𝓞 K), (∀ x, x ∈ S ↔ WidthLE x h) ∧
    S.card = Nat.card (WidthBox K h) := by
  classical
  have hs : Set.Finite {x : 𝓞 K | WidthLE x h} :=
    Set.finite_coe_iff.mp (inferInstanceAs (Finite (WidthBox K h)))
  exact ⟨hs.toFinset,by simp,by
    let := hs.fintype
    rw [Set.Finite.card_toFinset,← Nat.card_eq_fintype_card]; rfl⟩

/-- The large-prime separation condition has an explicit base threshold. -/
theorem fixed (w : ℝ) (hw : 0 ≤ w) (m : ℕ) (hm : 1 ≤ m)
    (hgt : Module.finrank ℚ K * (w + fee K w + 2) < (m:ℝ)) :
    ∃ b : Box (𝓞 K), b.B = m ∧ b.C.card = m * b.W.card + 1 ∧
      (∀ x : 𝓞 K, WidthLE x (w * m) → x ∈ b.W) ∧
      (∀ p : ℕ, 0 < p → (m:ℝ)^2 ≤ log p → ∀ φ : 𝓞 K →+* ZMod p,
        Function.Injective (fun z : b.Z => φ z)) ∧
      log b.C.card ≤ b.B * fee K w ∧
      log b.Z'.card ≤ log b.Z.card + Module.finrank ℚ K * log 3 := by
  classical
  have hm' : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  have hpos : 0 < (m:ℝ) := by linarith
  obtain ⟨W,hW,cW⟩ := table K (w*m)
  have w0 : W.Nonempty := ⟨0,(hW _).mpr WidthLE.zero⟩
  let C : Finset (𝓞 K) := (Finset.Ioc 0 (m * W.card + 1)).image Nat.cast
  have cC : C.card = m * W.card + 1 := by
    simp [C, Finset.card_image_of_injective _ Nat.cast_injective]
  have C0 : 0 < (C.card:ℝ) := by rw [cC]; positivity
  have hC : log C.card ≤ m * fee K w := by
    have hw' := w0.card_pos
    have hd : 0 ≤ (Module.finrank ℚ K : ℝ) := by positivity
    have h₀ : (C.card:ℝ) ≤ ((m:ℝ)+1) * W.card := by
      rw [cC,Nat.cast_add,Nat.cast_one,Nat.cast_mul,add_mul,one_mul]
      gcongr
      exact_mod_cast hw'
    have h₁ : log ((m:ℝ)+1) ≤ m := (log_le_iff_le_exp (by positivity)).mpr (add_one_le_exp _)
    have h₂ := log_card_widthBox_le K (mul_nonneg hw hpos.le)
    have h₃ := mul_le_mul_of_nonneg_left (le_mul_of_one_le_left
      (log_nonneg (by norm_num : (1:ℝ) ≤ 3)) hm') hd
    have e := log_le_log C0 h₀
    rw [log_mul (by positivity) (by positivity),cW] at e
    unfold fee
    linarith only [e,h₁,h₂,h₃]
  let h := m * fee K w + w * m
  obtain ⟨Z,hZ,cZ⟩ := table K (h + log 2)
  obtain ⟨Y,hY,cY⟩ := table K (h + log 3)
  have z0 : Z.Nonempty := ⟨0,(hZ _).mpr WidthLE.zero⟩
  have affine (z : Z) (c : C) (x : W) : (z:𝓞 K) + (c:𝓞 K) * (x:𝓞 K) ∈ Y := by
    obtain ⟨k,hk,he⟩ := Finset.mem_image.mp c.2
    have ht : WidthLE (c:𝓞 K) (m * fee K w) := by
      rw [← he]
      apply WidthLE.natCast
      refine le_trans ?_ ((log_le_iff_le_exp C0).mp hC)
      rw [cC]
      exact_mod_cast (Finset.mem_Ioc.mp hk).2
    apply (hY _).mpr
    have hcx : WidthLE ((c:𝓞 K)*(x:𝓞 K)) h := ht.mul ((hW _).mp x.2)
    apply ((hZ _).mp z.2).add_of_le hcx
    rw [exp_add h (log 2),exp_add h (log 3),exp_log (by norm_num : (0:ℝ)<2),exp_log (by norm_num : (0:ℝ)<3)]
    linarith
  refine ⟨⟨m,W,C,Z,Y,hm,w0,z0,by simp [C],by omega,affine⟩,
    rfl,cC,fun x => (hW x).mpr,?_,hC,?_⟩
  · intro p hp hpm φ x y he
    refine Subtype.ext (((hZ _).mp x.2).eq_of_map_eq ((hZ _).mp y.2) hp
      (lt_of_lt_of_le ?_ hpm) φ he)
    have ht : log 2 ≤ (m:ℝ) := by
      linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
    have hn := mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α := ℝ) (Module.finrank ℚ K))
    dsimp only [h]
    linarith only [hn,mul_lt_mul_of_pos_right hgt hpos]
  · change log Y.card ≤ log Z.card + _
    rw [cY,cZ]
    exact OrbitResidueBox.log_count K h

end FieldTarget.OrbitCatalyst

#print axioms FieldTarget.OrbitCatalyst.fixed
