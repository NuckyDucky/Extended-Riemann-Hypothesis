import TurnListTransfer

/-!
Count the occupied cells and remove all zero padding before summing
the tail. The final bound is independent of the number of entries.
-/
noncomputable section
namespace FieldTarget.CylinderThesis.TurnLists
open Finset TurnSites

variable {ι τ : Type} [Fintype ι]

theorem Cap.mono {F : Kernel τ} {β T A B : ℝ}
    (h : Cap F β T A) (h' : A ≤ B) : Cap F β T B := by
  intro I _ g s b hh
  exact (h _ _ _ _ hh).trans (mul_le_mul_of_nonneg_right h' (sum_nonneg fun _ _ => sq_nonneg _))

theorem drop_zero (b f : ι → ℝ) (h : ∀ i, b i = 0 → f i = 0) :
    ∑ i, f i = ∑ i : {i // b i ≠ 0}, f i.val := by
  rw [← Fintype.sum_subtype_add_sum_subtype (fun i => b i ≠ 0) f]
  exact add_eq_left.mpr (sum_eq_zero fun i _ => h _ (not_not.mp i.property))

theorem of_positive {F : Kernel τ} {β T D : ℝ}
    (h : ∀ (I : Type) [Fintype I] (g : I → τ) (s b : I → ℝ),
      fits β T g s b → (∀ i, b i ≠ 0) → pairSum F g s b ≤ D * ∑ i, (b i)^2) :
    Cap F β T D := by
  intro I _ g s b hf
  let A := {i // b i ≠ 0}
  let v : A → I := fun i => i.val
  have h₀ : fits β T (g ∘ v) (s ∘ v) (b ∘ v) :=
    ⟨fun i => hf.1 i.val,fun i => hf.2.1 i.val,fun i j hn => hf.2.2 i.val j.val
      (fun he => hn (Subtype.ext he))⟩
  have he : pairSum F g s b = pairSum F (g ∘ v) (s ∘ v) (b ∘ v) := by
    unfold pairSum
    rw [drop_zero b _ (by intro i hi; simp [hi])]
    exact sum_congr rfl fun i _ => drop_zero b _ (by intro j hj; simp [hj])
  rw [he,drop_zero b (fun i => b i ^ 2) (by intro i hi; simp [hi])]
  exact h _ _ _ _ h₀ fun i => i.property

variable [Fintype τ]

theorem packing {β T : ℝ} {g : ι → τ} {s b : ι → ℝ}
    (hb : 0 < β) (ht : 0 ≤ T) (h : fits β T g s b) (hp : ∀ i, b i ≠ 0) :
    (Fintype.card ι : ℝ) ≤ (Fintype.card τ : ℝ)*(T/β+1) := by
  have le (i : ι) : ⌊s i/β⌋₊ ≤ ⌊T/β⌋₊ :=
    Nat.floor_mono (div_le_div_of_nonneg_right (by linarith [(h.2.1 i).2]) hb.le)
  let f : ι → τ × Fin (⌊T/β⌋₊+1) :=
    fun i => (g i,⟨⌊s i/β⌋₊,Nat.lt_succ_of_le (le i)⟩)
  have inj : Function.Injective f := by
    intro i j he
    have hg : g i = g j := congrArg Prod.fst he
    have hv : ⌊s i/β⌋₊ = ⌊s j/β⌋₊ := congrArg (fun z => z.2.val) he
    have hx : cell β (s i) = cell β (s j) := by
      unfold cell
      rw [← Int.natCast_floor_eq_floor (div_nonneg (h.2.1 i).1 hb.le),
        ← Int.natCast_floor_eq_floor (div_nonneg (h.2.1 j).1 hb.le),hv]
    by_contra hn
    exact (not_lt_of_ge (same hb hx).le) (h.2.2 i j hn hg (hp i) (hp j))
  have hc := Fintype.card_le_of_injective f inj
  rw [Fintype.card_prod,Fintype.card_fin] at hc
  calc
    _ ≤ (Fintype.card τ : ℝ)*((⌊T/β⌋₊ : ℝ)+1) := by exact_mod_cast hc
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add_left (Nat.floor_le
      (div_nonneg ht hb.le)) _) (by positivity)

theorem transfer {F : Kernel τ} {β T L q R D : ℝ}
    (hb : 0 < β) (ht : 1 ≤ T) (hl : 0 ≤ L) (hq : 0 < q) (hs : q ≤ 3/8)
    (sym : Symmetric F) (bd : Boundary F q L) (gap : Gap (filterPair F L q) β)
    (hr : 0 ≤ R) (lin : LinearCap (filterPair F L q) β R)
    {n : ℕ} (hn : 0 < n) (hd : 0 ≤ D) (cap : Cap (filterPair F L q) β (T+n*L) D) :
    Cap F β T ((4/(1-q)^2)*D + 32*((Fintype.card τ:ℝ)*(T/β+1)*R*(T+L))*(3/4)^n) := by
  classical
  apply of_positive
  intro I _ g s b h hp
  have ht0 : 0 ≤ T := by linarith
  have hc := packing hb ht0 h hp
  apply (on_list hb ht hl hq hs h sym bd gap hr lin hn hd cap).trans
  have he : 0 ≤ ∑ i, b i ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have hm := mul_le_mul_of_nonneg_right hc
    (show 0 ≤ 32 * (∑ i, b i ^ 2) * R * (T+L) * (3/4:ℝ)^n by positivity)
  linarith only [hm]

#print axioms packing
#print axioms transfer
end FieldTarget.CylinderThesis.TurnLists
