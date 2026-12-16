import LiuCylinderReturn

/-! Integer consequences of the sign allocations on pp. 126, 163 and 172.
The numbers of distinct survivors and the common prefixes are inputs.
A formal pole in a candidate does not assert a pole of an Artin function. -/
namespace FieldTarget.LiuContinuations
open Finset LiuAllocation CylinderWeilTrace.Liu

/-- At an isolated pair, m is the order of N and d is the signed difference. -/
def Fits (m d x y : ℤ) : Prop := 2*x = m+d ∧ 2*y = m-d

theorem fits_iff (m d x y : ℤ) :
    Fits m d x y ↔ (label x y).re = 3*m ∧ (label x y).imI = 3*d := by
  rw [components]
  change (2*x = m+d ∧ 2*y = m-d) ↔ (3*(x+y) = 3*m ∧ 3*(x-y) = 3*d)
  omega

/-- The same N orders are assumed in the two candidate histories. -/
theorem common_prefix {ι : Type} (P : Set ι) (m d d' x y x' y' : ι → ℤ)
    (h : ∀ i ∈ P, Fits (m i) (d i) (x i) (y i))
    (h' : ∀ i ∈ P, Fits (m i) (d' i) (x' i) (y' i)) :
    Set.EqOn d d' P ↔ Set.EqOn x x' P ∧ Set.EqOn y y' P := by
  have at_i (i) (hi : i ∈ P) : d i = d' i ↔ x i = x' i ∧ y i = y' i := by
    obtain ⟨_, _⟩ := h i hi
    obtain ⟨_, _⟩ := h' i hi
    omega
  exact ⟨fun hd => ⟨fun i hi => ((at_i i hi).mp (hd hi)).1,
    fun i hi => ((at_i i hi).mp (hd hi)).2⟩,
    fun h _ hi => (at_i _ hi).mpr ⟨h.1 hi, h.2 hi⟩⟩

theorem simple_N (d x y : ℤ) (hd : d ∈ digits 1) :
    Fits 1 d x y ↔ (d = 1 ∧ x = 1 ∧ y = 0) ∨ (d = -1 ∧ x = 0 ∧ y = 1) := by
  simp [digits] at hd
  unfold Fits
  omega

theorem simple_VW (d x y : ℤ) (hd : d ∈ digits 2) :
    Fits 0 d x y ↔ (d = 0 ∧ x = 0 ∧ y = 0) ∨
      (d = 2 ∧ x = 1 ∧ y = -1) ∨ (d = -2 ∧ x = -1 ∧ y = 1) := by
  simp [digits] at hd
  unfold Fits
  omega

/-- Group a fixed tail by its N positions and its V or W positions, in
their original order within each group. No ordering decision is discarded. -/
abbrev Tail (r s : ℕ) := (Fin r → ℤ) × (Fin s → ℤ)
def columns (r : ℕ) (e : ℤ) : Finset (Fin r → ℤ) :=
  Fintype.piFinset fun _ => (digits e).toFinset
def tails (r s : ℕ) : Finset (Tail r s) := columns r 1 ×ˢ columns s 2

/-- Exactly the all-zero V/W column admits nonnegative orders everywhere.
The N column still contains all of its owner choices. -/
theorem tail_safe {r s : ℕ} {d : Tail r s} (hd : d ∈ tails r s)
    (x y : Fin r → ℤ) (u v : Fin s → ℤ)
    (hn : ∀ i, Fits 1 (d.1 i) (x i) (y i)) (ho : ∀ i, Fits 0 (d.2 i) (u i) (v i)) :
    ((∀ i, 0 ≤ x i ∧ 0 ≤ y i) ∧ (∀ i, 0 ≤ u i ∧ 0 ≤ v i)) ↔ d.2 = 0 := by
  have h (i) := List.mem_toFinset.mp (Fintype.mem_piFinset.mp (mem_product.mp hd).1 i)
  have h' (i) := List.mem_toFinset.mp (Fintype.mem_piFinset.mp (mem_product.mp hd).2 i)
  constructor
  · intro hs
    funext i
    change d.2 i = 0
    have := (simple_VW _ _ _ (h' i)).mp (ho i)
    have := hs.2 i
    omega
  · intro he
    constructor
    · intro i
      have := (simple_N _ _ _ (h i)).mp (hn i)
      omega
    · intro i
      have hz : d.2 i = 0 := congrFun he i
      have := (simple_VW _ _ _ (h' i)).mp (ho i)
      omega

private theorem sizes (r s : ℕ) :
    (tails r s).card = 2^r * 3^s ∧ ((tails r s).filter (fun d => d.2 = 0)).card = 2^r := by
  have hz : (0 : Fin s → ℤ) ∈ columns s 2 :=
    Fintype.mem_piFinset.mpr fun _ => by simp [digits]
  have he : (tails r s).filter (fun d => d.2 = 0) = columns r 1 ×ˢ {0} := by
    ext d
    simp only [tails, mem_filter, mem_product, mem_singleton]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1,h.2.symm ▸ hz⟩,h.2⟩⟩
  have ha : (digits 1).toFinset.card = 2 := by decide
  have hb : (digits 2).toFinset.card = 3 := by decide
  rw [he]
  simp [tails, columns, Fintype.card_piFinset, ha, hb]

/-- Page 163. The four positions N,V,N,W give a full Cartesian product. -/
theorem page163 (S : Finset (Tail 2 2)) (hsub : S ⊆ tails 2 2) (hc : S.card = 36) :
    S = tails 2 2 ∧ (S.filter (fun d => d.2 = 0)).card = 4 ∧
      (S.filter (fun d => ¬d.2 = 0)).card = 32 := by
  have he := eq_of_subset_of_card_le hsub (by rw [(sizes 2 2).1,hc]; decide)
  have hs : (S.filter (fun d => d.2 = 0)).card = 4 := he.symm ▸ (sizes 2 2).2
  have h := card_filter_add_card_filter_not (s:=S) (fun d => d.2 = 0)
  exact ⟨he, hs, by omega⟩

/-- Page 172. Four of the eight remaining positions are N pairs. -/
theorem page172 (S : Finset (Tail 4 4)) (hsub : S ⊆ tails 4 4) (hc : S.card = 171) :
    (S.filter (fun d => d.2 = 0)).card ≤ 16 ∧
      155 ≤ (S.filter (fun d => ¬d.2 = 0)).card := by
  have hs := (card_le_card (filter_subset_filter (fun d => d.2 = 0) hsub)).trans_eq (sizes 4 4).2
  have h := card_filter_add_card_filter_not (s:=S) (fun d => d.2 = 0)
  exact ⟨hs, by omega⟩

/-- Page 172, final two stages. With 59 possible prefixes and 171 completions
every last digit must occur. The last position cannot be of type N. -/
theorem last_digit {α : Type} (P : Finset α) (S : Finset (α × ℤ)) (e : ℤ)
    (he : e = 1 ∨ e = 2) (hP : P.card = 59) (hS : S.card = 171)
    (hsub : S ⊆ P ×ˢ (digits e).toFinset) :
    e = 2 ∧ (∀ d ∈ digits 2, 53 ≤ (S.filter (fun a => a.2 = d)).card ∧
      (S.filter (fun a => a.2 = d)).card ≤ 59) ∧ 112 ≤ (S.filter (fun a => ¬a.2 = 0)).card := by
  have htwo : e = 2 := by
    rcases he with rfl|rfl
    · have h := card_le_card hsub
      rw [card_product, hP, hS, show (digits 1).toFinset.card = 2 by decide] at h
      omega
    · rfl
  subst e
  have fibers (d : ℤ) (hd : d ∈ digits 2) :
      53 ≤ (S.filter (fun a => a.2 = d)).card ∧ (S.filter (fun a => a.2 = d)).card ≤ 59 := by
    have hyes : S.filter (fun a => a.2 = d) ⊆ P ×ˢ {d} := by
      intro a ha
      obtain ⟨ha,hd⟩ := mem_filter.mp ha
      exact mem_product.mpr ⟨(mem_product.mp (hsub ha)).1, mem_singleton.mpr hd⟩
    have hno : S.filter (fun a => ¬a.2 = d) ⊆ P ×ˢ (digits 2).toFinset.erase d := by
      intro a ha
      obtain ⟨ha,hd⟩ := mem_filter.mp ha
      obtain ⟨hp,hm⟩ := mem_product.mp (hsub ha)
      exact mem_product.mpr ⟨hp,mem_erase.mpr ⟨hd,hm⟩⟩
    have h₁ := card_le_card hyes
    have h₂ := card_le_card hno
    rw [card_product, hP, card_singleton] at h₁
    rw [card_product, hP, card_erase_of_mem (List.mem_toFinset.mpr hd),
      show (digits 2).toFinset.card = 3 by decide] at h₂
    have h := card_filter_add_card_filter_not (s:=S) (fun a => a.2 = d)
    omega
  have h := card_filter_add_card_filter_not (s:=S) (fun a => a.2 = 0)
  have hz := fibers 0 (by decide)
  exact ⟨rfl, fibers, by omega⟩

#print axioms fits_iff
#print axioms common_prefix
#print axioms simple_N
#print axioms simple_VW
#print axioms tail_safe
#print axioms page163
#print axioms page172
#print axioms last_digit
end FieldTarget.LiuContinuations
