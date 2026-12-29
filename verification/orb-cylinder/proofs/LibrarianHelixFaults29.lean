import HelixCover

/-! Fault tolerance for a single fixed scalar trace. The row index retains repetitions. -/
noncomputable section
namespace FieldTarget.CylinderThesis.Ellipse.Corners.Census.Faults29
open Finset ArithmeticFunction

variable {ι : Type} [DecidableEq ι] {ps : List ℕ} {N d q e s : ℕ}

def Distance (ps : List ℕ) (N q : ℕ) (p : ι → Fin ps.length → ℕ) : Prop :=
  ∀ B : Finset ι, B.card < q →
    separates ps N (fun i : {l // l ∉ B} => p i.val)

def Visible (N q : ℕ) (p : ι → Fin d → ℕ) : Prop :=
  ∀ B : Finset ι, B.card < q → covers N (fun i : {l // l ∉ B} => p i.val)

/-- A received word has at most one explanation after erasing E.
The two candidate error sets are independent, and erased entries are ignored. -/
def Corrects (ps : List ℕ) (N e s : ℕ) (p : ι → Fin ps.length → ℕ) : Prop :=
  ∀ (E U V : Finset ι), E.card ≤ s → U.card ≤ e → V.card ≤ e →
    ∀ y : ι → ℤ, ∀ f ∈ allTraces ps N, ∀ g ∈ allTraces ps N,
      (∀ l, l ∉ E → l ∉ U → f (p l) = y l) →
      (∀ l, l ∉ E → l ∉ V → g (p l) = y l) → f = g

theorem distance_card [Fintype ι] {p : ι → Fin ps.length → ℕ} :
    Distance ps N q p ↔ ∀ f ∈ allTraces ps N, ∀ g ∈ allTraces ps N, f ≠ g →
      q ≤ (univ.filter fun l => f (p l) ≠ g (p l)).card := by
  constructor
  · intro h f hf g hg hne
    by_contra! hl
    apply hne
    apply h _ hl hf hg
    funext i
    exact of_not_not (fun hne' => i.property (mem_filter.mpr ⟨mem_univ _,hne'⟩))
  · intro h B hB f hf g hg he
    by_contra hn
    apply (not_le_of_gt hB)
    refine (h f hf g hg hn).trans (card_le_card ?_)
    intro l hl
    by_contra hmem
    exact (mem_filter.mp hl).2 (congrFun he ⟨l,hmem⟩)

theorem visible_card [Fintype ι] {p : ι → Fin d → ℕ} :
    Visible N q p ↔ ∀ x : Fin d → ℕ, weight x ∣ N →
      q ≤ (univ.filter fun l => chi (weight (x+p l)) ≠ 0).card := by
  constructor
  · intro h x hx
    by_contra! hl
    obtain ⟨l,hv⟩ := h _ hl x hx
    exact l.property (mem_filter.mpr ⟨mem_univ _,hv⟩)
  · intro h B hB x hx
    by_contra! hn
    apply (not_le_of_gt hB)
    refine (h x hx).trans (card_le_card ?_)
    intro l hl
    by_contra hmem
    exact (mem_filter.mp hl).2 (hn ⟨l,hmem⟩)

theorem corrects_iff {p : ι → Fin ps.length → ℕ} :
    Corrects ps N e s p ↔ Distance ps N (2*e+s+1) p := by
  constructor
  · intro h B hB f hf g hg he
    obtain ⟨E,hE,cE⟩ := exists_subset_card_eq (min_le_right s B.card)
      (s := B)
    obtain ⟨U,hU,cU⟩ := exists_subset_card_eq (min_le_right e (B \ E).card)
      (s := B \ E)
    have cV : ((B \ E) \ U).card ≤ e := by
      rw [card_sdiff_of_subset hU,cU,card_sdiff_of_subset hE,cE]
      omega
    refine h E U ((B \ E) \ U) (cE.le.trans (min_le_left _ _))
      (cU.le.trans (min_le_left _ _)) cV (fun l => if l ∈ U then g (p l) else f (p l))
      f hf g hg ?_ ?_
    · intro l _ hl
      exact (if_neg hl).symm
    · intro l hl hv
      by_cases hu : l ∈ U
      · exact (if_pos hu).symm
      rw [if_neg hu]
      have hout : l ∉ B := fun hb => hv (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hb,hl⟩,hu⟩)
      exact (congrFun he ⟨l,hout⟩).symm
  · intro h E U V hs hu hv y f hf g hg hfy hgy
    have hb : (E ∪ (U ∪ V)).card < 2*e+s+1 := by
      have h₁ := card_union_le E (U ∪ V)
      have h₂ := card_union_le U V
      omega
    apply h _ hb hf hg
    funext l
    have hl := l.property
    simp only [mem_union,not_or] at hl
    exact (hfy _ hl.1 hl.2.1).trans (hgy _ hl.1 hl.2.2).symm

theorem necessary (hi : independent ps) (hn : 0 < N)
    {p : ι → Fin ps.length → ℕ} (h : Distance ps N q p) : Visible N q p :=
  fun B hB => must_cover hi hn (h B hB)

/-- Choose the lift before the erased positions or the unknown ellipse. -/
theorem lift_visible (hi : independent ps) (hn : 0 < N)
    {p : ι → Fin ps.length → ℕ} (h : Visible N q p) :
    ∃ z : ι → Fin ps.length → ℕ,
      (∀ l i, z l i ≤ (phase (p l) '' allTraces ps N).ncard.choose 2) ∧
      Distance ps N q (fun l => p l + turns (z l)) := by
  choose z hz hs using fun l => select_phase hi hn (p l)
  refine ⟨z,hz,?_⟩
  intro B hB f hf g hg he
  obtain ⟨x,a,u,h1⟩ := trace_model hi hn hf
  obtain ⟨y,b,v,h2⟩ := trace_model hi hn hg
  obtain ⟨l,hl⟩ := h B hB x h1.1
  exact phase_recovers hn h1 h2 (hs l.val f hf g hg (congrFun he l)) hl

theorem common_iff (hi : independent ps) (hn : 0 < N) :
    (∃ p : ι → Fin ps.length → ℕ, Corrects ps N e s p) ↔
    ∃ p : ι → Fin ps.length → ℕ, Visible N (2*e+s+1) p := by
  constructor
  · rintro ⟨p,h⟩
    exact ⟨p,necessary hi hn (corrects_iff.mp h)⟩
  · rintro ⟨p,h⟩
    obtain ⟨z,_,hz⟩ := lift_visible hi hn h
    exact ⟨_,corrects_iff.mpr hz⟩

theorem twelve (hi : independent ps) :
    (∃ p : Fin 12 → Fin ps.length → ℕ, Corrects ps 6 e s p) ↔
    ∃ p : Fin 12 → Fin ps.length → ℕ, ∀ x : Fin ps.length → ℕ, weight x ∣ 6 →
      2*e+s+1 ≤ (univ.filter fun l => chi (weight (x+p l)) ≠ 0).card := by
  rw [common_iff hi (by decide)]
  exact exists_congr fun _ => visible_card

#print axioms distance_card
#print axioms visible_card
#print axioms corrects_iff
#print axioms necessary
#print axioms lift_visible
#print axioms common_iff
#print axioms twelve
end FieldTarget.CylinderThesis.Ellipse.Corners.Census.Faults29
