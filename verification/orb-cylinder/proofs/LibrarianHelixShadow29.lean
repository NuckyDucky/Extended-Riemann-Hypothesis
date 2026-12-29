import LibrarianHelixBinary29
import Mathlib.Tactic.Linarith

noncomputable section
namespace FieldTarget.CylinderThesis.Ellipse.Corners.Census.Faults29
open Finset
variable {α ι : Type} [DecidableEq ι]

def deleted (F : α → Finset ι) (u : Σ i, ↥(F i)) := (F u.1).erase u.2.val

theorem deleted_rigid {F : α → Finset ι}
    (h : ∀ i j, i ≠ j → 2 ≤ (F i \ F j).card)
    (u v : Σ i, ↥(F i)) (hs : deleted F u ⊆ deleted F v) : u = v := by
  obtain ⟨i,a⟩ := u
  obtain ⟨j,b⟩ := v
  change (F i).erase a.val ⊆ (F j).erase b.val at hs
  have hij : i = j := by
    by_contra hn
    have sub : F i \ F j ⊆ {a.val} := by
      intro x hx
      obtain ⟨hi,hj⟩ := mem_sdiff.mp hx
      rw [mem_singleton]
      by_contra hne
      exact hj (mem_erase.mp (hs (mem_erase.mpr ⟨hne,hi⟩))).2
    have ht := (h i j hn).trans (card_le_card sub)
    simp at ht
  subst j
  have hab : b = a := by
    apply Subtype.ext
    by_contra hne
    exact (mem_erase.mp (hs (mem_erase.mpr ⟨hne,b.property⟩))).1 rfl
  subst b
  rfl

variable [Fintype α] [Fintype ι]

theorem shadow_lym {F : α → Finset ι}
    (h : ∀ i j, i ≠ j → 2 ≤ (F i \ F j).card) :
    ∑ i, ((F i).card : ℚ) * ((Nat.choose (Fintype.card ι) ((F i).card-1) : ℚ)⁻¹) ≤ 1 := by
  classical
  have inj : Function.Injective (deleted F) :=
    fun u v he => deleted_rigid h u v (le_of_eq he)
  have anti : IsAntichain (· ⊆ ·) (↑(univ.image (deleted F)) : Set (Finset ι)) := by
    intro x hx y hy hne hs
    obtain ⟨u,_,rfl⟩ := mem_image.mp hx
    obtain ⟨v,_,rfl⟩ := mem_image.mp hy
    exact hne (congrArg (deleted F) (deleted_rigid h u v hs))
  have ht := lubell_yamamoto_meshalkin_inequality_sum_inv_choose (𝕜:=ℚ) anti
  have he (i : α) (x : ↥(F i)) : (deleted F ⟨i,x⟩).card = (F i).card - 1 :=
    card_erase_of_mem x.property
  rw [sum_image inj.injOn, Fintype.sum_sigma] at ht
  simpa only [he,sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul] using ht

theorem shadow_bound {F : α → Finset ι} {K : ℕ} (hk : 0 < K)
    (h : ∀ i j, i ≠ j → 2 ≤ (F i \ F j).card)
    (cost : ∀ t, 1 ≤ t → t ≤ Fintype.card ι →
      Nat.choose (Fintype.card ι) (t-1) ≤ K*t) :
    Fintype.card α ≤ K := by
  classical
  by_cases small : Fintype.card α ≤ 1
  · exact small.trans hk
  haveI : Nontrivial α := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have ht : ∑ _i : α, (1:ℚ) / K ≤ 1 := by
    refine le_trans (sum_le_sum ?_) (shadow_lym h)
    intro i _
    obtain ⟨j,hj⟩ := exists_ne i
    have lo : 1 ≤ (F i).card := by
      have hl := (h i j hj.symm).trans (card_le_card (sdiff_subset : F i \ F j ⊆ F i))
      omega
    have hi := (F i).card_le_univ
    rw [← div_eq_mul_inv]
    apply (div_le_div_iff₀ (by exact_mod_cast hk)
      (by exact_mod_cast Nat.choose_pos (Nat.sub_le _ 1 |>.trans hi))).mpr
    rw [one_mul, mul_comm]
    exact_mod_cast cost _ lo hi
  rw [sum_const,card_univ,nsmul_eq_mul,← mul_div_assoc,mul_one] at ht
  have hu := (div_le_iff₀ (by exact_mod_cast hk : (0:ℚ) < K)).mp ht
  rw [one_mul] at hu
  exact_mod_cast hu

theorem shadow_twelve {F : α → Finset ι} (hm : Fintype.card ι = 12)
    (h : ∀ i j, i ≠ j → 2 ≤ (F i \ F j).card) :
    Fintype.card α ≤ 132 := by
  apply shadow_bound (by decide) h
  rw [hm]
  have hc : ∀ t : Fin 13, 1 ≤ t.val → Nat.choose 12 (t.val-1) ≤ 132*t.val := by
    decide +kernel
  exact fun t ht hu => hc ⟨t,by omega⟩ ht

theorem shadow_short {F : α → Finset ι} (hm : Fintype.card ι ≤ 11)
    (h : ∀ i j, i ≠ j → 2 ≤ (F i \ F j).card) :
    Fintype.card α ≤ 77 := by
  apply shadow_bound (by decide) h
  have hc : ∀ t : Fin 12, 1 ≤ t.val → Nat.choose 11 (t.val-1) ≤ 77*t.val := by
    decide +kernel
  intro t ht hu
  exact (Nat.choose_le_choose _ hm).trans (hc ⟨t,by omega⟩ ht)

/-- Reduce an arbitrary phase design to a binary directed-difference bound.
Each discarded row can account for at most one discarded axis. -/
theorem reduce_clean {d q K : ℕ} {p : ι → Fin d → ℕ} (h : Visible 6 q p)
    (bound : ∀ {A J : Type} [Fintype A] [Fintype J] [DecidableEq J],
      Fintype.card J ≤ Fintype.card ι → ∀ G : A → Finset J,
      (∀ i j, i ≠ j → q ≤ (G i \ G j).card) →
      Fintype.card A + (Fintype.card ι - Fintype.card J) ≤ K) :
    d ≤ K := by
  classical
  let bad (i : Fin d) := ∃ l, markOne (p l) = some i
  let clean (l : ι) := markOne (p l) = none
  let A := univ.filter (fun i => ¬bad i)
  let J := univ.filter clean
  have loss : (univ.filter bad).card ≤ (univ.filter fun l => ¬clean l).card := by
    by_cases hi : Nonempty ι
    · let pick (i : Fin d) := if h : bad i then h.choose else Classical.choice hi
      have hp (i : Fin d) (he : i ∈ univ.filter bad) :
          markOne (p (pick i)) = some i := by
        have hb := (mem_filter.mp he).2
        simp only [pick,dif_pos hb]
        exact hb.choose_spec
      apply card_le_card_of_injOn pick
      · intro i he
        exact mem_filter.mpr ⟨mem_univ _,by unfold clean; rw [hp i he]; simp⟩
      · intro i hei j hej he
        exact Option.some.inj ((hp i hei).symm.trans
          ((congrArg (fun l => markOne (p l)) he).trans (hp j hej)))
    · have hn (i : Fin d) : ¬bad i := fun ⟨l,_⟩ => hi ⟨l⟩
      have he : univ.filter bad = ∅ := by ext i; simp [hn i]
      rw [he,card_empty]
      exact Nat.zero_le _
  let G (i : ↥A) := (visitSet p i.val).subtype (fun l => l ∈ J)
  have hg (i j : ↥A) (hne : i ≠ j) : q ≤ (G i \ G j).card := by
    have hi : ¬∃ l, markOne (p l) = some i.val := (mem_filter.mp i.property).2
    have hj : ¬∃ l, markOne (p l) = some j.val := (mem_filter.mp j.property).2
    let S := visitSet p i.val \ visitSet p j.val
    have he : G i \ G j = S.subtype (fun l => l ∈ J) := by
      ext x
      simp only [G,S,mem_sdiff,mem_subtype]
    have keep : S.filter (fun l => l ∈ J) = S := by
      apply filter_eq_self.mpr
      intro l hl
      have hu : l ∈ visitSet p i.val := (mem_sdiff.mp hl).1
      simp only [visitSet,if_neg hi,mem_filter] at hu
      exact mem_filter.mpr ⟨mem_univ _,hu.2.1⟩
    rw [he,card_subtype,keep]
    exact clean_directed h (fun he => hne (Subtype.ext he)) hi hj
  have ht := bound (J:=↥J) (by rw [Fintype.card_coe]; exact card_le_univ J) G hg
  rw [Fintype.card_coe,Fintype.card_coe] at ht
  have ha := card_filter_add_card_filter_not (s:=univ) bad
  have hj := card_filter_add_card_filter_not (s:=univ) clean
  rw [card_univ,Fintype.card_fin] at ha
  rw [card_univ] at hj
  change (univ.filter bad).card + A.card = d at ha
  change J.card + (univ.filter fun l => ¬clean l).card = Fintype.card ι at hj
  omega

theorem erasure_upper {d : ℕ} {p : Fin 12 → Fin d → ℕ} (h : Visible 6 2 p) :
    d ≤ 132 := by
  apply reduce_clean h
  intro A J _ _ _ hm G hg
  rw [Fintype.card_fin] at hm ⊢
  by_cases he : Fintype.card J = 12
  · have := shadow_twelve he hg
    omega
  · have := shadow_short (by omega) hg
    omega

theorem one_erasure {ps : List ℕ} (hi : independent ps)
    {p : Fin 12 → Fin ps.length → ℕ} (h : Corrects ps 6 0 1 p) : ps.length ≤ 132 :=
  erasure_upper (necessary hi (by decide) (corrects_iff.mp h))

#print axioms reduce_clean
#print axioms erasure_upper
#print axioms one_erasure
#print axioms deleted_rigid
#print axioms shadow_lym
#print axioms shadow_bound
#print axioms shadow_twelve
#print axioms shadow_short
end FieldTarget.CylinderThesis.Ellipse.Corners.Census.Faults29
