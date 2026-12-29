import LibrarianHelixFaultRank29

/-! Equality at one quarter of the number of rows.
Normalized Hadamard incidence means the positive supports of all rows
except the all-positive row. -/
noncomputable section
namespace FieldTarget.CylinderThesis.Ellipse.Corners.Census.Faults29
open Finset Module Submodule
open scoped InnerProductSpace

def HadamardIncidence (q : ℕ) : Prop :=
  ∃ H : Fin (4*q-1) → Finset (Fin (4*q)),
    (∀ i, (H i).card = 2*q) ∧ (∀ i j, i ≠ j → (H i ∩ H j).card = q)

variable {A J : Type} [Fintype A] [Fintype J] [DecidableEq J] {q : ℕ}

private theorem balanced_real {a b c t : ℝ} (ht : 0 < t)
    (ha : c + t ≤ a) (hb : c + t ≤ b) (he : 4*t*c = a*b)
    (hn : 0 < a) (hp : 0 < b) : a = 2*t ∧ b = 2*t ∧ c = t := by
  have hv : a = b := by
    rcases lt_trichotomy a b with h|h|h
    · nlinarith [sq_nonneg (a-2*t),mul_le_mul_of_nonneg_left ha ht.le,
        mul_lt_mul_of_pos_left h hn]
    · exact h
    · nlinarith [sq_nonneg (b-2*t),mul_le_mul_of_nonneg_left hb ht.le,
        mul_lt_mul_of_pos_left h hp]
  subst b
  have hx : a = 2*t := by
    have hsq : (a-2*t)^2 ≤ 0 := by nlinarith [mul_le_mul_of_nonneg_left ha ht.le]
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _)))
  refine ⟨hx,hx,?_⟩
  rw [hx] at he
  apply mul_left_cancel₀ (show (4:ℝ)*t ≠ 0 by positivity)
  nlinarith

theorem orthogonal_sizes {S T : Finset J} (hm : Fintype.card J = 4*q)
    (hq : 0 < q) (hs : q ≤ (S \ T).card) (ht : q ≤ (T \ S).card)
    (he : ⟪centered S,centered T⟫_ℝ = 0) :
    S.card = 2*q ∧ T.card = 2*q ∧ (S ∩ T).card = q := by
  have ha := card_sdiff_add_card_inter S T
  have hb := card_sdiff_add_card_inter T S
  rw [inter_comm] at hb
  rw [centered_inner,hm] at he
  have eq := sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (by positivity))
  push_cast at eq
  have h := balanced_real (a:=S.card) (b:=T.card) (c:=(S ∩ T).card) (t:=q)
    (by positivity) (by exact_mod_cast (show (S ∩ T).card + q ≤ S.card by omega))
    (by exact_mod_cast (show (S ∩ T).card + q ≤ T.card by omega)) eq
    (by exact_mod_cast (show 0 < S.card by omega))
    (by exact_mod_cast (show 0 < T.card by omega))
  exact_mod_cast h

theorem extreme_incidence {G : A → Finset J} (hq : 2 ≤ q)
    (hm : Fintype.card J = 4*q) (ha : Fintype.card A = 2*(4*q-1))
    (h : ∀ i j, i ≠ j → q ≤ (G i \ G j).card) : HadamardIncidence q := by
  classical
  haveI : Nontrivial A := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have sizes (i : A) : 0 < (G i).card ∧ (G i).card < Fintype.card J := by
    obtain ⟨j,hj⟩ := exists_ne i
    have h₁ := (h i j hj.symm).trans (card_le_card (sdiff_subset : G i \ G j ⊆ G i))
    have h₂ := h j i hj
    have h₃ := card_sdiff_add_card (G j) (G i)
    have h₄ := (G j ∪ G i).card_le_univ
    omega
  have hj : 0 < Fintype.card J := by omega
  let K := (ℝ ∙ row (univ : Finset J))ᗮ
  have hr : row (univ : Finset J) ≠ 0 := by
    apply real_inner_self_pos.mp
    rw [row_inner,inter_self,card_univ]
    exact_mod_cast hj
  have hd : finrank ℝ K = 4*q - 1 := by
    have he := (ℝ ∙ row (univ : Finset J)).finrank_add_finrank_orthogonal
    rw [finrank_span_singleton hr,finrank_euclideanSpace] at he
    unfold K
    omega
  let u : A → K := fun i => ⟨centered (G i),centered_mem _⟩
  have nz (i : A) (_ : i ∈ univ) : u i ≠ 0 := by
    apply real_inner_self_pos.mp
    change 0 < ⟪centered (G i),centered (G i)⟫_ℝ
    rw [centered_inner,inter_self,← sub_mul]
    exact mul_pos (by exact_mod_cast hj)
      (mul_pos (sub_pos.mpr (by exact_mod_cast (sizes i).2)) (by exact_mod_cast (sizes i).1))
  have hn (i j : A) (hij : i ≠ j) : ⟪u i,u j⟫_ℝ ≤ 0 :=
    center_nonpos _ _ hm.le (h i j hij) (h j i hij.symm)
  have antipode := (obtuse _ K hd univ u nz
    (fun i _ j _ hij => hn i j hij)).2 (by rw [card_univ,ha])
  obtain ⟨l⟩ := Fintype.card_pos_iff.mp hj
  have sign (i : A) : 0 < (u i).val l ↔ l ∈ G i := by
    change 0 < (Fintype.card J : ℝ) * (if l ∈ G i then (1:ℝ) else 0) -
      ((G i).card : ℝ) * (if l ∈ (univ : Finset J) then (1:ℝ) else 0) ↔ _
    by_cases hi : l ∈ G i
    · simp [hi,(sizes i).2]
    · simp [hi]
  have nzl (i : A) : (u i).val l ≠ 0 := by
    by_cases hi : l ∈ G i
    · exact ((sign i).mpr hi).ne'
    change (Fintype.card J : ℝ) * (if l ∈ G i then (1:ℝ) else 0) -
      ((G i).card : ℝ) * (if l ∈ (univ : Finset J) then (1:ℝ) else 0) ≠ 0
    simp [hi,(sizes i).1.ne']
  have same (i j : A) (hne : i ≠ j) (hs : l ∈ G i ↔ l ∈ G j) :
      (G i).card = 2*q ∧ (G j).card = 2*q ∧ (G i ∩ G j).card = q := by
    obtain ⟨r,_,_,c,hc,hr'⟩ := antipode i (mem_univ _)
    have hrj : r ≠ j := by
      intro he
      subst r
      have hv : (u j).val l = c * (u i).val l :=
        congrArg (fun z : K => z.val l) hr'
      rcases lt_or_gt_of_ne (nzl i) with hi|hi
      · have pos : 0 < (u j).val l := hv.symm ▸ mul_pos_of_neg_of_neg hc hi
        exact (not_lt_of_ge hi.le) ((sign i).mpr (hs.mpr ((sign j).mp pos)))
      · have pos := (sign j).mpr (hs.mp ((sign i).mp hi))
        rw [hv] at pos
        exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg hc.le hi.le)) pos
    have hh := hn r j hrj
    rw [hr',real_inner_smul_left] at hh
    have eq : ⟪u i,u j⟫_ℝ = 0 :=
      le_antisymm (hn i j hne) (by by_contra! hn'; exact (not_lt_of_ge hh) (mul_pos_of_neg_of_neg hc hn'))
    exact orthogonal_sizes hm (by omega) (h i j hne) (h j i hne.symm) eq
  have pick : ∃ S : Finset A, 4*q-1 ≤ S.card ∧
      ∀ i ∈ S, ∀ j ∈ S, l ∈ G i ↔ l ∈ G j := by
    have hc := card_filter_add_card_filter_not (s:=(univ : Finset A)) (fun i => l ∈ G i)
    rw [card_univ,ha] at hc
    by_cases hh : 4*q-1 ≤ (univ.filter (fun i => l ∈ G i)).card
    · exact ⟨_,hh,fun _ hi _ hj => iff_of_true (mem_filter.mp hi).2 (mem_filter.mp hj).2⟩
    · refine ⟨univ.filter (fun i => ¬ l ∈ G i),by omega,?_⟩
      exact fun _ hi _ hj => iff_of_false (mem_filter.mp hi).2 (mem_filter.mp hj).2
  obtain ⟨S,hS,ss⟩ := pick
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin (4*q-1)) ≤ Fintype.card ↥S by simpa using hS)
  let e := (Fintype.equivFinOfCardEq hm).toEmbedding
  have spec (i j : Fin (4*q-1)) (hij : i ≠ j) :=
    same (f i).val (f j).val (fun he => hij (f.injective (Subtype.ext he)))
      (ss _ (f i).property _ (f j).property)
  refine ⟨fun i => (G (f i).val).map e,?_,?_⟩
  · intro i
    haveI : Nontrivial (Fin (4*q-1)) :=
      Fintype.one_lt_card_iff_nontrivial.mp (by rw [Fintype.card_fin]; omega)
    obtain ⟨j,hj'⟩ := exists_ne i
    rw [card_map]
    exact (spec i j hj'.symm).1
  · intro i j hij
    rw [← map_inter,card_map]
    exact (spec i j hij).2.2

#print axioms orthogonal_sizes
#print axioms extreme_incidence
end FieldTarget.CylinderThesis.Ellipse.Corners.Census.Faults29
