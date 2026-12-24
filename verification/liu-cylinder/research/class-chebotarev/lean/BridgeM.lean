import GreenQuatGuardPair
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.Final

noncomputable section
namespace ClassChebotarev.BridgeM
open Finset
open scoped Classical

variable {q : ℕ}

/-- Sector-tagged leg index of T_L = T₀₁,₂₃ ⊕ T₀₃,₁₂ at one vertex. -/
abbrev Bk (q : ℕ) := Fin q ⊕ Fin q
/-- The four leg indices of one block. -/
abbrev B4 (q : ℕ) := Bk q × Bk q × Bk q × Bk q
/-- One block's surviving index data: sector 01,23 carries (i, j); sector 03,12 carries (k, b). -/
abbrev Sec (q : ℕ) := (Fin q × Fin q) ⊕ (Fin q × Fin q)

/-- The block tensor T₀₁,₂₃ ⊕ T₀₃,₁₂ (zero on mixed sectors). -/
def T4 : B4 q → ℤ
  | (.inl a, .inl b, .inl c, .inl d) => if a = b ∧ c = d then 1 else 0
  | (.inr a, .inr b, .inr c, .inr d) => if a = d ∧ b = c then 1 else 0
  | _ => 0

/-- Decode surviving data into the four leg indices. -/
def dec : Sec q → B4 q
  | .inl x => (.inl x.1, .inl x.1, .inl x.2, .inl x.2)
  | .inr x => (.inr x.1, .inr x.2, .inr x.2, .inr x.1)

/-- **One block, arbitrary weight.** -/
theorem block (G : B4 q → ℝ) : ∑ y, (T4 y : ℝ) * G y = ∑ s, G (dec s) := by
  simp only [Fintype.sum_prod_type, Fintype.sum_sum_type, T4, dec, Int.cast_zero, zero_mul,
    sum_const_zero, add_zero, zero_add, Int.cast_ite, Int.cast_one, ite_mul, one_mul, ite_and]
  congr 1
  · refine sum_congr rfl fun i _ => ?_
    rw [sum_eq_single i (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
    refine sum_congr rfl fun j _ => ?_
    rw [sum_eq_single j (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
    simp
  · refine sum_congr rfl fun k _ => ?_
    refine sum_congr rfl fun b _ => ?_
    rw [sum_eq_single b (fun c _ hc => by simp [Ne.symm hc]) (by simp)]
    rw [sum_eq_single k (fun c _ hc => by simp [Ne.symm hc]) (by simp)]
    simp

theorem cons_dec {m : ℕ} (s0 : Sec q) (sr : Fin m → Sec q) :
    (fun t => dec ((Fin.cons s0 sr : Fin (m+1) → Sec q) t)) =
      (Fin.cons (dec s0) (fun t => dec (sr t)) : Fin (m+1) → B4 q) := by
  funext t
  refine Fin.cases ?_ (fun t => ?_) t <;> simp

/-- **m blocks, arbitrary weight: the 2^m-sector expansion with the surviving data made explicit.** -/
theorem blocks (m : ℕ) (G : (Fin m → B4 q) → ℝ) :
    ∑ Y : Fin m → B4 q, (∏ t, (T4 (Y t) : ℝ)) * G Y = ∑ s : Fin m → Sec q, G (fun t => dec (s t)) := by
  induction m with
  | zero =>
    simp only [Finset.univ_unique, Fin.prod_univ_zero, one_mul, Finset.sum_singleton]
    congr 1; funext t; exact Fin.elim0 t
  | succ m ih =>
    have hprod : ∀ (y0 : B4 q) (Yr : Fin m → B4 q),
        (∏ t, (T4 ((Fin.cons y0 Yr : Fin (m+1) → B4 q) t) : ℝ)) = (T4 y0 : ℝ) * ∏ t, (T4 (Yr t) : ℝ) := by
      intro y0 Yr; rw [Fin.prod_univ_succ]; simp
    have lhs : ∑ Y : Fin (m+1) → B4 q, (∏ t, (T4 (Y t) : ℝ)) * G Y =
        ∑ y0, ∑ Yr : Fin m → B4 q, (T4 y0 : ℝ) * ((∏ t, (T4 (Yr t) : ℝ)) * G (Fin.cons y0 Yr)) := by
      rw [← (Fin.consEquiv (fun _ => B4 q)).sum_comp, Fintype.sum_prod_type]
      refine sum_congr rfl fun y0 _ => sum_congr rfl fun Yr _ => ?_
      simp only [Fin.consEquiv_apply]; rw [hprod]; ring
    have rhs : ∑ s : Fin (m+1) → Sec q, G (fun t => dec (s t)) =
        ∑ s0, ∑ sr : Fin m → Sec q, G (fun t => dec ((Fin.cons s0 sr : Fin (m+1) → Sec q) t)) := by
      rw [← (Fin.consEquiv (fun _ => Sec q)).sum_comp, Fintype.sum_prod_type]
      simp only [Fin.consEquiv_apply]
    rw [lhs, rhs]
    calc ∑ y0, ∑ Yr : Fin m → B4 q, (T4 y0 : ℝ) * ((∏ t, (T4 (Yr t) : ℝ)) * G (Fin.cons y0 Yr))
        = ∑ y0, (T4 y0 : ℝ) * ∑ Yr : Fin m → B4 q, (∏ t, (T4 (Yr t) : ℝ)) * G (Fin.cons y0 Yr) :=
          sum_congr rfl fun y0 _ => (mul_sum _ _ _).symm
      _ = ∑ y0, (T4 y0 : ℝ) * ∑ sr : Fin m → Sec q, G (Fin.cons y0 (fun t => dec (sr t))) := by
          refine sum_congr rfl fun y0 _ => ?_
          rw [ih (fun Yr => G (Fin.cons y0 Yr))]
      _ = ∑ sr : Fin m → Sec q, ∑ y0, (T4 y0 : ℝ) * G (Fin.cons y0 (fun t => dec (sr t))) := by
          simp only [mul_sum]; exact sum_comm
      _ = ∑ sr : Fin m → Sec q, ∑ s0, G (Fin.cons (dec s0) (fun t => dec (sr t))) :=
          sum_congr rfl fun sr _ => block (fun y0 => G (Fin.cons y0 (fun t => dec (sr t))))
      _ = ∑ s0, ∑ sr : Fin m → Sec q, G (fun t => dec ((Fin.cons s0 sr : Fin (m+1) → Sec q) t)) := by
          rw [sum_comm]
          refine sum_congr rfl fun s0 _ => sum_congr rfl fun sr _ => ?_
          rw [cons_dec]

/-! ## Stage 2: group the sectors by pattern and read each as one four-cycle sum -/

variable {m : ℕ}

/-- Sector pattern: `true` where the block is in sector 01,23. -/
def pat (s : Fin m → Sec q) : Fin m → Bool := fun t => (s t).isLeft

abbrev Pos (W : Fin m → Bool) := {t : Fin m // W t = true}
abbrev Neg (W : Fin m → Bool) := {t : Fin m // W t = false}

def mergeSec (W : Fin m → Bool) (p : Pos W → Fin q × Fin q) (r : Neg W → Fin q × Fin q) :
    Fin m → Sec q :=
  fun t => if h : W t = true then .inl (p ⟨t, h⟩) else .inr (r ⟨t, by simpa using h⟩)

def mergeIdx (W : Fin m → Bool) (i : Pos W → Fin q) (k : Neg W → Fin q) : Fin m → Bk q :=
  fun t => if h : W t = true then .inl (i ⟨t, h⟩) else .inr (k ⟨t, by simpa using h⟩)

def getVal : Sec q → Fin q × Fin q := Sum.elim id id

theorem pat_merge (W : Fin m → Bool) (p : Pos W → Fin q × Fin q) (r : Neg W → Fin q × Fin q) :
    pat (mergeSec W p r) = W := by
  funext t
  by_cases h : W t = true
  · simp [pat, mergeSec, h]
  · simp [pat, mergeSec, h]

theorem merge_get (W : Fin m → Bool) (s : Fin m → Sec q) (hs : pat s = W) :
    mergeSec W (fun t => getVal (s t.1)) (fun t => getVal (s t.1)) = s := by
  funext t
  have ht := congrFun hs t
  simp only [pat] at ht
  by_cases h : W t = true
  · rw [h] at ht
    simp only [mergeSec, h, dif_pos]
    cases hst : s t with
    | inl x => simp [getVal, hst]
    | inr x => rw [hst] at ht; simp at ht
  · have h' : W t = false := by simpa using h
    rw [h'] at ht
    simp only [mergeSec, h, dif_neg, not_false_eq_true]
    cases hst : s t with
    | inl x => rw [hst] at ht; simp at ht
    | inr x => simp [getVal, hst]

/-- **Grouping by sector pattern.** -/
theorem group (F : (Fin m → Sec q) → ℝ) :
    ∑ s, F s = ∑ W : Fin m → Bool, ∑ p : Pos W → Fin q × Fin q, ∑ r : Neg W → Fin q × Fin q,
      F (mergeSec W p r) := by
  rw [← Finset.sum_fiberwise (s := univ) (g := pat) (f := F)]
  refine sum_congr rfl fun W _ => ?_
  rw [← Fintype.sum_prod_type']
  refine Finset.sum_nbij' (fun s => ((fun t => getVal (s t.1)), (fun t => getVal (s t.1))))
    (fun pr => mergeSec W pr.1 pr.2) (by simp) ?_ ?_ ?_ ?_
  · intro pr _; simp [pat_merge]
  · intro s hs
    simp only [mem_filter, mem_univ, true_and] at hs
    exact merge_get W s hs
  · intro pr _
    obtain ⟨p, r⟩ := pr
    refine Prod.ext ?_ ?_
    · funext ⟨t, h⟩; simp [mergeSec, h, getVal]
    · funext ⟨t, h⟩
      have h' : ¬ W t = true := by simp [h]
      simp [mergeSec, h', getVal]
  · intro s hs
    simp only [mem_filter, mem_univ, true_and] at hs
    rw [merge_get W s hs]

/-- Leg projections of a block-index family. -/
def P0 (Y : Fin m → B4 q) : Fin m → Bk q := fun t => (Y t).1
def P1 (Y : Fin m → B4 q) : Fin m → Bk q := fun t => (Y t).2.1
def P2 (Y : Fin m → B4 q) : Fin m → Bk q := fun t => (Y t).2.2.1
def P3 (Y : Fin m → B4 q) : Fin m → Bk q := fun t => (Y t).2.2.2

theorem proj_merge (W : Fin m → Bool) (p : Pos W → Fin q × Fin q) (r : Neg W → Fin q × Fin q) :
    P0 (fun t => dec (mergeSec W p r t)) = mergeIdx W (fun t => (p t).1) (fun t => (r t).1) ∧
    P1 (fun t => dec (mergeSec W p r t)) = mergeIdx W (fun t => (p t).1) (fun t => (r t).2) ∧
    P2 (fun t => dec (mergeSec W p r t)) = mergeIdx W (fun t => (p t).2) (fun t => (r t).2) ∧
    P3 (fun t => dec (mergeSec W p r t)) = mergeIdx W (fun t => (p t).2) (fun t => (r t).1) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> funext t <;> by_cases h : W t = true <;>
    simp [P0, P1, P2, P3, mergeSec, mergeIdx, dec, h]

/-- **One sector as one four-cycle sum** (alphabets Pos W → Fin q and Neg W → Fin q), for any vertex
weights. -/
theorem sector_cycle (W : Fin m → Bool) (A₀ A₁ A₂ A₃ : (Fin m → Bk q) → ℝ) :
    ∑ p : Pos W → Fin q × Fin q, ∑ r : Neg W → Fin q × Fin q,
      A₀ (P0 (fun t => dec (mergeSec W p r t))) * A₁ (P1 (fun t => dec (mergeSec W p r t))) *
      A₂ (P2 (fun t => dec (mergeSec W p r t))) * A₃ (P3 (fun t => dec (mergeSec W p r t))) =
    ∑ i : Pos W → Fin q, ∑ j : Pos W → Fin q, ∑ a : Neg W → Fin q, ∑ b : Neg W → Fin q,
      A₀ (mergeIdx W i b) * A₁ (mergeIdx W i a) * A₂ (mergeIdx W j a) * A₃ (mergeIdx W j b) := by
  simp only [fun p r => (proj_merge (q := q) W p r).1, fun p r => (proj_merge (q := q) W p r).2.1,
    fun p r => (proj_merge (q := q) W p r).2.2.1, fun p r => (proj_merge (q := q) W p r).2.2.2]
  rw [← (Equiv.arrowProdEquivProdArrow (Pos W) (fun _ => Fin q) (fun _ => Fin q)).symm.sum_comp]
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [← (Equiv.arrowProdEquivProdArrow (Neg W) (fun _ => Fin q) (fun _ => Fin q)).symm.sum_comp]
  rw [Fintype.sum_prod_type, sum_comm]
  rfl

/-! ## Stage 3: Terms, leftover bits, and the assembly -/

open OAI.NumberTheory.Transcendence.Tensor.Diagonal

/-- A contraction of T_L^{⊗m} (all index assignments, sector-tagged) with vertex matrices A. -/
def contr {q m : ℕ} (A : Fin 4 → (Fin m → Fin q) → (Fin m → Bk q) → ℤ) (x : Fin 4 → (Fin m → Fin q)) : ℝ :=
  ∑ Y : Fin m → B4 q, (∏ t, (T4 (Y t) : ℝ)) *
    ((A 0 (x 0) (P0 Y) : ℝ) * A 1 (x 1) (P1 Y) * A 2 (x 2) (P2 Y) * A 3 (x 3) (P3 Y))

/-- The target S_L^{⊗m}: the crossing on words. -/
def cross {α : Type} (x : Fin 4 → α) : ℝ := if x 0 = x 2 ∧ x 1 = x 3 then 1 else 0

/-- **Liu's approximate order S_L ≼_a T_L** (§32.2), spelled out on words of m letters of L bits:
for each η > 0 and C′ ≥ 1, for all large m and every θ, at most e^{ηm} signed contractions of
T_L^{⊗m}, divided by 2^{h_ν}, approximate θ·S_L^{⊗m} modulo ℤ within e^{−C′m} entrywise. -/
def ApproxCross (L : ℕ) : Prop :=
  ∀ η : ℝ, 0 < η → ∀ C' : ℝ, 1 ≤ C' → ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ θ : ℝ,
    ∃ (J : ℕ) (h : Fin J → ℕ) (A : Fin J → Fin 4 → (Fin m → Fin (2^L)) → (Fin m → Bk (2^L)) → ℤ),
      (J : ℝ) ≤ Real.exp (η * m) ∧ (∀ ν v x y, |A ν v x y| ≤ 1) ∧
      ∀ x : Fin 4 → (Fin m → Fin (2^L)), ∃ z : ℤ,
        |θ * cross x - ∑ ν, (2:ℝ)⁻¹ ^ h ν * contr (A ν) x - z| ≤ Real.exp (-(C' * m))

theorem contr_eq {q m : ℕ} (A : Fin 4 → (Fin m → Fin q) → (Fin m → Bk q) → ℤ) (x : Fin 4 → (Fin m → Fin q)) :
    contr A x = ∑ W : Fin m → Bool, ∑ i : Pos W → Fin q, ∑ j : Pos W → Fin q,
      ∑ a : Neg W → Fin q, ∑ b : Neg W → Fin q,
        (A 0 (x 0) (mergeIdx W i b) : ℝ) * A 1 (x 1) (mergeIdx W i a) *
          A 2 (x 2) (mergeIdx W j a) * A 3 (x 3) (mergeIdx W j b) := by
  unfold contr
  rw [blocks m (fun Y => (A 0 (x 0) (P0 Y) : ℝ) * A 1 (x 1) (P1 Y) * A 2 (x 2) (P2 Y) * A 3 (x 3) (P3 Y))]
  rw [group]
  refine sum_congr rfl fun W _ => ?_
  exact sector_cycle W (fun y => (A 0 (x 0) y : ℝ)) (fun y => (A 1 (x 1) y : ℝ))
    (fun y => (A 2 (x 2) y : ℝ)) (fun y => (A 3 (x 3) y : ℝ))

theorem contr_bound {q m : ℕ} (A : Fin 4 → (Fin m → Fin q) → (Fin m → Bk q) → ℤ)
    (hA : ∀ v x y, |A v x y| ≤ 1) (x : Fin 4 → (Fin m → Fin q)) :
    |contr A x| ≤ ((q * q + q * q : ℕ) : ℝ) ^ m := by
  unfold contr
  rw [blocks m (fun Y => (A 0 (x 0) (P0 Y) : ℝ) * A 1 (x 1) (P1 Y) * A 2 (x 2) (P2 Y) * A 3 (x 3) (P3 Y))]
  have h1 : ∀ v xx y, |(A v xx y : ℝ)| ≤ 1 := fun v xx y => by exact_mod_cast hA v xx y
  calc |∑ s : Fin m → Sec q, _| ≤ ∑ s : Fin m → Sec q, (1:ℝ) := by
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun s _ => ?_)
        rw [abs_mul, abs_mul, abs_mul]
        have := h1 0 (x 0) (P0 fun t => dec (s t)); have := h1 1 (x 1) (P1 fun t => dec (s t))
        have := h1 2 (x 2) (P2 fun t => dec (s t)); have := h1 3 (x 3) (P3 fun t => dec (s t))
        have h0 := abs_nonneg ((A 0 (x 0) (P0 fun t => dec (s t)) : ℝ))
        have h1' := abs_nonneg ((A 1 (x 1) (P1 fun t => dec (s t)) : ℝ))
        have h2' := abs_nonneg ((A 2 (x 2) (P2 fun t => dec (s t)) : ℝ))
        have h3' := abs_nonneg ((A 3 (x 3) (P3 fun t => dec (s t)) : ℝ))
        calc _ ≤ (1:ℝ) * 1 * 1 * 1 := by gcongr
          _ = 1 := by ring
    _ = ((q * q + q * q : ℕ) : ℝ) ^ m := by
        rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_sum, Fintype.card_prod,
          Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul, mul_one]
        push_cast; ring

theorem card_pos_neg {m : ℕ} (W : Fin m → Bool) : Fintype.card (Pos W) + Fintype.card (Neg W) = m := by
  have e : Pos W ⊕ Neg W ≃ Fin m :=
    (Equiv.sumCongr (Equiv.refl _) (Equiv.subtypeEquivRight (fun t => by simp))).trans
      (Equiv.sumCompl (fun t => W t = true))
  rw [← Fintype.card_sum, Fintype.card_congr e, Fintype.card_fin]

/-- The width-w label as (high word of m letters of L bits, low r bits). -/
def split (L m r : ℕ) : Crossing.Label (L * m + r) ≃ (Fin m → Fin (2^L)) × Fin (2^r) :=
  Fintype.equivOfCardEq (by
    simp only [Crossing.Label, Fintype.card_fin, Fintype.card_prod, Fintype.card_fun]
    rw [pow_add, pow_mul])

def eI (L : ℕ) {m : ℕ} (W : Fin m → Bool) : Crossing.Label (L * Fintype.card (Pos W)) ≃ (Pos W → Fin (2^L)) :=
  Fintype.equivOfCardEq (by simp [Crossing.Label, Fintype.card_fun, pow_mul])

def eK (L : ℕ) {m : ℕ} (W : Fin m → Bool) : Crossing.Label (L * Fintype.card (Neg W)) ≃ (Neg W → Fin (2^L)) :=
  Fintype.equivOfCardEq (by simp [Crossing.Label, Fintype.card_fun, pow_mul])

/-- The OpenAI `Term` for one contraction, one sector pattern W, and low labels a (vertices 0, 2),
c (vertices 1, 3), with exponent e. -/
def mkTerm (L m r : ℕ) (A : Fin 4 → (Fin m → Fin (2^L)) → (Fin m → Bk (2^L)) → ℤ) (W : Fin m → Bool)
    (a c : Fin (2^r)) (e : ℤ) : Crossing.Term (L * m + r) where
  u := L * Fintype.card (Pos W)
  v := L * Fintype.card (Neg W)
  width := by rw [← mul_add, card_pos_neg]; omega
  t₁ := fun x i b => A 0 (split L m r x).1 (mergeIdx W (eI L W i) (eK L W b)) *
    (if (split L m r x).2 = a then 1 else 0)
  t₂ := fun x i a' => A 1 (split L m r x).1 (mergeIdx W (eI L W i) (eK L W a')) *
    (if (split L m r x).2 = c then 1 else 0)
  t₃ := fun x j a' => A 2 (split L m r x).1 (mergeIdx W (eI L W j) (eK L W a')) *
    (if (split L m r x).2 = a then 1 else 0)
  t₄ := fun x j b => A 3 (split L m r x).1 (mergeIdx W (eI L W j) (eK L W b)) *
    (if (split L m r x).2 = c then 1 else 0)
  e := e

theorem reindex4 {I I' K K' : Type} [Fintype I] [Fintype I'] [Fintype K] [Fintype K']
    (e₁ : I ≃ I') (e₂ : K ≃ K') (f : I' → I' → K' → K' → ℝ) :
    ∑ i, ∑ j, ∑ a, ∑ b, f (e₁ i) (e₁ j) (e₂ a) (e₂ b) = ∑ i, ∑ j, ∑ a, ∑ b, f i j a b := by
  apply Fintype.sum_equiv e₁; intro i
  apply Fintype.sum_equiv e₁; intro j
  apply Fintype.sum_equiv e₂; intro a
  apply Fintype.sum_equiv e₂; intro b
  rfl

theorem term_contract (L m r : ℕ) (A : Fin 4 → (Fin m → Fin (2^L)) → (Fin m → Bk (2^L)) → ℤ)
    (W : Fin m → Bool) (a c : Fin (2^r)) (e : ℤ) (x₁ x₂ x₃ x₄ : Crossing.Label (L * m + r)) :
    (((mkTerm L m r A W a c e).contract x₁ x₂ x₃ x₄ : ℤ) : ℝ) =
      ((if (split L m r x₁).2 = a then 1 else 0) * (if (split L m r x₂).2 = c then 1 else 0) *
        (if (split L m r x₃).2 = a then 1 else 0) * (if (split L m r x₄).2 = c then 1 else 0) : ℝ) *
      ∑ i : Pos W → Fin (2^L), ∑ j : Pos W → Fin (2^L), ∑ a' : Neg W → Fin (2^L), ∑ b : Neg W → Fin (2^L),
        (A 0 (split L m r x₁).1 (mergeIdx W i b) : ℝ) * A 1 (split L m r x₂).1 (mergeIdx W i a') *
          A 2 (split L m r x₃).1 (mergeIdx W j a') * A 3 (split L m r x₄).1 (mergeIdx W j b) := by
  simp only [Crossing.Term.contract, mkTerm]
  push_cast
  simp only [mul_sum]
  rw [← reindex4 (eI L W) (eK L W) (fun i j a' b =>
    ((if (split L m r x₁).2 = a then 1 else 0) * (if (split L m r x₂).2 = c then 1 else 0) *
        (if (split L m r x₃).2 = a then 1 else 0) * (if (split L m r x₄).2 = c then 1 else 0) : ℝ) *
      ((A 0 (split L m r x₁).1 (mergeIdx W i b) : ℝ) * A 1 (split L m r x₂).1 (mergeIdx W i a') *
        A 2 (split L m r x₃).1 (mergeIdx W j a') * A 3 (split L m r x₄).1 (mergeIdx W j b)))]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun a' _ =>
    sum_congr rfl fun b _ => ?_
  ring

theorem ind_sum (r : ℕ) (l l' : Fin (2^r)) :
    ∑ a : Fin (2^r), ((if l = a then 1 else 0) * (if l' = a then 1 else 0) : ℝ) =
      if l = l' then 1 else 0 := by
  rw [Finset.sum_eq_single l]
  · by_cases h : l = l'
    · simp [h]
    · simp [h, Ne.symm h]
  · intro b _ hb; simp [Ne.symm hb]
  · simp

theorem low_sum (r : ℕ) (l₁ l₂ l₃ l₄ : Fin (2^r)) :
    ∑ a : Fin (2^r), ∑ c : Fin (2^r),
      ((if l₁ = a then 1 else 0) * (if l₂ = c then 1 else 0) * (if l₃ = a then 1 else 0) *
        (if l₄ = c then 1 else 0) : ℝ) = (if l₁ = l₃ ∧ l₂ = l₄ then 1 else 0) := by
  have e : ∀ a c : Fin (2^r), ((if l₁ = a then 1 else 0) * (if l₂ = c then 1 else 0) *
      (if l₃ = a then 1 else 0) * (if l₄ = c then 1 else 0) : ℝ) =
      ((if l₁ = a then 1 else 0) * (if l₃ = a then 1 else 0)) *
        ((if l₂ = c then 1 else 0) * (if l₄ = c then 1 else 0)) := by intro a c; ring
  simp only [e]
  rw [← Finset.sum_mul_sum, ind_sum, ind_sum]
  by_cases h1 : l₁ = l₃ <;> by_cases h2 : l₂ = l₄ <;> simp [h1, h2]

theorem cross_split (L m r : ℕ) (x₁ x₂ x₃ x₄ : Crossing.Label (L * m + r)) :
    (if x₁ = x₃ ∧ x₂ = x₄ then (1:ℝ) else 0) =
      cross ![(split L m r x₁).1, (split L m r x₂).1, (split L m r x₃).1, (split L m r x₄).1] *
      (if (split L m r x₁).2 = (split L m r x₃).2 ∧ (split L m r x₂).2 = (split L m r x₄).2 then 1 else 0) := by
  have key : ∀ y z : Crossing.Label (L * m + r), y = z ↔ (split L m r y).1 = (split L m r z).1 ∧
      (split L m r y).2 = (split L m r z).2 := by
    intro y z; rw [← Prod.ext_iff, (split L m r).injective.eq_iff]
  simp only [cross, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons]
  simp only [key x₁ x₃, key x₂ x₄]
  by_cases a1 : (split L m r x₁).1 = (split L m r x₃).1 <;> by_cases a2 : (split L m r x₂).1 = (split L m r x₄).1 <;>
    by_cases b1 : (split L m r x₁).2 = (split L m r x₃).2 <;> by_cases b2 : (split L m r x₂).2 = (split L m r x₄).2 <;>
    simp [a1, a2, b1, b2]

/-! ## Assembly -/

theorem tab_bound (k : ℤ) (hk : |k| ≤ 1) (P : Prop) [Decidable P] : |k * (if P then 1 else 0)| ≤ 1 := by
  split_ifs <;> simp [hk]

theorem zpow_split (a h : ℕ) : (2:ℝ) ^ (((a : ℕ) : ℤ) - (h : ℤ)) = (2:ℝ) ^ a * (2:ℝ)⁻¹ ^ h := by
  rw [zpow_sub₀ two_ne_zero, zpow_natCast, zpow_natCast, inv_pow, div_eq_mul_inv]

/-- One contraction's terms (all sector patterns W and low labels a, c) collapse back to it. -/
theorem per_nu (L m r : ℕ) (Aν : Fin 4 → (Fin m → Fin (2^L)) → (Fin m → Bk (2^L)) → ℤ) (e : ℤ)
    (x₁ x₂ x₃ x₄ : Crossing.Label (L * m + r)) :
    ∑ W : Fin m → Bool, ∑ a : Fin (2^r), ∑ c : Fin (2^r),
      (((mkTerm L m r Aν W a c e).contract x₁ x₂ x₃ x₄ : ℤ) : ℝ) =
    (if (split L m r x₁).2 = (split L m r x₃).2 ∧ (split L m r x₂).2 = (split L m r x₄).2 then 1 else 0) *
      contr Aν ![(split L m r x₁).1, (split L m r x₂).1, (split L m r x₃).1, (split L m r x₄).1] := by
  simp only [term_contract]
  have step : ∀ W : Fin m → Bool, ∑ a : Fin (2^r), ∑ c : Fin (2^r),
      ((if (split L m r x₁).2 = a then 1 else 0) * (if (split L m r x₂).2 = c then 1 else 0) *
        (if (split L m r x₃).2 = a then 1 else 0) * (if (split L m r x₄).2 = c then 1 else 0) : ℝ) *
      ∑ i : Pos W → Fin (2^L), ∑ j : Pos W → Fin (2^L), ∑ a' : Neg W → Fin (2^L), ∑ b : Neg W → Fin (2^L),
        (Aν 0 (split L m r x₁).1 (mergeIdx W i b) : ℝ) * Aν 1 (split L m r x₂).1 (mergeIdx W i a') *
          Aν 2 (split L m r x₃).1 (mergeIdx W j a') * Aν 3 (split L m r x₄).1 (mergeIdx W j b) =
      (if (split L m r x₁).2 = (split L m r x₃).2 ∧ (split L m r x₂).2 = (split L m r x₄).2 then 1 else 0) *
      ∑ i : Pos W → Fin (2^L), ∑ j : Pos W → Fin (2^L), ∑ a' : Neg W → Fin (2^L), ∑ b : Neg W → Fin (2^L),
        (Aν 0 (split L m r x₁).1 (mergeIdx W i b) : ℝ) * Aν 1 (split L m r x₂).1 (mergeIdx W i a') *
          Aν 2 (split L m r x₃).1 (mergeIdx W j a') * Aν 3 (split L m r x₄).1 (mergeIdx W j b) := by
    intro W
    simp only [← sum_mul]
    rw [low_sum]
  simp only [step, ← mul_sum]
  congr 1
  rw [contr_eq]
  rfl


theorem count_fits' (D w : ℕ) (hD : 0 < D) (hw : 16 * D * D ≤ w) :
    2 * (w / (4 * D)) + 2 * (4 * D) ≤ w / D := by
  set q := w / (4 * D) with hq
  have h4D : 0 < 4 * D := by omega
  have hq1 : 4 * D ≤ q := by
    rw [hq, Nat.le_div_iff_mul_le h4D]
    nlinarith
  have hmul : 4 * D * q ≤ w := by rw [hq]; exact Nat.mul_div_le w (4 * D)
  have hwD : 4 * q ≤ w / D := by
    rw [Nat.le_div_iff_mul_le hD]
    nlinarith
  omega


theorem q_card (L : ℕ) : (((2^L * 2^L + 2^L * 2^L : ℕ)) : ℝ) = (2:ℝ) ^ (2 * L + 1) := by
  push_cast; rw [pow_succ, two_mul, pow_add]; ring

theorem exp_two (k : ℕ) : Real.exp (Real.log 2 * k) = (2:ℝ) ^ k := by
  rw [mul_comm, Real.exp_nat_mul, Real.exp_log two_pos]

theorem exp_neg_two (k : ℕ) : Real.exp (-(Real.log 2 * k)) = ((2:ℝ) ^ k)⁻¹ := by
  rw [Real.exp_neg, exp_two]

/-- **The bridge.** If S_L ≼_a T_L for every block length L, then OpenAI's `CrossingRule` holds.
Constants: L = 4D, C = A + 2L + 2, η = log 2, C′ = (16AD + 2)·log 2, truncation H = 2Aw + (2L+2)m. -/
theorem crossingRule_of_approx (hyp : ∀ L, 0 < L → ApproxCross L) : CrossingRule := by
  intro A D hD
  set L := 4 * D with hL
  have hL0 : 0 < L := by omega
  refine ⟨A + 2 * L + 2, ?_⟩
  have hlog : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hC' : (1:ℝ) ≤ ((16 * A * D + 2 : ℕ) : ℝ) * Real.log 2 := by
    have : (2:ℝ) ≤ ((16 * A * D + 2 : ℕ) : ℝ) := by push_cast; nlinarith [Nat.zero_le (A * D)]
    nlinarith
  obtain ⟨m₀, hm₀⟩ := hyp L hL0 (Real.log 2) (Real.log_pos one_lt_two) _ hC'
  filter_upwards [Filter.eventually_ge_atTop (L * (m₀ + 1) + 16 * D * D + 8 * D + 1)] with w hw
  obtain ⟨m, r, hr, rfl⟩ : ∃ m r, r < L ∧ w = L * m + r :=
    ⟨w / L, w % L, Nat.mod_lt _ hL0, (Nat.div_add_mod w L).symm⟩
  -- basic facts about m
  have hLm : L * m₀ < L * m := by nlinarith
  have hmm₀ : m₀ ≤ m := le_of_lt (Nat.lt_of_mul_lt_mul_left hLm) |>.trans (le_refl _) |> fun h => by
    have := Nat.lt_of_mul_lt_mul_left hLm; omega
  have hm1 : 1 ≤ m := by
    have := Nat.lt_of_mul_lt_mul_left hLm; omega
  have hmw : m ≤ L * m + r := by nlinarith
  have hdiv : (L * m + r) / L = m := by
    rw [Nat.add_comm, Nat.add_mul_div_left _ _ hL0, Nat.div_eq_of_lt hr, zero_add]
  obtain ⟨J, h, Aν, hJ, hA, happ⟩ := hm₀ m hmm₀ ((2:ℝ) ^ (A * (L * m + r)))⁻¹
  set w := L * m + r with hw_def
  set H := 2 * A * w + (2 * L + 2) * m with hH
  -- the index set and the terms
  let ι := {ν : Fin J // h ν ≤ H} × (Fin m → Bool) × Fin (2^r) × Fin (2^r)
  let term : ι → Crossing.Term w := fun p =>
    mkTerm L m r (Aν p.1.1) p.2.1 p.2.2.1 p.2.2.2 ((A * w : ℕ) - (h p.1.1 : ℤ))
  refine ⟨Fintype.card ι, fun i => term ((Fintype.equivFin ι).symm i), ?_, ?_, ?_⟩
  · -- count
    have hJn : J ≤ 2 ^ m := by
      have h1 : (J : ℝ) ≤ (2:ℝ) ^ m := by
        have := hJ; rwa [exp_two] at this
      exact_mod_cast h1
    have hcard : Fintype.card ι ≤ 2 ^ m * (2 ^ m * (2 ^ r * 2 ^ r)) := by
      simp only [ι, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      have : Fintype.card {ν : Fin J // h ν ≤ H} ≤ 2 ^ m :=
        (Fintype.card_subtype_le _).trans (by simpa using hJn)
      exact Nat.mul_le_mul_right _ this
    have hfit : 2 * m + 2 * L ≤ w / D := by
      have := ClassChebotarev.BridgeM.count_fits' D w hD (by nlinarith)
      rwa [show w / (4 * D) = m by rw [← hL, hw_def, hdiv]] at this
    calc Fintype.card ι ≤ 2 ^ m * (2 ^ m * (2 ^ r * 2 ^ r)) := hcard
      _ = 2 ^ (2 * m + 2 * r) := by ring
      _ ≤ 2 ^ (w / D) := Nat.pow_le_pow_right (by norm_num) (by omega)
  · -- smallness
    intro i
    beta_reduce
    generalize (Fintype.equivFin ι).symm i = p
    obtain ⟨⟨ν, hν⟩, W, a, c⟩ := p
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · change |((A * w : ℕ) : ℤ) - (h ν : ℤ)| ≤ (((A + 2 * L + 2) * w : ℕ) : ℤ)
      have e2 : (2 * L + 2) * m ≤ (2 * L + 2) * w := Nat.mul_le_mul_left _ hmw
      have hνH : h ν ≤ 2 * A * w + (2 * L + 2) * m := hν
      rw [abs_le]
      constructor
      · have : (h ν : ℤ) ≤ 2 * (A * w : ℕ) + ((2 * L + 2) * m : ℕ) := by
          have := hνH; zify at this; push_cast; linarith
        have e2' : (((2 * L + 2) * m : ℕ) : ℤ) ≤ (((2 * L + 2) * w : ℕ) : ℤ) := by exact_mod_cast e2
        have e1 : (((A + 2 * L + 2) * w : ℕ) : ℤ) = ((A * w : ℕ) : ℤ) + (((2 * L + 2) * w : ℕ) : ℤ) := by
          push_cast; ring
        rw [e1]; linarith
      · have e1 : (((A + 2 * L + 2) * w : ℕ) : ℤ) = ((A * w : ℕ) : ℤ) + (((2 * L + 2) * w : ℕ) : ℤ) := by
          push_cast; ring
        have : (0:ℤ) ≤ (((2 * L + 2) * w : ℕ) : ℤ) := by positivity
        rw [e1]; linarith [Int.natCast_nonneg (h ν)]
    all_goals
      intro x i' b'
      simp only [term, mkTerm]
      exact (tab_bound _ (hA _ _ _ _) _).trans (one_le_pow₀ (by norm_num))
  · -- approximation
    intro x₁ x₂ x₃ x₄
    set X : Fin 4 → (Fin m → Fin (2^L)) :=
      ![(split L m r x₁).1, (split L m r x₂).1, (split L m r x₃).1, (split L m r x₄).1] with hX
    obtain ⟨z0, hz0⟩ := happ X
    set P : Prop := (split L m r x₁).2 = (split L m r x₃).2 ∧ (split L m r x₂).2 = (split L m r x₄).2
    set Xr : ℝ := if P then 1 else 0 with hXr
    refine ⟨if P then z0 else 0, ?_⟩
    set S : Finset (Fin J) := univ.filter (fun ν => h ν ≤ H)
    set Skept := ∑ ν ∈ S, (2:ℝ)⁻¹ ^ h ν * contr (Aν ν) X
    set Sdrop := ∑ ν ∈ univ.filter (fun ν => ¬ h ν ≤ H), (2:ℝ)⁻¹ ^ h ν * contr (Aν ν) X
    have hall : ∑ ν, (2:ℝ)⁻¹ ^ h ν * contr (Aν ν) X = Skept + Sdrop :=
      (sum_filter_add_sum_filter_not _ _ _).symm
    -- the sum of terms
    have hsum : ∑ i, (2:ℝ) ^ (term ((Fintype.equivFin ι).symm i)).e *
        (((term ((Fintype.equivFin ι).symm i)).contract x₁ x₂ x₃ x₄ : ℤ) : ℝ) =
        (2:ℝ) ^ (A * w) * Xr * Skept := by
      rw [Equiv.sum_comp (Fintype.equivFin ι).symm (fun p => (2:ℝ) ^ (term p).e *
        (((term p).contract x₁ x₂ x₃ x₄ : ℤ) : ℝ))]
      simp only [ι, Fintype.sum_prod_type, term]
      have inner : ∀ ν : {ν : Fin J // h ν ≤ H},
          ∑ W : Fin m → Bool, ∑ a : Fin (2^r), ∑ c : Fin (2^r),
            (2:ℝ) ^ (mkTerm L m r (Aν ν.1) W a c ((A * w : ℕ) - (h ν.1 : ℤ))).e *
              (((mkTerm L m r (Aν ν.1) W a c ((A * w : ℕ) - (h ν.1 : ℤ))).contract x₁ x₂ x₃ x₄ : ℤ) : ℝ) =
          (2:ℝ) ^ (A * w) * Xr * ((2:ℝ)⁻¹ ^ h ν.1 * contr (Aν ν.1) X) := by
        intro ν
        have he : ∀ W a c, (mkTerm L m r (Aν ν.1) W a c ((A * w : ℕ) - (h ν.1 : ℤ))).e =
            ((A * w : ℕ) : ℤ) - (h ν.1 : ℤ) := fun _ _ _ => rfl
        simp only [he, zpow_split, ← mul_sum]
        rw [per_nu]
        ring
      rw [sum_congr rfl fun ν _ => inner ν, ← mul_sum]
      congr 1
      exact (Finset.sum_subtype S (p := fun ν => h ν ≤ H) (f := fun ν => (2:ℝ)⁻¹ ^ h ν * contr (Aν ν) X)
        (fun ν => by simp only [S, Finset.mem_filter, Finset.mem_univ, true_and])).symm
    -- the crossing splits into high and low parts
    have hcross : ∀ d : Decidable (x₁ = x₃ ∧ x₂ = x₄), (@ite ℝ (x₁ = x₃ ∧ x₂ = x₄) d 1 0) = cross X * Xr := by
      intro d; convert cross_split L m r x₁ x₂ x₃ x₄
    have hz : (((if P then z0 else 0 : ℤ)) : ℝ) = Xr * z0 := by
      by_cases hp : P <;> simp [Xr, hp]
    rw [hsum, hcross, hz]
    have hXr01 : 0 ≤ Xr ∧ Xr ≤ 1 := by by_cases hp : P <;> simp [Xr, hp]
    have hpos : (0:ℝ) < 2 ^ (A * w) := by positivity
    -- error bounds
    have hε : |((2:ℝ) ^ (A * w))⁻¹ * cross X - (Skept + Sdrop) - z0| ≤ ((2:ℝ) ^ (2 * A * w + 1))⁻¹ := by
      rw [← hall]
      refine hz0.trans ?_
      have hC : ((16 * A * D + 2 : ℕ) : ℝ) * Real.log 2 * m = Real.log 2 * ((16 * A * D + 2) * m : ℕ) := by
        push_cast; ring
      rw [hC, exp_neg_two]
      apply inv_anti₀ (by positivity)
      apply pow_le_pow_right₀ (by norm_num)
      have hr' : r < 4 * D := hr
      have h1 : A * r ≤ A * (4 * D) := Nat.mul_le_mul_left _ hr'.le
      have h2 : A * D ≤ A * D * m := Nat.le_mul_of_pos_right _ hm1
      rw [hw_def, hL]
      nlinarith [h1, h2, hm1]
    have hdrop : |Sdrop| ≤ ((2:ℝ) ^ (2 * A * w + 1))⁻¹ := by
      have hJn : (J : ℝ) ≤ 2 ^ m := by have := hJ; rwa [exp_two] at this
      have hterm : ∀ ν ∈ univ.filter (fun ν => ¬ h ν ≤ H),
          |(2:ℝ)⁻¹ ^ h ν * contr (Aν ν) X| ≤ (2:ℝ)⁻¹ ^ (H + 1) * (2:ℝ) ^ ((2 * L + 1) * m) := by
        intro ν hν
        simp only [mem_filter, mem_univ, true_and, not_le] at hν
        rw [abs_mul, abs_of_pos (by positivity)]
        apply mul_le_mul (pow_le_pow_of_le_one (by norm_num) (by norm_num) hν)
        · have := contr_bound (Aν ν) (hA ν) X
          rwa [q_card, ← pow_mul] at this
        · exact abs_nonneg _
        · positivity
      calc |Sdrop| ≤ ∑ ν ∈ univ.filter (fun ν => ¬ h ν ≤ H), |(2:ℝ)⁻¹ ^ h ν * contr (Aν ν) X| :=
            abs_sum_le_sum_abs _ _
        _ ≤ ∑ ν ∈ univ.filter (fun ν => ¬ h ν ≤ H), (2:ℝ)⁻¹ ^ (H + 1) * (2:ℝ) ^ ((2 * L + 1) * m) :=
            sum_le_sum hterm
        _ ≤ J * ((2:ℝ)⁻¹ ^ (H + 1) * (2:ℝ) ^ ((2 * L + 1) * m)) := by
            rw [sum_const, nsmul_eq_mul]
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            have := Finset.card_filter_le (univ : Finset (Fin J)) (fun ν => ¬ h ν ≤ H)
            simp only [card_univ, Fintype.card_fin] at this
            exact_mod_cast this
        _ ≤ 2 ^ m * ((2:ℝ)⁻¹ ^ (H + 1) * (2:ℝ) ^ ((2 * L + 1) * m)) :=
            mul_le_mul_of_nonneg_right hJn (by positivity)
        _ = ((2:ℝ) ^ (2 * A * w + 1))⁻¹ := by
            rw [hH, inv_pow, show 2 * A * w + (2 * L + 2) * m + 1 = (2 * A * w + 1) + (m + (2 * L + 1) * m) by ring,
              pow_add, pow_add]
            field_simp
            try rw [← pow_add]
    -- combine
    have key : (cross X * Xr - (2:ℝ) ^ (A * w) * Xr * Skept - (2:ℝ) ^ (A * w) * (Xr * z0)) =
        Xr * (2:ℝ) ^ (A * w) * ((((2:ℝ) ^ (A * w))⁻¹ * cross X - (Skept + Sdrop) - z0) + Sdrop) := by
      field_simp; ring
    rw [key, abs_mul, abs_mul, abs_of_nonneg hXr01.1, abs_of_pos hpos]
    calc Xr * 2 ^ (A * w) * |((2:ℝ) ^ (A * w))⁻¹ * cross X - (Skept + Sdrop) - z0 + Sdrop|
        ≤ 1 * 2 ^ (A * w) * (((2:ℝ) ^ (2 * A * w + 1))⁻¹ + ((2:ℝ) ^ (2 * A * w + 1))⁻¹) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_right hXr01.2 hpos.le)
            ((abs_add_le _ _).trans (add_le_add hε hdrop)) (abs_nonneg _) (by positivity)
      _ = ((2:ℝ) ^ (A * w))⁻¹ := by
          rw [show 2 * A * w + 1 = A * w + A * w + 1 by ring, pow_succ, pow_add]
          field_simp; ring

theorem M_of_noCrossing (nc : NoCrossing) : ∃ L, 0 < L ∧ ¬ ApproxCross L := by
  by_contra hcon
  push_neg at hcon
  exact nc.impossible (crossingRule_of_approx hcon)

end ClassChebotarev.BridgeM
end

#print axioms ClassChebotarev.BridgeM.block
#print axioms ClassChebotarev.BridgeM.blocks
#print axioms ClassChebotarev.BridgeM.group
#print axioms ClassChebotarev.BridgeM.sector_cycle
#print axioms ClassChebotarev.BridgeM.contr_eq
#print axioms ClassChebotarev.BridgeM.contr_bound
#print axioms ClassChebotarev.BridgeM.term_contract
#print axioms ClassChebotarev.BridgeM.low_sum
#print axioms ClassChebotarev.BridgeM.cross_split
#print axioms ClassChebotarev.BridgeM.crossingRule_of_approx
#print axioms ClassChebotarev.BridgeM.M_of_noCrossing
