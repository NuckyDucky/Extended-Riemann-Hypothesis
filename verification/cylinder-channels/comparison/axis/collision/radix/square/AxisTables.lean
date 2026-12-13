import OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Mask
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.PatchCrossing

/-!
# Keep the masks on the four boundary sites

A word made from masks is a single mask on a product of horizontal and
vertical edges. The support of its pure integer kernel factors into four
binary tables, so each column has an integral realization without rounding.
The four-site indexing follows OpenAI math, Tensor/Tropical/Crossing.lean,
Apache-2.0, 0a7d702ba75db81ba09de7600adeefcd637588c1. We use the rational
objects and mask normal form of Schanuel/TensorPrice/Mask.lean.
-/

noncomputable section
open OAI.NumberTheory.Transcendence Tensor Schanuel.TensorPrice
open Diagonal Crossing
open scoped Classical Pointwise

namespace FieldTarget.AxisTables

abbrev S := Fin 4
abbrev pair (a b c d : S) (w : ℕ) :=
  (Raw.edge ℚ a b (Label w)).prod (Raw.edge ℚ c d (Label w))
abbrev cross := pair 0 2 1 3
abbrev horiz := pair 0 1 2 3
abbrev vert := pair 1 2 0 3
abbrev boundary (u v : ℕ) := (horiz u).prod (vert v)
def stock : Set (Obj ℚ S) := {(horiz 1).obj, (vert 1).obj}

lemma pair_pow (a b c d : S) (w : ℕ) :
    (pair a b c d 1).obj ^ w = (pair a b c d w).obj := by
  let e : (Fin w → Label 1) ≃ Label w := Fintype.equivOfCardEq (by simp [Label])
  simp only [pair, Raw.prod_obj, mul_pow, Raw.edge_pow, Raw.edge_equiv ℚ _ _ e]

lemma live : Live stock :=
  ⟨(horiz 1).obj, .inl rfl, mul_ne_zero (Raw.edge_ne ℚ (0:S) 1 (Label 1)) (Raw.edge_ne ℚ (2:S) 3 (Label 1))⟩

private lemma boundary_of_mem {w : ℕ} {x : Obj ℚ S} (hx : x ∈ stock^w) :
    ∃ u v, u+v = w ∧ (boundary u v).obj = x := by
  suffices ∃ u v, u+v = w ∧ (horiz 1).obj^u * (vert 1).obj^v = x by
    obtain ⟨u,v,h,rfl⟩ := this
    exact ⟨u,v,h,by rw [pair_pow, pair_pow]; rfl⟩
  induction w generalizing x with
  | zero =>
    rw [pow_zero, Set.mem_one] at hx
    exact ⟨0,0,rfl,by simp [hx]⟩
  | succ w ih =>
    rw [pow_succ] at hx
    obtain ⟨y,hy,z,hz,rfl⟩ := hx
    obtain ⟨u,v,h,rfl⟩ := ih hy
    rcases hz with (rfl|hz)
    · exact ⟨u+1,v,by omega,by rw [pow_succ]; ac_rfl⟩
    obtain rfl : z = (vert 1).obj := hz
    exact ⟨u,v+1,by omega,by rw [pow_succ]; ac_rfl⟩

/-- Tensoring two binary masks preserves both locality and the binary alphabet. -/
theorem mask_prod {r s t u : Raw ℚ S} (h : Mask r s) (g : Mask t u) :
    Mask (r.prod t) (s.prod u) := by
  obtain ⟨k,hk,bk,ek⟩ := h
  obtain ⟨l,hl,bl,el⟩ := g
  let swap : (r.X × t.X) × (s.X × u.X) → (r.X × s.X) × (t.X × u.X) :=
    fun x => ((x.1.1,x.2.1),(x.1.2,x.2.2))
  have hswap : ((r.prod t).lay.prod (s.prod u).lay).Local
      ((r.lay.prod s.lay).prod (t.lay.prod u.lay)) swap :=
    fun _ _ _ h => ⟨⟨h.1.1,h.2.1⟩,⟨h.1.2,h.2.2⟩⟩
  refine ⟨_, (hk.tmul hl).pull hswap, fun x => ?_, fun x => ?_⟩
  · change k (swap x).1 * l (swap x).2 = 0 ∨ k (swap x).1 * l (swap x).2 = 1
    rcases bk (swap x).1 with h|h <;> simp [h, bl (swap x).2]
  let := Fintype.ofFinite r.X
  let := Fintype.ofFinite t.X
  change s.val x.1 * u.val x.2 =
    ∑ᶠ y : r.X × t.X, (r.val y.1 * t.val y.2) * ((k (y.1,x.1) * l (y.2,x.2) : ℤ) : ℚ)
  rw [ek,el]
  simp only [finsum_eq_sum_of_fintype, Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum,
    Int.cast_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  ring

private lemma mask_iso {r s t u : Raw ℚ S} (h : Mask r s) (e : t.Iso r) (f : u.Iso s) :
    Mask t u := by
  obtain ⟨k,hk,bk,ek⟩ := h
  obtain ⟨a,ha,va⟩ := e
  obtain ⟨b,hb,vb⟩ := f
  have loc : (t.lay.prod u.lay).Local (r.lay.prod s.lay) (a.prodCongr b) :=
    fun i _ _ g => ⟨ha i g.1, hb i g.2⟩
  refine ⟨_, hk.pull loc, fun _ => bk _, fun j => ?_⟩
  let := Fintype.ofFinite r.X
  let := Fintype.ofFinite t.X
  rw [vb,ek,finsum_eq_sum_of_fintype,finsum_eq_sum_of_fintype]
  symm
  exact Fintype.sum_equiv a _ _ fun i => by rw [va]; rfl

def sent (m : ℕ) (x : Obj ℚ S) : Prop :=
  ∃ r s : Raw ℚ S, r.obj ∈ stock^m ∧ s.obj = x ∧ Mask r s

def alphabet : Alpha ℚ S := {p | sent p.1 p.2}

theorem receives : Receives alphabet stock := by
  intro m _ x hx
  obtain ⟨r,rfl⟩ := x.exists_rep
  refine ⟨r,rfl,fun n _ s h => ⟨r.power n,s,?_,rfl,h⟩⟩
  rw [Raw.power_obj, pow_mul]
  exact Set.pow_mem_pow hx

lemma sent_mul {m n : ℕ} {x y : Obj ℚ S} (h : sent m x) (g : sent n y) :
    sent (m+n) (x*y) := by
  obtain ⟨r,s,hr,rfl,h⟩ := h
  obtain ⟨t,u,ht,rfl,g⟩ := g
  refine ⟨r.prod t,s.prod u,?_,rfl,mask_prod h g⟩
  rw [pow_add]
  exact ⟨_,hr,_,ht,rfl⟩

theorem word_mask {w : ℕ} {s : Raw ℚ S} (h : s.obj ∈ Words alphabet w) :
    ∃ u v, u + v = w ∧ Mask (boundary u v) s := by
  have unit : sent 0 1 := by
    let r := Raw.one ℚ S
    refine ⟨r,r, by rw [pow_zero]; exact Set.mem_one.mpr rfl,rfl,
      fun _ => 1, ?_, fun _ => .inr rfl, ?_⟩
    · exact Layout.pure_const _ _
    · intro j
      simp [r, Raw.one, Raw.of, finsum_eq_sum_of_fintype]
  obtain ⟨r,t,hr,ht,hm⟩ := word_induction (p := sent) h unit (fun _ _ _ ht => ht)
    (fun _ _ _ _ => sent_mul)
  obtain ⟨u,v,hw,hu⟩ := boundary_of_mem hr
  refine ⟨u,v,hw,?_⟩
  by_cases hz : s.obj = 0
  · refine ⟨fun _ => 0, Layout.pure_const _ _, fun _ => .inl rfl, fun j => ?_⟩
    simp [Raw.obj_zero.mp hz]
  have ne : (boundary u v).obj ≠ 0 := by
    simp [boundary, horiz, vert, pair]
  exact mask_iso hm (Raw.iso_of hu ne) (Raw.iso_of ht.symm hz)

variable {u v w : ℕ}

abbrev diag (i j : Label u) (a b : Label v) : (boundary u v).X :=
  (((i,i),(j,j)),((a,a),(b,b)))
abbrev same (x : Label w) : (cross w).X := ((x,x),(x,x))

private lemma diag_sum (g : (boundary u v).X → ℚ) :
    ∑ y, (boundary u v).val y * g y = ∑ i, ∑ j, ∑ a, ∑ b, g (diag i j a b) := by
  change ∑ y, (wire _ ℚ y.1.1 * wire _ ℚ y.1.2 *
    (wire _ ℚ y.2.1 * wire _ ℚ y.2.2)) * g y = _
  simp only [Fintype.sum_prod_type, mul_assoc, ← Finset.mul_sum]
  simp [wire, diag]

/-- A pure kernel with values in {0,1} is the indicator of a product of
local supports. No bound on the sizes of its original factors is needed. -/
theorem binary {X : Type} {L : Layout S X} {k : X → ℤ}
    (pure : L.Pure k) (bit : ∀ x, k x = 0 ∨ k x = 1) :
    ∃ g : S → X → ℤ, (∀ i, L.At i (g i)) ∧ (∀ i x, g i x = 0 ∨ g i x = 1) ∧
      ∀ x, k x = ∏ i, g i x := by
  obtain ⟨f, atSite, eq⟩ := pure.factor_all
  refine ⟨fun i x => if f i x = 0 then 0 else 1, fun i x y h => by dsimp only; rw [atSite i x y h],
    fun i x => by dsimp only; split <;> simp, fun x => ?_⟩
  dsimp only
  by_cases h : ∃ i, f i x = 0
  · obtain ⟨i,hi⟩ := h
    rw [eq, Finset.prod_eq_zero (Finset.mem_univ i) hi]
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])).symm
  push Not at h
  have ne : k x ≠ 0 := by rw [eq]; exact Finset.prod_ne_zero_iff.mpr fun i _ => h i
  rw [(bit x).resolve_left ne]
  symm
  apply Finset.prod_eq_one
  exact fun i _ => ite_eq_right (h i)

def Binary (t : Term w) : Prop :=
  (∀ x i a, |t.t₁ x i a| ≤ 1) ∧ (∀ x i a, |t.t₂ x i a| ≤ 1) ∧
  (∀ x i a, |t.t₃ x i a| ≤ 1) ∧ (∀ x i a, |t.t₄ x i a| ≤ 1)

def column (t : Term w) (x : (cross w).X) : ℤ :=
  t.contract x.1.1 x.2.1 x.1.2 x.2.2

theorem tables {W : (cross w).X → ℚ}
    (word : (Raw.of (cross w).lay W).obj ∈ Words alphabet w) :
    ∃ t : Term w, Binary t ∧ ∀ x, W x = (column t x : ℚ) := by
  obtain ⟨u,v,hw,k,hk,bk,ek⟩ := word_mask word
  obtain ⟨g,hg,bg,eg⟩ := binary hk bk
  let T (s : S) : Table w u v := fun x i a => g s (diag i i a a, same x)
  have ht (s) (x) (i) (a) : |T s x i a| ≤ 1 := by
    unfold T
    rcases bg s (diag i i a a,same x) with h|h <;> simp [h]
  refine ⟨⟨u,v,hw.le,T 0,T 1,T 2,T 3,0⟩, ⟨ht 0,ht 1,ht 2,ht 3⟩,fun x => ?_⟩
  change (Raw.of (cross w).lay W).val x = _
  rw [ek, finsum_eq_sum_of_fintype, diag_sum]
  simp only [column, Term.contract, Int.cast_sum]
  iterate 4
    refine Finset.sum_congr rfl (fun _ _ => ?_)
  rw [eg, Fin.prod_univ_four]
  apply congrArg (fun z : ℤ => (z : ℚ))
  unfold T
  congr 1
  · congr 1
    · congr 1
      all_goals apply hg
      all_goals simp +decide [diag, same, cross, boundary, horiz, vert, pair, Raw.edge,
        Raw.prod, Raw.of, Layout.wire]
    · apply hg
      simp +decide [diag, same, cross, boundary, horiz, vert, pair, Raw.edge, Raw.prod,
        Raw.of, Layout.wire]
  · apply hg
    simp +decide [diag, same, cross, boundary, horiz, vert, pair, Raw.edge, Raw.prod,
      Raw.of, Layout.wire]

private lemma sum_bound {n : ℕ} {f : Label n → ℤ} {b : ℤ} (h : ∀ x, |f x| ≤ b) :
    |∑ x, f x| ≤ 2^n * b := by
  apply (Finset.abs_sum_le_sum_abs ..).trans
  simpa [Label] using (Finset.sum_le_sum (s := Finset.univ) (fun x _ => h x))

private lemma unit_mul {a b : ℤ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) : |a*b| ≤ 1 := by
  rw [abs_mul]
  exact (mul_le_mul ha hb (abs_nonneg _) (by norm_num)).trans (by norm_num)

theorem column_bound {t : Term w} (h : Binary t) (x : (cross w).X) :
    |column t x| ≤ 2 ^ (2*w) := by
  apply le_trans (b := 2^t.u * (2^t.u * (2^t.v * (2^t.v * 1))))
  · refine sum_bound fun i => sum_bound fun j => sum_bound fun a => sum_bound fun b => ?_
    exact unit_mul (unit_mul (unit_mul (h.1 _ _ _) (h.2.1 _ _ _))
      (h.2.2.1 _ _ _)) (h.2.2.2 _ _ _)
  rw [mul_one, ← pow_add, ← pow_add, ← pow_add]
  apply pow_le_pow_right₀ (by norm_num)
  have := t.width
  omega

/-- Absorb a common residue into only the first of the four tables. -/
def scale (t : Term w) (c : ℤ) (e : ℤ) : Term w :=
  { t with t₁ := fun x i a => c * t.t₁ x i a, e := e }

theorem scale_contract (t : Term w) (c e : ℤ) (x : (cross w).X) :
    column (scale t c e) x = c * column t x := by
  simp only [column, Term.contract, scale, Finset.mul_sum, mul_assoc]
  rfl

theorem small {t : Term w} (ht : Binary t) {A : ℕ} {c : ℤ}
    (hc : |c| ≤ 2 ^ ((2*A+15)*w)) :
    (scale t c (-(((A+15)*w : ℕ) : ℤ))).Small (2*A+15) := by
  have h1 : (1:ℤ) ≤ 2 ^ ((2*A+15)*w) := one_le_pow₀ (by norm_num)
  refine ⟨?_, fun x i a => ?_, fun x i a => (ht.2.1 x i a).trans h1,
    fun x i a => (ht.2.2.1 x i a).trans h1, fun x i a => (ht.2.2.2 x i a).trans h1⟩
  · change |-(((A+15)*w : ℕ) : ℤ)| ≤ _
    rw [abs_neg, abs_of_nonneg (by positivity)]
    exact_mod_cast Nat.mul_le_mul_right w (show A+15 ≤ 2*A+15 by omega)
  · change |c * _| ≤ _
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left (ht.1 x i a) (abs_nonneg c)).trans
      (by simpa using hc)

end FieldTarget.AxisTables

#print axioms FieldTarget.AxisTables.mask_prod
#print axioms FieldTarget.AxisTables.word_mask
#print axioms FieldTarget.AxisTables.binary
#print axioms FieldTarget.AxisTables.tables
#print axioms FieldTarget.AxisTables.column_bound
#print axioms FieldTarget.AxisTables.scale_contract
#print axioms FieldTarget.AxisTables.small
