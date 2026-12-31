import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Data.List.Sort
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.Convex.Topology
open Set Finset
noncomputable section
namespace Joint30

/-- Separation with normalized nonnegative weights. Empty test sets are allowed. -/
theorem finite {ι : Type} [Fintype ι] {P : Set (ι → ℝ)}
    (ne : P.Nonempty) (cp : IsCompact P) (cv : Convex ℝ P) (a : ℝ)
    (avg : ∀ w : ι → ℝ, (∀ i, 0 ≤ w i) → ∑ i, w i = 1 →
      ∃ x ∈ P, a ≤ ∑ i, w i * x i) :
    ∃ x ∈ P, ∀ i, a ≤ x i := by
  classical
  let c : ι → ℝ := fun _ => a
  by_contra bad
  have d : Disjoint P (Set.Ici c) :=
    Set.disjoint_left.mpr fun x hx h => bad ⟨x,hx,h⟩
  obtain ⟨f,u,v,lo,uv,hi⟩ := geometric_hahn_banach_compact_closed cv cp
    (convex_Ici c) isClosed_Ici d
  let e : ι → ι → ℝ := fun i j => if i = j then 1 else 0
  let w : ι → ℝ := fun i => f (e i)
  have rep (x : ι → ℝ) : f x = ∑ i, w i * x i := by
    have h : ∑ i, x i • e i = x := by
      ext j
      simp [Finset.sum_apply,e]
    calc
      f x = f (∑ i, x i • e i) := congrArg f h.symm
      _ = _ := by simp [map_sum,w,mul_comm]
  have pos (i : ι) : 0 ≤ w i := by
    by_contra! neg
    let t := (f c - v) / (-w i)
    have hc := hi c (Set.mem_Ici.mpr le_rfl)
    have ht : 0 ≤ t := div_nonneg (by linarith) (by linarith)
    have hh := hi (c + t • e i) (show c ≤ c + t • e i from fun j =>
      le_add_of_nonneg_right (mul_nonneg ht (show 0 ≤ e i j by unfold e; split <;> simp)))
    rw [map_add,map_smul,smul_eq_mul] at hh
    change v < f c + t * w i at hh
    have he : t * (-w i) = f c - v := div_mul_cancel₀ _ (by linarith)
    linarith
  have gap (x) (hx : x ∈ P) : (∑ i, w i * x i) < (∑ i, w i) * a := by
    rw [Finset.sum_mul, ← rep]
    exact (lo x hx).trans (uv.trans (by have hc := hi c (Set.mem_Ici.mpr le_rfl); rw [rep] at hc; exact hc))
  have total : 0 < ∑ i, w i := by
    obtain ⟨x,hx⟩ := ne
    by_contra! h
    have z := (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ)
      (f := w) (fun i _ => pos i)).mp (le_antisymm h (Finset.sum_nonneg fun i _ => pos i))
    have zz (i : ι) := z i (Finset.mem_univ i)
    simpa [zz] using gap x hx
  obtain ⟨x,hx,ax⟩ := avg (fun i => w i / ∑ j, w j)
    (fun i => div_nonneg (pos i) total.le) (by simp only [div_eq_mul_inv, ← Finset.sum_mul]; exact mul_inv_cancel₀ total.ne')
  simp only [div_mul_eq_mul_div] at ax; simp only [div_eq_mul_inv, ← Finset.sum_mul] at ax
  exact (gap x hx).not_ge (by rw [mul_comm]; exact (le_div_iff₀ total).mp (by rw [div_eq_mul_inv]; exact ax))

/-- An arbitrary test family. Each mixture is supported on its own finite subset. -/
theorem simultaneous {ι : Type} {P : Set (ι → ℝ)}
    (ne : P.Nonempty) (cp : IsCompact P) (cv : Convex ℝ P) (a : ℝ)
    (avg : ∀ (s : Finset ι) (w : s → ℝ), (∀ i, 0 ≤ w i) → ∑ i, w i = 1 →
      ∃ x ∈ P, a ≤ ∑ i, w i * x i) :
    ∃ x ∈ P, ∀ i, a ≤ x i := by
  classical
  let F : ι → Set (ι → ℝ) := fun i => {x | a ≤ x i}
  have meet (s : Finset ι) : (P ∩ ⋂ i ∈ s, F i).Nonempty := by
    let L : (ι → ℝ) →ₗ[ℝ] (s → ℝ) := { toFun := fun x i => x i
                                       map_add' := by intros; rfl
                                       map_smul' := by intros; rfl }
    have co : Continuous L := continuous_pi fun i => continuous_apply i.val
    obtain ⟨_,⟨x,hx,rfl⟩,h⟩ := finite (ne.image L) (cp.image co) (cv.linear_image L) a
      (by
        intro w hw sw
        obtain ⟨x,hx,ax⟩ := avg s w hw sw
        exact ⟨L x, ⟨x,hx,rfl⟩, ax⟩)
    exact ⟨x,hx,Set.mem_iInter₂.mpr fun i hi => h ⟨i,hi⟩⟩
  obtain ⟨x,hx,h⟩ := cp.inter_iInter_nonempty F
    (fun i => isClosed_le continuous_const (continuous_apply i)) meet
  exact ⟨x,hx,Set.mem_iInter.mp h⟩

#print axioms finite
#print axioms simultaneous

end Joint30
end

open Real
noncomputable section
namespace Finite30

structure Piece where
  len : ℝ
  pos : 0 < len
  cost : ℝ

def disc (p : Piece) := exp (-p.len / 2)
def price (p : Piece) := p.cost / (1 - disc p)
def bill : List Piece → ℝ
  | [] => 0
  | p :: ps => p.cost + disc p * bill ps

lemma disc_lt (p : Piece) : disc p < 1 :=
  exp_lt_one_iff.mpr (by linarith [p.pos])

lemma exchange (p q : Piece) (ps : List Piece) (h : price p ≤ price q) :
    bill (p :: q :: ps) ≤ bill (q :: p :: ps) := by
  have hh := (div_le_div_iff₀ (sub_pos.mpr (disc_lt p)) (sub_pos.mpr (disc_lt q))).mp h
  simp only [bill]
  linarith

def cheaper (p q : Piece) : Prop := price p ≤ price q
instance : DecidableRel cheaper := fun p q => inferInstanceAs (Decidable (price p ≤ price q))
instance : IsTrans Piece cheaper := ⟨fun _ _ _ a b => le_trans a b⟩
instance : Std.Total cheaper := ⟨fun p q => le_total (price p) (price q)⟩

lemma insert (p : Piece) (ps : List Piece) :
    bill (ps.orderedInsert cheaper p) ≤ bill (p :: ps) := by
  induction ps with
  | nil => exact le_rfl
  | cons q qs ih =>
    rw [List.orderedInsert_cons]
    split
    · exact le_rfl
    · next h =>
      refine le_trans ?_ (exchange q p qs (le_of_not_ge h))
      exact add_le_add_right (mul_le_mul_of_nonneg_left ih (exp_pos _).le) _

theorem optimal (ps : List Piece) :
    (ps.insertionSort cheaper).Perm ps ∧ (ps.insertionSort cheaper).Pairwise cheaper ∧
    bill (ps.insertionSort cheaper) ≤ bill ps := by
  refine ⟨List.perm_insertionSort _ _, List.pairwise_insertionSort _ _, ?_⟩
  induction ps with
  | nil => exact le_rfl
  | cons p ps ih =>
    rw [List.insertionSort_cons]
    exact (insert p _).trans (add_le_add_right (mul_le_mul_of_nonneg_left ih (exp_pos _).le) _)

/-- Excess as a difference of a cumulative reading. Per-piece estimates only need
to hold where the piece and its translated suffix fit. -/
def width : List Piece → ℝ
  | [] => 0
  | p :: ps => p.len + width ps

theorem finitebound (F : ℝ → ℝ) (ps : List Piece) (A r R M b : ℝ)
    (bound : ∀ p ∈ ps, ∀ x : ℝ, r - width ps ≤ x - p.len → x ≤ r →
      F x - F (x - p.len) - p.len * A ≤ exp ((x-R)/2) / (M*b^49) * p.cost) :
    F r - F (r - width ps) - width ps * A ≤ exp ((r-R)/2) / (M*b^49) * bill ps := by
  induction ps generalizing r with
  | nil => simp [width,bill]
  | cons p ps ih =>
    have hp : 0 ≤ width ps := by
      clear ih bound
      induction ps with
      | nil => exact le_rfl
      | cons q qs h => exact add_nonneg q.pos.le h
    have first := bound p (by simp) r (by simp only [width]; linarith) le_rfl
    have rest := ih (r - p.len) (by
      intro q hq x hx xr
      exact bound q (by simp [hq]) x (by simp only [width]; linarith) (by linarith [p.pos]))
    rw [show r - p.len - width ps = r - width (p :: ps) by rw [width]; ring,
        show (r - p.len - R)/2 = (r-R)/2 + -p.len/2 by ring, exp_add] at rest
    simp only [width,bill,disc,div_eq_mul_inv] at *
    linarith
#print axioms optimal
#print axioms finitebound
end Finite30
end
namespace Joint30

/-- Cell and test rows form the coordinates. The sum of cell rows is one
on every column, eliminating the usual extra Carathéodory point. -/
theorem sparse {m n : ℕ} {S : Set (Fin (m+n) → ℝ)}
    (L : (Fin (m+n) → ℝ) →ₗ[ℝ] ℝ) (one : ∀ x ∈ S, L x = 1)
    {x : Fin (m+n) → ℝ} (hx : x ∈ convexHull ℝ S) :
    ∃ (ι : Type) (_ : Fintype ι) (z : ι → Fin (m+n) → ℝ) (w : ι → ℝ),
       Set.range z ⊆ S ∧ Fintype.card ι ≤ m+n ∧ (∀ i, 0 < w i) ∧
       ∑ i, w i = 1 ∧ ∑ i, w i • z i = x := by
  obtain ⟨ι,fi,z,w,sub,ai,p,t,e⟩ := eq_pos_convex_span_of_mem_convexHull hx
  refine ⟨ι,fi,z,w,sub,?_,p,t,e⟩
  have li : LinearIndependent ℝ z := by
    apply Fintype.linearIndependent_iff.mpr
    intro c he
    have h1 (i) : L (z i) = 1 := one _ (sub ⟨i,rfl⟩)
    have h0 : ∑ i, c i = 0 := by simpa [map_sum,h1] using congrArg L he
    apply (affineIndependent_iff_of_fintype ℝ z).mp ai c h0
    rw [Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero _ c z h0 0]
    simpa [Finset.weightedVSubOfPoint_apply] using he
  simpa using li.fintype_card_le_finrank
#print axioms sparse
end Joint30
namespace Joint30
/-- Weighted upper comparisons and per-mixture grid matches give a two-sided
guarantee with separate grid, realization and trimming errors. -/
theorem joint {ι : Type} [Nonempty ι] {P C : Set (ι → ℝ)}
    (ne : P.Nonempty) (cp : IsCompact P) (cv : Convex ℝ P)
    (B V e₁ e₂ e₃ : ℝ)
    (upper : ∀ a, (∃ x ∈ C, ∀ i, a ≤ x i) → a ≤ V)
    (approx : ∀ a < V, ∃ x ∈ C, ∀ i, a ≤ x i)
    (dual : ∀ a > B, ∃ (s : Finset ι) (w : s → ℝ), (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧
       ∀ x ∈ C, ∑ i, w i * x i < a)
    (grid : ∀ (s : Finset ι) (w : s → ℝ), (∀ i, 0 ≤ w i) → ∑ i, w i = 1 →
      ∃ x ∈ P, B - e₁ ≤ ∑ i, w i * x i)
    (lift : ∀ x ∈ P, ∃ y ∈ C, ∀ i, x i - e₂ - e₃ ≤ y i) :
    0 ≤ B - V ∧ B - V ≤ e₁ + e₂ + e₃ := by
  constructor
  · by_contra! h
    obtain ⟨a,ha,hv⟩ := exists_between (show B < V by linarith)
    obtain ⟨x,hx,ax⟩ := approx a hv
    obtain ⟨s,w,hw,sw,hh⟩ := dual a ha
    exact (hh x hx).not_ge (calc
      a = ∑ i, w i * a := by rw [← Finset.sum_mul,sw,one_mul]
      _ ≤ _ := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (ax i) (hw i))
  · obtain ⟨x,hx,h⟩ := simultaneous ne cp cv (B - e₁) grid
    obtain ⟨y,hy,xy⟩ := lift x hx
    have hV := upper (B - e₁ - e₂ - e₃) ⟨y,hy,fun i => by linarith [xy i,h i]⟩
    linarith
#print axioms joint
end Joint30


namespace Joint30
/-- A pure policy specifies one legal lift on each grid cell. Passing from
finite tests to a single distribution on pure policies requires no assumed
compactness, even when the index of readings is infinite. -/
theorem policies {ι α : Type} [Finite α] [Nonempty α] (A : α → ι → ℝ) (B : ℝ)
    (test : ∀ (s : Finset ι) (w : s → ℝ), (∀ i, 0 ≤ w i) → ∑ i, w i = 1 →
      ∃ k, B ≤ ∑ i, w i * A k i) :
    ∃ (τ : Type) (_ : Fintype τ) (k : τ → α) (p : τ → ℝ),
      (∀ j, 0 < p j) ∧ ∑ j, p j = 1 ∧ ∀ i, B ≤ ∑ j, p j * A (k j) i := by
  classical
  have ne : (convexHull ℝ (Set.range A)).Nonempty :=
    (Set.range_nonempty A).mono (subset_convexHull ℝ _)
  obtain ⟨x,hx,lower⟩ := simultaneous ne ((Set.finite_range A).isCompact_convexHull ℝ)
    (convex_convexHull ℝ _) B (by
      intro s w pw sw
      obtain ⟨k,hk⟩ := test s w pw sw
      exact ⟨A k, subset_convexHull ℝ _ ⟨k,rfl⟩,hk⟩)
  obtain ⟨τ,ft,z,p,sub,_,pp,ps,e⟩ := eq_pos_convex_span_of_mem_convexHull hx
  choose k hk using (show ∀ j, ∃ k, A k = z j from fun j => sub ⟨j,rfl⟩)
  refine ⟨τ,ft,k,p,pp,ps,fun i => ?_⟩
  simp only [hk]
  rw [← e] at lower
  simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using lower i
#print axioms policies
end Joint30

namespace Joint30
open Set
/-- Normalized columns encode the m cell constraints and n test integrals.
The first map selects the cell rows. The second extracts the test outcomes
(including each test's affine offset distributed over the cell masses). -/
theorem allocation {m n : ℕ} {α : Type} [Finite α]
    (col : α → Fin (m+n) → ℝ)
    (L : (Fin (m+n) → ℝ) →ₗ[ℝ] ℝ) (one : ∀ i, L (col i) = 1)
    (T : (Fin (m+n) → ℝ) →L[ℝ] (Fin m → ℝ))
    (R : (Fin (m+n) → ℝ) →L[ℝ] (Fin n → ℝ))
    (c : Fin m → ℝ) (B : ℝ)
    (feasible : ∃ x ∈ convexHull ℝ (Set.range col), T x = c)
    (test : ∀ w : Fin n → ℝ, (∀ i, 0 ≤ w i) → ∑ i, w i = 1 →
      ∃ x ∈ convexHull ℝ (Set.range col), T x = c ∧ B ≤ ∑ i, w i * R x i) :
    ∃ (τ : Type) (_ : Fintype τ) (k : τ → α) (p : τ → ℝ),
       Fintype.card τ ≤ m+n ∧ (∀ j, 0 < p j) ∧ ∑ j, p j = 1 ∧
       T (∑ j, p j • col (k j)) = c ∧ ∀ i, B ≤ R (∑ j, p j • col (k j)) i := by
  classical
  let S := convexHull ℝ (Set.range col) ∩ T ⁻¹' {c}
  have compact : IsCompact S := ((Set.finite_range col).isCompact_convexHull ℝ).inter_right
    (isClosed_singleton.preimage T.continuous)
  have convex : Convex ℝ S := (convex_convexHull ℝ _).inter
    ((convex_singleton c).linear_preimage T.toLinearMap)
  obtain ⟨x,hx,cx⟩ := feasible
  have ne : S.Nonempty := ⟨x,hx,cx⟩
  obtain ⟨_,⟨y,hy,rfl⟩,low⟩ := finite (ne.image R) (compact.image R.continuous)
    (convex.linear_image R.toLinearMap) B (by
      intro w pw sw
      obtain ⟨z,hz,tz,bz⟩ := test w pw sw
      exact ⟨R z,⟨z,⟨hz,tz⟩,rfl⟩,bz⟩)
  obtain ⟨τ,ft,z,w,s,hcard,pos,unit,total⟩ := sparse (S := Set.range col) L
    (by rintro _ ⟨i,rfl⟩; exact one i) hy.1
  choose k hk using (show ∀ j, ∃ k, col k = z j from fun j => s ⟨j,rfl⟩)
  refine ⟨τ,ft,k,w,hcard,pos,unit,?_⟩
  simp only [hk,total]
  exact ⟨hy.2,low⟩
#print axioms allocation
end Joint30
namespace Joint30
/-- A prime address block, indexed by all lifted grid cells in slab order.
Both realizations have identical total masses on each cell. The only costs
come from cells cut by either of the two endpoints. -/
theorem twoEnds {α : Type} [LinearOrder α] [Fintype α] (s : ℝ) (hs : 0 ≤ s)
    (a b : α) (f g : α → ℝ)
    (cap : ∀ i, f i ≤ s) (pos : ∀ i, 0 ≤ g i)
    (outside : ∀ i, i < a ∨ b < i → f i = 0)
    (inside : ∀ i, a < i → i < b → f i = g i) :
    ∑ i, f i ≤ ∑ i, g i + 2*s := by
  classical
  let t : Finset α := {a,b}
  have count : t.card ≤ 2 := by
    by_cases e : a = b
    · simp [t,e]
    · simp [t,e]
  have bound : ∑ i ∈ t, (f i - g i) ≤ 2*s := by
    calc
      _ ≤ ∑ _i ∈ t, s := Finset.sum_le_sum fun i _ => by linarith [cap i,pos i]
      _ = (t.card : ℝ)*s := by rw [Finset.sum_const,nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast count) hs
  have rem : ∑ i ∈ (Finset.univ \ t), (f i - g i) ≤ 0 := by
    apply Finset.sum_nonpos
    intro i hi
    have ne := (Finset.mem_sdiff.mp hi).2
    simp only [t,Finset.mem_insert,Finset.mem_singleton,not_or] at ne
    rcases lt_or_gt_of_ne ne.1 with l|l
    · rw [outside i (Or.inl l)]; linarith [pos i]
    rcases lt_or_gt_of_ne ne.2 with r|r
    · rw [inside i l r,sub_self]
    rw [outside i (Or.inr r)]; linarith [pos i]
  have h := add_le_add rem bound
  rw [Finset.sum_sdiff (Finset.subset_univ t),Finset.sum_sub_distrib] at h
  linarith

#print axioms twoEnds
end Joint30

namespace Joint30
/-- Each prime loses at most h and at most the total removed log length.
The core may retain different fractions of different prime segments. -/
theorem trim {α : Type} [Fintype α]
    (w full kept : α → ℝ) (h b N M : ℝ) (pw : ∀ p, 0 ≤ w p)
    (sub : ∀ p, kept p ≤ full p)
    (width : ∀ p, full p - kept p ≤ h)
    (cost : ∀ p, full p - kept p ≤ 4*b*N/M^100) :
    0 ≤ (∑ p, w p * full p) - ∑ p, w p * kept p ∧
    (∑ p, w p * full p) - ∑ p, w p * kept p ≤
       (∑ p, w p) * min h (4*b*N/M^100) := by
  rw [← Finset.sum_sub_distrib, Finset.sum_mul]
  constructor
  · exact Finset.sum_nonneg fun p _ => sub_nonneg.mpr (mul_le_mul_of_nonneg_left (sub p) (pw p))
  · exact Finset.sum_le_sum fun p _ => by
      rw [← mul_sub]
      exact mul_le_mul_of_nonneg_left (le_min (width p) (cost p)) (pw p)

/-- The same band attains a score on every test after trimming, with the
exact finite-family coefficient and the same denominator lower bound. -/
theorem trimmed_level {ι : Type} (m n : ℕ) (M b W g B : ℝ)
    (mp : 0 < M) (bp : 0 < b) (wp : 0 ≤ W) (gp : 0 < g)
    (h d t full kept : ι → ℝ) (hp : ∀ i, 0 < h i) (dp : ∀ i, 0 < d i)
    (den : ∀ i, g ≤ h i * d i)
    (score : ∀ i, B ≤ (full i / h i - t i) / d i)
    (loss : ∀ i, full i - kept i ≤ W * min (h i) (4*b*((m:ℝ)+n)/M^100)) :
    ∀ i, B - 4*b*((m:ℝ)+n)*W/(g*M^100) ≤ (kept i/h i-t i)/d i := by
  intro i
  let c := 4*b*((m:ℝ)+n)/M^100
  have cp : 0 ≤ c := by unfold c; positivity
  have diff : (full i / h i - t i) / d i - (kept i/h i-t i)/d i ≤
      4*b*((m:ℝ)+n)*W/(g*M^100) := by
    calc
      _ = (full i - kept i) / (h i*d i) := by
        have a := hp i; have b₀ := dp i; field_simp <;> ring 
      _ ≤ W*c/(h i*d i) := div_le_div_of_nonneg_right
        ((loss i).trans (mul_le_mul_of_nonneg_left (min_le_right _ _) wp))
        (mul_pos (hp i) (dp i)).le
      _ ≤ W*c/g := div_le_div_of_nonneg_left (mul_nonneg wp cp) gp (den i)
      _ = _ := by unfold c; field_simp <;> ring
  linarith only [score i,diff]

#print axioms trim
#print axioms trimmed_level
end Joint30


namespace Joint30
theorem fractions {m n : ℕ} {κ : Fin m → Type}
    [∀ i, Finite (κ i)] [∀ i, Nonempty (κ i)]
    (c : Fin m → ℝ) (pos : ∀ i, 0 < c i) (total : ∑ i, c i = 1)
    (A : ∀ i, κ i → Fin n → ℝ) (B : ℝ)
    (test : ∀ w : Fin n → ℝ, (∀ i, 0 ≤ w i) → ∑ i, w i = 1 →
      ∃ k : ∀ i, κ i, B ≤ ∑ j, w j * ∑ i, c i * A i (k i) j) :
    ∃ (τ : Type) (_ : Fintype τ) (a : τ → Fin m) (k : ∀ j, κ (a j)) (p : τ → ℝ),
       Fintype.card τ ≤ m+n ∧ (∀ j, 0 < p j) ∧
       (∀ i, ∑ j, (if a j = i then p j else 0) = c i) ∧
       ∀ i, B ≤ ∑ j, p j * A (a j) (k j) i := by
  classical
  let col := fun z : Sigma κ => Fin.append (fun i => if z.1 = i then (1:ℝ) else 0) (A z.1 z.2)
  let T : (Fin (m+n) → ℝ) →L[ℝ] (Fin m → ℝ) :=
    ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (Fin.castAdd n i)
  let R : (Fin (m+n) → ℝ) →L[ℝ] (Fin n → ℝ) :=
    ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (Fin.natAdd m i)
  let L : (Fin (m+n) → ℝ) →ₗ[ℝ] ℝ := ∑ i : Fin m, LinearMap.proj (Fin.castAdd n i)
  have one (z) : L (col z) = 1 := by simp [L,col,LinearMap.sum_apply]
  let x := fun k : ∀ i, κ i => ∑ i, c i • col ⟨i,k i⟩
  have good (k) : x k ∈ convexHull ℝ (Set.range col) ∧ T (x k) = c := by
    constructor
    · apply (convex_convexHull ℝ _).sum_mem (fun i _ => (pos i).le) total
      exact fun i _ => subset_convexHull ℝ _ ⟨⟨i,k i⟩,rfl⟩
    · ext i
      change x k (Fin.castAdd n i) = _
      simp [x,col,Finset.sum_apply,mul_ite]
  obtain ⟨τ,ft,z,p,card,pp,_,mass,low⟩ := allocation col L one T R c B
    ⟨_,good (fun _ => Classical.arbitrary _)⟩ (by
      intro w hw sw
      obtain ⟨k,h⟩ := test w hw sw
      refine ⟨_,(good k).1,(good k).2,?_⟩
      have eq (j) : R (x k) j = ∑ i, c i * A i (k i) j := by
        change x k (Fin.natAdd m j) = _
        simp [x,col,Finset.sum_apply]
      simp only [eq]; exact h)
  refine ⟨τ,ft,fun j => (z j).1,fun j => (z j).2,p,card,pp,?_,?_⟩
  · intro i
    have h := congrFun mass i
    change (∑ j, p j • col (z j)) (Fin.castAdd n i) = c i at h
    simpa [Finset.sum_apply,col,mul_ite] using h
  · intro i
    have h := low i
    change B ≤ (∑ j, p j • col (z j)) (Fin.natAdd m i) at h
    simpa [Finset.sum_apply,col] using h
#print axioms fractions
end Joint30



namespace Joint30
theorem division {m : ℕ} {τ : Type} [Fintype τ]
    (a : τ → Fin m) (p : τ → ℝ) (pos : ∀ j, 0 < p j)
    (Q : ℝ) (qp : 0 < Q)
    (c : ℕ → ℝ) (start : c 0 = 0) (finish : c m = Q)
    (mass : ∀ i : Fin m, ∑ j, (if a j = i then p j else 0) = (c (i.val+1)-c i)/Q) :
    ∃ (e : Fin (Fintype.card τ) ≃ τ) (t : ℕ → ℝ),
      t 0 = 0 ∧ t (Fintype.card τ) = Q ∧
      (∀ i j, i < j → j ≤ Fintype.card τ → t i < t j) ∧
      ∀ j : Fin (Fintype.card τ), t (j.val+1)-t j = p (e j)*Q ∧
        c (a (e j)) ≤ t j ∧ t (j.val+1) ≤ c ((a (e j)).val+1) := by
  classical
  let N := Fintype.card τ
  let e₀ := (Fintype.equivFin τ).symm
  let e := (Tuple.sort (a ∘ e₀)).trans e₀
  have mono : Monotone (a ∘ e) := Tuple.monotone_sort (a ∘ e₀)
  let w := fun i : Fin N => p (e i)*Q
  have wp (i) : 0 < w i := mul_pos (pos _) qp
  let t := fun k : ℕ => ∑ i : Fin N, if i.val < k then w i else 0
  have step (k : Fin N) : t (k.val+1)-t k = w k := by
    unfold t
    rw [← Finset.sum_sub_distrib,Finset.sum_eq_single k]
    · simp
    · intro b _ h
      have ne : b.val ≠ k.val := fun e => h (Fin.ext e)
      by_cases lt : b.val < k.val
      · simp [lt,show b.val < k.val+1 by omega]
      · simp [lt,show ¬b.val < k.val+1 by omega]
    · simp
  have beforeCut (k : ℕ) (hk : k ≤ m) :
      (∑ i : Fin N, if (a (e i)).val < k then w i else 0) = c k := by
    induction k with
    | zero => simp [start]
    | succ k ih =>
      let z : Fin m := ⟨k,hk⟩
      have eq : (∑ i : Fin N, if a (e i) = z then w i else 0) = c (k+1)-c k := by
        have h := (e.sum_comp (fun j => if a j = z then p j else 0)).trans (mass z)
        have H := (eq_div_iff qp.ne').mp h
        simpa [Finset.sum_mul,ite_mul,w,z] using H
      conv_rhs => rw [← sub_add_cancel (c (k+1)) (c k)]
      rw [← eq,← ih (by omega),← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      by_cases h : a (e i) = z
      · simp [h,z]
      · have ne : (a (e i)).val ≠ k := fun t => h (Fin.ext t)
        simp [h,show ((a (e i)).val < k+1) ↔ (a (e i)).val < k by omega]
  refine ⟨e,t,by simp [t],?_,?_,?_⟩
  · have H := beforeCut m le_rfl
    simpa [t,N,finish] using H
  · intro i j h hj
    have le : t (i+1) ≤ t j := by
      apply Finset.sum_le_sum
      intro b _
      by_cases u : b.val < i+1
      · simp [u,show b.val < j by omega]
      · simp [u]; split <;> first | exact (wp b).le | exact le_rfl
    exact lt_of_lt_of_le (sub_pos.mp ((wp ⟨i,by omega⟩).trans_eq (step ⟨i,by omega⟩).symm)) le
  · intro j
    refine ⟨step j,?_,?_⟩
    · rw [← beforeCut _ (a (e j)).isLt.le]
      apply Finset.sum_le_sum
      intro i _
      by_cases ij : i.val < j.val
      · simp [ij]; split <;> first | exact (wp i).le | exact le_rfl
      · have h : ¬(a (e i)).val < (a (e j)).val := not_lt.mpr (mono (show j ≤ i from le_of_not_gt ij))
        simp [h,ij]
    · rw [← beforeCut _ (a (e j)).isLt]
      apply Finset.sum_le_sum
      intro i _
      by_cases ij : i.val < j.val+1
      · have h : (a (e i)).val < (a (e j)).val+1 := Nat.lt_succ_of_le (mono (show i ≤ j from Nat.le_of_lt_succ ij))
        simp [ij,h]
      · simp [ij]; split <;> first | exact (wp i).le | exact le_rfl
#print axioms division
end Joint30



namespace Joint30
theorem mesh {m n : ℕ} {κ : Fin m → Type}
    [∀ i, Finite (κ i)] [∀ i, Nonempty (κ i)]
    (Q : ℝ) (qp : 0 < Q)
    (c : ℕ → ℝ) (start : c 0 = 0) (finish : c m = Q)
    (inc : ∀ i : Fin m, c i < c (i.val+1))
    (total : ∑ i : Fin m, (c (i.val+1)-c i) = Q)
    (A : ∀ i, κ i → Fin n → ℝ) (B : ℝ)
    (test : ∀ w : Fin n → ℝ, (∀ i, 0 ≤ w i) → ∑ i, w i = 1 →
      ∃ k : ∀ i, κ i, B ≤ ∑ j, w j * ∑ i : Fin m, (c (i.val+1)-c i) * A i (k i) j) :
    ∃ (N : ℕ) (a : Fin N → Fin m) (k : ∀ j, κ (a j)) (t : ℕ → ℝ),
      N ≤ m+n ∧ t 0 = 0 ∧ t N = Q ∧
      (∀ i j, i < j → j ≤ N → t i < t j) ∧
      (∀ j : Fin N, c (a j) ≤ t j ∧ t (j.val+1) ≤ c ((a j).val+1)) ∧
      ∀ i, B ≤ ∑ j : Fin N, (t (j.val+1)-t j)*A (a j) (k j) i := by
  let d := fun i : Fin m => (c (i.val+1)-c i)/Q
  have unit : ∑ i, d i = 1 := by
    unfold d
    simp only [div_eq_mul_inv]
    rw [← Finset.sum_mul,total,mul_inv_cancel₀ qp.ne']
  obtain ⟨τ,ft,a,k,p,card,pos,mass,low⟩ := fractions d
    (fun i => div_pos (sub_pos.mpr (inc i)) qp) unit (κ := κ)
    (fun i h j => Q * A i h j) B (by
      intro w pw sw
      obtain ⟨k,h⟩ := test w pw sw
      refine ⟨k,?_⟩
      simp only [d,← mul_assoc,div_mul_cancel₀ _ qp.ne']
      exact h)
  obtain ⟨e,t,zero,last,mono,cells⟩ := division a p pos Q qp c start finish mass
  refine ⟨Fintype.card τ,a ∘ e,fun j => k (e j),t,card,zero,last,mono,fun j => (cells j).2,?_⟩
  intro i
  refine (low i).trans_eq ?_
  rw [← e.sum_comp (fun j => p j * (Q * A (a j) (k j) i))]
  apply Finset.sum_congr rfl
  intro j _
  simp only [(cells j).1,mul_assoc,Function.comp_apply]
#print axioms mesh
end Joint30


