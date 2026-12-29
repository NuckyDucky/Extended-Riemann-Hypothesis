import Mathlib.Tactic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Data.Fintype.Prod
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/- The distinguished vertex is none. Independent unoriented weights and
outgoing masses are indexed by the nonstar pairs and two copies of the leaves. -/
noncomputable section
namespace FieldTarget.EllipseFlows29
variable {V : Type*} [LinearOrder V] [Fintype V]

abbrev Pairs (V : Type*) [LinearOrder V] := {p : V × V // p.1 < p.2}
abbrev Weight (V : Type*) (R : Type*) := Option V → Option V → R

def inside {R : Type*} [AddCommGroup R] (z : Pairs V → R) (i j : V) : R :=
  if h : i < j then z ⟨(i,j),h⟩ else if h : j < i then -z ⟨(j,i),h⟩ else 0

def extend {R : Type*} [AddCommGroup R] (z : Pairs V → R) : Weight V R
  | some i, some j => inside z i j
  | some i, none => -∑ j, inside z i j
  | none, some i => ∑ j, inside z i j
  | none, none => 0

theorem inside_skew {R : Type*} [AddCommGroup R] (z : Pairs V → R) (i j : V) :
    inside z i j = -inside z j i := by
  rcases lt_trichotomy i j with h|rfl|h
  · simp [inside,h,h.not_gt]
  · simp [inside]
  · simp [inside,h,h.not_gt]

theorem total_zero {R : Type*} [AddCommGroup R] (f : V → V → R)
    (hs : ∀ i j, f i j = -f j i) (hd : ∀ i, f i i = 0) :
    ∑ i, ∑ j, f i j = 0 := by
  let g : V → V → R := fun i j => if i < j then f i j else 0
  have e (i j : V) : f i j = g i j - g j i := by
    rcases lt_trichotomy i j with h|rfl|h
    · simp [g,h,h.not_gt]
    · simp [g,hd]
    · simpa [g,h,h.not_gt] using hs i j
  have b : (∑ i, ∑ j, g i j) = ∑ i, ∑ j, g j i := Finset.sum_comm
  calc
    _ = ∑ i, ∑ j, (g i j - g j i) := by
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => e i j
    _ = 0 := by simp only [Finset.sum_sub_distrib,sub_eq_zero]; exact b

def Circulation {R : Type*} [AddCommGroup R] (w : Weight V R) :=
  (∀ i, w i i = 0) ∧ (∀ i j, w i j = -w j i) ∧ (∀ i, ∑ j, w i j = 0)

theorem extend_circulation {R : Type*} [AddCommGroup R] (z : Pairs V → R) :
    Circulation (extend z) := by
  refine ⟨?_,?_,?_⟩
  · rintro (_ | i) <;> simp [extend,inside]
  · rintro (_ | i) (_ | j) <;> simp [extend]
    exact inside_skew z i j
  · rintro (_ | i)
    · simp only [Fintype.sum_option,extend,zero_add]
      exact total_zero _ (inside_skew z) (by simp [inside])
    · simp [Fintype.sum_option,extend]

/-- The coordinate of a triangle is the directed weight on its unique
edge away from the distinguished vertex. This works integrally. -/
theorem free_triangles {R : Type*} [AddCommGroup R] (w : Weight V R) :
    Circulation w ↔ ∃! z : Pairs V → R, extend z = w := by
  constructor
  · rintro ⟨hd,hs,hr⟩
    let z : Pairs V → R := fun p => w (some p.val.1) (some p.val.2)
    have he (i j : V) : inside z i j = w (some i) (some j) := by
      rcases lt_trichotomy i j with h|rfl|h
      · simp [inside,z,h]
      · simp [inside,hd]
      · simp [inside,z,h,h.not_gt]
        exact (hs _ _).symm
    have star (i : V) : w (some i) none = -∑ j, inside z i j := by
      simp_rw [he]
      exact eq_neg_of_add_eq_zero_left (by simpa [Fintype.sum_option] using hr (some i))
    refine ⟨z,?_,?_⟩
    · funext i j
      cases i <;> cases j
      · exact (hd none).symm
      · rw [hs none,star,neg_neg]
        rfl
      · exact (star _).symm
      · exact he _ _
    · intro z' he'
      funext p
      obtain ⟨⟨i,j⟩,h⟩ := p
      have ht := congrFun (congrFun he' (some i)) (some j)
      simpa [extend,inside,h] using ht
  · rintro ⟨z,rfl,_⟩
    exact extend_circulation z

#print axioms free_triangles

def clean (w : Weight V ℝ) : Weight V ℝ := fun i j => if i = j then 0 else w i j

abbrev Params (V : Type*) [LinearOrder V] := (Option V → ℝ) × (Pairs V → ℝ)

def fill (t : Params V) : Weight V ℝ :=
  fun i j => if i = j then t.1 i else extend t.2 i j

theorem extend_add (z t : Pairs V → ℝ) (x y : Option V) :
    extend (z+t) x y = extend z x y + extend t x y := by
  have h (i j : V) : inside (z+t) i j = inside z i j + inside t i j := by
    unfold inside
    split_ifs <;> simp [add_comm]
  cases x <;> cases y <;> simp [extend,h,Finset.sum_add_distrib,add_comm]

theorem extend_smul (a : ℝ) (z : Pairs V → ℝ) (x y : Option V) :
    extend (a • z) x y = a * extend z x y := by
  have h (i j : V) : inside (a • z) i j = a * inside z i j := by
    unfold inside
    split_ifs <;> simp
  cases x <;> cases y <;> simp [extend,h,Finset.mul_sum]

def filling : Params V →ₗ[ℝ] Weight V ℝ where
  toFun := fill
  map_add' a b := by
    funext i j
    by_cases e : i = j <;> simp [fill,e,extend_add]
  map_smul' c a := by
    funext i j
    by_cases e : i = j <;> simp [fill,e,extend_smul]

theorem clean_fill (t : Params V) : clean (fill t) = extend t.2 := by
  funext i j
  by_cases h : i = j
  · subst j
    simp [clean,(extend_circulation t.2).1]
  simp [clean,fill,h]

theorem filling_injective : Function.Injective (filling (V := V)) := by
  intro s t h
  change fill s = fill t at h
  apply Prod.ext
  · funext i
    simpa [fill] using congrFun (congrFun h i) i
  · have e := congrArg clean h
    rw [clean_fill,clean_fill] at e
    exact ((free_triangles _).mp (extend_circulation t.2)).unique e rfl

theorem filling_range (w : Weight V ℝ) :
    w ∈ LinearMap.range filling ↔ Circulation (clean w) := by
  constructor
  · rintro ⟨t,rfl⟩
    change Circulation (clean (fill t))
    rw [clean_fill]
    exact extend_circulation t.2
  · intro h
    obtain ⟨z,hz,_⟩ := (free_triangles _).mp h
    refine ⟨(fun i => w i i,z),?_⟩
    change fill (fun i => w i i,z) = w
    funext i j
    by_cases e : i = j <;> simp [fill,e,hz,clean]

theorem pair_card : Fintype.card (Pairs V) = (Fintype.card V).choose 2 := by
  rw [Fintype.card_subtype]
  exact Fintype.card_product_filter_lt

theorem total_card (n : ℕ) :
    (n+1)*(n+1) = (n+1).choose 2 + n + (n+1+n.choose 2) := by
  have e : 2 * n.choose 2 + n = n * n := by
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [Nat.choose_succ_succ,Nat.choose_one_right]
      nlinarith
  rw [Nat.choose_succ_succ,Nat.choose_one_right]
  nlinarith

theorem rank {E : Type*} [AddCommGroup E] [Module ℝ E]
    (T : Weight V ℝ →ₗ[ℝ] E)
    (h : ∀ w, T w = 0 ↔ Circulation (clean w)) :
    Module.finrank ℝ (LinearMap.range T) =
      (Fintype.card V + 1).choose 2 + Fintype.card V := by
  have hk : LinearMap.ker T = LinearMap.range filling := by
    ext w
    exact (h w).trans (filling_range w).symm
  have he := T.finrank_range_add_finrank_ker
  rw [hk,LinearMap.finrank_range_of_inj filling_injective,Module.finrank_prod,
    Module.finrank_pi,Module.finrank_pi,pair_card,Fintype.card_option,
    Module.finrank_pi_fintype] at he
  simp only [Module.finrank_pi,Finset.sum_const,Finset.card_univ,Fintype.card_option,
    smul_eq_mul] at he
  rw [total_card] at he
  exact Nat.add_right_cancel he

#print axioms rank
end FieldTarget.EllipseFlows29
