import OrbLowerPrice

/-! ## Charge only the sensors still active at the current level -/
noncomputable section
namespace OrbArithmetic.Level
open OAI.NumberTheory.ExtendedRiemannHypothesis
open NumberField OAI.NumberTheory.Transcendence Tensor Arith Primes Filter Set
open Activation Activation.Gain
open scoped Topology
set_option linter.concreteInstances false
set_option maxRecDepth 5000
set_option maxHeartbeats 950000

variable {K L : Type} [Field K] [NumberField K]
variable {V : View Plane L} {S T : Sensors (𝓞 K) L}
variable {peak goal ε : ℝ} {d u : T.I → ℝ}

variable [Sensors.Law] [Finite L] [Nonempty L] {A : Type} [Field A] [IsAlgClosed A]
    {H : ColdPrice A} {i : K →+* A} {U h r x y : ℝ} {p : T.I → ℝ}

open scoped Classical

omit [Sensors.Law] [Finite L] [Nonempty L] in
lemma window_at {w : Tent} {a b v : ℝ} (hw : w.Window a b v)
    (hv : v ≤ peak) (hx : 0 ≤ x) : (w.lower x).Window a b peak := by
  refine ⟨hw.pos,hw.lt,?_,?_,?_,?_⟩
  · rw [Tent.f_lower,max_eq_left hx]
    linarith only [hx,hw.f_neg]
  · rw [Tent.f_lower,Tent.g_lower]
    exact sub_lt_sub_right hw.f_lt _
  · rw [Tent.g_lower,max_eq_left hx]
    linarith only [hx,hw.g_neg]
  · intro t
    rw [Tent.W_lower,max_eq_left hx]
    linarith only [hx,hv,hw.bound t]

omit [Sensors.Law] [Finite L] [Nonempty L] in
lemma gains_at {w : Tent} {a b c : ℝ} {z : L → 𝓞 K}
    (hg : Gains S V z w a b c) (hx : 0 ≤ x) : Gains S V z (w.lower x) a b c := by
  obtain ⟨ρ,hρ,δ,hδ,hg⟩ := hg
  refine ⟨ρ,hρ,δ,hδ,?_⟩
  intro t ht
  obtain ⟨D,m,h,c⟩ := hg t ht
  refine ⟨D,m,h,fun v hv => ⟨(c v hv).1,?_⟩⟩
  apply Bose.VTag.mono (c v hv).2
  intro f hf P hP hnear
  rw [Tent.W_lower,max_eq_left hx]
  exact le_trans (add_le_add (sub_le_self _ hx) le_rfl) (hf P hP hnear)

def subfamily (T : Sensors (𝓞 K) L) (D : Finset T.I) (x : ℝ) : Sensors (𝓞 K) L where
  I := ↥D
  z j := T.z j.val
  tent j := (T.tent j.val).lower x

def level (S T : Sensors (𝓞 K) L) (V : View Plane L) (H : ColdPrice A)
    (i : K →+* A) (x : ℝ) := (S ++ T.lower (fun _ => x)).bar V (H.global i)

omit [IsAlgClosed A] [NumberField K] in
lemma covered (D : Finset T.I) (hx : 0 ≤ x)
    (bound : ∀ j, ∀ s, (T.tent j).W s < p j)
    (gone : ∀ j ∉ D, p j ≤ x) :
    level S T V H i x ≤ (S ++ subfamily T D x).bar V (H.global i) := by
  apply S.bar_append_mono
  intro j
  by_cases hj : j ∈ D
  · exact .inr ⟨_,(subfamily T D x).has ⟨j,hj⟩,fun _ => le_max_left ..⟩
  · refine .inl fun t => ?_
    change ((T.tent j).lower x).W t ≤ 0
    rw [Tent.W_lower,max_eq_left hx]
    exact sub_nonpos.mpr ((bound j t).le.trans (gone j hj))

omit [IsAlgClosed A] [NumberField K] in
lemma shifted (D : Finset T.I) (hx : 0 ≤ x) (hy : x ≤ y) :
    (S ++ (subfamily T D x).lower (fun _ => y-x)).bar V (H.global i) ≤
      level S T V H i y := by
  apply S.bar_append_mono
  intro j
  refine .inr ⟨_,(T.lower (fun _ => y)).has j.val,fun t => le_max_of_le_left ?_⟩
  change (((T.tent j.val).lower x).lower (y-x)).W t ≤ ((T.tent j.val).lower y).W t
  simp only [Tent.W_lower,max_eq_left hx,max_eq_left (hx.trans hy),
    max_eq_left (sub_nonneg.mpr hy)]
  linarith

theorem active_price (heat : Thermal) (hPF : H.ProductFormulaAt i)
    (old : S.Charged V (H.global i) U) (hU : 0 ≤ U) (hh : 0 ≤ h)
    (hr : 1 ≤ r) (hp : 0 < peak)
    (hw : ∀ j l, WidthLE (T.z j l) h)
    (window : ∀ j, (T.tent j).Window (d j) (u j) (p j))
    (gain : ∀ j, Gains S V (T.z j) (T.tent j) (d j) (u j) (h+r))
    (top : ∀ j, p j ≤ peak)
    (D : Finset T.I) (hx : 0 ≤ x) (hy : x ≤ y) (gone : ∀ j ∉ D, p j ≤ x) :
    level S T V H i x - level S T V H i y ≤
      (y-x)*(U+4*Real.exp (-(r-1))*∑ j ∈ D, 1/d j) := by
  have hc := lower_price (T := subfamily T D x) (d := fun j => d j.val)
    (u := fun j => u j.val) heat hPF old hU hh hr hp (sub_nonneg.mpr hy)
    (fun j => hw j.val) (fun j => window_at (window j.val) (top j.val) hx)
    (fun j => gains_at (gain j.val) hx)
  refine (sub_le_sub (covered D hx (fun j => (window j).bound) gone) (shifted D hx hy)).trans ?_
  rw [← D.sum_attach (fun j => 1/d j)]
  exact hc

#print axioms active_price
end OrbArithmetic.Level
