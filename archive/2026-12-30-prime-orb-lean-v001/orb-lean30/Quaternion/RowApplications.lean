import RowTransfer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import SieveExtra
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FunProp
section
open Finset Real Filter Topology OrbWeights30 OrbRows30 OrbQuad30 OrbGroup30
noncomputable section
namespace OrbFar30

variable {ι κ : Type*} [DecidableEq ι]

/-- The two types of observation may use disjoint tags in ι. A sampled
observation has its own weight, recovered by sums over the full grid. -/
structure Family (ι κ : Type*) [DecidableEq ι] where
  w : ι → ℝ
  z : ι → ℝ
  D : ℕ → Finset ι
  C : ℕ → Finset ι
  nodes : ℕ → Finset ι
  φ : ℕ → ι → ι → ℝ
  edges : ℕ → Finset κ
  mesh : ∀ j, Mesh (D j) (nodes j) (φ j) (edges j)
  transfer : ∀ j, ∀ f : ℝ → ℝ, (∑ i ∈ C j, w i*f (z i)) =
    ∑ i ∈ nodes j, weights (D j) w (φ j) i * f (z i)
  positive : ∀ i, 0 < w i
  hm : ∀ j, 0 < mass (D j) w
  B : ℕ → ℝ
  τ : ℕ → ℝ
  m : ℕ → ℝ
  R : ℝ
  L : ℝ
  hb : ∀ j, 0 < B j
  ht : ∀ j, 0 < τ j
  he : ∀ j, OrbMean30.Quad.energy (D j) w
    (fun i => z i-interp (nodes j) (φ j) z i) ≤ L*B j
  hc : ∀ j, mass (D j) w * τ j ^ 2 ≤ L*B j
  hl : 0 ≤ L
  hr : 1 ≤ R
  hmin : ∀ j, 0 < m j
  hratio : ∀ j, ∀ i ∈ D j, m j ≤ w i ∧ w i ≤ R*m j

def Bound (B f : ℕ → ℝ) := ∃ k : ℝ, 0 < k ∧ ∀ j, f j ≤ k*B j
def SomeLater (F : Family ι κ) := ∃ k : ℝ, 0 < k ∧ ∀ j, ∃ i, j+2 ≤ i ∧
    T F.w F.z (F.C j) (F.D i) (F.τ j) ≤ k*F.B j
def EveryLater (F : Family ι κ) := ∃ k : ℝ, 0 < k ∧ ∀ j i, j+2 ≤ i →
    T F.w F.z (F.C j) (F.D i) (F.τ j) ≤ k*F.B j

variable (F : Family ι κ)
theorem same_mass (j : ℕ) : mass (F.C j) F.w = mass (F.D j) F.w := by
  have hh := F.transfer j (fun _ => 1)
  simp only [mul_one] at hh
  exact hh.trans (restore _ _ _ _ (F.mesh j))

theorem sample_pos (j : ℕ) : 0 < mass (F.C j) F.w := by rw [same_mass]; exact F.hm j

theorem elementary {u v e : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (he : 0 ≤ e)
    (hh : |√u-√v| ≤ √e) : u ≤ 2*v+2*e ∧ v ≤ 2*u+2*e := by
  have hs := pow_le_pow_left₀ (abs_nonneg _) hh 2
  rw [sq_abs,Real.sq_sqrt he] at hs
  constructor <;> nlinarith [Real.sq_sqrt hu,Real.sq_sqrt hv,
    sq_nonneg (√u-2*√v),sq_nonneg (√v-2*√u)]

theorem compare (j : ℕ) (t : ℝ) :
    loss (F.D j) F.w F.z t ≤ 2*loss (F.C j) F.w F.z t+2*F.L*F.B j ∧
    loss (F.C j) F.w F.z t ≤ 6*F.R*(loss (F.D j) F.w F.z t+F.L*F.B j) := by
  have hw := fun i => (F.positive i).le
  have h := OrbQuad30.quadrature _ _ _ F.z _ (F.mesh j) hw (F.hmin j) F.hr (F.hratio j) t
  dsimp only at h
  have eq : loss (F.C j) F.w F.z t =
      loss (F.nodes j) (weights (F.D j) F.w (F.φ j)) F.z t := F.transfer j (fun x => (x-t)^2)
  rw [← eq] at h
  have hh := elementary (nonneg _ _ hw _ _) (nonneg _ _ hw _ _)
    (by exact sum_nonneg fun i _ => mul_nonneg (hw i) (sq_nonneg _)) h.2.2
  constructor
  · linarith only [h.1,hh.1,F.he j]
  · refine h.2.1.trans ?_
    have hR : 0 ≤ F.R := by linarith [F.hr]
    linarith only [mul_le_mul_of_nonneg_left hh.2 hR,mul_le_mul_of_nonneg_left (F.he j) hR]

theorem mesh_iff :
    Bound F.B (fun j => V F.w F.z (F.D j)) ↔ Bound F.B (fun j => V F.w F.z (F.C j)) := by
  have hR : 0 < F.R := by linarith [F.hr]
  have hL := F.hl
  constructor
  · rintro ⟨k,hk,h⟩
    refine ⟨6*F.R*(k+F.L),by positivity,fun j => ?_⟩
    refine (minimal _ _ _ (sample_pos F j) (fit (F.D j) F.w F.z)).trans
      ((compare F j _).2.trans ?_)
    have hv : loss (F.D j) F.w F.z (fit (F.D j) F.w F.z) ≤ k*F.B j := h j
    linarith only [mul_le_mul_of_nonneg_left hv hR.le]
  · rintro ⟨k,hk,h⟩
    refine ⟨2*k+2*F.L,by positivity,fun j => ?_⟩
    refine (minimal _ _ _ (F.hm j) (fit (F.C j) F.w F.z)).trans ((compare F j _).1.trans ?_)
    have hv : loss (F.C j) F.w F.z (fit (F.C j) F.w F.z) ≤ k*F.B j := h j
    linarith

theorem local_iff :
    Bound F.B (fun j => V F.w F.z (F.C j)) ↔
    Bound F.B (fun j => T F.w F.z (F.C j) (F.C j) (F.τ j)) := by
  have hL := F.hl
  constructor
  · rintro ⟨k,hk,h⟩
    refine ⟨2*k,by positivity,fun j => ?_⟩
    exact (self_bound _ _ _ (F.ht j) F.positive (sample_pos F j)).2.trans (by linarith [h j])
  · rintro ⟨k,hk,h⟩
    refine ⟨9/8*k+F.L,by positivity,fun j => ?_⟩
    have hn := F.hc j
    rw [← same_mass F j] at hn
    exact (self_bound _ _ _ (F.ht j) F.positive (sample_pos F j)).1.trans (by linarith [h j])

theorem from_later (h : SomeLater F) :
    Bound F.B (fun j => V F.w F.z (F.C j)) := by
  obtain ⟨k,hk,h⟩ := h
  have hL := F.hl
  refine ⟨9/8*k+F.L,by positivity,fun j => ?_⟩
  obtain ⟨i,_,hi⟩ := h j
  have hn := F.hc j
  rw [← same_mass F j] at hn
  exact (minimal _ _ _ (sample_pos F j) _).trans
    ((actual_groups _ _ _ _ (F.ht j) F.positive (F.hm i)).1.trans (by linarith))

structure Growth (F : Family ι κ) (c : ℝ) where
  η : ℝ
  γ : ℝ
  l : ℝ
  he : 0 < η
  hg : 0 < γ
  hl : γ < l
  overlap : ∀ j, η*mass (F.D j) F.w ≤ mass (F.D j ∩ F.D (j+1)) F.w
  growth : ∀ j, l*mass (F.D j) F.w ≤ mass (F.D (j+1)) F.w
  budget : ∀ j, F.B (j+1) ≤ γ*F.B j
  uniform : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ i ∈ F.D j, |F.z i-c| ≤ ε

variable {c : ℝ}

theorem identify (G : Growth F c) : Tendsto (fun j => fit (F.D j) F.w F.z) atTop (𝓝 c) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [G.uniform (ε/2) (by positivity)] with j hj
  rw [Real.dist_eq]
  refine lt_of_le_of_lt (rho_lower _ _ _ (fun i _ => (F.positive i).le) (F.hm j) c) ?_
  unfold rho
  rw [div_lt_iff₀ (F.hm j)]
  have h0 := F.hm j
  refine lt_of_le_of_lt ?_ (show ε/2*mass (F.D j) F.w < ε*mass (F.D j) F.w by nlinarith)
  unfold mass
  rw [mul_sum]
  exact sum_le_sum fun i hi => (mul_le_mul_of_nonneg_left (hj i hi) (F.positive i).le).trans_eq (mul_comm _ _)

theorem centered (G : Growth F c) (h : Bound F.B (fun j => V F.w F.z (F.D j))) :
    Bound F.B (fun j => loss (F.D j) F.w F.z c) := by
  obtain ⟨k,hk,h⟩ := h
  have hm (s : Finset ι) : OrbChain30.H F.w (fun _ => 1) s = mass s F.w := by
    simp [OrbChain30.H,mass]
  have hf (s : Finset ι) : OrbChain30.fit F.w (fun _ => 1) F.z s = fit s F.w F.z := by
    simp [OrbChain30.fit,hm,fit]
  have he (s : Finset ι) (u : ℝ) :
      OrbChain30.loss F.w (fun _ => 1) F.z s u = loss s F.w F.z u := by
    simp [OrbChain30.loss,loss]
  obtain ⟨a,ha,hl⟩ := OrbChain30.chain F.w (fun _ => 1) F.z (fun i => (F.positive i).le)
    F.D (fun j => k*F.B j) G.η G.γ G.l G.he G.hg G.hl
    (by simpa only [hm] using F.hm)
    (by simpa only [hm] using G.overlap)
    (by simpa only [hm] using G.growth)
    (fun j => mul_pos hk (F.hb j))
    (fun j => by linarith only [mul_le_mul_of_nonneg_left (G.budget j) hk.le])
    (by simpa only [he,hf,V] using h)
  simp only [hf] at ha
  simp only [he,tendsto_nhds_unique ha (identify F G)] at hl
  let C := 1+(1+√G.γ)^2/(G.η*(1-√(G.γ/G.l))^2)
  have hp : 0 < C := by have := G.he; unfold C; positivity
  refine ⟨C*k,mul_pos hp hk,fun j => ?_⟩
  rw [mul_assoc]
  exact hl j

theorem ratio (G : Growth F c) :
    Antitone (fun j => F.B j / mass (F.D j) F.w) := by
  apply antitone_nat_of_succ_le
  intro j
  rw [div_le_div_iff₀ (F.hm _) (F.hm _)]
  have ht := (mul_le_mul_of_nonneg_right G.hl.le (F.hm j).le).trans (G.growth j)
  linarith only [mul_le_mul_of_nonneg_right (G.budget j) (F.hm j).le,
    mul_le_mul_of_nonneg_left ht (F.hb j).le]

theorem all_later (G : Growth F c) (h : Bound F.B (fun j => loss (F.D j) F.w F.z c)) :
    EveryLater F := by
  obtain ⟨k,hk,h⟩ := h
  let A := 12*F.R*(k+F.L)+2*k
  have hR : 0 < F.R := by linarith [F.hr]
  have hA : 0 < A := by have := F.hl; unfold A; positivity
  refine ⟨A+√(A*k),by positivity,?_⟩
  intro j i hij
  let p := F.D i
  let q := F.C j
  let u := fit p F.w F.z
  have hp : 0 < mass p F.w := F.hm i
  have hq : 0 < mass q F.w := sample_pos F j
  have hh := ratio F G (show j ≤ i by omega)
  change F.B i / mass p F.w ≤ F.B j / mass (F.D j) F.w at hh
  rw [← same_mass F j,div_le_div_iff₀ hp hq] at hh
  have cross : mass q F.w * loss p F.w F.z c ≤ k*F.B j*mass p F.w := by
    linarith only [mul_le_mul_of_nonneg_left (h i) hq.le,mul_le_mul_of_nonneg_left hh hk.le]
  have hv : 0 ≤ V F.w F.z p := nonneg _ _ (fun i => (F.positive i).le) _ _
  have hshift : mass q F.w * (c-u)^2 ≤ k*F.B j := by
    rw [linear_fit _ _ _ hp] at cross
    apply le_of_mul_le_mul_right _ hp
    unfold u
    linarith only [cross,mul_nonneg hq.le hv]
  have hb : loss q F.w F.z u ≤ A*F.B j := by
    refine (move _ _ (fun i => (F.positive i).le) q c u).trans ?_
    unfold A q
    linarith only [hshift,(compare F j c).2,mul_le_mul_of_nonneg_left (h j) hR.le]
  have hv' : mass q F.w * V F.w F.z p / mass p F.w ≤ k*F.B j := by
    rw [div_le_iff₀ hp]
    exact (mul_le_mul_of_nonneg_left (minimal _ _ p hp c) hq.le).trans cross
  refine (actual_groups _ _ q p (F.ht j) F.positive hp).2.trans ?_
  rw [add_mul]
  refine add_le_add hb ?_
  rw [show loss q F.w F.z u * mass q F.w * V F.w F.z p / mass p F.w =
      loss q F.w F.z u * (mass q F.w * V F.w F.z p / mass p F.w) by ring]
  have hj := F.hb j
  have hsq := mul_le_mul hb hv' (div_nonneg (mul_nonneg hq.le hv) hp.le) (by positivity)
  refine (Real.sqrt_le_sqrt hsq).trans_eq ?_
  rw [show A*F.B j*(k*F.B j) = A*k*(F.B j)^2 by ring,Real.sqrt_mul (by positivity),
    Real.sqrt_sq hj.le]

theorem rows_far (G : Growth F c) :
    let v := Bound F.B (fun j => V F.w F.z (F.D j))
    (v ↔ Bound F.B (fun j => V F.w F.z (F.C j))) ∧
    (v ↔ Bound F.B (fun j => T F.w F.z (F.C j) (F.C j) (F.τ j))) ∧
    (v ↔ Bound F.B (fun j => loss (F.D j) F.w F.z c)) ∧
    (v ↔ SomeLater F) ∧ (v ↔ EveryLater F) := by
  intro v
  have ha : v → EveryLater F := fun h => all_later F G (centered F G h)
  have hb : EveryLater F → SomeLater F := by
    rintro ⟨k,hk,h⟩
    exact ⟨k,hk,fun j => ⟨j+2,le_rfl,h j (j+2) le_rfl⟩⟩
  have hc : SomeLater F → v := fun h => (mesh_iff F).mpr (from_later F h)
  refine ⟨mesh_iff F,(mesh_iff F).trans (local_iff F),⟨centered F G,?_⟩,
    ⟨hb ∘ ha,hc⟩,⟨ha,hc ∘ hb⟩⟩
  rintro ⟨k,hk,h⟩
  exact ⟨k,hk,fun j => (minimal _ _ _ (F.hm j) c).trans (h j)⟩
#print axioms compare
#print axioms mesh_iff
#print axioms local_iff
#print axioms centered
#print axioms all_later
#print axioms rows_far
end OrbFar30
end
end

section
open Finset Real OrbWeights30 OrbRows30 OrbBend30
noncomputable section
namespace OrbNext30

variable {ι : Type*} [DecidableEq ι] (w z : ι → ℝ)

theorem select (hw : ∀ i, 0 ≤ w i) (a d f : Finset ι) (ha : a.Nonempty)
    (had : a ⊆ d) {r : ℝ} (hr : 0 ≤ r) (hm : mass f w ≤ r*mass a w) :
    ∃ i ∈ a, mass f w*(z i-fit d w z)^2 ≤ r*V w z d := by
  obtain ⟨i,hi,hmin⟩ := exists_min_image a (fun k => (z k-fit d w z)^2) ha
  refine ⟨i,hi,?_⟩
  calc
    _ ≤ r*mass a w*(z i-fit d w z)^2 := mul_le_mul_of_nonneg_right hm (sq_nonneg _)
    _ = r*(∑ k ∈ a, w k*(z i-fit d w z)^2) := by rw [← sum_mul,mul_assoc]; rfl
    _ ≤ r*loss a w z (fit d w z) := mul_le_mul_of_nonneg_left
      (sum_le_sum fun k hk => mul_le_mul_of_nonneg_left (hmin k hk) (hw k)) hr
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg had
      (fun k _ _ => mul_nonneg (hw k) (sq_nonneg _))) hr

theorem outside {u v t a E K : ℝ} (ha : |a| ≤ K) (ha' : |1-a| ≤ K)
    (he : |t-((1-a)*u+a*v)| ≤ E) : t^2 ≤ 3*E^2 + 3*K^2*(u^2+v^2) := by
  have h1 := pow_le_pow_left₀ (abs_nonneg _) ha 2
  have h2 := pow_le_pow_left₀ (abs_nonneg _) ha' 2
  have h3 := pow_le_pow_left₀ (abs_nonneg _) he 2
  rw [sq_abs] at h1 h2 h3
  let x := t-((1-a)*u+a*v)
  let y := (1-a)*u
  let z := a*v
  have heq : t^2 ≤ 3*x^2+3*y^2+3*z^2 := by
    rw [show t = x+y+z by unfold x y z; ring]
    nlinarith [sq_nonneg (x-y),sq_nonneg (x-z),sq_nonneg (y-z)]
  unfold x y z at heq
  linarith only [heq,h3,mul_le_mul_of_nonneg_right h1 (sq_nonneg v),
    mul_le_mul_of_nonneg_right h2 (sq_nonneg u)]

/-- A new edge controlled by extrapolation from any two separated old groups. -/
theorem edge (hw : ∀ i, 0 ≤ w i) (a b d f : Finset ι)
    (ha : a.Nonempty) (hb : b.Nonempty) (had : a ⊆ d) (hbd : b ⊆ d)
    {r E K : ℝ} (hr : 0 ≤ r) (hm : mass f w ≤ r*mass a w) (hn : mass f w ≤ r*mass b w)
    (he : ∀ i ∈ a, ∀ j ∈ b, ∀ k ∈ f, ∃ t : ℝ,
      |t| ≤ K ∧ |1-t| ≤ K ∧ |z k-((1-t)*z i+t*z j)| ≤ E) :
    loss f w z (fit d w z) ≤ 3*mass f w*E^2 + 6*K^2*r*V w z d := by
  obtain ⟨i,hi,h1⟩ := select w z hw a d f ha had hr hm
  obtain ⟨j,hj,h2⟩ := select w z hw b d f hb hbd hr hn
  let c := fit d w z
  let B := 3*E^2+3*K^2*((z i-c)^2+(z j-c)^2)
  calc
    _ ≤ ∑ k ∈ f, w k * B := by
      apply sum_le_sum
      intro k hk
      obtain ⟨t,ht,ht',hh⟩ := he i hi j hj k hk
      apply mul_le_mul_of_nonneg_left _ (hw k)
      apply outside (u := z i-c) (v := z j-c) ht ht'
      rw [show z k-fit d w z-((1-t)*(z i-c)+t*(z j-c)) =
        z k-((1-t)*z i+t*z j) by unfold c; ring]
      exact hh
    _ = mass f w * B := by rw [← sum_mul]; rfl
    _ ≤ _ := by
      unfold B c
      linarith only [mul_le_mul_of_nonneg_left (add_le_add h1 h2) (sq_nonneg K)]

theorem extend (hw : ∀ i, 0 ≤ w i) (d q f : Finset ι) (hsub : q ⊆ d ∪ f) :
    loss q w z (fit d w z) ≤ V w z d + loss f w z (fit d w z) := by
  refine (show loss q w z (fit d w z) ≤ loss (d ∪ f) w z (fit d w z) from
    sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => mul_nonneg (hw k) (sq_nonneg _))).trans ?_
  have h : loss (d ∪ f) w z (fit d w z) + loss (d ∩ f) w z (fit d w z) =
      V w z d + loss f w z (fit d w z) := sum_union_inter
  exact (le_add_of_nonneg_right (nonneg w z hw (d ∩ f) _)).trans_eq h

def coef (A s : ℝ) := 1920*(s^2+s)+15360*s^2/(1-1/s)+3840*s/(1-1/s)*A^(-1/s)

/-- The fifth-power edge estimate for the actual prime ordinate, with
all constants independent of the old residuals. -/
theorem rows_next (split : ℕ → Prop) (hw : ∀ i, 0 ≤ w i)
    (a b d q f : Finset ι) (ha : a.Nonempty) (hb : b.Nonempty)
    (had : a ⊆ d) (hbd : b ⊆ d) (hsub : q ⊆ d ∪ f)
    {r K A R s g D : ℝ} (hr : 0 ≤ r) (hk : 0 < K)
    (hm : mass f w ≤ r*mass a w) (hn : mass f w ≤ r*mass b w)
    (hA : 0 < A) (hR : 0 < R) (hs : 1 < s) (hg : 1 ≤ g) (hx : 4 ≤ A*R^s)
    (hvol : mass f w ≤ D*g*R^(s-1))
    (u : ι → ℝ) (hu : ∀ i ∈ a ∪ b ∪ f, u i ∈ Set.Icc 0 g)
    (hsep : ∀ i ∈ a, ∀ j ∈ b, g ≤ K*|u j-u i|)
    (hz : ∀ i ∈ a ∪ b ∪ f, z i = ordinate split A s (R+u i)) :
    loss q w z (fit d w z) ≤
      (1+6*K^2*r)*V w z d + 3*D*((1+2*K)*coef A s)^2*g^5*R^(s-5) := by
  have hs' : 0 < s := by linarith
  have hv : 0 < 1-1/s := by rw [sub_pos,div_lt_iff₀ hs']; linarith
  have hv' : 1-1/s ≤ 1 := sub_le_self _ (by positivity)
  let E := (1+2*K)*(coef A s*g^2/R^2)
  have he : ∀ i ∈ a, ∀ j ∈ b, ∀ k ∈ f, ∃ t : ℝ,
      |t| ≤ K ∧ |1-t| ≤ K ∧ |z k-((1-t)*z i+t*z j)| ≤ E := by
    intro i hi j hj k hk'
    have hi' : i ∈ a ∪ b ∪ f := mem_union_left _ (mem_union_left _ hi)
    have hj' : j ∈ a ∪ b ∪ f := mem_union_left _ (mem_union_right _ hj)
    have hk'' : k ∈ a ∪ b ∪ f := mem_union_right _ hk'
    obtain ⟨heq,h1,h2⟩ := separated (by linarith : 0 < g) hk (hu i hi') (hu j hj') (hu k hk'')
      (hsep i hi j hj)
    refine ⟨_,h2,h1,?_⟩
    rw [hz k hk'',hz i hi',hz j hj']
    exact (rows_bend split hA hR hx hs' hv hv' (hu i hi') (hu j hj') (hu k hk'') heq h1 h2).trans
      (mul_le_mul_of_nonneg_left (error_fast hA hR hs hg) (by positivity))
  refine (extend w z hw d q f hsub).trans
    ((add_le_add le_rfl (edge w z hw a b d f ha hb had hbd hr hm hn he)).trans ?_)
  have hmass := mul_le_mul_of_nonneg_right hvol (sq_nonneg E)
  have hh : D*g*R^(s-1)*E^2 = D*((1+2*K)*coef A s)^2*g^5*R^(s-5) := by
    rw [show s-5 = s-1-(4:ℕ) by norm_num; ring,Real.rpow_sub_natCast hR.ne']
    unfold E
    ring
  linarith only [hh,hmass]

#print axioms select
#print axioms edge
#print axioms rows_next
end OrbNext30
end
end

section
open Finset Real Filter Topology OrbWeights30 OrbRows30
open scoped Classical
noncomputable section
namespace OrbCount30

def subpower (f : ℕ → ℝ) := ∀ ε : ℝ, 0 < ε →
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, f n ≤ C*(n:ℝ)^ε

def hits (p : ℕ → Prop) (n : ℕ) := (Icc 3 n).filter p

def test (f v : ℕ → ℝ) (η : ℝ) := ∀ᶠ n in atTop,
    v n + (n:ℝ)^(1-η) ≤ ((hits (fun m => f m ≤ (m:ℝ)^η) n).card:ℝ)

theorem absorb {f : ℕ → ℝ} (hf : subpower f) {η : ℝ} (he : 0 < η) :
    ∀ᶠ n in atTop, f n ≤ (n:ℝ)^η := by
  obtain ⟨C,hc,h⟩ := hf (η/2) (by positivity)
  have hn : Tendsto (fun n : ℕ => (n:ℝ)^(η/2)) atTop atTop :=
    (tendsto_rpow_atTop (by positivity : 0 < η/2)).comp tendsto_natCast_atTop_atTop
  filter_upwards [h,hn.eventually (eventually_ge_atTop C),eventually_ge_atTop 1] with n hv hC h1
  have hp : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  refine hv.trans ((mul_le_mul_of_nonneg_right hC (by positivity)).trans_eq ?_)
  rw [← Real.rpow_add hp,add_halves]

theorem forward {f v : ℕ → ℝ} (hf : subpower f)
    (hv : ∀ᶠ n in atTop, v n ≤ (n:ℝ)/4) {η : ℝ} (he : 0 < η) : test f v η := by
  obtain ⟨m,hm⟩ := eventually_atTop.1 (absorb hf he)
  have hn : Tendsto (fun n : ℕ => (n:ℝ)^η) atTop atTop :=
    (tendsto_rpow_atTop he).comp tendsto_natCast_atTop_atTop
  unfold test
  filter_upwards [hv,hn.eventually (eventually_ge_atTop 4),eventually_ge_atTop (2*(m+3))] with n h h4 h2
  have hp : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hl : (n:ℝ)^(1-η) ≤ (n:ℝ)/4 := by
    rw [Real.rpow_sub hp,Real.rpow_one]
    exact div_le_div_of_nonneg_left hp.le (by norm_num) h4
  have hs : Icc (m+3) n ⊆ hits (fun i => f i ≤ (i:ℝ)^η) n := by
    intro i hi
    obtain ⟨ha,hb⟩ := mem_Icc.mp hi
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,hb⟩,hm i (by omega)⟩
  refine le_trans ?_ (Nat.cast_le.mpr (card_le_card hs))
  have ht : (n:ℝ) ≤ 2*((Icc (m+3) n).card:ℝ) := by
    exact_mod_cast (show n ≤ 2*(Icc (m+3) n).card by rw [Nat.card_Icc]; omega)
  linarith

theorem unbounded {p : ℕ → Prop} {v : ℕ → ℝ} {η : ℝ} (he : η < 1)
    (hv : ∀ᶠ n in atTop, 0 ≤ v n)
    (hc : ∀ᶠ n in atTop, v n + (n:ℝ)^(1-η) ≤ ((hits p n).card:ℝ)) :
    ∀ q : ℕ, ∃ n, q < n ∧ p n := by
  intro q
  have hn : Tendsto (fun n : ℕ => (n:ℝ)^(1-η)) atTop atTop :=
    (tendsto_rpow_atTop (by linarith : 0 < 1-η)).comp tendsto_natCast_atTop_atTop
  obtain ⟨n,hnv,hnc,hq⟩ := (hv.and (hc.and (hn.eventually (eventually_gt_atTop (q:ℝ))))).exists
  by_contra! h
  have hs : hits p n ⊆ Icc 1 q := by
    intro i hi
    obtain ⟨ha,hb⟩ := mem_filter.mp hi
    have := (mem_Icc.mp ha).1
    exact mem_Icc.mpr ⟨by omega,le_of_not_gt (fun t => h i t hb)⟩
  have ht : (hits p n).card ≤ q := by simpa using card_le_card hs
  linarith [show ((hits p n).card:ℝ) ≤ q by exact_mod_cast ht]

theorem bracket {p : ℕ → Prop} (hun : ∀ q : ℕ, ∃ n, q < n ∧ p n) (k : ℕ) :
    ∀ᶠ q in atTop, ∃ m n, k ≤ m ∧ m ≤ q ∧ q < n ∧ p m ∧ p n ∧
      (∀ i, m < i → i < n → ¬p i) ∧ (hits p (n-1)).card ≤ m := by
  obtain ⟨a,ha,hpa⟩ := hun (k+3)
  filter_upwards [eventually_ge_atTop a] with q hq
  have hne : (hits p q).Nonempty := ⟨a,mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,hq⟩,hpa⟩⟩
  let m := (hits p q).max' hne
  let n := Nat.find (hun q)
  have hn : q < n ∧ p n := Nat.find_spec (hun q)
  have hm : m ∈ hits p q := max'_mem _ _
  obtain ⟨hi,hpm⟩ := mem_filter.mp hm
  have hmq := (mem_Icc.mp hi).2
  have ham : a ≤ m := le_max' _ _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,hq⟩,hpa⟩)
  have hnxt (i) (h1 : m < i) (h2 : i < n) (h3 : p i) : False := by
    by_cases hil : i ≤ q
    · exact h1.not_ge (le_max' _ _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,hil⟩,h3⟩))
    · exact Nat.find_min (hun q) h2 ⟨by omega,h3⟩
  refine ⟨m,n,by omega,hmq,hn.1,hpm,hn.2,hnxt,?_⟩
  have sub : hits p (n-1) ⊆ Icc 1 m := by
    intro i hi
    obtain ⟨h0,h1⟩ := mem_filter.mp hi
    have hh := mem_Icc.mp h0
    exact mem_Icc.mpr ⟨by omega,le_of_not_gt (fun h => hnxt i h (by omega) h1)⟩
  simpa using card_le_card sub

variable {ι : Type*} [DecidableEq ι] (w z : ι → ℝ) (S : ℕ → Finset ι)

/-- Geometry separate from the measurements. This controls how much
the two rows overlap once the inverse cutoff is passed. -/
def Geometry (v : ℕ → ℝ) := ∀ η : ℝ, 0 < η → η < 1 →
  ∃ k : ℕ, ∃ A : ℝ, 0 < A ∧ ∀ m q n : ℕ, k ≤ m → m ≤ q → q < n →
    v (n-1)+((n-1:ℕ):ℝ)^(1-η) ≤ m →
    S q ⊆ S m ∪ S n ∧ n ≤ q^2 ∧
    mass (S m) w ≤ A*(n:ℝ)^η * mass (S m ∩ S n) w

theorem rows_count {v : ℕ → ℝ} (hw : ∀ i, 0 ≤ w i) (hm : ∀ᶠ n in atTop, 0 < mass (S n) w)
    (hgeo : Geometry w S v) (hv : ∀ᶠ n in atTop, 0 ≤ v n ∧ v n ≤ (n:ℝ)/4) :
    subpower (fun m => V w z (S m)) ↔
      ∀ δ : ℝ, 0 < δ → ∃ η : ℝ, 0 < η ∧ η < δ ∧ test (fun m => V w z (S m)) v η := by
  constructor
  · intro h δ hd
    exact ⟨δ/2,by positivity,by linarith,forward h (hv.mono fun _ h => h.2) (by positivity)⟩
  intro h ε he
  obtain ⟨η,hη,hδ,hc⟩ := h (min 1 (ε/4)) (by positivity)
  have h1 := (lt_min_iff.mp hδ).1
  have h2 := (lt_min_iff.mp hδ).2
  obtain ⟨k,A,ha,hg⟩ := hgeo η hη h1
  let p := fun n : ℕ => V w z (S n) ≤ (n:ℝ)^η
  have hun := unbounded (p := p) h1 (hv.mono fun _ h => h.1) hc
  obtain ⟨i,hi⟩ := eventually_atTop.1 hc
  obtain ⟨j,hj⟩ := eventually_atTop.1 hm
  refine ⟨2+4*A,by positivity,?_⟩
  filter_upwards [bracket hun (k+i+j+1)] with q hq
  obtain ⟨m,n,hk,hmq,hqn,hpm,hpn,_,ht⟩ := hq
  have hcut : v (n-1)+((n-1:ℕ):ℝ)^(1-η) ≤ m :=
    (hi (n-1) (by omega)).trans (Nat.cast_le.mpr ht)
  obtain ⟨hsub,hsize,hfrac⟩ := hg m q n (by omega) hmq hqn hcut
  have hq1 : (1:ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hvm : V w z (S m) ≤ (n:ℝ)^η :=
    hpm.trans (Real.rpow_le_rpow (by positivity) (by exact_mod_cast (show m ≤ n by omega)) hη.le)
  have hbound := count_power w z hw (S m) (S n) (S q) (hj q (by omega)) (hj m (by omega))
    hsub (Real.one_le_rpow hn1 hη.le) ha.le hfrac hvm hpn
  refine hbound.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  calc
    _ ≤ (((q:ℝ)^2)^η)^2 := by gcongr; exact_mod_cast hsize
    _ = (q:ℝ)^(2*η*2:ℝ) := by
      rw [Real.rpow_mul (by positivity : (0:ℝ) ≤ q),Real.rpow_mul (by positivity : (0:ℝ) ≤ q),
        Real.rpow_two,Real.rpow_two]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hq1 (by linarith)

#print axioms forward
#print axioms bracket
#print axioms rows_count
end OrbCount30
end
end

section

open Finset Filter Topology OrbWeights30 OrbRows30
noncomputable section
namespace OrbCount30

variable {ι : Type*} [DecidableEq ι] (w z : ι → ℝ) (S : ℕ → Finset ι)

def subOn (p : ℕ → Prop) (f : ℕ → ℝ) := ∀ ε : ℝ, 0 < ε →
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, p n → f n ≤ C*(n:ℝ)^ε

def Successive (p : ℕ → Prop) (m n : ℕ) :=
  m < n ∧ p m ∧ p n ∧ ∀ i, m < i → i < n → ¬p i

def links (p : ℕ → Prop) := ∀ ε : ℝ, 0 < ε →
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ m in atTop, ∀ n, Successive p m n → J w z (S m) (S n) ≤ C*(m:ℝ)^ε

/-- An upper bound for the omission edge and its relative mass. -/
structure Spacing (p : ℕ → Prop) where
  k : ℕ
  A : ℝ
  ha : 0 < A
  size : ∀ m n, k ≤ m → Successive p m n → n ≤ m^2
  outside : ∀ m q n, k ≤ m → m ≤ q → q < n → Successive p m n →
    ∃ f, S q ⊆ S m ∪ S n ∪ f ∧ mass f w ≤ A*h w (S m) (S n) ∧
      loss f w z (fit (S m) w z) ≤ A*(V w z (S m)+1)

theorem power_pair {m n q : ℕ} (_hm : 1 ≤ m) (hmq : m ≤ q) (hn : n ≤ m^2)
    {ε : ℝ} (he : 0 < ε) : (n:ℝ)^(ε/2) ≤ (q:ℝ)^ε := by
  have hp : (0:ℝ) ≤ q := by positivity
  have hh : (n:ℝ) ≤ (q:ℝ)^2 := by
    exact_mod_cast hn.trans (Nat.pow_le_pow_left hmq 2)
  refine (Real.rpow_le_rpow (by positivity) hh (by positivity : 0 ≤ ε/2)).trans_eq ?_
  rw [← Real.rpow_two,← Real.rpow_mul hp,show (2:ℝ)*(ε/2) = ε by ring]

theorem fill (hw : ∀ i, 0 ≤ w i) (hm : ∀ᶠ n in atTop, 0 < mass (S n) w)
    {p : ℕ → Prop} (hun : ∀ q, ∃ n, q < n ∧ p n) (G : Spacing w z S p)
    (hV : subOn p (fun n => V w z (S n))) (hJ : links w z S p) :
    subpower (fun n => V w z (S n)) := by
  intro ε he
  obtain ⟨C,hc,hc'⟩ := hV (ε/2) (by positivity)
  obtain ⟨D,hd,hd'⟩ := hJ ε he
  obtain ⟨k,hk⟩ := eventually_atTop.1 (hm.and (hc'.and hd'))
  have ha := G.ha
  refine ⟨2*C+(1+2*G.A)*D+2*G.A*(C+1),by positivity,?_⟩
  filter_upwards [bracket hun (k+G.k+1)] with q hq
  obtain ⟨m,n,hk',hmq,hqn,hpm,hpn,hnext,_⟩ := hq
  have suc : Successive p m n := ⟨by omega,hpm,hpn,hnext⟩
  obtain ⟨f,hsub,hfrac,hcost⟩ := G.outside m q n (by omega) hmq hqn suc
  have aux := gap w z hw _ _ _ f (hk q (by omega)).1 (hk m (by omega)).1 (hk n (by omega)).1
    hsub ha.le hfrac
  have hmq' : (m:ℝ) ≤ q := by exact_mod_cast hmq
  have hp := power_pair (by omega : 1 ≤ m) hmq (G.size m n (by omega) suc) he
  have hm' : V w z (S m) ≤ C*(q:ℝ)^ε := ((hk m (by omega)).2.1 hpm).trans
    (mul_le_mul_of_nonneg_left (power_pair (by omega : 1 ≤ m) hmq
      (by nlinarith [show 1 ≤ m by omega] : m ≤ m^2) he) hc.le)
  have hn' : V w z (S n) ≤ C*(q:ℝ)^ε := ((hk n (by omega)).2.1 hpn).trans
    (mul_le_mul_of_nonneg_left hp hc.le)
  have hj := ((hk m (by omega)).2.2 n suc).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hmq' he.le) hd.le)
  have h1 : 1 ≤ (q:ℝ)^ε := Real.one_le_rpow (by exact_mod_cast (show 1 ≤ q by omega)) he.le
  linarith only [aux,hcost,hm',hn',mul_le_mul_of_nonneg_left hj (show 0 ≤ 1+2*G.A by positivity),
    mul_le_mul_of_nonneg_left (add_le_add hm' h1) ha.le]

theorem from_center (hw : ∀ i, 0 ≤ w i) (hm : ∀ᶠ n in atTop, 0 < mass (S n) w)
    {p : ℕ → Prop} (G : Spacing w z S p) {c : ℝ}
    (hc : subpower (fun n => loss (S n) w z c)) : links w z S p := by
  intro ε he
  obtain ⟨C,hc,hc'⟩ := hc (ε/2) (by positivity)
  obtain ⟨k,hk⟩ := eventually_atTop.1 (hm.and hc')
  refine ⟨2*C,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (k+G.k+1)] with m hm
  intro n hn
  have hmn := hn.1
  have h0 : 1 ≤ m := by omega
  have h1 : (m:ℝ)^(ε/2) ≤ (m:ℝ)^ε :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast h0) (by linarith)
  have h2 := power_pair h0 le_rfl (G.size m n (by omega) hn) he
  have h3 := joint w z hw _ _ (hk m (by omega)).1 (hk n (by omega)).1 c
  linarith only [h3,(hk m (by omega)).2,(hk n (by omega)).2,mul_le_mul_of_nonneg_left h1 hc.le,
    mul_le_mul_of_nonneg_left h2 hc.le]
#print axioms fill
#print axioms from_center
/-- Explicit geometric inputs for the converse of Rows-gaps. -/
structure Doubling (c : ℝ) where
  k : ℕ
  η : ℝ
  he : 0 < η
  hm : ∀ m, k ≤ m → 0 < mass (S m) w
  overlap : ∀ m, k ≤ m → η * mass (S m) w ≤ mass (S m ∩ S (2*m)) w
  growth : ∀ m, k ≤ m → 3*mass (S m) w ≤ mass (S (2*m)) w
  identify : Tendsto (fun m => fit (S m) w z) atTop (𝓝 c)

theorem center_subpower (hw : ∀ i, 0 ≤ w i) {c : ℝ} (D : Doubling w z S c)
    (h : subpower (fun m => V w z (S m))) :
    subpower (fun m => loss (S m) w z c) := by
  intro ε he
  let δ := min 1 ε
  have hd : 0 < δ := lt_min one_pos he
  obtain ⟨K,hK,hv⟩ := h δ hd
  obtain ⟨k,hk⟩ := eventually_atTop.1 hv
  let L := 1+(1+Real.sqrt 2)^2/(D.η*(1-Real.sqrt (2/3))^2)
  have hl : 0 < L := by have := D.he; unfold L; positivity
  refine ⟨L*K,mul_pos hl hK,?_⟩
  filter_upwards [eventually_ge_atTop (k+D.k+1)] with m hm
  let u := fun j : ℕ => 2^j*m
  have hu (j : ℕ) : m ≤ u j := Nat.le_mul_of_pos_left _ (by positivity)
  have hu' (j : ℕ) : u (j+1) = 2*u j := by unfold u; rw [pow_succ]; ring
  have hj (j : ℕ) : D.k ≤ u j := by have := hu j; omega
  have hu0 (j : ℕ) : 0 < (u j:ℝ) := by exact_mod_cast (show 0 < u j by have := hu j; omega)
  have hmass (a : Finset ι) : OrbChain30.H w (fun _ => 1) a = mass a w := by
    simp [OrbChain30.H,mass]
  have hfit (a : Finset ι) : OrbChain30.fit w (fun _ => 1) z a = fit a w z := by
    simp [OrbChain30.fit,hmass,fit]
  have hloss (a : Finset ι) (t : ℝ) :
      OrbChain30.loss w (fun _ => 1) z a t = loss a w z t := by
    simp [OrbChain30.loss,loss]
  have hdec (j : ℕ) : K*(u (j+1):ℝ)^δ ≤ 2*(K*(u j:ℝ)^δ) := by
    rw [hu',Nat.cast_mul,Nat.cast_ofNat,Real.mul_rpow (by norm_num) (hu0 j).le]
    have htwo : (2:ℝ)^δ ≤ 2 := by
      simpa using Real.rpow_le_rpow_of_exponent_le (show (1:ℝ) ≤ 2 by norm_num)
        (show δ ≤ 1 from min_le_left _ _)
    linarith only [mul_le_mul_of_nonneg_right htwo
      (show 0 ≤ K*(u j:ℝ)^δ by positivity)]
  obtain ⟨a,ha,ha'⟩ := OrbChain30.chain w (fun _ => 1) z hw (fun j => S (u j))
    (fun j => K*(u j:ℝ)^δ) D.η 2 3 D.he (by norm_num) (by norm_num)
    (fun j => by rw [hmass]; exact D.hm _ (hj j))
    (fun j => by rw [hmass,hmass,hu']; exact D.overlap _ (hj j))
    (fun j => by rw [hmass,hmass,hu']; exact D.growth _ (hj j))
    (fun j => mul_pos hK (Real.rpow_pos_of_pos (hu0 j) δ)) hdec
    (fun j => by rw [hloss,hfit]; exact hk _ (by have := hu j; omega))
  simp only [hfit] at ha
  have ht : Tendsto u atTop atTop := by
    apply tendsto_atTop_mono (f := fun j : ℕ => 2^j)
    · intro j; exact Nat.le_mul_of_pos_right _ (by omega)
    · exact tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2:ℕ))
  have heq : a = c := tendsto_nhds_unique ha (D.identify.comp ht)
  have h0 := ha' 0
  rw [hloss,heq,show u 0 = m by simp [u]] at h0
  rw [mul_assoc]
  exact h0.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ m by omega))
      (min_le_right _ _)) hK.le) hl.le)

theorem rows_gaps (hw : ∀ i, 0 ≤ w i) {c : ℝ} (D : Doubling w z S c)
    {p : ℕ → Prop} (hun : ∀ q, ∃ n, q < n ∧ p n) (G : Spacing w z S p) :
    subpower (fun n => V w z (S n)) ↔
      subOn p (fun n => V w z (S n)) ∧ links w z S p := by
  have hm : ∀ᶠ n in atTop, 0 < mass (S n) w := eventually_atTop.2 ⟨D.k,D.hm⟩
  constructor
  · intro h
    refine ⟨?_,from_center w z S hw hm G (center_subpower w z S hw D h)⟩
    intro ε he
    obtain ⟨C,hc,hf⟩ := h ε he
    exact ⟨C,hc,hf.mono fun _ h _ => h⟩
  · exact fun h => fill w z S hw hm hun G h.1 h.2
#print axioms center_subpower
#print axioms rows_gaps

end OrbCount30
end
end

section
open Finset Real Filter Topology OrbWeights30 OrbRows30
noncomputable section
namespace OrbLimit30
variable {ι : Type*} [DecidableEq ι] (w z : ι → ℝ)

theorem fixed_limit (hw : ∀ i, 0 ≤ w i) (s : Finset ι) (B : ℕ → Finset ι)
    (hB : ∀ n, 0 < mass (B n) w) {c : ℝ}
    (hu : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ i ∈ B n, |z i-c| ≤ ε) :
    Tendsto (fun n => mass s w*|K w z s (B n)|) atTop
      (𝓝 (mass s w*|fit s w z-c| * (rho s w z ((fit s w z+c)/2) + |fit s w z-c|/2))) := by
  let b := fun n => fit (B n) w z
  let u := (fit s w z+c)/2
  let t := fun n => (fit s w z+b n)/2
  have hfit : Tendsto b atTop (𝓝 c) := by
    apply Metric.tendsto_nhds.mpr
    intro ε he
    filter_upwards [hu (ε/2) (by positivity)] with n hn
    rw [Real.dist_eq]
    refine (rho_lower _ _ _ (fun i _ => hw i) (hB n) c).trans_lt ?_
    rw [rho,div_lt_iff₀ (hB n)]
    refine lt_of_le_of_lt ?_ (mul_lt_mul_of_pos_right (half_lt_self he) (hB n))
    unfold mass
    rw [mul_sum]
    exact sum_le_sum fun i hi => (mul_le_mul_of_nonneg_left (hn i hi) (hw i)).trans_eq (mul_comm _ _)
  have ht : Tendsto t atTop (𝓝 u) := (tendsto_const_nhds.add hfit).div_const _
  have hs : Continuous (rho s w z) := by unfold rho; fun_prop
  have hr : Tendsto (fun n => rho (B n) w z (t n)) atTop (𝓝 |c-u|) := by
    apply Metric.tendsto_nhds.mpr
    intro ε he
    filter_upwards [hu (ε/4) (by positivity),Metric.tendsto_nhds.mp ht (ε/4) (by positivity)]
      with n hn hv
    rw [Real.dist_eq] at hv ⊢
    rw [rho,div_sub' (hB n).ne',abs_div,abs_of_pos (hB n),div_lt_iff₀ (hB n)]
    refine lt_of_le_of_lt ?_ (mul_lt_mul_of_pos_right (half_lt_self he) (hB n))
    unfold mass
    simp only [mul_sum,sum_mul,← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
    intro i hi
    have h : |(|z i-t n| - |c-u|)| ≤ ε/2 := by
      refine (abs_abs_sub_abs_le _ _).trans ?_
      rw [abs_le]
      constructor <;> linarith [(abs_le.mp (hn i hi)).1,(abs_le.mp (hn i hi)).2,
        (abs_lt.mp hv).1,(abs_lt.mp hv).2]
    rw [← mul_sub,abs_mul,abs_of_nonneg (hw i),mul_comm (ε/2)]
    exact mul_le_mul_of_nonneg_left h (hw i)
  have h := (tendsto_const_nhds (x := mass s w)).mul
    (((tendsto_const_nhds (x := fit s w z)).sub hfit).mul ((hs.continuousAt.tendsto.comp ht).add hr)).abs
  have hc : |c-u| = |fit s w z-c|/2 := by
    rw [show c-u = -(fit s w z-c)/2 by unfold u; ring,abs_div,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<2)]
  have hnn : 0 ≤ rho s w z u := div_nonneg
    (sum_nonneg fun i _ => mul_nonneg (hw i) (abs_nonneg _)) (sum_nonneg fun i _ => hw i)
  rw [abs_mul,abs_of_nonneg (add_nonneg hnn (abs_nonneg _)),hc,← mul_assoc] at h
  exact h
#print axioms fixed_limit
end OrbLimit30
end
end

