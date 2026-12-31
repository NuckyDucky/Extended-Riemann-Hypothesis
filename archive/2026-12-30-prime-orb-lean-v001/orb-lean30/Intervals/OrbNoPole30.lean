import OAI.NumberTheory.ExtendedRiemannHypothesis.DedekindZeta
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section
namespace PrimeOrb.Continuous
open OAI.NumberTheory.ExtendedRiemannHypothesis
/-- The pole at one is excluded. -/
def orderMatch (f F : ℂ → ℂ) (β : ℝ) :=
  ∀ z : ℂ, β < z.re → z.re < 1 →
    meromorphicOrderAt f z = 3 * meromorphicOrderAt F z

theorem remove_one {K : Type} [Field K] [NumberField K] {f : ℂ → ℂ}
    (hf : IsContinuation K f) {s : ℂ} (hs : s ≠ 1) :
    meromorphicOrderAt (meromorphicZeta f) s = meromorphicOrderAt f s := by
  have ha : AnalyticAt ℂ (fun z : ℂ => z-1) s := analyticAt_id.sub analyticAt_const
  change meromorphicOrderAt (f / (fun z : ℂ => z-1)) s = _
  rw [meromorphicOrderAt_div (hf.entire.analyticAt _).meromorphicAt ha.meromorphicAt,
    ha.meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr (sub_ne_zero.mpr hs),sub_zero]


end PrimeOrb.Continuous
end

noncomputable section
namespace PrimeOrb.Continuous
open Filter Complex
open OAI.NumberTheory.ExtendedRiemannHypothesis
open scoped Topology
set_option maxHeartbeats 1600000
set_option maxRecDepth 6200
variable {K23 L23 : Type} [Field K23] [NumberField K23] [Field L23] [NumberField L23]
variable {f g F q : ℂ → ℂ} {β : ℝ}


/-- The meromorphic function of §26. Its order depends only on the punctured germ. -/
def combined (f F : ℂ → ℂ) (s : ℂ) :=
  (1/2:ℂ)*logDeriv (meromorphicZeta f) s - (3/2:ℂ)*logDeriv (meromorphicZeta F) s

def noPole (f F : ℂ → ℂ) (β : ℝ) :=
  ∀ z : ℂ, β < z.re → z.re < 1 → 0 ≤ meromorphicOrderAt (combined f F) z

theorem joint_order {z : ℂ} (hf : IsContinuation L23 f) (hF : IsContinuation K23 F)
    (hz : z ≠ 1) :
    0 ≤ meromorphicOrderAt (combined f F) z ↔
      meromorphicOrderAt f z = 3 * meromorphicOrderAt F z := by
  let u := meromorphicZeta f
  let v := meromorphicZeta F
  have a : AnalyticAt ℂ u z := hf.analyticAt hz
  have b : AnalyticAt ℂ v z := hF.analyticAt hz
  have hu : meromorphicOrderAt u z ≠ ⊤ := hf.order_ne_top z
  have hv : meromorphicOrderAt v z ≠ ⊤ := hF.order_ne_top z
  have nz {g : ℂ → ℂ} (ag : AnalyticAt ℂ g z) (ng : meromorphicOrderAt g z ≠ ⊤) :
      ∀ᶠ y in 𝓝[≠] z, g y ≠ 0 :=
    ag.eventually_eq_zero_or_eventually_ne_zero.resolve_left
      (fun h => ng (meromorphicOrderAt_eq_top_iff.mpr (h.filter_mono nhdsWithin_le_nhds)))
  let Q := u / v^3
  have hm : MeromorphicAt Q z := a.meromorphicAt.div (b.pow 3).meromorphicAt
  have hr : MeromorphicAt (logDeriv Q) z := hm.deriv.div hm
  have eq : combined f F =ᶠ[𝓝[≠] z] ((fun _ => (1/2:ℂ)) * logDeriv Q) := by
    filter_upwards [nz a hu,nz b hv, a.eventually_analyticAt.filter_mono nhdsWithin_le_nhds,
      b.eventually_analyticAt.filter_mono nhdsWithin_le_nhds] with y au bv ay by'
    have eqv : v^3 = (fun s => v s ^ 3) := funext fun x => Pi.pow_apply v 3 x
    rw [Pi.mul_apply]
    unfold Q
    rw [eqv, logDeriv_div (f := u) (g := fun s => v s ^ 3) y au (pow_ne_zero 3 bv)
      ay.differentiableAt (by'.differentiableAt.pow 3), logDeriv_fun_pow by'.differentiableAt]
    simp only [combined, u, v]
    push_cast
    ring
  have ho : meromorphicOrderAt Q z = meromorphicOrderAt f z - 3 * meromorphicOrderAt F z := by
    rw [← remove_one hf hz,← remove_one hF hz]
    unfold Q
    rw [meromorphicOrderAt_div a.meromorphicAt (b.pow 3).meromorphicAt,
      meromorphicOrderAt_pow b.meromorphicAt]
    norm_num [u,v]
  have hn : meromorphicOrderAt Q z ≠ ⊤ := by
    rw [ho,← remove_one hf hz,← remove_one hF hz]
    change meromorphicOrderAt u z - 3 * meromorphicOrderAt v z ≠ ⊤
    lift meromorphicOrderAt u z to ℤ using hu with i
    lift meromorphicOrderAt v z to ℤ using hv with j
    exact (show (↑(i-3*j) : WithTop ℤ) ≠ ⊤ from WithTop.coe_ne_top)
  have iff : meromorphicOrderAt Q z = 0 ↔
      meromorphicOrderAt f z = 3 * meromorphicOrderAt F z := by
    rw [ho,← remove_one hf hz,← remove_one hF hz]
    change meromorphicOrderAt u z - 3 * meromorphicOrderAt v z = 0 ↔
      meromorphicOrderAt u z = 3 * meromorphicOrderAt v z
    lift meromorphicOrderAt u z to ℤ using hu with i
    lift meromorphicOrderAt v z to ℤ using hv with j
    change ((↑(i-3*j) : WithTop ℤ) = ↑(0:ℤ)) ↔ ((i:WithTop ℤ) = ↑(3*j))
    rw [WithTop.coe_inj,WithTop.coe_inj,sub_eq_zero]
  rw [← iff,meromorphicOrderAt_congr eq,meromorphicOrderAt_mul (f := fun _ : ℂ => (1/2:ℂ)) analyticAt_const.meromorphicAt hr,
    meromorphicOrderAt_const,ite_eq_right (by norm_num),zero_add]
  constructor
  · intro h
    by_contra bad
    rw [meromorphicOrderAt_logDeriv_eq_neg_one bad hn] at h
    have impossible : (0:ℤ) ≤ -1 := WithTop.coe_le_coe.mp (show ((0:ℤ):WithTop ℤ) ≤ ↑(-1:ℤ) from h)
    norm_num at impossible
  · exact meromorphicOrderAt_logDeriv_nonneg hm

theorem no_pole_iff (hf : IsContinuation L23 f) (hF : IsContinuation K23 F) :
    noPole f F β ↔ orderMatch f F β := by
  constructor
  · exact fun h z a b => (joint_order hf hF (by rintro rfl; simp at b)).mp (h z a b)
  · exact fun h z a b => (joint_order hf hF (by rintro rfl; simp at b)).mpr (h z a b)

end PrimeOrb.Continuous
end
#print axioms PrimeOrb.Continuous.joint_order
#print axioms PrimeOrb.Continuous.no_pole_iff
