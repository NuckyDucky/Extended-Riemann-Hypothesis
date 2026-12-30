import RayTransfer
import RayResponse

/-! ## Uniform pointwise control from a lower estimate on a single average -/
noncomputable section
namespace OrbArithmetic.Sharp
open Filter Real Finset MeasureTheory
open OAI.NumberTheory.ExtendedRiemannHypothesis Primes
open scoped Classical Topology
set_option maxHeartbeats 900000
set_option maxRecDepth 6000
set_option linter.concreteInstances false

open NumberField Points
variable {K : Type} [Field K] [NumberField K]

lemma sum_center [IsGalois ℚ K] (h : ℝ) :
    ∑ _g : Gal(K/ℚ), center K h = h := by
  have hd : 0 < Module.finrank ℚ K := Module.finrank_pos
  rw [sum_const,card_univ,← Nat.card_eq_fintype_card,IsGalois.card_aut_eq_finrank,
    nsmul_eq_mul,center,mul_div_cancel₀ _ (by positivity)]

variable {n : ℕ} {C : Finset Cell} {h T R c W ε U : ℝ} {B : ℝ → ℝ}

def overflow (K : Type) [Field K] [NumberField K] (h T R ε : ℝ) (f : ℝ → ℝ) :=
  {z ∈ Set.Icc (T-R) (T+R) | ∃ g : Gal(K/ℚ),
    center K h + ε < score (strip T) (ordinary g) z f}

def size (K : Type) [Field K] [NumberField K] (c ε U : ℝ) :=
  (U + (Module.finrank ℚ K + 1)*ε) / c

def anchored (K : Type) [Field K] [NumberField K] (h T R U : ℝ) (B : ℝ → ℝ) : Prop :=
  ∀ z ∈ Set.Icc (T-R) T, h-U ≤ ∑ g : Gal(K/ℚ), score (strip T) (ordinary g) z B

lemma size_pos (K : Type) [Field K] [NumberField K] (hc : 0 < c)
    (he : 0 < ε) (hu : 0 ≤ U) : 0 < size K c ε U := by
  unfold size
  positivity

variable [IsGalois ℚ K]

theorem two_probes (s : Late h T) (p : BaseTest h T R c B) (t : Tree n 0 R C)
    (r : R ≤ log T) (hr : h ≤ R) (he : 0 ≤ ε) (anchor : anchored K h T R U B)
    {z : ℝ} (hz : z ∈ Set.Icc (T-R) T) (σ : Signs C)
    (ok : z ∉ overflow K h T R ε (probe B n h c σ) ∪ overflow K h T R ε (probe B n h (-c) σ))
    (g : Gal(K/ℚ)) :
    |test (vector C n (ordinary g) h (center K h) z) σ| ≤ size K c ε U := by
  have hz' : z ∈ Set.Icc (T-R) (T+R) := ⟨hz.1,by linarith only [hz.2,s.sh,hr]⟩
  have good (i : Gal(K/ℚ)) := probe_pass (ε := ε) (b := center K h) s p t r hr
    (abs_of_pos p.pos) (ordinary i) hz σ
    (le_of_not_gt fun bad => ok (Or.inl ⟨hz',i,bad⟩))
  have other (i : Gal(K/ℚ)) := probe_pass (ε := ε) (b := center K h) s p t r hr
    (show |-c|=c by rw [abs_neg,abs_of_pos p.pos]) (ordinary i) hz σ
    (le_of_not_gt fun bad => ok (Or.inr ⟨hz',i,bad⟩))
  have d (i : Gal(K/ℚ)) :
      0 ≤ center K h + ε - score (strip T) (ordinary i) z B := by
    linarith only [good i,other i]
  have one := single_le_sum (fun i _ => d i) (mem_univ g)
  rw [sum_sub_distrib,sum_add_distrib,sum_center,sum_const,card_univ,
    ← Nat.card_eq_fintype_card,IsGalois.card_aut_eq_finrank,nsmul_eq_mul] at one
  have cap : |ε*c*sgn σ none| ≤ ε := by
    rw [abs_mul,sgn_abs,mul_one,abs_of_nonneg (mul_nonneg he p.pos.le)]
    exact mul_le_of_le_one_right he (by linarith only [p.small])
  rw [size,le_div_iff₀ p.pos,← abs_of_pos p.pos,← abs_mul,abs_le]
  constructor <;>
    linarith only [good g,other g,one,anchor z hz,(abs_le.mp cap).1,(abs_le.mp cap).2]

theorem one_shift (s : Late h T) (p : BaseTest h T R c B) (t : Tree n 0 R C)
    (q : Depth T n) (r : R ≤ log T) (hr : h ≤ R) (he : 0 ≤ ε)
    (hw : 0 < W) (room : 4*W < R)
    (upper : control K h T R W ε) (anchor : anchored K h T R U B)
    (g : Gal(K/ℚ)) :
    ∃ z ∈ Set.Icc (T-R) T, ∀ i, |vector C n (ordinary g) h (center K h) z i| ≤ size K c ε U := by
  let S := fun σ : Signs C =>
    overflow K h T R ε (probe B n h c σ) ∪ overflow K h T R ε (probe B n h (-c) σ)
  refine find_shift _ _ _ _ (W+W) (by positivity) (by linarith only [room]) S ?_ ?_
  · intro σ
    rw [ENNReal.ofReal_add hw.le hw.le]
    refine (measure_union_le ..).trans (add_le_add ?_ ?_)
    · exact upper _ (p.short t s hr (abs_of_pos p.pos) σ r q)
    · exact upper _ (p.short t s hr (show |-c|=c by rw [abs_neg,abs_of_pos p.pos]) σ r q)
  intro z hz σ hi
  exact Classical.byContradiction fun ok => hi.not_ge (two_probes s p t r hr he anchor hz σ ok g)

theorem pointwise (s : Late h T) (p : BaseTest h T R c B) (r : R ≤ log T) (hr : h ≤ R)
    (he : 0 < ε) (hu : 0 ≤ U) (hw : 0 < W) (room : 4*W < R)
    (upper : control K h T R W ε) (anchor : anchored K h T R U B)
    (g : Gal(K/ℚ)) :
    |inc (ordinary g) T h - center K h| ≤
      5*T^2*size K c ε U + loss 44 T := by
  obtain ⟨n,q⟩ := s.get_depth
  obtain ⟨C,t⟩ := Tree.exists_tree n 0 R (s.sh.trans_le hr)
  obtain ⟨z,hz,all⟩ := one_shift s p t q r hr he.le hw room upper anchor g
  have sz := size_pos K p.pos he hu
  have dn : 0 < (n:ℝ)+1 := by positivity
  have data (a) (ha : a ∈ C) :
      |inc (ordinary g) (z+a.2) h-inc (ordinary g) (z+a.1) h| ≤
      size K c ε U * ((n:ℝ)+1) := by
    have b := all (some ⟨a,ha⟩)
    rw [vector,abs_div,abs_of_pos dn,div_le_iff₀ dn,abs_sub_comm] at b
    exact b
  have part := t.prefix_le (fun x => inc (ordinary g) (z+x) h)
    _ _ (mul_pos sz dn).le (loss_pos 44 s.st).le data (fun x hx y hy =>
      s.tiny_gap g q r hz hx hy) (T-z)
      ⟨by linarith only [hz.2],by linarith only [hz.1]⟩
  rw [show z+(T-z)=T by ring,add_zero] at part
  have start := all none
  rw [vector] at start
  have pay : ((n:ℝ)*(n+1)+1) ≤ 5*T^2 := by
    have nn : (0:ℝ) ≤ n := Nat.cast_nonneg _
    have b : (n:ℝ)+1 ≤ 2*T := by exact_mod_cast q.height
    nlinarith only [nn,pow_le_pow_left₀ dn.le b 2,s.ht]
  refine (abs_sub_le _ (inc (ordinary g) z h) _).trans ?_
  linarith only [start,part,mul_le_mul_of_nonneg_right pay sz.le]

#print axioms sum_center
#print axioms two_probes
#print axioms one_shift
#print axioms pointwise
end OrbArithmetic.Sharp
