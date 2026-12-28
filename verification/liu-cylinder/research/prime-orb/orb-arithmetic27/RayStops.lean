import RayMesh

/-! ## All real shifts reduce to finitely many changes of membership -/
noncomputable section
namespace OrbArithmetic.Sharp
open Filter Real Finset MeasureTheory
open OAI.NumberTheory.ExtendedRiemannHypothesis Primes Primes.Round
open scoped Classical Topology
set_option maxHeartbeats 900000
set_option maxRecDepth 6000
set_option linter.concreteInstances false

variable {h : ℝ} {N : ℕ} (g : Mesh h N)
variable {ι : Type} (P : Finset ι) (x w : ι → ℝ) (K : Finset ℤ) (R : ℝ)

def probes (y : ι → Fin N → ℤ → ℝ) : Finset ℝ :=
  ((P ×ˢ (univ ×ˢ K)) : Finset (ι × Fin N × ℤ)).image fun v => y v.1 v.2.1 v.2.2

def stops : Finset ℝ :=
  insert R (probes P K (fun p i k => x p - g.left i k) ∪
            probes P K (fun p i k => x p - g.right i k))

lemma stop_count : (stops g P x K R).card ≤ 2*(P.card*(N*K.card))+1 := by
  refine (card_insert_le ..).trans (Nat.add_le_add_right ?_ _)
  refine (card_union_le ..).trans ?_
  rw [two_mul]
  exact Nat.add_le_add (card_image_le.trans (by simp)) (card_image_le.trans (by simp))

def slice (i : Fin N) (k : ℤ) (t : ℝ) : ℝ :=
  ∑ p ∈ P, if g.left i k ≤ x p - t ∧ x p - t < g.right i k then w p else 0

lemma stop_exists {t : ℝ} (ht : t ≤ R) :
    ∃ r ∈ stops g P x K R, ∀ i k, k ∈ K → slice g P x w i k t = slice g P x w i k r := by
  let S := stops g P x K R
  let U := S.filter (t ≤ ·)
  have hu : U.Nonempty := ⟨R,mem_filter.mpr ⟨mem_insert_self ..,ht⟩⟩
  let r := U.min' hu
  have hr : r ∈ S ∧ t ≤ r := mem_filter.mp (min'_mem U hu)
  have shift {z : ℝ} (hz : z ∈ S) : t ≤ z ↔ r ≤ z :=
    ⟨fun l => min'_le U z (mem_filter.mpr ⟨hz,l⟩),hr.2.trans⟩
  refine ⟨r,hr.1,?_⟩
  intro i k hk
  unfold slice
  apply sum_congr rfl
  intro p hp
  have l : x p - g.left i k ∈ S := mem_insert_of_mem (mem_union_left _
    (mem_image.mpr ⟨(p,i,k),mem_product.mpr ⟨hp,mem_product.mpr ⟨mem_univ _,hk⟩⟩,rfl⟩))
  have u : x p - g.right i k ∈ S := mem_insert_of_mem (mem_union_right _
    (mem_image.mpr ⟨(p,i,k),mem_product.mpr ⟨hp,mem_product.mpr ⟨mem_univ _,hk⟩⟩,rfl⟩))
  have a : g.left i k ≤ x p - t ↔ g.left i k ≤ x p - r := by
    rw [le_sub_comm,shift l,le_sub_comm]
  have b : x p - t < g.right i k ↔ x p - r < g.right i k := by
    rw [← not_le,le_sub_comm,shift u,le_sub_comm,not_le]
  simp only [a,b]

lemma slice_bounds {M : ℝ} (hM : 0 ≤ M) (hw : ∀ p ∈ P, w p ∈ Set.Icc 0 M)
    (hgap : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → 2*(h/N) < |x p - x q|)
    (i : Fin N) (k : ℤ) (t : ℝ) : slice g P x w i k t ∈ Set.Icc 0 M := by
  constructor
  · exact sum_nonneg fun p hp => by split <;> [exact (hw p hp).1; exact le_rfl]
  refine sum_ite_le_unique hM (fun p hp _ => (hw p hp).2) ?_
  rintro p hp ⟨hp₁,hp₂⟩ q hq ⟨hq₁,hq₂⟩
  by_contra e
  apply (hgap p hp q hq e).not_ge
  rw [abs_le]
  constructor <;> linarith [(g.length i k).2]

theorem round_all (hk : K.Nonempty)
    (f : ℝ → ℝ) (hf : ∀ v, 0 ≤ f v)
    (hp : ∀ v, ∑ k ∈ K, f (v + k*h) ≤ 1)
    {M θ ε : ℝ} (hM : 0 ≤ M) (hw : ∀ p ∈ P, w p ∈ Set.Icc 0 M)
    (hgap : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → 2*(h/N) < |x p - x q|)
    (hθ : 0 < θ) (hs : θ*M ≤ 1)
    (hu : 2*((P.card:ℝ)*(N*K.card))+1 ≤ exp (θ*ε-N*(θ*M)^2)) :
    ∃ a : Fin N → ℤ, (∀ i, a i ∈ K) ∧ ∀ t ≤ R,
      ∑ i, ∑ k ∈ K, f (g.left i k)*slice g P x w i k t ≤
        (∑ i, slice g P x w i (a i) t)+ε := by
  have cnt : ((stops g P x K R).card:ℝ) ≤ 2*((P.card:ℝ)*(N*K.card))+1 := by
    exact_mod_cast stop_count g P x K R
  obtain ⟨a,ha,bound⟩ := choose_options (ε := ε) (stops g P x K R) hk (slice g P x w)
    (fun i k => f (g.left i k)) (fun _ _ _ => hf _) (fun i => hp (g.cut i)) hM
    (fun i k _ t _ => slice_bounds g P x w hM hw hgap i k t) hθ hs
    (by simpa only [Fintype.card_fin] using cnt.trans hu)
  refine ⟨a,ha,?_⟩
  intro t ht
  obtain ⟨r,hr,eq⟩ := stop_exists g P x w K R ht
  refine le_trans ?_ ((bound r hr).trans ?_)
  · exact le_of_eq (sum_congr rfl fun i _ => sum_congr rfl fun k hk' => by rw [eq i k hk'])
  · exact le_of_eq (congrArg (· + ε) (sum_congr rfl fun i _ => (eq i (a i) (ha i)).symm))

#print axioms stop_count
#print axioms stop_exists
#print axioms round_all
end OrbArithmetic.Sharp
