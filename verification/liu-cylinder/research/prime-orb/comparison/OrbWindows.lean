import OrbTwo
import OrbRounds
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.SeparatorConstruction
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.SeparatorTree
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.DiskPanel
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.DiskRouting
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.PatchFinish
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Two finite windows of patch requests

The separator parameters are chosen once. The other three shape parameters
then stay fixed across both libraries and every large integer scale.
-/

noncomputable section
namespace PrimeOrb.Schedule
open Filter OAI.NumberTheory.Transcendence.Tensor.Diagonal
open Grammar Grammar.Params
set_option exponentiation.threshold 6100
set_option linter.concreteInstances false
set_option maxHeartbeats 1600000
set_option maxRecDepth 6500

def step (t T r : ℕ) := 1 + 12*r + (t+1)*T

theorem bits (s : Scale) (t r : ℕ) :
    patchBits (width t s r) = 2 ^ step t s.T r := by
  rw [patchBits, width, s.B_eq, show 4096 = (2:ℕ)^12 by decide, ← pow_mul]
  unfold step
  rw [pow_add, pow_add, pow_one, mul_assoc]

def Good (p : Params) (T t : ℕ) : Prop :=
  ∀ r < T, Patch.CanExpand p.K p.M p.L p.H (2 ^ step t T r)

def Separators (p : Params) (e : ℕ) : Prop :=
  ∀ n, ∃ S : SepScheme n p.rate p.K, Nat.card S.alphabet ≤ (n+2)^e

theorem calls (p : Params) (s : Scale) (t : ℕ) (h : Good p s.T t) :
    ∀ r < s.T, p.CanPatch (width t s r) := by
  intro r hr
  rw [CanPatch, bits]
  exact h r hr

theorem simultaneous (p : Params) (e : ℕ) (ha : p.a = 2^(Two.size+1))
    (sep : Separators p e) :
    ∀ᶠ s in large, ¬ (Good p s.T 100 ∧ Good p s.T 10000) := by
  let : HasPanelCert := @HasPanelCert.assemblyStep HasNames.assemblyStep
  let : HasOpenLift := HasOpenLift.assemblyStep
  let : SparseGenus := SparseGenus.assemblyStep
  filter_upwards [prepare p Two.size Two.volumeA 100 e ha,
    prepare p Two.size Recut.recutIndex 10000 e ha] with s readyA readyB both
  have a := readyA (calls _ _ _ both.1)
  have b := readyB (calls _ _ _ both.2)
  have h : 0 < s.arity := (Nat.mul_pos s.L_pos s.n_pos).trans_le (Nat.le_add_left ..)
  exact Two.pointwise s ⟨fun _ small => a.compress
      (fun r _ => sep (area Two.size s r)) (fun _ => h) (fun _ => small),
    fun _ small => b.compress (fun r _ => sep (area Two.size s r))
      Recut.terminals_pos small⟩

theorem eventually_dominated (k : ℕ) : ∀ᶠ T : ℕ in atTop, T ^ k < 2 ^ T := by
  have small := tendsto_pow_const_div_const_pow_of_one_lt k (r := 2) (by norm_num)
  filter_upwards [small.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1))]
    with T h
  have h' : (T:ℝ)^k < 2^T := by
    simpa only [one_mul] using (div_lt_iff₀ (by positivity : (0:ℝ) < 2^T)).mp h
  exact_mod_cast h'

theorem every_scale : ∀ᶠ T : ℕ in atTop, ∃ s : Scale, s.T = T := by
  filter_upwards [eventually_gt_atTop horizon, eventually_dominated horizon] with T hT h''
  exact ⟨⟨T, fun i => 2^(i*T), fun _ => rfl, horizon, le_rfl, hT,
    by simpa only [one_mul] using h''⟩,rfl⟩

def parameters (a : ℕ) (ha : 0 < a) (K M : ℕ) (hk : 0 < K) : Params :=
  ⟨a, K, M, ha, hk⟩

def Fails (p : Params) (T : ℕ) := ¬ (Good p T 100 ∧ Good p T 10000)

theorem windows (a : ℕ) (ha : 0 < a) (hsz : a = 2^(Two.size+1)) : ∃ K, ∃ hk : 0 < K, ∀ M,
    ∀ᶠ T in atTop, Fails (parameters a ha K M hk) T := by
  obtain ⟨K,e,hK,sep⟩ := @HasSeparator.scheme HasSeparator.assemblyStep (12 * a)
  refine ⟨K,hK,fun M => ?_⟩
  have h := simultaneous (parameters a ha K M hK) e hsz sep
  filter_upwards [every_scale, eventually_comap.mp h] with T s hs
  obtain ⟨s,rfl⟩ := s
  exact hs s rfl

/-- Both libraries can draw from the first schedule if it succeeds twice. -/
theorem rescale (p : Params) (T : ℕ) (h : Good p (97*T) 100) :
    Good p T 10000 := by
  intro r hr
  rw [show step 10000 T r = step 100 (97*T) (17*T+r) by unfold step; omega]
  exact h _ (by omega)

theorem single (p : Params) (T : ℕ) (h : Fails p T) :
    ¬ (Good p T 100 ∧ Good p (97*T) 100) :=
  fun q => h ⟨q.1,rescale p T q.2⟩

theorem missed (p : Params) (T : ℕ) (h : Fails p T) :
    ∃ t, (t = 100 ∨ t = 10000) ∧ ∃ r < T,
      ¬ Patch.CanExpand p.K p.M p.L p.H (2 ^ step t T r) := by
  by_contra! hl
  exact h ⟨hl _ (Or.inl rfl),hl _ (Or.inr rfl)⟩

theorem residue (p : Params) (h : ∀ᶠ T in atTop, Fails p T) (a N : ℕ) :
    ∃ k ≥ N, k % 12 = a % 12 ∧ ¬ Patch.CanExpand p.K p.M p.L p.H (2 ^ k) := by
  obtain ⟨b,hb⟩ := eventually_atTop.mp h
  let T := 12 * (N+b+1) + 5 * (a+11)
  obtain ⟨t,ht,r,_,hr⟩ := missed p T (hb _ (by unfold T; omega))
  refine ⟨step t T r,?_,?_,hr⟩ <;> rcases ht with rfl | rfl <;>
    unfold step T <;> omega

theorem exclude (a : ℕ) (ha : 0 < a) (hsz : a = 2^(Two.size+1)) : ¬ PatchRule := by
  intro rule
  obtain ⟨K,hk,h⟩ := windows a ha hsz
  obtain ⟨M,_,hM⟩ := rule K
  let p := parameters a ha K M hk
  obtain ⟨b,hb⟩ := eventually_atTop.mp (hM p.L p.H p.ML (p.ML.trans_le p.LH))
  obtain ⟨k,hk',_,no⟩ := residue p (h M) 0 b
  exact no (hb _ (hk'.trans (Nat.lt_two_pow_self).le))

theorem choose_parameter (n : ℕ) : ∃ a : ℕ, 0 < a ∧ a = 2^n :=
  ⟨_,Nat.pow_pos (by decide : 0 < 2),rfl⟩

theorem not_patch : ¬ PatchRule := by
  obtain ⟨a,ha,hsz⟩ := choose_parameter (Two.size+1)
  exact exclude a ha hsz

theorem no_crossing : NoCrossing :=
  ⟨fun h => not_patch (CrossingImpliesPatch.assemblyStep h)⟩

end PrimeOrb.Schedule
end
#print axioms PrimeOrb.Schedule.simultaneous
#print axioms PrimeOrb.Schedule.every_scale
#print axioms PrimeOrb.Schedule.windows
#print axioms PrimeOrb.Schedule.single
#print axioms PrimeOrb.Schedule.missed
#print axioms PrimeOrb.Schedule.residue
#print axioms PrimeOrb.Schedule.not_patch
#print axioms PrimeOrb.Schedule.no_crossing
