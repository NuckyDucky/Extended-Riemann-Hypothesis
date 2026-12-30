import Batteries.Tactic.OpenPrivate
import OrbWindows
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.DSLGrid
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bound

/-!
# Tight schedules with the original output types

The construction of the second slab and compressed phase adapts
Tensor/Diagonal/PhaseBSlabs and PhaseBOutput, OpenAI math revision
0a7d702ba75db81ba09de7600adeefcd637588c1 (Apache-2.0).
Here the slab and its compressed output use different width indices.
-/

noncomputable section
namespace PrimeOrb.Tight
open Filter OAI.NumberTheory.Transcendence.Tensor.Diagonal
open Grammar Grammar.Params PrimeOrb.Schedule
open private Recut.Starter.codec_fast Recut.Starter.lab_easy
  Recut.Starter.wt_easy Recut.Starter.wt_bound Recut.Starter.compiled_sum
  from OAI.NumberTheory.Transcendence.Tensor.Diagonal.PhaseBSlabs

set_option exponentiation.threshold 6100
set_option linter.concreteInstances false
set_option maxHeartbeats 2100000
set_option maxRecDepth 6500
variable {s : Scale}

theorem slabs (u : Recut.Starter s) :
    ∃ S : (n : Recut.Index s) → Slab (Recut.terminals n),
      (∀ n, (S n).Small (s.B Two.size) (s.B 1002)) ∧
      (∀ j : u.Job, (S j.index).value (u.bits j) = u.factor j) := by
  choose S small value using fun n => (Recut.Starter.codec_fast u n).slab
    ((Recut.Starter.lab_easy u n).mono (Nat.zero_le _)) (Recut.Starter.wt_easy u n) (Recut.Starter.wt_bound u n)
  refine ⟨S, fun n => (small n).mono ?_ (by diag_bound s),
    fun j => (value _ _).trans (Recut.Starter.compiled_sum u j)⟩
  unfold Two.size
  diag_bound s [n.isLt]

def Second (s : Scale) : Prop :=
  ∀ S : (n : Recut.Index s) → Slab (Recut.terminals n),
    (∀ n, (S n).Small (s.B Two.size) (s.B 1002)) →
    Nonempty (Compression s Recut.recutIndex 10000 S)

theorem second (h : Second s) (A : Soup s) (small : A.SmallA) (fast : A.FastA) :
    ∃ B : Soup s, B.SmallB ∧ B.FastB ∧ ∀ x, Near (1/4) (A.val x) (B.val x) := by
  obtain ⟨f⟩ := fast
  let u : Recut.Starter s := ⟨A, small, f⟩
  obtain ⟨S,hs,spec⟩ := slabs u
  obtain ⟨c⟩ := h S hs
  let E : Recut.Stage u := ⟨S,spec,c⟩
  refine ⟨E.output, E.small, E.fast, fun x => ?_⟩
  rw [E.value_eq]
  exact E.value_near x

theorem pointwise (s : Scale) (a : Two.First s) (b : Second s) : False := by
  let : SparseGenus := SparseGenus.assemblyStep
  let : HasMeso := @HasMeso.assemblyStep Graded.Numeric.assemblyStep
  obtain ⟨F,hfast,switch⟩ := Host.assemblyStep s
  obtain ⟨A,small,fast,before⟩ := Two.first a F hfast
  obtain ⟨B,hsize,hrun,after⟩ := second b A small fast
  obtain ⟨x,jump⟩ := switch B hsize hrun
  have h := ((before x).trans (after x)).diag jump
  norm_num at h

theorem simultaneous (p : Params) (e : ℕ) (ha : p.a = 2^(Two.size+1))
    (sep : Separators p e) :
    ∀ᶠ s in large, ¬ (Good p s.T 186 ∧ Good p s.T 1002) := by
  let : HasPanelCert := @HasPanelCert.assemblyStep HasNames.assemblyStep
  let : HasOpenLift := HasOpenLift.assemblyStep
  let : SparseGenus := SparseGenus.assemblyStep
  filter_upwards [prepare p Two.size Two.volumeA 186 e ha,
    prepare p Two.size Recut.recutIndex 1002 e ha] with s readyA readyB both
  have a := readyA (calls _ _ _ both.1)
  have b := readyB (calls _ _ _ both.2)
  have h : 0 < s.arity := (Nat.mul_pos s.L_pos s.n_pos).trans_le (Nat.le_add_left ..)
  exact pointwise s (fun _ small => a.compressAs 100 (by decide)
      (fun r _ => sep (area Two.size s r)) (fun _ => h) (fun _ => small.mono le_rfl (s.B_mono (by decide))))
    (fun _ small => b.compressAs 10000 (by decide) (fun r _ => sep (area Two.size s r))
      Recut.terminals_pos small)

def Fails (p : Params) (T : ℕ) := ¬ (Good p T 186 ∧ Good p T 1002)

theorem windows (a : ℕ) (ha : 0 < a) (hsz : a = 2^(Two.size+1)) : ∃ K, ∃ hk : 0 < K, ∀ M,
    ∀ᶠ T in atTop, Fails (parameters a ha K M hk) T := by
  obtain ⟨K,e,hK,sep⟩ := @HasSeparator.scheme HasSeparator.assemblyStep (12 * a)
  refine ⟨K,hK,fun M => ?_⟩
  have h := simultaneous (parameters a ha K M hK) e hsz sep
  filter_upwards [every_scale, eventually_comap.mp h] with T s hs
  obtain ⟨s,rfl⟩ := s
  exact hs s rfl

theorem missed (p : Params) (T : ℕ) (h : Fails p T) :
    ∃ t, (t = 186 ∨ t = 1002) ∧ ∃ r < T,
      ¬ Patch.CanExpand p.K p.M p.L p.H (2 ^ step t T r) := by
  by_contra! hl
  exact h ⟨hl _ (Or.inl rfl),hl _ (Or.inr rfl)⟩

theorem bounded (p : Params) (T : ℕ) (h : Fails p T) :
    ∃ k, 187*T+1 ≤ k ∧ k ≤ 1015*T ∧ k % 12 = (1+7*T) % 12 ∧
      ¬ Patch.CanExpand p.K p.M p.L p.H (2^k) := by
  obtain ⟨t,ht,r,hr,no⟩ := missed p T h
  refine ⟨step t T r,?_,?_,?_,no⟩ <;> rcases ht with rfl | rfl <;> unfold step <;> omega

end PrimeOrb.Tight
end
#print axioms PrimeOrb.Tight.slabs
#print axioms PrimeOrb.Tight.pointwise
#print axioms PrimeOrb.Tight.simultaneous
#print axioms PrimeOrb.Tight.windows
#print axioms PrimeOrb.Tight.bounded
