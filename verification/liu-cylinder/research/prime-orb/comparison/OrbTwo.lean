import Batteries.Tactic.OpenPrivate
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.PhaseA
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.PhaseAWeave
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.PhaseALoomHost
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.PhaseBOutput
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.PhaseBSlabs
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.HostSimulate
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.DiskRouting
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.SeparatorMeso
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.SeparatorNumeric

/-!
# A pointwise obstruction with two specified compression calls

Adapted from OpenAI math, Tensor/Diagonal/{PhaseA,PhaseBSlabs,
PhaseBOutput,Final}, revision 0a7d702ba75db81ba09de7600adeefcd637588c1,
Apache-2.0. The two calls have a common size bound. The first library
has one member. The second has its specified index and terminal family.
Neither call asks for all libraries or any second scale.
-/
noncomputable section
namespace PrimeOrb.Two
open OAI.NumberTheory.Transcendence.Tensor.Diagonal
open private PhaseA.p PhaseA.z PhaseA.arity_pos PhaseA.host_slab PhaseA.bus
  PhaseA.small PhaseA.near PhaseA.Comp
  from OAI.NumberTheory.Transcendence.Tensor.Diagonal.PhaseA
set_option linter.concreteInstances false
set_option exponentiation.threshold 6000
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000

abbrev volumeA := peak + 10^10
abbrev size := (10:ℕ)^1400

def First (s : Scale) : Prop :=
  ∀ a : Slab s.arity, a.Small (s.B size) (s.B 100) →
    Nonempty (Grammar.Compression s volumeA 100 (fun _ : Unit => a))

def Second (s : Scale) : Prop :=
  ∀ S : (n : Recut.Index s) → Slab (Recut.terminals n),
    (∀ n, (S n).Small (s.B size) (s.B 10000)) →
    Nonempty (Grammar.Compression s Recut.recutIndex 10000 S)

variable {s : Scale}

theorem first [SparseGenus] [HasMeso] (h : First s) (F : Host s) (hf : F.Fast) :
    ∃ A : Soup s, A.SmallA ∧ A.FastA ∧ ∀ x, Near (1/4) (F.val x) (A.val x) := by
  obtain ⟨a,small_a,ha⟩ := PhaseA.host_slab hf
  have hw : PhaseA.p ≤ size := Nat.pow_le_pow_right (by decide : 0 < 10) (by decide)
  obtain ⟨c⟩ : Nonempty (PhaseA.Comp a) :=
    h a (small_a.mono (s.B_mono hw) le_rfl)
  obtain ⟨A,sa,fa,v⟩ := Loom.exists_soup ((PhaseA.small c).fast)
    ((PhaseA.bus c).regular (PhaseA.bus c).correct)
  exact ⟨A,sa,fa,fun x => by rw [v]; exact PhaseA.near c ha x⟩

theorem second (h : Second s) (A : Soup s) (small : A.SmallA) (fast : A.FastA) :
    ∃ B : Soup s, B.SmallB ∧ B.FastB ∧ ∀ x, Near (1/4) (A.val x) (B.val x) := by
  obtain ⟨f⟩ := fast
  let u : Recut.Starter s := ⟨A, small, f⟩
  obtain ⟨S,hs,spec⟩ := u.slabs
  obtain ⟨c⟩ := h S hs
  let E : Recut.Stage u := ⟨S,spec,c⟩
  refine ⟨E.output, E.small, E.fast, fun x => ?_⟩
  rw [E.value_eq]
  exact E.value_near x

theorem obstruction [SparseGenus] [HasMeso] (host : HostDiagonal) (s : Scale)
    (a : First s) (b : Second s) : False := by
  obtain ⟨F,hfast,switch⟩ := host s
  obtain ⟨A,small,fast,before⟩ := first a F hfast
  obtain ⟨B,hsize,hrun,after⟩ := second b A small fast
  obtain ⟨x,jump⟩ := switch B hsize hrun
  have h := ((before x).trans (after x)).diag jump
  norm_num at h

theorem pointwise (s : Scale) : ¬ (First s ∧ Second s) := by
  let : SparseGenus := SparseGenus.assemblyStep
  let : HasMeso := @HasMeso.assemblyStep Graded.Numeric.assemblyStep
  exact fun h => obstruction Host.assemblyStep s h.1 h.2

theorem not_compressible : ¬ HasCompression := by
  intro h
  obtain ⟨ta, a⟩ := h size volumeA 100 le_rfl
  obtain ⟨tb, b⟩ := h size Recut.recutIndex 10000 (by decide)
  obtain ⟨s,hs⟩ := Scale.exists_large (max ta tb)
  obtain ⟨ha,hb⟩ := max_le_iff.mp hs
  exact pointwise s ⟨fun _ small => a s ha _ (fun _ => PhaseA.arity_pos s) (fun _ => small),
    fun S small => b s hb S Recut.terminals_pos small⟩

end PrimeOrb.Two
end
#print axioms PrimeOrb.Two.first
#print axioms PrimeOrb.Two.second
#print axioms PrimeOrb.Two.obstruction
#print axioms PrimeOrb.Two.pointwise
#print axioms PrimeOrb.Two.not_compressible
