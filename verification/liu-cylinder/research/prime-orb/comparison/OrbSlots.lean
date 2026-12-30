import Batteries.Tactic.OpenPrivate
import OrbWide
import OrbFlex
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.DSLGrid
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bound

/-!
# First and second stages with their own input and output sizes

The construction of the second slab and compressed phase adapts
Tensor/Diagonal/PhaseBSlabs and PhaseBOutput, OpenAI math revision
0a7d702ba75db81ba09de7600adeefcd637588c1 (Apache-2.0).
The second stage starts at its actual slab width plus the ten-bit
encoding overhead. The output bounds used by the host do not change.
-/

noncomputable section
namespace PrimeOrb.Slots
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
      (∀ n, (S n).Small (s.B Two.size) (s.B 1000 + 10)) ∧
      (∀ j : u.Job, (S j.index).value (u.bits j) = u.factor j) := by
  choose S small value using fun n => (Recut.Starter.codec_fast u n).slab
    ((Recut.Starter.lab_easy u n).mono (Nat.zero_le _)) (Recut.Starter.wt_easy u n) (Recut.Starter.wt_bound u n)
  refine ⟨S, fun n => (small n).mono ?_ le_rfl,
    fun j => (value _ _).trans (Recut.Starter.compiled_sum u j)⟩
  unfold Two.size
  diag_bound s [n.isLt]

def Second (s : Scale) : Prop :=
  ∀ S : (n : Recut.Index s) → Slab (Recut.terminals n),
    (∀ n, (S n).Small (s.B Two.size) (s.B 1000 + 10)) →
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

theorem pointwise (s : Scale) (a : Wide.First s) (b : Second s) : False := by
  let : SparseGenus := SparseGenus.assemblyStep
  let : HasMeso := @HasMeso.assemblyStep Graded.Numeric.assemblyStep
  obtain ⟨F,hfast,switch⟩ := Host.assemblyStep s
  obtain ⟨A,small,fast,before⟩ := Wide.first a F hfast
  obtain ⟨B,hsize,hrun,after⟩ := second b A small fast
  obtain ⟨x,jump⟩ := switch B hsize hrun
  have h := ((before x).trans (after x)).diag jump
  norm_num at h

/-- The right endpoint is included. The stride leaves exactly twelve
bits to cover the next call to the grammar. -/
def gap (n : ℕ) := n+13

def Available (p : Params) (n start R : ℕ) : Prop :=
  ∀ r < R, ∃ W, 2^(start + gap n*r) ≤ W ∧ W ≤ 2^(start + gap n*r+n+1) ∧ p.CanPatch W

theorem select {p : Params} {n start R : ℕ} (success : Available p n start R) :
    ∃ W : ℕ → ℕ, (∀ r, 2^(start + gap n*r) ≤ W r ∧ W r ≤ 2^(start + gap n*r+n+1)) ∧
      (∀ r < R, p.CanPatch (W r)) := by
  have hall : ∀ r, ∃ w, (2^(start + gap n*r) ≤ w ∧ w ≤ 2^(start + gap n*r+n+1)) ∧
      (r < R → p.CanPatch w) := by
    intro r
    by_cases hr : r < R
    · obtain ⟨w,l,h,c⟩ := success r hr
      exact ⟨w,⟨l,h⟩,fun _ => c⟩
    · exact ⟨_,⟨le_rfl,Nat.pow_le_pow_right (by decide) (by omega)⟩,fun h => (hr h).elim⟩
  choose W h c using hall
  exact ⟨W,h,c⟩

theorem rise {W : ℕ → ℕ} {n start : ℕ}
    (h : ∀ r, 2^(start + gap n*r) ≤ W r ∧ W r ≤ 2^(start + gap n*r+n+1)) (r : ℕ) :
    4096 * W r ≤ W (r+1) := by
  calc
    _ ≤ 2^12 * 2^(start + gap n*r+n+1) := Nat.mul_le_mul_left _ (h r).2
    _ = 2^(start + gap n*(r+1)) := by
      rw [← pow_add, Nat.mul_succ]
      congr 1
      unfold gap
      omega
    _ ≤ _ := (h (r+1)).1

theorem finish {K w v R h : ℕ} (late : 4*(K+4) ≤ 2^R) (small : w ≤ 2^v)
    (budget : 2^(R+v)/4 ≤ h) : (K+1)*w+3 ≤ h := by
  apply le_trans _ budget
  rw [Nat.le_div_iff_mul_le (by decide : 0 < 4), pow_add]
  have a := Nat.mul_le_mul_right (2^v) late
  have b := Nat.mul_le_mul_left (K+1) small
  have c : 1 ≤ (2:ℕ)^v := Nat.pow_pos (by decide)
  nlinarith only [a,b,c]

theorem route {p : Params} {m z e R n start u h : ℕ} {s : Scale}
    (bd : Flex.Bounds p m z e s) (rounds : 0 < R) (stop : R ≤ s.T)
    (late : 4*(p.K+4) ≤ 2^R) (shrink : 1 < p.a) (stock : s.B m ≤ p.a^R)
    (initial : m*s.T+u ≤ 2^start) (lower : s.T ≤ start)
    (upper : start + gap n*R + n + 1 ≤ 1006*s.T)
    (budget : 2^(R + (start + gap n*R+n+1))/4 ≤ h) (calls : Available p n start R) :
    ∃ W, Flex.Path p m z e s R u h W := by
  obtain ⟨W,hW,go⟩ := select calls
  refine ⟨W,bd,rounds,stop,shrink,stock,?_,?_,?_,fun r _ => rise hW r,go,
    finish late (hW R).2 budget⟩
  · rw [s.B_eq,← pow_add]
    apply Nat.pow_le_pow_right (by decide)
    exact initial.trans (by simpa using (hW 0).1 : 2^start ≤ W 0)
  · intro r _
    rw [s.B_one]
    exact (Nat.pow_le_pow_right (by decide) (by omega)).trans (hW r).1
  · intro r hr
    have := Nat.mul_le_mul_left (gap n) hr
    apply le_trans (hW r).2
    apply le_trans _ (start_width 1005 s s.T)
    rw [s.B_eq]
    exact Nat.pow_le_pow_right (by decide) (by omega)

end PrimeOrb.Slots
end
#print axioms PrimeOrb.Slots.pointwise
#print axioms PrimeOrb.Slots.rise
#print axioms PrimeOrb.Slots.route
