import PrimeOrbFlatten29
import PrimeOrbWebList29
import PrimeOrbEvery29
import PrimeOrbEndpoint29
import PrimeOrbDigitBudget29

/-!
# The web obstruction is equivalent to the original integer tests

One sequence of widths handles all reciprocal chunk sizes and even a
growing height parameter. Load alone suffices for smaller chunks. The
initial square has a single state of weight one, with no free data in
the target evaluation. The coefficient of each loose leaf may be real.
-/
noncomputable section
namespace PrimeOrb.Square
open Filter FieldTarget FieldTarget.CylinderTest
open OAI.NumberTheory.Transcendence.Tensor.Diagonal
open Patch Crossing
set_option maxHeartbeats 2000000
set_option maxRecDepth 7000

variable {w C D H k d : ℕ} {P : Polygon 4 w 4}

theorem reject (hw : 0 < w) (test : Tests C D w) (p : Input P)
    (pay : 2^(d+k) * (2*H*w+1)^4 ≤ 2^(w/D)) :
    ¬ Loose P k ((max C 1+4)*w) d H := by
  intro loose
  obtain ⟨I,fin,t,b,count,small,app⟩ := columns p loose
  obtain ⟨f,box,kill,ne⟩ := DigitBudget.lift test t small
    ((Nat.mul_le_mul_right _ count).trans pay)
  apply ne
  refine Endpoint.sharp hw (by omega : 0 < max C 1) f ?_
    (fun i => CylinderTest.read (t i)) b kill app
  exact fun x => (box x).trans (pow_le_pow_right₀ (by decide)
    (Nat.mul_le_mul_right _ (le_max_left ..)))

/-- At each good width all of the following bounds apply to one square.
Only the first conjunct forgets the move record. -/
def Holds (P : Polygon 4 w 4) (A D H : ℕ) : Prop :=
  (∀ k ≤ w/reserve D, ¬ Loose P k (A*w) (w/(D+1)) H) ∧
  (∀ J : ℕ, 0 < J → ¬ Flat P (w/J) (A*w) (w/(D+1)) H)

theorem all_chunks (hw : 0 < w) (hD : 0 < D) (test : Tests C D w) (p : Input P)
    (large : reserve D * reserve D ≤ w)
    (scale : 2*w+1 ≤ 2^(w/(reserve D*8))) (height : H ≤ 2^(w/(reserve D*8))) :
    Holds P (max C 1+4) D H := by
  have low (k) (hk : k ≤ w/reserve D) :=
    reject hw test p (allocate hD (le_refl _) hk scale height)
  refine ⟨low,fun J hj h => ?_⟩
  rcases every (reserve_pos hD) large hj with small|rem
  · exact low _ small h.loose
  · exact low _ rem (residual p h)

def Uniform : Prop :=
  ∃ A D : ℕ, 0 < D ∧ ∃ᶠ w : ℕ in atTop,
    ∀ P : Polygon 4 w 4, Input P → ∀ H ≤ 2^(w/(reserve D*8)), Holds P A D H

theorem uniform (h : Separation) : Uniform := by
  obtain ⟨C,D,hD,tests⟩ := h
  refine ⟨max C 1+4,D,hD,?_⟩
  refine (tests.and_eventually ((eventually_gt_atTop 0).and (late hD))).mono ?_
  rintro w ⟨test,hw,large,scale⟩ P p H height
  exact all_chunks hw hD test p large scale height

theorem Uniform.loose (h : Uniform) : LooseWeb := by
  obtain ⟨A,D,hD,freq⟩ := h
  have ht := reserve_pos hD
  refine ⟨4,0,A,D+1,reserve D,Nat.succ_pos _,ht,fun H => ?_⟩
  refine (freq.and_eventually (eventually_exp 0 H _ (Nat.mul_pos ht (by decide : 0 < 8)))).mono ?_
  rintro w ⟨all,big⟩
  obtain ⟨P,p⟩ := build w
  exact ⟨4,P,p.1,(all P p H (by simpa using big)).1 _ le_rfl⟩

theorem uniform_iff : Uniform ↔ Separation := ⟨fun h => h.loose.separation,uniform⟩

theorem loose_iff : LooseWeb ↔ Separation :=
  ⟨LooseWeb.separation,fun h => (uniform h).loose⟩

theorem hard_iff : HardWeb ↔ Separation :=
  ⟨HardWeb.separation,fun h => (uniform h).loose.hard⟩

theorem fixed (h : Separation) (J : ℕ) (hj : 0 < J) :
    ∃ A D : ℕ, 0 < D ∧ ∃ᶠ w : ℕ in atTop,
      ∃ P : Polygon 4 w 4, Input P ∧
        ∀ H ≤ 2^(w/(reserve D*8)), ¬ Flat P (w/J) (A*w) (w/(D+1)) H := by
  obtain ⟨A,D,hD,freq⟩ := uniform h
  refine ⟨A,D,hD,freq.mono fun w all => ?_⟩
  obtain ⟨P,p⟩ := build w
  exact ⟨P,p,fun H hH => (all P p H hH).2 J hj⟩

end PrimeOrb.Square
end

#print axioms PrimeOrb.Square.reject
#print axioms PrimeOrb.Square.all_chunks
#print axioms PrimeOrb.Square.uniform_iff
#print axioms PrimeOrb.Square.loose_iff
#print axioms PrimeOrb.Square.hard_iff
#print axioms PrimeOrb.Square.fixed
