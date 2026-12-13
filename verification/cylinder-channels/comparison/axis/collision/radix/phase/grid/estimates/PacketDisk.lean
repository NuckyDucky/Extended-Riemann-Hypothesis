import FiniteGridERH

/-!
# Uniform recovery of two entire functions on any fixed disk

The decoder below sees just one array. The j-th coefficient uses its
first j+1 rows. On any fixed disk the total error, including the
Taylor tail, decays geometrically. The constant and starting index
may depend on the two functions, the measurements and the disk.
-/
noncomputable section
namespace FieldTarget.FiniteGrid.PacketDisk
open Filter Topology Recovery Recovery.Joint CylinderWire
open Prefix (rate)

def outerMass (H : ℂ → ℂ) (R : ℝ) :=
  ∑' j, ‖taylor H j‖ * (2*R)^j

variable {H G : ℂ → ℂ} {u v : ℕ → ℂ} {R : ℝ}

theorem outer_summable (h : Differentiable ℂ H) (hr : 0 ≤ R) :
    Summable (fun j => ‖taylor H j‖ * (2*R)^j) := by
  have ht := (expansion h (1+((2*R:ℝ):ℂ))).summable.norm
  simpa only [add_sub_cancel_left,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg hr,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] using ht

theorem tail (h : Differentiable ℂ H) (hr : 0 ≤ R) (k : ℕ) {s : ℂ} (hs : ‖s-1‖ ≤ R) :
    ‖H s - ∑ j ∈ Finset.range (k+1), taylor H j * (s-1)^j‖ ≤
      rate k * outerMass H R := by
  let f := fun j => taylor H j * (s-1)^j
  have hf : HasSum f (H s) := expansion h s
  have hi : Function.Injective (fun j : ℕ => j + (k+1)) :=
    fun _ _ he => Nat.add_right_cancel he
  have he : H s = (∑ j ∈ Finset.range (k+1), taylor H j * (s-1)^j) +
      ∑' j, f (j+(k+1)) :=
    hf.tsum_eq.symm.trans (hf.summable.sum_add_tsum_nat_add (k+1)).symm
  have ht := (hf.summable.comp_injective hi).norm
  have hp := (Prefix.rate_pos k).le
  rw [he,add_sub_cancel_left,outerMass,← tsum_mul_left]
  refine (norm_tsum_le_tsum_norm ht).trans (Summable.tsum_le_tsum_of_inj
    (fun j => j + (k+1)) hi (fun _ _ => by positivity) ?_ ht ((outer_summable h hr).mul_left _))
  intro j
  dsimp [f]
  rw [norm_mul,norm_pow,mul_left_comm (rate k)]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  refine (pow_le_pow_left₀ (norm_nonneg _) hs _).trans ?_
  let l := j + (k + 1)
  calc
    _ = (1/2:ℝ)^l * (2*R)^l := by rw [← mul_pow,show (1/2:ℝ)*(2*R)=R by ring]
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one
      (by norm_num) (by norm_num) (show k ≤ l by unfold l; omega)) (by positivity)

theorem uniform (h : Differentiable ℂ H) (a : Accurate H u) (hr : 0 ≤ R) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ᶠ k : ℕ in atTop, ∀ s : ℂ, ‖s-1‖ ≤ R →
      ‖approximation u k s - H s‖ ≤ L * rate k := by
  obtain ⟨L,hL,late⟩ := disk h a
  have hm : 0 ≤ outerMass H R := tsum_nonneg (fun _ => by positivity)
  refine ⟨L+outerMass H R,add_nonneg hL hm,?_⟩
  filter_upwards [late,tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop R)]
    with k hk hR
  intro s hs
  rw [add_mul,mul_comm (outerMass H R)]
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    (add_le_add (hk s (hs.trans hR)) ?_)
  rw [norm_sub_rev]
  exact tail h hr k hs

def firstRows {j k : ℕ} (hj : j ≤ k) (P : Slot k 1 → ℂ) : Slot j 1 → ℂ :=
  fun a => P (Fin.castLE (Nat.succ_le_succ hj) a.1,a.2)

theorem first_packet (u v : ℕ → ℂ) {j k : ℕ} (hj : j ≤ k) (n : ℕ) :
    firstRows hj (packet u v k n) = packet u v j n := rfl

def decode (k : ℕ) (P : Slot k 1 → ℂ) (b : Word 1) (s : ℂ) :=
  ∑ j : Fin (k+1), (stage k : ℂ)^j.val *
    (readerOf (Fin.last j.val,b) ⬝ᵥ firstRows (Nat.le_of_lt_succ j.isLt) P) * (s-1)^j.val

theorem decode_eq (u v : ℕ → ℂ) (k : ℕ) (b : Word 1) (s : ℂ) :
    decode k (packet u v k (stage k)) b s =
      ∑ j ∈ Finset.range (k+1), readAt u v b j (stage k) * (s-1)^j := by
  rw [decode,← Fin.sum_univ_eq_sum_range]
  simp only [first_packet,readAt]

theorem joint (h : Differentiable ℂ H) (g : Differentiable ℂ G)
    (a : Accurate H u) (b : Accurate G v) (hr : 0 ≤ R) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ᶠ k : ℕ in atTop, ∀ s : ℂ, ‖s-1‖ ≤ R →
      let P := packet u v k (stage k)
      ‖decode k P topSlot s - H s‖ + ‖decode k P baseSlot s - G s‖ ≤ L * rate k := by
  obtain ⟨A,hA,ht⟩ := uniform h a hr
  obtain ⟨B,hB,hb⟩ := uniform g b hr
  refine ⟨A+B,add_nonneg hA hB,?_⟩
  filter_upwards [ht,hb] with k hk hl
  intro s hs
  simp only [decode_eq,top_read,base_read,add_mul]
  exact add_le_add (hk s hs) (hl s hs)

open OAI.NumberTheory.ExtendedRiemannHypothesis

theorem fields (K F : Type) [Field K] [NumberField K] [Field F] [NumberField F]
    (hr : 0 ≤ R) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ᶠ k : ℕ in atTop, ∀ s : ℂ, ‖s-1‖ ≤ R →
      let P := packet (Prefix.value K) (Prefix.value F) k (stage k)
      ‖decode k P topSlot s - field K s‖ + ‖decode k P baseSlot s - field F s‖ ≤ L * rate k := by
  obtain ⟨f,hf,_⟩ := existsContinuation K
  obtain ⟨g,hg,_⟩ := existsContinuation F
  rw [field_eq hf,field_eq hg]
  exact joint (Series.entire hf) (Series.entire hg) (Prefix.precision hf) (Prefix.precision hg) hr

end FieldTarget.FiniteGrid.PacketDisk
end

#print axioms FieldTarget.FiniteGrid.PacketDisk.outer_summable
#print axioms FieldTarget.FiniteGrid.PacketDisk.tail
#print axioms FieldTarget.FiniteGrid.PacketDisk.uniform
#print axioms FieldTarget.FiniteGrid.PacketDisk.first_packet
#print axioms FieldTarget.FiniteGrid.PacketDisk.decode_eq
#print axioms FieldTarget.FiniteGrid.PacketDisk.joint
#print axioms FieldTarget.FiniteGrid.PacketDisk.fields
