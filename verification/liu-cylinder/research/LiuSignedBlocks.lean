import LiuBlocks
import LiuCylinderReturn
import LiuOriginalProbe

/-!
Signed blocks in the original base-minus-upper cylinder convention.
The coefficients here are the existing marks P−4s, before any log p weight.
The support rule for odd exponents requires a unit modulo 12.
Every block is a finite set of events. Its weights are supplied separately.
-/

noncomputable section
namespace LiuSignedBlocks
open CylinderWeilTrace CylinderWeilTrace.Liu FieldTarget FieldTarget.RingPaint.Probes
open Finset Filter Topology

theorem unit_square {r : ZMod 12} (hr : IsUnit r) : r^2 = 1 := by
  obtain ⟨u,rfl⟩ := hr
  exact (show ∀ a b : ZMod 12, a*b = 1 → a^2 = 1 by decide +kernel) _ _ u.val_inv

theorem residue_gate {r : ZMod 12} (hr : IsUnit r) (k : ℕ) :
    r^k ≠ 1 ↔ Odd k ∧ r ≠ 1 := by
  rw [pow_eq_pow_mod k (unit_square hr),Nat.odd_iff]
  rcases (show k % 2 = 0 ∨ k % 2 = 1 by omega) with h|h <;> simp [h]

/-- The coefficient table holds for all residues. The sign is that of P−4s. -/
theorem table (g : RootPerm) (r : ZMod 12) (k : ℕ) :
    balanced g r k = if r^k ≠ 1 then
      (if g^k = 1 then 16 else if s3StandardTrace (g^k) = -1 then -8 else 0) else 0 := by
  have hp : ∀ u : RootPerm, 8*s3StandardTrace u =
      (if u = 1 then 16 else if s3StandardTrace u = -1 then -8 else 0) := by decide +kernel
  rw [(channels g r k).2.1, ← hp]
  unfold sexticRelativeMark
  by_cases h : r^k = 1 <;> simp [h]
  ring

theorem support (g : RootPerm) {r : ZMod 12} (hr : IsUnit r) (k : ℕ) :
    balanced g r k = if Odd k ∧ r ≠ 1 then 8*s3StandardTrace (g^k) else 0 := by
  simp only [← residue_gate hr k]
  rw [(channels g r k).2.1]
  unfold sexticRelativeMark
  by_cases h : r^k = 1 <;> simp [h]
  ring

theorem nonunit {r : ZMod 12} (hr : ¬IsUnit r) (g : RootPerm) {k : ℕ} (hk : k ≠ 0) :
    balanced g r k = 8*s3StandardTrace (g^k) := by
  have h : r^k ≠ 1 := fun he => hr (IsUnit.of_pow_eq_one he hk)
  rw [(channels g r k).2.1, ite_eq_right h, sexticRelativeMark]
  ring

/-- An actual three-cycle gives negative mass even at exponent two if
the unit restriction is dropped. This is a formal mark, not a local factor. -/
theorem even_nonunit {r : ZMod 12} (hr : ¬IsUnit r) :
    balanced (Equiv.swap 0 1 * Equiv.swap 1 2) r 2 = -8 := by
  rw [nonunit hr _ (by decide)]
  decide +kernel

theorem turn_power (g : RootPerm) (k : ℕ) :
    s3StandardTrace (g^k) = -1 ↔ (∀ i, g i ≠ i) ∧ ¬3 ∣ k := by
  have h : ∀ u : RootPerm, ∀ j : Fin 6, s3StandardTrace (u^j.val) = -1 ↔
      (∀ i, u i ≠ i) ∧ ¬3 ∣ j.val := by decide +kernel
  have hg := (show ∀ u : RootPerm, u^6 = 1 by decide +kernel) g
  rw [pow_eq_pow_mod k hg]
  exact (h g ⟨k%6,by omega⟩).trans (and_congr_right fun _ => by
    change ¬3 ∣ k % 6 ↔ ¬3 ∣ k
    omega)

def hit (g : RootPerm) (r : ZMod 12) (k : ℕ) : Prop :=
  r ≠ 1 ∧ k.Coprime 6 ∧ ∀ i, g i ≠ i

instance (g : RootPerm) (r : ZMod 12) (k : ℕ) : Decidable (hit g r k) := by
  unfold hit
  infer_instance

theorem negative_mark (g : RootPerm) {r : ZMod 12} (hr : IsUnit r) (k : ℕ) :
    max (-(balanced g r k)) 0 = if hit g r k then 8 else 0 := by
  have ht : ∀ u : RootPerm, max (-(8*s3StandardTrace u)) 0 =
      if s3StandardTrace u = -1 then 8 else 0 := by decide +kernel
  have hk : k.Coprime 6 ↔ Odd k ∧ ¬3 ∣ k := by
    have h₂ : Nat.Prime 2 := by decide
    have h₃ : Nat.Prime 3 := by decide
    rw [show 6=(2:ℕ)*3 by rfl,Nat.coprime_mul_iff_right,Nat.odd_iff]
    have a : k.Coprime 2 ↔ ¬2 ∣ k := Nat.coprime_comm.trans h₂.coprime_iff_not_dvd
    have b : k.Coprime 3 ↔ ¬3 ∣ k := Nat.coprime_comm.trans h₃.coprime_iff_not_dvd
    rw [a,b]
    omega
  rw [support g hr k]
  split
  · simp only [ht,turn_power,hit,hk]
    split_ifs <;> tauto
  · simp only [neg_zero,max_self,hit,hk]
    split_ifs <;> tauto

def neg (x : ℝ) : ℝ := max (-x) 0

theorem neg_eq (x : ℝ) : neg x = (|x|-x)/2 := by
  unfold neg
  rcases le_total 0 x with hx|hx
  · rw [max_eq_right (by linarith : -x ≤ 0),abs_of_nonneg hx]
    ring
  · rw [max_eq_left (by linarith : 0 ≤ -x),abs_of_nonpos hx]
    ring

variable {ι κ : Type}

/-- Negative mass before any cancellations. -/
def mass (s : Finset ι) (w f : ι → ℝ) : ℝ := ∑ i ∈ s, w i * neg (f i)

theorem by_cross (s : Finset ι) (w f : ι → ℝ) :
    mass s w f = crossRead s w (fun i => neg (f i)) :=
  (paired _ _ _).symm

theorem by_two (s : Finset ι) (w f : ι → ℝ) :
    mass s w f = (crossRead s w (fun i => |f i|) - crossRead s w f)/2 := by
  rw [mass,paired,paired,← sum_sub_distrib,sum_div]
  exact sum_congr rfl fun i _ => by rw [neg_eq]; ring

/-- The amount hidden by replacing a block by its signed sum. -/
theorem cancellation (s : Finset ι) (w f : ι → ℝ) :
    mass s w f - neg (crossRead s w f) =
      (crossRead s w (fun i => |f i|) - |crossRead s w f|)/2 := by
  rw [by_two,neg_eq]
  ring

theorem single_le (s : Finset ι) (w f : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i) :
    neg (crossRead s w f) ≤ mass s w f := by
  have h : |crossRead s w f| ≤ crossRead s w (fun i => |f i|) := by
    rw [paired,paired]
    apply (abs_sum_le_sum_abs _ _).trans
    exact sum_le_sum fun i hi => by rw [abs_mul,abs_of_nonneg (hw i hi)]
  linarith [cancellation s w f]

def grouped [DecidableEq κ] (s : Finset ι) (w f : ι → ℝ) (key : ι → κ) : ℝ :=
  ∑ z ∈ s.image key, neg (crossRead (s.filter fun i => key i = z) w f)

theorem grouped_le [DecidableEq κ] (s : Finset ι) (w f : ι → ℝ) (key : ι → κ)
    (hw : ∀ i ∈ s, 0 ≤ w i) :
    0 ≤ grouped s w f key ∧ grouped s w f key ≤ mass s w f := by
  constructor
  · exact sum_nonneg fun _ _ => le_max_right _ _
  · calc
      _ ≤ ∑ z ∈ s.image key, mass (s.filter fun i => key i = z) w f :=
        sum_le_sum fun _ _ => single_le _ _ _ (fun i hi => hw i (mem_filter.mp hi).1)
      _ = _ := sum_fiberwise_of_maps_to (g := key) (t := s.image key)
        (fun _ hi => mem_image_of_mem key hi) (fun i => w i * neg (f i))

theorem before_grouping (s : Finset ι) (w f : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i) :
    mass s w f = ∑ i ∈ s, neg (w i * f i) := by
  apply sum_congr rfl
  intro i hi
  rw [neg_eq,neg_eq,abs_mul,abs_of_nonneg (hw i hi)]
  ring

def mark (g : ι → RootPerm) (r : ι → ZMod 12) (k : ι → ℕ) (i : ι) : ℝ :=
  (balanced (g i) (r i) (k i) : ℝ)

theorem selected (s : Finset ι) (w : ι → ℝ)
    (g : ι → RootPerm) (r : ι → ZMod 12) (k : ι → ℕ)
    (hr : ∀ i ∈ s, IsUnit (r i)) :
    mass s w (mark g r k) = 8 * ∑ i ∈ s with hit (g i) (r i) (k i), w i := by
  rw [mass,sum_filter,mul_sum]
  apply sum_congr rfl
  intro i hi
  have hs := congrArg (fun z : ℤ => (z:ℝ)) (negative_mark (g i) (hr i hi) (k i))
  by_cases h : hit (g i) (r i) (k i)
  · have h' : neg (mark g r k i) = 8 := by
      simpa [h,neg,mark,Int.cast_max] using hs
    rw [h',ite_eq_left h,mul_comm]
  · have h' : neg (mark g r k i) = 0 := by
      simpa [h,neg,mark,Int.cast_max] using hs
    rw [h',ite_eq_right h,mul_zero,mul_zero]

/-- A cancellation example with actual marks, one fixed and one rotating.
All numbers here are finite test data. -/
theorem signed_zero :
    let f := mark (fun i : Bool => if i then Equiv.swap 0 1 * Equiv.swap 1 2 else 1)
      (fun _ => 5) (fun _ => 1)
    let w := fun i : Bool => if i then (2:ℝ) else 1
    crossRead univ w f = 0 ∧ mass univ w f = 16 := by
  have hf : balanced 1 5 1 = 16 := by decide +kernel
  have ht : balanced (Equiv.swap 0 1 * Equiv.swap 1 2) 5 1 = -8 := by decide +kernel
  norm_num [paired,mass,mark,neg,Fintype.sum_bool,hf,ht]

/-- Same integer endpoints for the mass computed before and after grouping.
The input (67) is imposed on the full pre-grouped mass. -/
theorem same_windows [DecidableEq κ] (S : ℕ → Finset ι) (w f : ι → ℝ) (key : ι → κ)
    (hw : ∀ j, ∀ i ∈ S j, 0 ≤ w i)
    (hs : LiuBlocks.condition67 (fun j => mass (S j) w f)) :
    ∃ J L : ℕ → ℕ, (∀ n, 0 < J n ∧ J n ≤ L n) ∧
      Tendsto J atTop atTop ∧ Tendsto (fun n => (L n:ℝ)/(J n:ℝ)) atTop atTop ∧
      Tendsto (fun n => LiuBlocks.block (fun j => mass (S j) w f) (J n) (L n)) atTop (𝓝 0) ∧
      Tendsto (fun n => LiuBlocks.block (fun j => grouped (S j) w f key) (J n) (L n))
        atTop (𝓝 0) := by
  obtain ⟨J,L,hjl,hJ,hr,hb⟩ := LiuBlocks.from_67 hs
  refine ⟨J,L,hjl,hJ,hr,hb,squeeze_zero (fun _ => sum_nonneg fun _ _ => sq_nonneg _) ?_ hb⟩
  intro n
  apply sum_le_sum
  intro j _
  have h := grouped_le (S j) w f key (hw j)
  exact (sq_le_sq₀ h.1 (h.1.trans h.2)).mpr h.2

/-- (67) → (66) specialized to the original cylinder and to its grouped
readings. The supplied weights may include any nonnegative normalization. -/
theorem cylinder_windows [DecidableEq κ] (S : ℕ → Finset ι) (w : ι → ℝ)
    (g : ι → RootPerm) (r : ι → ZMod 12) (k : ι → ℕ) (key : ι → κ)
    (hr : ∀ j, ∀ i ∈ S j, IsUnit (r i))
    (hw : ∀ j, ∀ i ∈ S j, 0 ≤ w i)
    (hs : LiuBlocks.condition67
      (fun j => 8 * ∑ i ∈ S j with hit (g i) (r i) (k i), w i)) :
    LiuBlocks.condition66 (fun j => mass (S j) w (mark g r k)) ∧
    LiuBlocks.condition66 (fun j => grouped (S j) w (mark g r k) key) := by
  have hmass : LiuBlocks.condition67 (fun j => mass (S j) w (mark g r k)) := by
    have he : (fun j => mass (S j) w (mark g r k)) =
        (fun j => 8 * ∑ i ∈ S j with hit (g i) (r i) (k i), w i) :=
      funext fun j => selected (S j) w g r k (hr j)
    rwa [he]
  obtain ⟨J,L,hjl,hJ,hl,hm,hg⟩ := same_windows S w (mark g r k) key hw hmass
  exact ⟨⟨J,L,hjl,hJ,hl,hm⟩,⟨J,L,hjl,hJ,hl,hg⟩⟩

end LiuSignedBlocks
end

#print axioms LiuSignedBlocks.support
#print axioms LiuSignedBlocks.even_nonunit
#print axioms LiuSignedBlocks.negative_mark
#print axioms LiuSignedBlocks.by_cross
#print axioms LiuSignedBlocks.by_two
#print axioms LiuSignedBlocks.grouped_le
#print axioms LiuSignedBlocks.before_grouping
#print axioms LiuSignedBlocks.selected
#print axioms LiuSignedBlocks.signed_zero
#print axioms LiuSignedBlocks.same_windows
#print axioms LiuSignedBlocks.cylinder_windows
