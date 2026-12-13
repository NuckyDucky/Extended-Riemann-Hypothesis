import OrbitGaussCenters
import Mathlib.Data.Nat.Factorial.Basic

/-!
# One arithmetic direction for every physical exponent

A common multiple of the shifted exponents J+50 synchronizes the
readings. At each stage there is only one auxiliary test. All physical
labels of that test share the same prime center, margin, and bands.
The physical bases may differ. We can include a prescribed exponent
depending on the dilation power in addition to the whole finite prefix.
-/
namespace FieldTarget.OrbitTogether
open Filter
open OrbitRescale (exponent)
open OrbitCenters (Witness Reading)
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes

def Covers (E N : ℕ) : Prop :=
  ∀ J : ℕ, J ≤ N → ∃ B : ℕ, 2 ≤ B ∧ exponent B J = E

/-- The original multiplier can be increased by any positive factor. -/
theorem reindex {A D : ℕ} (hd : 0 < D) (J : ℕ) :
    ∃ K : ℕ, exponent A K = exponent (A*D) J := by
  have h : 50 ≤ D * (J+50) :=
    le_trans (by omega : 50 ≤ J+50) (Nat.le_mul_of_pos_left _ hd)
  exact ⟨D*(J+50)-50, by unfold exponent; rw [Nat.sub_add_cancel h, Nat.mul_assoc]⟩

theorem multiple (N : ℕ) : ∃ D : ℕ, N+2 ≤ D ∧ ∀ J : ℕ, J ≤ N → J+50 ∣ D :=
  ⟨Nat.factorial (N+50),le_trans (by omega : N+2 ≤ N+50) (Nat.self_le_factorial _),
    fun J hj => Nat.dvd_factorial (by omega : 0 < J+50) (by omega : J+50 ≤ N+50)⟩

theorem cover_initial {A D N : ℕ} (ha : 2 ≤ A) (hd0 : N+2 ≤ D)
    (hs : ∀ J : ℕ, J ≤ N → J+50 ∣ D) (M : ℕ) :
    Covers (exponent (A * D) M) N := by
  intro J hj
  obtain ⟨d,hd⟩ := hs J hj
  have hd' : 0 < d := Nat.pos_of_ne_zero (fun h =>
    (show D ≠ 0 by omega) (by rw [hd,h,mul_zero]))
  refine ⟨A*d*(M+50), ha.trans ((Nat.le_mul_of_pos_right A hd').trans
    (Nat.le_mul_of_pos_right _ (show 0 < M+50 by omega))), ?_⟩
  unfold exponent
  rw [hd]
  congr 1
  ring

variable {q A J B K d : ℕ} {c : ℝ} {v : Nat.Primes → ℝ}

theorem relabel (ha : 2 ≤ A) (hb : 2 ≤ B) (he : exponent A J = exponent B K)
    (hw : Witness q A J d c v) : Witness q B K d c v := by
  unfold Witness at *
  filter_upwards [hw, eventually_ge_atTop 1] with t ht ht1
  obtain ⟨H,L,C,hH,hL,hn,_,_,hr⟩ := ht
  have hx := (OrbitRescale.excess ha J ht1 q H C d v).mpr hr
  simp only [← he]
  refine ⟨H,L,C,hH,hL,hn,hH.subset.trans (OrbitRescale.window hb ht1),
    hL.subset.trans (OrbitRescale.window hb ht1),?_⟩
  rw [he] at hx
  exact (OrbitRescale.excess hb K ht1 q H C d v).mp hx

/-- The bands come before the label being read, even when the set of
labels is chosen after the bands. Regularity refers to the common scale. -/
theorem same_bands (ha : 2 ≤ A) (hw : Witness q A J d c v) :
    ∀ᶠ t : ℕ in atTop, ∃ H L C,
      RegularH t (t ^ exponent A J) c H ∧ RegularL t (t ^ exponent A J) q L C ∧
      H.carrier.Nonempty ∧ ∀ B K : ℕ, 2 ≤ B → exponent B K = exponent A J →
        Xval (t^B) ((t^B)^K) = Xval (t^A) ((t^A)^J) ∧ Reading q B K t d H C v := by
  filter_upwards [hw, eventually_ge_atTop 1] with t ht ht1
  obtain ⟨H,L,C,hH,hL,hn,_,_,hr⟩ := ht
  refine ⟨H,L,C,hH,hL,hn,fun B K hb he => ⟨?_,?_⟩⟩
  · rw [← OrbitRescale.scale hb, ← OrbitRescale.scale ha J, he]
  · have hx := (OrbitRescale.excess ha J ht1 q H C d v).mpr hr
    rw [← he] at hx
    exact (OrbitRescale.excess hb K ht1 q H C d v).mp hx

variable {G : Type} [Fintype G] {w : G → Nat.Primes → ℝ} {r : G → ℂ → ℂ}
  {ρ : ℂ}

/-- One direction serves arbitrarily long prefixes and the prescribed
schedule, simultaneously for every digit base. The multiplier and
regularity constant can change between prefixes. -/
theorem synchronized (schedule : ℕ → ℕ)
    (han : ∀ g, PrimeAnalytic (w g) (r g) d)
    (hreal : ∀ x : ℝ, 1/2 < x → x < 1 → 0 ≤ (∑ g, r g x).re)
    (hl : 1/2 < ρ.re) (hu : ρ.re < 1) (hpole : ∃ g, r g ρ ≠ 0) :
    ∃ g, ∃ᶠ N : ℕ in atTop, ∃ B : ℕ, N+2 ≤ B ∧ Covers (exponent B (schedule B)) N ∧
      ∃ k : ℝ, 0 < k ∧ ∀ q : ℕ, 1 < q → Witness q B (schedule B) d k (w g) := by
  obtain ⟨A,ha,h⟩ := OrbitGauss.all han hreal hl hu hpole
  apply frequently_exists.mp
  apply Eventually.frequently
  apply Eventually.of_forall
  intro N
  obtain ⟨D,hd,hs⟩ := multiple N
  have hb := hd.trans (Nat.le_mul_of_pos_left D (show 0 < A by omega))
  obtain ⟨K,he⟩ := reindex (A := A) (by omega : 0 < D) (schedule (A*D))
  obtain ⟨g,k,hk,hw⟩ := h K
  exact ⟨g,A*D,hb,cover_initial ha hd hs _,k,hk,
    fun q hq => relabel ha (by omega) he (hw q hq)⟩

theorem one_direction
    (han : ∀ g, PrimeAnalytic (w g) (r g) d)
    (hreal : ∀ x : ℝ, 1/2 < x → x < 1 → 0 ≤ (∑ g, r g x).re)
    (hl : 1/2 < ρ.re) (hu : ρ.re < 1) (hpole : ∃ g, r g ρ ≠ 0) :
    ∃ g, ∀ J : ℕ, ∃ B : ℕ, 2 ≤ B ∧ ∃ k : ℝ, 0 < k ∧
      ∀ q : ℕ, 1 < q → Witness q B J d k (w g) := by
  obtain ⟨g,hg⟩ := synchronized (fun _ => 0) han hreal hl hu hpole
  refine ⟨g,fun J => ?_⟩
  obtain ⟨N,⟨A,ha,hc,k,hk,hw⟩,hN⟩ := (hg.and_eventually (eventually_ge_atTop J)).exists
  obtain ⟨B,hb,he⟩ := hc J hN
  exact ⟨B,hb,k,hk,fun q hq => relabel (by omega) hb he.symm (hw q hq)⟩

end FieldTarget.OrbitTogether

#print axioms FieldTarget.OrbitTogether.reindex
#print axioms FieldTarget.OrbitTogether.multiple
#print axioms FieldTarget.OrbitTogether.cover_initial
#print axioms FieldTarget.OrbitTogether.relabel
#print axioms FieldTarget.OrbitTogether.same_bands
#print axioms FieldTarget.OrbitTogether.synchronized
#print axioms FieldTarget.OrbitTogether.one_direction
