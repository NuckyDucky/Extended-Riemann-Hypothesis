import PrimeOrbResponseFamily29

/-!
# Two chronological scans, one quaternion minor

Visit every external quadruple once per mark in arbitrary order.
A scan's own area may depend on that order. Exchange the two intact
scans. The two intrinsic areas cancel, leaving their interface wedge.
-/
noncomputable section
namespace PrimeOrb.ResponseArea
open Finset FieldTarget FieldTarget.CylinderTest FieldTarget.AxisTables
open OAI.NumberTheory.Transcendence.Tensor.Diagonal
open OAI.NumberTheory.Transcendence.Tensor.Diagonal.Crossing
open PrimeOrb.Triangle
set_option maxHeartbeats 1400000
set_option maxRecDepth 5000
variable {w : ℕ}

def increment (z : Term w) (f : Quad w → ℤ) (x : Quad w) : Map.Plane :=
  ((f x * read z x : ℤ), (f x * target x : ℤ))

def scan (z : Term w) (f : Quad w → ℤ) (σ : Quad w ≃ Quad w) :=
  (univ : Finset (Quad w)).toList.map (fun x => increment z f (σ x))

theorem displacement (z : Term w) (f : Quad w → ℤ) (σ : Quad w ≃ Quad w) :
    (scan z f σ).sum = response z f := by
  rw [scan, Finset.sum_map_toList, σ.sum_comp (increment z f)]
  ext <;> simp [Prod.fst_sum, Prod.snd_sum, increment,response,pairing]

def exchange (a b : List Map.Plane) : ℝ :=
  (QuaternionArea.integral (a ++ b)).imI - (QuaternionArea.integral (b ++ a)).imI

theorem between (a b : List Map.Plane) :
    exchange a b = 2 * (Map.wedge a.sum b.sum : ℝ) := by
  rw [exchange,QuaternionArea.signed,QuaternionArea.signed,SignedArea.fold,SignedArea.fold]
  unfold Map.wedge
  push_cast
  ring

/-- Each order stays fixed inside its own block. The two orders can differ. -/
theorem exchange_det (z : Term w) (f g : Quad w → ℤ) (σ τ : Quad w ≃ Quad w) :
    exchange (scan z f σ) (scan z g τ) = 2 * (det z f g : ℝ) := by
  rw [between,displacement,displacement]
  simp only [response,det,Map.wedge]
  push_cast
  ring

theorem exchange_jet (z : Term w) (f g : Quad w → ℤ) (σ τ : Quad w ≃ Quad w) :
    (QuaternionArea.ordered (scan z f σ ++ scan z g τ)).snd.snd.imI -
      (QuaternionArea.ordered (scan z g τ ++ scan z f σ)).snd.snd.imI =
      4 * (det z f g : ℝ) := by
  have h := exchange_det z f g σ τ
  rw [exchange, QuaternionArea.signed,QuaternionArea.signed] at h
  rw [(QuaternionArea.mixed 0 _).2.2, (QuaternionArea.mixed 0 _).2.2]
  linear_combination 2*h

theorem exchange_iff (z : Term w) (f g : Quad w → ℤ) (σ τ : Quad w ≃ Quad w) :
    (QuaternionArea.integral (scan z f σ ++ scan z g τ)).imI ≠
      (QuaternionArea.integral (scan z g τ ++ scan z f σ)).imI ↔ det z f g ≠ 0 := by
  rw [← sub_ne_zero, ← exchange, exchange_det]
  simp

/-- A nonzero exchange on just one pair of internal orders is sufficient. -/
theorem by_exchange {r : ℕ} (hw : 3 ≤ w) (t : Fin r → Term w)
    (ht : ∀ i, Binary (t i)) (j : Fin r) {f g : Quad w → ℤ} (h : ∀ x, |f x| ≤ 4)
    (off : ∀ i, i ≠ j → pairing f (read (t i)) = 0) (hg : masks 33 t j g)
    (σ τ : Quad w ≃ Quad w)
    (hne : (QuaternionArea.integral (scan (t j) f σ ++ scan (t j) g τ)).imI ≠
      (QuaternionArea.integral (scan (t j) g τ ++ scan (t j) f σ)).imI) :
    Separates 40 t :=
  separate hw t ht j h off hg ((polarized _ _ _).mpr ((exchange_iff _ _ _ _ _).mp hne))

#print axioms by_exchange

/-- One pair of short masks works for every order. -/
theorem full_scan (hw : 3 ≤ w) (u v : Fin (w+2) → ℕ) (full : ∀ i, u i + v i = w) :
    ∃ f g, masks 33 (Example.family u v full) 0 f ∧ masks 33 (Example.family u v full) 0 g ∧
      ∀ σ τ : Quad w ≃ Quad w,
        8 * (2:ℝ)^(2*w) ≤ |exchange (scan (Example.family u v full 0) f σ)
          (scan (Example.family u v full 0) g τ)| := by
  obtain ⟨f,g,hf,hg,_,low⟩ := (Example.witness u v full hw).1
  refine ⟨f,g,hf,hg,fun σ τ => ?_⟩
  rw [integer] at low
  rw [exchange_det,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  linarith

#print axioms exchange_det
#print axioms exchange_jet
#print axioms exchange_iff
#print axioms full_scan
end PrimeOrb.ResponseArea
end

