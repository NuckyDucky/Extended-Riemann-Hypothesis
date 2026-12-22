import GreenInsideEnvelope

noncomputable section
namespace GreenInsideRequests
open FieldTarget NumberField Real GreenInsideEnvelope
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
open scoped Classical

def z (b m : ℕ) (i : ℝ × Nat.Primes) := log i.2.val - log (Xval b m) + log i.1

def Requests (b m q : ℕ) (H : Band) (d : ℕ) (w : Nat.Primes → ℝ) : Prop :=
  ∃ r : ℝ × Nat.Primes → ℝ, Compatible q (z b m) r ∧
    ∀ s ∈ H.carrier, log q / d + 2 * ((b : ℝ) / m) ≤
      ∑' p : Nat.Primes, w p * (if |z b m (s,p)| ≤ log b / 2 then r (s,p) else 0)

theorem truncated (b m : ℕ) (s : ℝ) (w f : Nat.Primes → ℝ) :
    Summable (fun p : Nat.Primes => w p *
      (if |z b m (s,p)| ≤ log b / 2 then f p else 0)) := by
  obtain ⟨n,hn⟩ := exists_nat_gt (exp (log b/2 + log (Xval b m) - log s))
  apply summable_of_hasFiniteSupport
  apply ((Set.finite_Iic n).preimage Nat.Primes.coe_nat_injective.injOn).subset
  intro p hp
  have h : |z b m (s,p)| ≤ log b / 2 := by
    by_contra h
    exact hp (by simp [h])
  have hlog := (abs_le.mp h).2
  unfold z at hlog
  have hpos : 0 < (p.val : ℝ) := by exact_mod_cast p.property.pos
  have hle : (p.val : ℝ) ≤ exp (log b/2 + log (Xval b m) - log s) :=
    (Real.log_le_iff_le_exp hpos).mp (by dsimp at hlog; linarith)
  change p.val ≤ n
  exact_mod_cast hle.trans hn.le

theorem criterion (b m q : ℕ) (H : Band) (d : ℕ) (w : Nat.Primes → ℝ)
    (hw : ∀ p, 0 ≤ w p) : Smoothed b m q H d w ↔ Requests b m q H d w := by
  constructor
  · rintro ⟨W,h0,h1,hper,hscore⟩
    exact ⟨fun i => W (z b m i), necessary (W := W) ⟨h0,h1,hper⟩ (fun _ => le_rfl), hscore⟩
  · rintro ⟨r,hc,hr⟩
    obtain ⟨W,⟨h0,h1,hper⟩,hdom⟩ := GreenInsideEnvelope.criterion.mp hc
    refine ⟨W,h0,h1,hper,fun s hs => (hr s hs).trans ?_⟩
    refine Summable.tsum_le_tsum ?_ (truncated b m s w (fun p => r (s,p)))
      (truncated b m s w (fun p => W (z b m (s,p))))
    intro p
    apply mul_le_mul_of_nonneg_left _ (hw p)
    unfold z
    split
    · exact hdom (s,p)
    · exact le_rfl

#print axioms truncated
#print axioms criterion
end GreenInsideRequests
