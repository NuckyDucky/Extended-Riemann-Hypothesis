import OrbitSpread

/-!
# A common dilation power preserving the prime scale

The Gaussian and band interfaces are those of OpenAI math, Primes/Scale and
Primes/Round/Statement, revision 0a7d702ba75db81ba09de7600adeefcd637588c1,
Apache-2.0. We keep the exact center while separately tracking the window,
excess and two scale parameters.
-/
namespace FieldTarget.OrbitRescale
open Real Filter
open scoped ComplexConjugate
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes

def exponent (A J : ℕ) : ℕ := A*(J+50)-50

variable {A J t : ℕ}

theorem split (ha : 2 ≤ A) (J : ℕ) :
    exponent A J = A*J + 50*(A-1) := by
  unfold exponent
  rw [Nat.mul_add, Nat.mul_sub_left_distrib, Nat.mul_one, mul_comm A 50]
  omega

theorem pos (ha : 2 ≤ A) : 1 ≤ exponent A J := by
  rw [split ha]
  omega

theorem degree (ha : 2 ≤ A) (J : ℕ) :
    2*exponent A J+100 = A*(2*J+100) := by
  rw [split ha, Nat.mul_sub_left_distrib, Nat.mul_one]
  have h : 50 ≤ 50*A := by omega
  zify [h]
  ring

theorem mass (ha : 2 ≤ A) (J t : ℕ) :
    t ^ exponent A J = (t^A)^J * t^(50*(A-1)) := by
  rw [split ha,pow_add,pow_mul]

theorem scale (ha : 2 ≤ A) (J t : ℕ) :
    Xval t (t ^ exponent A J) = Xval (t^A) ((t^A)^J) := by
  simp only [Xval, Nat.cast_pow, ← pow_mul, ← pow_add]
  congr 1
  nlinarith only [degree ha J]

theorem ratio (ha : 2 ≤ A) (J : ℕ) (ht : 1 ≤ t) :
    (t:ℝ) / (t ^ exponent A J : ℕ) =
      (((t^A : ℕ):ℝ) / ((t^A)^J : ℕ)) / (t:ℝ)^(51*(A-1)) := by
  have ht0 : 0 < (t:ℝ) := by exact_mod_cast ht
  rw [mass ha J t]
  push_cast
  rw [show 51*(A-1) = (A-1) + 50*(A-1) by omega, pow_add,
    show (t:ℝ)^A = (t:ℝ) * (t:ℝ)^(A-1) by
      rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ A)]]
  field_simp

/-- The worst exponent is J=0. One multiplier suffices for all J. -/
theorem common {x : ℝ} (hx : 1/2 < x) :
    ∃ A : ℕ, 2 ≤ A ∧ ∀ J : ℕ, 1/2 + 51/(2*(exponent A J : ℝ)+100) < x := by
  obtain ⟨A,h⟩ := exists_nat_gt (max 1 (51/(x-1/2)))
  obtain ⟨h1,hx'⟩ := max_lt_iff.mp h
  have ha : 2 ≤ A := by exact_mod_cast h1
  refine ⟨A,ha,fun J => (OrbitSpread.cutoff hx _).mpr ?_⟩
  have hd : 2*(exponent A J : ℝ)+100 = (A:ℝ)*(2*(J:ℝ)+100) := by
    exact_mod_cast degree ha J
  linarith only [hd,h1,hx',show 0 ≤ (A:ℝ)*J by positivity]

theorem window (ha : 2 ≤ A) (ht : 1 ≤ t) :
    Set.Icc (1/(t:ℝ)) (t:ℝ) ⊆ Set.Icc (1/((t^A:ℕ):ℝ)) ((t^A:ℕ):ℝ) := by
  have h : (t:ℝ) ≤ ((t^A:ℕ):ℝ) := by
    exact_mod_cast Nat.le_self_pow (show A ≠ 0 by omega) t
  exact Set.Icc_subset_Icc (one_div_le_one_div_of_le (by exact_mod_cast ht) h) h

/-- For J>0 the physical count can also use a constant independent of t. -/
theorem physicalH {H : Band} {c : ℝ} (ha : 2 ≤ A) (hJ : 0 < J) (ht : 1 ≤ t)
    (hc : 0 < c) (hH : RegularH t (t ^ exponent A J) c H) :
    RegularH (t^A) ((t^A)^J) (c / exponent A J) H := by
  have he : (1:ℝ) ≤ exponent A J := by exact_mod_cast pos (J := J) ha
  have he0 := zero_lt_one.trans_le he
  have ht1 : (1:ℝ) ≤ t := by exact_mod_cast ht
  have hlog := log_nonneg ht1
  have hAJ : (1:ℝ) ≤ ((A*J:ℕ):ℝ) := by
    exact_mod_cast (show 1 ≤ A*J from Nat.mul_pos (by omega) hJ)
  have hAJ' : ((A*J:ℕ):ℝ) ≤ exponent A J := by
    rw [split ha]
    exact_mod_cast Nat.le_add_right (A*J) (50*(A-1))
  have hle : c / exponent A J ≤ c := div_le_self hc.le he
  have hl : log ((t ^ exponent A J : ℕ):ℝ) = (exponent A J:ℝ)*log t := by
    rw [Nat.cast_pow,log_pow]
  have hr : log (((t^A)^J:ℕ):ℝ) = ((A*J:ℕ):ℝ)*log t := by
    rw [← pow_mul,Nat.cast_pow,log_pow]
  refine ⟨hH.subset.trans (window ha ht),?_,?_,fun i hi => hle.trans (hH.length i hi)⟩
  · refine le_trans ?_ hH.le_card
    rw [hl,hr]
    exact mul_le_mul hle (mul_le_mul_of_nonneg_right hAJ' hlog) (by positivity) hc.le
  · refine hH.card_le.trans ?_
    rw [hl,hr,inv_div]
    calc
      _ = ((exponent A J:ℝ)/c)*log t := by rw [div_eq_mul_inv]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hlog hAJ) (by positivity)

/-- A smoothed reading with separate prime center, log radius and excess unit. -/
def SmoothedAt (X R ε : ℝ) (q : ℕ) (H : Band) (d : ℕ) (w : Nat.Primes → ℝ) : Prop :=
  ∃ W : ℝ → ℝ,
    (∀ x, 0 ≤ W x) ∧
    (∀ x y, W x ≤ W y + |x - y|) ∧
    (∀ x (s : Finset ℤ), ∑ k ∈ s, W (x + k * log q) ≤ 1) ∧
    ∀ s ∈ H.carrier,
      log q / d + 2 * ε ≤ ∑' p, w p *
        (if |log p.val - log X + log s| ≤ R then W (log p.val - log X + log s) else 0)

theorem read (ha : 2 ≤ A) (J : ℕ) (ht : 1 ≤ t) (q : ℕ) (H : Band) (d : ℕ)
    (w : Nat.Primes → ℝ) :
    Smoothed t (t ^ exponent A J) q H d w ↔
      SmoothedAt (Xval (t^A) ((t^A)^J)) (log t / 2)
        ((((t^A:ℕ):ℝ) / ((t^A)^J:ℕ)) / (t:ℝ)^(51*(A-1))) q H d w := by
  rw [← scale ha, ← ratio ha J ht]
  rfl

variable {G : Type} [Fintype G] {w : G → Nat.Primes → ℝ} {r : G → ℂ → ℂ}
  {d : ℕ} {ρ : ℂ}

theorem spread
    (hexp : Gaussian.Explicit w r)
    (hmain : ∀ g, r g 1 = 1 / (d : ℂ))
    (hconj : ∀ g (z : ℂ), 1 / 2 < z.re → r g (conj z) = conj (r g z))
    (hreal : ∀ x : ℝ, 1 / 2 < x → x < 1 → 0 ≤ (∑ g, r g x).re)
    (hρ₁ : ρ.re < 1) (hpole : ∃ g, r g ρ ≠ 0)
    (ha : 2 ≤ A) (hcut : ∀ J : ℕ, 1/2 + 51/(2*(exponent A J : ℝ)+100) < ρ.re)
    (J q : ℕ) (hq : 1 < q) :
    ∃ g c, 0 < c ∧ ∀ᶠ t : ℕ in atTop,
      let m' := t ^ exponent A J
      ∃ H, RegularH t m' c H ∧ Smoothed t m' q H d (w g) ∧
        H.carrier ⊆ Set.Icc (1/((t^A:ℕ):ℝ)) ((t^A:ℕ):ℝ) ∧
        SmoothedAt (Xval (t^A) ((t^A)^J)) (log t / 2)
          ((((t^A:ℕ):ℝ) / ((t^A)^J:ℕ)) / (t:ℝ)^(51*(A-1))) q H d (w g) := by
  obtain ⟨g,c,hc,hs⟩ := OrbitSpread.geometric hexp hmain hconj hreal
    (pos ha) (hcut J) hρ₁ hpole q hq
  refine ⟨g,c,hc,?_⟩
  filter_upwards [hs, eventually_ge_atTop 1] with t h ht
  obtain ⟨H,hreg,hread⟩ := h
  exact ⟨H,hreg,hread,hreg.subset.trans (window ha ht),(read ha J ht q H d (w g)).mp hread⟩

end FieldTarget.OrbitRescale

#print axioms FieldTarget.OrbitRescale.split
#print axioms FieldTarget.OrbitRescale.pos
#print axioms FieldTarget.OrbitRescale.degree
#print axioms FieldTarget.OrbitRescale.mass
#print axioms FieldTarget.OrbitRescale.scale
#print axioms FieldTarget.OrbitRescale.ratio
#print axioms FieldTarget.OrbitRescale.common
#print axioms FieldTarget.OrbitRescale.window
#print axioms FieldTarget.OrbitRescale.physicalH
#print axioms FieldTarget.OrbitRescale.read
#print axioms FieldTarget.OrbitRescale.spread
