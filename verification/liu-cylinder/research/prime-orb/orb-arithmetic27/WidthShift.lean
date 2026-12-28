import WidthBoost

/-! ## The incremental price of a broad receiver with its own tags -/
noncomputable section
namespace OrbArithmetic.Width
open Filter Real Topology NumberField FieldTarget
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Primes Activation Activation.High
set_option linter.concreteInstances false
set_option maxRecDepth 5000
set_option maxHeartbeats 950000
open OrbArithmetic.Windows
open scoped Classical

variable {K L A : Type} [Field K] [NumberField K] [Field A] [IsAlgClosed A]
  {n q d : ℕ} {P : ScaleParams} {s : Scale q P}
  {H : ColdPrice A} {i : K →+* A} {V : View Plane L} {S T : Sensors (𝓞 K) L}
  {z : Fin n → L → 𝓞 K} {B : Band} {a b h τ : ℝ}
variable {j m : ℕ} {w x y c t p : ℝ}

/-- Data fixed for all vertical shifts of the broad receiver. -/
structure Supports (s : Scale q P) (g : Gal(K/ℚ)) (V : View Plane L)
    (S T : Sensors (𝓞 K) L) (z : Fin n → L → 𝓞 K) (B : Band)
    (j : ℕ) (h b w : ℝ) : Prop where
  st : Stock K w
  back : Stored T z B j
  keep : Preserves S T
  dis : Disjoint s.core.carrier B.carrier
  high : ∀ y ∈ s.core.carrier ∪ B.carrier, b < y
  enough : ∀ c : ℝ, 0 < c → c ≤ 200*b →
    h+1 ≤ s.m*s.core.weight c (primeWeight g) + B.weight c (primeWeight (1 : Gal(K/ℚ))) ∧
    ∀ p ∈ s.core.primes c, s.m < p.val
  el : ∀ l, Eligible s g V S (z l)
  height : 0 ≤ h
  width : ∀ k l, WidthLE (z k l) h

def deck (z : Fin n → L → 𝓞 K) (ha : 0 < a) (hb : 0 < b) (x : ℝ) :
    Sensors (𝓞 K) L := { I := Fin n, z := z, tent := fun _ => (broad ha hb).lower x }

variable [Mask.Law] [Sensors.Law] [Finite L] [Nonempty L] {g : Gal(K/ℚ)} {U : ℝ}

theorem Supports.shift (supply : Supports s g V S T z B j h b w)
    (heat : Gain.Thermal) (hPF : H.ProductFormulaAt i)
    (old : T.Charged V (H.global i) U) (hU : 0 ≤ U)
    (ha : 0 < a) (hb : 0 < b) (hx : 0 ≤ x) (hx' : a+x ≤ b) (hxy : x ≤ y) (m : ℕ) :
    (T ++ deck z ha hb x).bar V (H.global i) - (T ++ deck z ha hb y).bar V (H.global i) ≤
      (y-x) * (U + 4 * ((n:ℝ) * (decay m / (a+x))) + n*((m:ℝ)/(b/w^m/2))) := by
  let D := deck z ha hb x
  have held : Simultaneous.Supported D D :=
    fun l => .inr ⟨l,rfl,fun _ => le_max_left ..⟩
  have wp := (exp_pos 2).trans_le supply.st.1
  have price := Localized.lower (T:=D) (d:=fun _ => a+x) (u:=fun _ => 200*b)
    (cut:=b/w^m) (R:=m) heat hPF old hU supply.height (Nat.cast_nonneg _) (by positivity)
    hb (sub_nonneg.mpr hxy) supply.width
    (fun _ => cut_window ha hb (by linarith) hx hx') held
    (fun l => boost ha hb hx supply.st m supply.back supply.keep supply.dis supply.high
      (fun c hc => supply.enough c (ha.trans_le hc.1) hc.2) (supply.el l) (D.has l))
  have weak : (T ++ D.lower (fun _ => y-x)).bar V (H.global i) ≤
      (T ++ deck z ha hb y).bar V (H.global i) := by
    apply T.bar_append_mono
    intro l
    refine .inr ⟨_,(deck z ha hb y).has l,fun t => le_max_of_le_left ?_⟩
    change (((broad ha hb).lower x).lower (y-x)).W t ≤ ((broad ha hb).lower y).W t
    simp only [Tent.W_lower,max_eq_left hx,max_eq_left (hx.trans hxy),
      max_eq_left (sub_nonneg.mpr hxy)]
    linarith
  refine (sub_le_sub_left weak _).trans (price.trans_eq ?_)
  change (y-x)*(U + 4*(∑ _ : Fin n, decay m/(a+x)) + ∑ _ : Fin n, (m:ℝ)/(b/w^m/2)) = _
  simp

#print axioms Supports.shift
end OrbArithmetic.Width
