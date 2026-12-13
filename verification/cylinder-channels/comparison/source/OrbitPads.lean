/-
Adapted from OpenAI math, Clock/Bits/Result.lean, revision
0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
The tensor extension and pricing lemmas are reused. The bit slots, coefficients,
exact card and log width are given by OrbitBinary and OrbitBits.
-/
import OrbitBits
import Batteries.Tactic.OpenPrivate
import OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Result
import OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Chunks
import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.BandOps
import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Digit.Residue

namespace FieldTarget.OrbitPads
open Filter Real NumberField OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Primes Clock Clock.Bits Clock.Bits.Build
open private lowOK pads pads_withLows price height low_width pad_width basic_bounds from
  OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Result
open scoped Classical

/-- Each entry and lane needs exactly one pad per signed position and frequency
chunk. In particular, at most 2 B² pads are used per integral coordinate. -/
theorem prepare (K : Type) [Field K] [NumberField K] (Q : DigitPrime K) :
    ∃ B₀ : ℕ, ∀ p : Params, B₀ ≤ p.B → Q.q = p.q →
      ∀ C u : ℕ, p.B ^ 500 ≤ u → u ≤ p.m → p.M ≤ (p.m : ℝ) ^ C →
      ∀ (E : Type) [Finite E] (V : View Plane E) (n : ℕ),
      ∀ (X : Type) [Fintype X], Fintype.card X ≤ p.m ^ C →
      ∀ (x : X → Fin n → E → 𝓞 K) (U : X → Cell),
      (∀ a j e, WidthLE (x a j e) p.B) →
      (∀ a j, V.center.HoldsOn (U a) (x a j)) →
      (∀ P : Plane, ∃ t : Finset X, t.card ≤ 2 ∧
        ∀ a ∉ t, p.Z * ‖P‖ ≤ (U a).support P) →
      ∃ w : Bits Q p C u V n x U,
        Fintype.card w.Bit = Fintype.card (OrbitBits.Axis K) *
          (OrbitBinary.depth (OrbitBits.radius K p.B) + 1) ∧
        Fintype.card w.Bit ≤ Fintype.card (OrbitBits.Axis K) * (2*p.B) ∧
        ∀ b, WidthLE (w.c b) (p.B + 2*widthCoordCost K + log 2) := by
  have cast : Tendsto (fun B : ℕ => (B:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlarge : ∀ᶠ B : ℕ in atTop, Q.C ≤ B ∧ Q.c ≤ B :=
    (cast.eventually (eventually_ge_atTop Q.C)).and (cast.eventually (eventually_ge_atTop Q.c))
  obtain ⟨B₀, hB₀⟩ := eventually_atTop.mp (hlarge.and (OrbitBits.sizes K))
  refine ⟨B₀, ?_⟩
  intro p hp heq C u hu hu' hM E _ V n X _ hX x U wx hx hwall
  obtain ⟨hq, hcount, hcard, hwidth⟩ := hB₀ p.B hp
  obtain ⟨hv, hu₀, hr, heta, hh₀, hh⟩ := basic_bounds hq hu
  have hq₁ : (1 : ℝ) < Q.q := by exact_mod_cast Q.prime_q.one_lt
  let I := Bits.Idx X n (OrbitBits.Idx K p.B) p
  let Fresh := I → ZMod Q.q
  let fresh : View Plane Fresh := pads Q (fun k : I => (U k.1).vertices)
  let bit a j b (e : E × Fresh) := OrbitBits.bit K p.B b (x a j e.1)
  let pad (k : I) (e : E × Fresh) := Q.repOne (e.2 k)
  have bit_held a j b : (V.prod fresh).center.HoldsOn (U a) (bit a j b) :=
    ((hx a j).map (OrbitBits.bit K p.B b)).pull_center (f := Prod.fst) (fun _ _ _ h => h.1.1)
  have pad_held k : (V.prod fresh).center.HoldsOn (U k.1) (pad k) := by
    rw [← (U k.1).convexHull_vertices]
    exact View.HoldsOn.convexHull fun _ hvtx =>
      .actual fun _ _ h => congrArg Q.repOne (h.1.2 k hvtx)
  have F (i) := freq_pos p hu₀ i
  have F' (i) := lt_mul_of_one_lt_left (F i) hq₁
  let band (i) := Band.single (F i) (F' i)
  let L (k : I) : Low Q (E × Fresh) :=
    { x := fun e => Q.β p.r * bit k.1 k.2.1 k.2.2.1 e + pad k e
      h := height Q p
      cell := U k.1
      S := band k.2.2.2
      s := freq p u k.2.2.2
      v := p.V
      h_nonneg := hh₀
      width := fun _ => low_width hq (OrbitBits.binary K p.B _ _) _
      fundamental := Band.fundamental_single (F _) (F' _) hq₁ rfl
      s_pos := F _
      s_le := by simp only [band, Band.carrier_single]; exact fun {_} h => h.1
      v_pos := hv }
  have res (k e) : (L k).res e = e.2 k := by
    simp only [Low.res, L, pad, Function.comp_apply, map_add, map_mul,
      Q.res_eq_zero.mpr (Q.α_dvd_β hr), zero_mul, zero_add, Q.res_repOne]
  refine ⟨{
    Fresh := Fresh
    fresh := fresh
    freshPlus := pads Q (fun k => insert (L k).dest (L k).cell.vertices)
    Bit := OrbitBits.Idx K p.B
    bit := bit
    c := OrbitBits.c K p.B
    card_le := hcard
    rep := fun _ _ _ => OrbitBits.rep K _ (wx _ _ _)
    c_width := fun i => (OrbitBits.width K p.B i).mono hwidth
    bit_idem := fun _ _ _ _ => OrbitBits.binary K p.B _ _
    bit_held := bit_held
    pad := fun a j b i => pad (a, j, b, i)
    pad_width := fun _ _ _ _ _ => pad_width hq _
    pad_held := fun a j b i => pad_held (a, j, b, i)
    pad_at := ?_
    low := L
    lowOK := ?_
    low_x := fun _ _ _ _ _ => rfl
    low_width := fun k => (L k).width
    eta_le := heta
    low_cell := fun _ => rfl
    low_v := fun _ => rfl
    cover := ?_
    withLows_eq := pads_withLows V L res
    price := fun H J => price H J L }, OrbitBits.count K p.B, hcount, OrbitBits.width K p.B⟩
  · intro a j b i e e' h
    exact congrArg Q.repOne (h.1.2 (a, j, b, i) (Finset.mem_insert_self ..))
  · exact lowOK hu hu' hM hX hcard hwall L (fun _ => hh)
      (fun _ => rfl) (fun _ => rfl) (fun _ => inv_freq_le p hu₀ _)
      (fun _ => Band.card_single (F _) (F' _))
      (fun k => (bit_held k.1 k.2.1 k.2.2.1).map₂ (pad_held k)
        (fun b a => Q.β p.r * b + a))
  · intro l hl hl'
    obtain ⟨i, hi⟩ := exists_good_freq p hu₀ (by exact_mod_cast hu') hl hl'
    refine ⟨i, fun s hs hs' => ?_⟩
    obtain ⟨hlo, hhi, h⟩ := hi s hs hs'
    refine ⟨fun _ _ _ => ?_, h⟩
    change l * s ∈ interior (band i).carrier
    unfold band
    rw [Band.carrier_single, interior_Icc, heq]
    exact ⟨hlo, hhi⟩

theorem bits : BitsThm := by
  intro K _ _ Q
  obtain ⟨B₀,h⟩ := prepare K Q
  refine ⟨B₀, ?_⟩
  intro p hp heq C u hu hu' hM E _ V n X _ hX x U wx hx hwall
  obtain ⟨w,_⟩ := h p hp heq C u hu hu' hM E V n X hX x U wx hx hwall
  exact ⟨w⟩

end FieldTarget.OrbitPads

#print axioms FieldTarget.OrbitPads.prepare
#print axioms FieldTarget.OrbitPads.bits
