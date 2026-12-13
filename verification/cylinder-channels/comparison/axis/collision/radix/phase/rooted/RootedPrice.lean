import CylinderShop
import AxisResidue
import AxisTables
import OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Extension
import OAI.NumberTheory.Transcendence.Schanuel.Cube.Geodesic
import OAI.NumberTheory.Transcendence.Tensor.WireGeometry.Crossing

/-!
# A plane price from an obstruction to fitting cylinder trace products

We use OpenAI math, Apache-2.0, revision 0a7d702ba75db81ba09de7600adeefcd637588c1.
The two-element menu, comparison by prices, and the final passage from a
non-tree metric to a plane follow Schanuel/TensorPrice/Square.lean.
Between these steps we keep the actual integer columns, reduce their
coefficients modulo a common period, and use a common matrix obstruction for all injective words.
-/

noncomputable section
open OAI.NumberTheory.Transcendence Tensor Schanuel.TensorPrice
open WireGeometry Diagonal Crossing Filter
open scoped Classical Pointwise

namespace FieldTarget.RootedPrice
open AxisTables

/-- Orthogonality on integral mask columns suffices for the rational price test. -/
theorem rational_test {I : Type} [Fintype I] {w A : ℕ}
    (W : Finset (I → ℚ)) (Y : I → ℤ) (Z : W → I → ℤ)
    (matchZ : ∀ j : W, ∀ i, j.val i = (Z j i : ℚ))
    (test : ∀ f : I → ℚ, (∀ i, ShortEntry (((2*A+3:ℕ):ℝ) * w) (f i)) →
      (∀ v ∈ W, ∑ i, f i * v i = 0) → ∑ i, f i * (Y i : ℚ) = 0) :
    ∀ f : I → ℤ, (∀ i, |(f i : ℝ)| ≤ 2 ^ ((2*A+3)*w)) →
      (∀ j, ∑ i, (f i : ℝ) * Z j i = 0) → ∑ i, (f i : ℝ) * Y i = 0 := by
  intro f hf h
  have short (i) : ShortEntry (((2*A+3:ℕ):ℝ) * w) (f i : ℚ) := by
    apply ShortEntry.int
    rw [← Nat.cast_mul, Real.rpow_natCast]
    exact hf i
  have ann (v) (hv : v ∈ W) : ∑ i, (f i : ℚ) * v i = 0 := by
    have e : v = fun i => (Z ⟨v,hv⟩ i : ℚ) := funext (matchZ ⟨v,hv⟩)
    rw [e]
    dsimp only
    exact_mod_cast h ⟨v,hv⟩
  exact_mod_cast test _ short ann

private lemma count {r w D : ℕ} (hD : 0 < D) (h : 2*D ≤ w)
    (hr : (r:ℝ) ≤ 2 ^ (((2*D:ℕ):ℝ)⁻¹ * w)) :
    r ≤ 2 ^ (w / D) := by
  have bound : w ≤ (w/D) * (2*D) := by
    have h₁ := Nat.mod_lt w hD
    have h₂ := Nat.mod_add_div w D
    rw [mul_left_comm, Nat.mul_comm (w / D)]
    omega
  have d : (0 : ℝ) < ((2*D:ℕ):ℝ) := by positivity
  have z : ((2*D:ℕ):ℝ)⁻¹ * w ≤ ((w / D : ℕ):ℝ) := by
    rw [inv_mul_le_iff₀ d, mul_comm]
    exact_mod_cast bound
  have hz := hr.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) z)
  rw [Real.rpow_natCast] at hz
  exact_mod_cast hz


/-- At one width, the target is the trace of a product of two oriented
cylinder matrix units. Each competitor is a product of four local integer
matrices with one common dyadic denominator across the entire list. The
encoder may use any number of twelve-class letters. -/
def Fit (A D w : ℕ) : Prop :=
  ∃ (l : ℕ) (code : Label w → CylinderWire.Word l), Function.Injective code ∧
    ∃ (r : ℕ) (t : Fin r → Term w) (c : Fin r → ℤ),
      r ≤ 2 ^ (w / D) ∧
      (∀ i, Binary (t i)) ∧
      (∀ i, |c i| ≤ 2 ^ ((2*A+9)*w)) ∧
      ∀ a b d f : Label w, ∃ z : ℤ,
        |CylinderWire.crossing (code a) (code b) (code d) (code f)
          - (∑ i, (2:ℝ)^(-(((A+9)*w : ℕ):ℤ)) *
            ↑(c i * (CylinderShop.top (t i) a b * CylinderShop.bottom (t i) d f).trace))
          - 2^(A*w)*z| ≤ (2^(A*w):ℝ)⁻¹

/-- One pair of exponents rules out every injective encoding at the
same unbounded family of widths, with mixed rectangle sizes allowed. -/
def Obstruction : Prop :=
  ∃ A D : ℕ, 0 < D ∧ ∃ᶠ w : ℕ in atTop, ¬ Fit A D w

/-- Convert a matrix offer into the diagonal argument's local rule at
this width. The scalar goes into one face, so the port load is unchanged. -/
theorem local_rule {A D w : ℕ} (h : Fit A D w) :
    ∃ (r : ℕ) (t : Fin r → Term w),
      r ≤ 2 ^ (w / D) ∧ (∀ i, (t i).Small (2*A+9)) ∧
      ∀ a b d f : Label w, ∃ z : ℤ,
        |(if a = d ∧ b = f then (1:ℝ) else 0)
          - (∑ i, (2:ℝ)^(t i).e * ↑((t i).contract a b d f))
          - 2^(A*w)*z| ≤ (2^(A*w):ℝ)⁻¹ := by
  obtain ⟨l,code,inj,r,t,c,hr,ht,hc,approx⟩ := h
  let e := -(((A+9)*w : ℕ):ℤ)
  refine ⟨r, fun i => scale (t i) (c i) e,hr,fun i => small (ht i) (hc i),?_⟩
  intro a b d f
  obtain ⟨z,hz⟩ := approx a b d f
  refine ⟨z,?_⟩
  simp only [CylinderWire.crossing_eq,inj.eq_iff,← CylinderShop.around] at hz
  have hcol (i : Fin r) :
      (scale (t i) (c i) e).contract a b d f = c i * (t i).contract a b d f :=
    scale_contract (t i) (c i) e ((a,d),(b,f))
  simp only [hcol]
  exact hz

theorem obstruction (nc : NoCrossing) : Obstruction := by
  by_contra fail
  apply nc.impossible
  intro A D hD
  refine ⟨2*A+9, ?_⟩
  have good : ∀ᶠ w : ℕ in atTop, Fit A D w := by
    by_contra bad
    exact fail ⟨A,D,hD,not_eventually.mp bad⟩
  exact good.mono fun _ h => local_rule h

/-- Price comparison supplies a cylinder fit at every late width, using
the two turn rows in the residue alphabet as a binary encoding. -/
theorem direct (buy : AsymptoticSpan (cross 1).obj stock)
    (A D : ℕ) (hD : 0 < D) : ∀ᶠ w : ℕ in atTop, Fit A D w := by
  obtain ⟨B,_,hb,h⟩ := buy.mask live receives ((2*A+3:ℕ):ℝ) (by positivity)
    (((2*D:ℕ):ℝ)⁻¹) (by positivity)
  filter_upwards [eventually_ge_atTop (2*D), h] with w hw dual
  have hw' : 0 < w := by omega
  rw [one_mul, zero_add] at dual
  let I := (cross w).X
  obtain ⟨W,card,mem,test⟩ := dual I (cross w).lay (cross w).val (pair_pow _ _ _ _ _).symm
  choose t ht he using fun v : W => tables (words_mono hb (mem v v.2))
  let Y (x : I) : ℤ := if x.1.1 = x.1.2 ∧ x.2.1 = x.2.2 then 1 else 0
  have ey : (cross w).val = fun x => (Y x : ℚ) := by
    funext x
    change wire _ ℚ x.1 * wire _ ℚ x.2 = _
    by_cases h : x.1.1 = x.1.2 <;> simp [wire,Y,h]
  rw [ey] at test
  have size : Fintype.card I = 2 ^ (4*w) := by
    change Fintype.card ((Label w × Label w) × Label w × Label w) = _
    simp only [Fintype.card_prod, Label, Fintype.card_fin, ← pow_add]
    congr 1
    omega
  obtain ⟨c,hc,approx⟩ := AxisResidue.dyadic A w hw' size (fun v => column (t v)) Y
    (fun v => column_bound (ht v)) (rational_test W Y _ he test)
  let eq := (Fintype.equivFin (↥W)).symm
  let e := -(((A+9)*w : ℕ):ℤ)
  refine ⟨w,CylinderWire.encode,CylinderWire.encode_injective,
    _,fun i => t (eq i),fun i => c (eq i),?_,fun i => ht (eq i),fun i => hc (eq i),?_⟩
  · rw [Fintype.card_coe]
    exact count hD hw card
  intro a b d f
  let x : I := ((a,d),(b,f))
  obtain ⟨z,hz⟩ := approx x
  refine ⟨z, ?_⟩
  have hs := eq.sum_comp (fun v => (2:ℝ)^e * ((c v * column (t v) x : ℤ) : ℝ))
  rw [CylinderWire.binary]
  simp only [← CylinderShop.around]
  change |(if a = d ∧ b = f then (1:ℝ) else 0) -
    (∑ i, (2:ℝ)^e * ↑(c (eq i) * column (t (eq i)) x)) - 2^(A*w)*z| ≤ _
  rw [hs]
  simpa only [Y, x, apply_ite Int.cast, Int.cast_one, Int.cast_zero] using hz

theorem cannot_buy (blocked : Obstruction) : ¬ AsymptoticSpan (cross 1).obj stock := by
  obtain ⟨A,D,hD,h⟩ := blocked
  exact fun buy => h ((direct buy A D hD).mono fun _ hfit hno => hno hfit)

/-- A non-tree rational price forced by the two planar pairings. -/
theorem nonTree (nc : Obstruction) : ∃ p : Price ℚ S, NonTree p.d := by
  by_contra! h
  apply cannot_buy nc
  refine AsymptoticOrder.buy (AsymptoticOrder.of_prices {(cross 1).obj} stock
    (Set.finite_singleton _) ?_ ((Set.finite_singleton _).insert _) live ?_) rfl
  · exact ⟨(cross 1).obj, rfl, by simp [cross,pair]⟩
  rintro p _ (rfl : _ = (cross 1).obj)
  have pairPrice (a b c d : S) : p (pair a b c d 1).obj = p.d a b + p.d c d :=
    p.mul (Raw.edge_ne ℚ a b (Label 1)) (Raw.edge_ne ℚ c d (Label 1))
  have g : p (cross 1).obj ≤ max (p (horiz 1).obj) (p (vert 1).obj) := by
    rw [pairPrice, pairPrice, pairPrice, p.d_symm 1 2, add_comm (p.d 2 1)]
    exact le_of_not_gt fun gt => h p ⟨0,2,1,3,gt⟩
  rcases le_max_iff.mp g with g|g
  · exact ⟨_, .inl rfl, g⟩
  · exact ⟨_, .inr rfl, g⟩

attribute [local instance] PriceGeometry.assemblyStep

theorem plane (nc : Obstruction) (K : Type) [Field K] [CharZero K] :
    ∃ q : Price K Plane, q.d = dist := by
  obtain ⟨p,h⟩ := nonTree nc
  have : Schanuel.Cube.Geodesic.Geometry ℚ :=
    ⟨wirelaws (Rat.castHom ℂ), Price.compact, stretch⟩
  obtain ⟨u,e⟩ := Schanuel.Cube.Geodesic.plane p h
  obtain ⟨q,g⟩ := extend_field (Rat.castHom K) u
  exact ⟨q, (extended_d _ u q g).trans e⟩

theorem laws (nc : Obstruction) : Schanuel.TensorPrice.Laws where
  splice := splice
  compare := AsymptoticOrder.of_prices
  wirelaws := wirelaws
  stretch := stretch
  plane K := plane nc K
  compact := Price.compact
  lift := extend_field
  profile := profile
  summation p := p.summation
  wire p a b _ := p.edge a b
  label p := fun g _ => p.label g
  width_mono p := fun _ _ => p.width_mono
  d_width p := p.d_width
  width_star p := p.width_star
  cost p r := p.cost r
  colocate := Price.colocate
  move := Price.move

end FieldTarget.RootedPrice


#print axioms FieldTarget.RootedPrice.rational_test
#print axioms FieldTarget.RootedPrice.local_rule
#print axioms FieldTarget.RootedPrice.obstruction
#print axioms FieldTarget.RootedPrice.direct
#print axioms FieldTarget.RootedPrice.cannot_buy
#print axioms FieldTarget.RootedPrice.nonTree
#print axioms FieldTarget.RootedPrice.plane
#print axioms FieldTarget.RootedPrice.laws
