import Discriminant23FiniteWeil
import Batteries.Tactic.OpenPrivate
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic

/-! The paired intersection on the split cubic order when several labels
are scaled by one representative. -/

namespace SuperZetaResearch.LiuComparison

open private splitCubicResidues split_cubic_lattice_mem cubic_square_dvd_iff
  dvd_mul_of_isUnit_iff from Discriminant23FiniteWeil

variable {R : Type*} [CommRing R]

/-- The first half of a diagonal split local representative. -/
def scaleCubicLabels (a b c : R) : (R × R × R) →+ (R × R × R) where
  toFun x := (a * x.1, b * x.2.1, c * x.2.2)
  map_zero' := by simp
  map_add' x y := by simp [mul_add]

private theorem phase_sub_dvd_three {w : R} (hw : w ^ 2 + w + 1 = 0) :
    (w - 1) ∣ (3 : R) :=
  (dvd_pow_self _ (by decide : 2 ≠ 0)).trans ((cubic_square_dvd_iff hw 3).mpr dvd_rfl)

/-- The coefficient of the common label in the second lattice congruence. -/
def cubicDiagonalDefect (w a b c : R) : R :=
  c - (w + 1) * b + w * a

private theorem third_defect_of_diagonal (w a b c z : R) :
    let y := scaleCubicLabels a b c (z, z, z)
    y.2.2 - y.1 - (w + 1) * (y.2.1 - y.1) = cubicDiagonalDefect w a b c * z := by
  change c * z - a * z - (w + 1) * (b * z - a * z) = _
  unfold cubicDiagonalDefect
  ring

/-- When the second congruence sees the common label with a unit
coefficient, it forces the first congruence as well. -/
theorem split_cubic_diagonal_mem_iff {w a b c : R}
    (hw : w ^ 2 + w + 1 = 0) (hunit : IsUnit (cubicDiagonalDefect w a b c))
    {x : R × R × R} (hx : x ∈ splitCubicLattice w) :
    let y := scaleCubicLabels a b c x
    y ∈ splitCubicLattice w ↔ (3 : R) ∣ y.2.2 - y.1 - (w + 1) * (y.2.1 - y.1) := by
  obtain ⟨h1, h2⟩ := (split_cubic_lattice_mem w x).mp hx
  have hthree := phase_sub_dvd_three hw
  have h3 : w - 1 ∣ x.2.2 - x.1 := by
    have h := dvd_add (hthree.trans h2) (dvd_mul_of_dvd_right h1 (w + 1))
    convert h using 1
    ring
  dsimp only
  rw [split_cubic_lattice_mem]
  refine ⟨And.right, fun hz => ⟨?_, hz⟩⟩
  change (3 : R) ∣ c * x.2.2 - a * x.1 - (w + 1) * (b * x.2.1 - a * x.1) at hz
  have h0 : w - 1 ∣ x.1 := by
    apply (dvd_mul_of_isUnit_iff hunit).mp
    have hrem : w - 1 ∣ c * (x.2.2 - x.1) - (w + 1) * b * (x.2.1 - x.1) :=
      dvd_sub (dvd_mul_of_dvd_right h3 c) (dvd_mul_of_dvd_right h1 ((w + 1) * b))
    convert dvd_sub (hthree.trans hz) hrem using 1
    unfold cubicDiagonalDefect
    ring
  change w - 1 ∣ b * x.2.1 - a * x.1
  convert dvd_add (dvd_mul_of_dvd_right h1 b) (dvd_mul_of_dvd_right h0 (b - a)) using 1
  ring

/-- Diagonal representatives exhaust the incoming cosets in the unit case. -/
theorem split_cubic_diagonal_incoming_index {w a b c : R}
    (hw : w ^ 2 + w + 1 = 0) (hunit : IsUnit (cubicDiagonalDefect w a b c)) :
    ((splitCubicLattice w).comap (scaleCubicLabels a b c)).relIndex (splitCubicLattice w) =
      Nat.card (R ⧸ Ideal.span {(3 : R)}) := by
  let A := splitCubicLattice w
  let g := scaleCubicLabels a b c
  let f : A →+ R ⧸ Ideal.span {(3 : R)} :=
    (AddMonoidHom.snd _ _).comp ((splitCubicResidues w).comp (g.comp A.subtype))
  have hs : Function.Surjective f := by
    intro z
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨u, hu⟩ := hunit
    let k : R := (↑u⁻¹ : R) * y
    have hk : (k, k, k) ∈ A := (split_cubic_lattice_mem w _).mpr (by simp)
    refine ⟨⟨(k, k, k), hk⟩, ?_⟩
    change Ideal.Quotient.mk _ ((g (k, k, k)).2.2 - (g (k, k, k)).1 -
      (w + 1) * ((g (k, k, k)).2.1 - (g (k, k, k)).1)) = Ideal.Quotient.mk _ y
    rw [third_defect_of_diagonal, ← hu]
    simp [k, ← mul_assoc]
  have hk : (A.comap g).addSubgroupOf A = f.ker := by
    ext x
    change g x.val ∈ A ↔ Ideal.Quotient.mk _ ((g x.val).2.2 - (g x.val).1 -
      (w + 1) * ((g x.val).2.1 - (g x.val).1)) = 0
    have hmem := split_cubic_diagonal_mem_iff hw hunit x.property
    dsimp only at hmem
    rw [hmem, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  change ((A.comap g).addSubgroupOf A).index = _
  rw [hk, AddSubgroup.index]
  exact Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective f hs).toEquiv

private theorem scaleCubicLabels_injective [IsDomain R] {a b c : R}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    Function.Injective (scaleCubicLabels a b c) := by
  intro x y h
  exact Prod.ext (mul_left_cancel₀ ha (congrArg Prod.fst h))
    (Prod.ext (mul_left_cancel₀ hb (congrArg (fun z : R × R × R => z.2.1) h))
      (mul_left_cancel₀ hc (congrArg (fun z : R × R × R => z.2.2) h)))

private theorem scaling_outgoing_index {G : Type*} [AddCommGroup G]
    (A : AddSubgroup G) (g : G →+ G) (hg : Function.Injective g) (hA : A.index ≠ 0) :
    let H := A ⊓ A.comap g
    (H.map g).relIndex A = H.relIndex A * g.range.index := by
  let H := A ⊓ A.comap g
  change (H.map g).relIndex A = _
  have hgH : (H.map g).relIndex g.range = H.index := by
    simpa only [AddSubgroup.map_top, AddSubgroup.relIndex_top_right] using
      AddSubgroup.relIndex_map_map_of_injective H ⊤ hg
  have hmapA : H.map g ≤ A := AddSubgroup.map_le_iff_le_comap.mpr inf_le_right
  have hmapRange : H.map g ≤ g.range := fun _ ⟨y, _, hxy⟩ => ⟨y, hxy⟩
  apply Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hA)
  calc
    (H.map g).relIndex A * A.index = (H.map g).index := AddSubgroup.relIndex_mul_index hmapA
    _ = H.index * g.range.index := by
      rw [← AddSubgroup.relIndex_mul_index hmapRange, hgH]
    _ = H.relIndex A * g.range.index * A.index := by
      rw [← AddSubgroup.relIndex_mul_index (show H ≤ A from inf_le_left)]
      ac_rfl

theorem scale_cubic_labels_range_index (a b c : R) :
    (scaleCubicLabels a b c).range.index =
      Nat.card (R ⧸ Ideal.span {a}) * Nat.card (R ⧸ Ideal.span {b}) *
        Nat.card (R ⧸ Ideal.span {c}) := by
  let f : (R × R × R) →+
      (R ⧸ Ideal.span {a}) × (R ⧸ Ideal.span {b}) × (R ⧸ Ideal.span {c}) :=
    { toFun := fun x => (Ideal.Quotient.mk _ x.1, Ideal.Quotient.mk _ x.2.1,
        Ideal.Quotient.mk _ x.2.2)
      map_zero' := by simp
      map_add' := by simp }
  have hs : Function.Surjective f := by
    rintro ⟨u, v, z⟩
    obtain ⟨u', rfl⟩ := Ideal.Quotient.mk_surjective u
    obtain ⟨v', rfl⟩ := Ideal.Quotient.mk_surjective v
    obtain ⟨z', rfl⟩ := Ideal.Quotient.mk_surjective z
    exact ⟨(u', v', z'), rfl⟩
  have hk : (scaleCubicLabels a b c).range = f.ker := by
    ext x
    change (∃ y, scaleCubicLabels a b c y = x) ↔
      (Ideal.Quotient.mk (Ideal.span {a}) x.1, Ideal.Quotient.mk (Ideal.span {b}) x.2.1,
        Ideal.Quotient.mk (Ideal.span {c}) x.2.2) = (0, 0, 0)
    rw [Prod.mk.injEq, Prod.mk.injEq]
    simp only [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨dvd_mul_right _ _, dvd_mul_right _ _, dvd_mul_right _ _⟩
    · rintro ⟨⟨u, hu⟩, ⟨v, hv⟩, ⟨z, hz⟩⟩
      exact ⟨(u, v, z), Prod.ext hu.symm (Prod.ext hv.symm hz.symm)⟩
  rw [hk, AddSubgroup.index]
  rw [mul_assoc, ← Nat.card_prod, ← Nat.card_prod]
  exact Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective f hs).toEquiv

theorem split_cubic_diagonal_paired_index [IsDomain R] {w a b c : R}
    (hw : w ^ 2 + w + 1 = 0) (hunit : IsUnit (cubicDiagonalDefect w a b c))
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    [Finite (R ⧸ Ideal.span {w - 1})] [Finite (R ⧸ Ideal.span {(3 : R)})] :
    let A := splitCubicLattice w
    let g := scaleCubicLabels a b c
    let H := A ⊓ A.comap g
    H.relIndex A * (H.map g).relIndex A =
      (Nat.card (R ⧸ Ideal.span {a}) * Nat.card (R ⧸ Ideal.span {b}) *
        Nat.card (R ⧸ Ideal.span {c})) * Nat.card (R ⧸ Ideal.span {(3 : R)}) ^ 2 := by
  have hA : (splitCubicLattice w).index ≠ 0 := by
    rw [split_cubic_lattice_index]
    exact mul_ne_zero Nat.card_pos.ne' Nat.card_pos.ne'
  dsimp only
  rw [scaling_outgoing_index _ _ (scaleCubicLabels_injective ha hb hc) hA,
    AddSubgroup.inf_relIndex_left, split_cubic_diagonal_incoming_index hw hunit,
    scale_cubic_labels_range_index, pow_two]
  ac_rfl

private theorem cubicDiagonalDefect_two (w t : R) :
    cubicDiagonalDefect w t t 1 = 1 - t := by
  unfold cubicDiagonalDefect
  ring

/-- With a common scaling on the first two labels, the incoming coset
is read from the third label modulo three. -/
theorem split_cubic_two_scaled_mem_iff {w t : R}
    (hw : w ^ 2 + w + 1 = 0) (ht : IsUnit (t - 1))
    {x : R × R × R} (hx : x ∈ splitCubicLattice w) :
    scaleCubicLabels t t 1 x ∈ splitCubicLattice w ↔ (3 : R) ∣ x.2.2 := by
  have ht' : IsUnit (1 - t) := by simpa only [neg_sub] using ht.neg
  have hu : IsUnit (cubicDiagonalDefect w t t 1) := by rwa [cubicDiagonalDefect_two]
  have hmem := split_cubic_diagonal_mem_iff hw hu hx
  dsimp only at hmem
  rw [hmem]
  change (3 : R) ∣ 1 * x.2.2 - t * x.1 - (w + 1) * (t * x.2.1 - t * x.1) ↔ _
  rw [show 1 * x.2.2 - t * x.1 - (w + 1) * (t * x.2.1 - t * x.1) =
    t * (x.2.2 - x.1 - (w + 1) * (x.2.1 - x.1)) + (1 - t) * x.2.2 by ring]
  have h := dvd_mul_of_dvd_right ((split_cubic_lattice_mem w x).mp hx).2 t
  rw [show (3 : R) ∣ t * (x.2.2 - x.1 - (w + 1) * (x.2.1 - x.1)) + (1 - t) * x.2.2 ↔
    (3 : R) ∣ (1 - t) * x.2.2 from
      ⟨fun hd => by simpa using dvd_sub hd h, dvd_add h⟩, dvd_mul_of_isUnit_iff ht']

/-- A diagonal scaling preserves the order precisely when its triple of
scalars belongs to the order. -/
theorem split_cubic_scaling_preserves_iff {w a b c : R} (hw : w ^ 2 + w + 1 = 0) :
    splitCubicLattice w ≤ (splitCubicLattice w).comap (scaleCubicLabels a b c) ↔
      (a, b, c) ∈ splitCubicLattice w := by
  constructor
  · intro h
    have hOne : ((1, 1, 1) : R × R × R) ∈ splitCubicLattice w :=
      (split_cubic_lattice_mem w _).mpr (by simp)
    have hScaled : scaleCubicLabels a b c (1, 1, 1) ∈ splitCubicLattice w := h hOne
    simpa [scaleCubicLabels] using hScaled
  · intro h x hx
    obtain ⟨h1, h2⟩ := (split_cubic_lattice_mem w x).mp hx
    obtain ⟨h1', h2'⟩ := (split_cubic_lattice_mem w (a, b, c)).mp h
    change (w - 1) ∣ b - a at h1'
    change (3 : R) ∣ c - a - (w + 1) * (b - a) at h2'
    have hab : w - 1 ∣ c - b := by
      have hsum := dvd_add ((phase_sub_dvd_three hw).trans h2') (dvd_mul_of_dvd_right h1' w)
      convert hsum using 1
      ring
    have hcross : (3 : R) ∣ (c - b) * (x.2.1 - x.1) :=
      (cubic_square_dvd_iff hw _).mp (by rw [pow_two]; exact mul_dvd_mul hab h1)
    change scaleCubicLabels a b c x ∈ splitCubicLattice w
    rw [split_cubic_lattice_mem]
    change (w - 1 ∣ b * x.2.1 - a * x.1) ∧
      ((3 : R) ∣ c * x.2.2 - a * x.1 - (w + 1) * (b * x.2.1 - a * x.1))
    constructor
    · convert dvd_add (dvd_mul_of_dvd_right h1 b) (dvd_mul_of_dvd_left h1' x.1) using 1
      ring
    · have hsum := dvd_add (dvd_add (dvd_mul_of_dvd_right h2 c) (dvd_mul_of_dvd_left h2' x.1))
          (dvd_mul_of_dvd_right hcross (w + 1))
      convert hsum using 1
      ring

/-- In the zero-third-coordinate sublattice the outgoing equivalence
reduces to multiplication by the common scalar. -/
theorem split_cubic_two_outgoing_zero_third {w t : R}
    (hw : w ^ 2 + w + 1 = 0) (ht : IsUnit (t - 1))
    {x : R × R × R} (hx : x.2.2 = 0) :
    let A := splitCubicLattice w
    let g := scaleCubicLabels t t 1
    let H := A ⊓ A.comap g
    x ∈ H.map g ↔
      ∃ y ∈ A, y.2.2 = 0 ∧ scaleCubicLabels t t t y = x := by
  have scale_eq (y : R × R × R) (hz : y.2.2 = 0) :
      scaleCubicLabels t t t y = scaleCubicLabels t t 1 y := by
    change (t * y.1, t * y.2.1, t * y.2.2) = (t * y.1, t * y.2.1, 1 * y.2.2)
    simp [hz]
  constructor
  · rintro ⟨y, hy, hxy⟩
    have hz : y.2.2 = 0 := by
      have h := congrArg (fun z : R × R × R => z.2.2) hxy
      change 1 * y.2.2 = x.2.2 at h
      simpa [hx] using h
    exact ⟨y, hy.1, hz, (scale_eq y hz).trans hxy⟩
  · rintro ⟨y, hy, hz, hxy⟩
    have hgy := (split_cubic_two_scaled_mem_iff hw ht hy).mpr (hz ▸ dvd_zero _)
    exact ⟨y, ⟨hy, hgy⟩, (scale_eq y hz).symm.trans hxy⟩

/-- The cosets of the intersection in the scaled lattice have
representatives `g (z,z,z)`, indexed by `z` modulo three. -/
theorem split_cubic_two_scaled_coset_iff [IsDomain R] {w t : R}
    (hw : w ^ 2 + w + 1 = 0) (ht₀ : t ≠ 0) (ht : IsUnit (t - 1))
    {x y : R × R × R} (hx : x ∈ splitCubicLattice w) (hy : y ∈ splitCubicLattice w) :
    let A := splitCubicLattice w
    let g := scaleCubicLabels t t 1
    let H := A ⊓ A.comap g
    g x - g y ∈ H.map g ↔ (3 : R) ∣ x.2.2 - y.2.2 := by
  let A := splitCubicLattice w
  let g := scaleCubicLabels t t 1
  let H := A ⊓ A.comap g
  have hg : Function.Injective g := scaleCubicLabels_injective ht₀ ht₀ one_ne_zero
  have hxy : x - y ∈ A := A.sub_mem hx hy
  change g x - g y ∈ H.map g ↔ _
  rw [← map_sub]
  constructor
  · rintro ⟨z, hz, he⟩
    have he' := hg he
    have hz' : g (x - y) ∈ A := he' ▸ hz.2
    exact (split_cubic_two_scaled_mem_iff hw ht hxy).mp hz'
  · intro h
    exact ⟨x - y, ⟨hxy, (split_cubic_two_scaled_mem_iff hw ht hxy).mpr h⟩, rfl⟩

private theorem split_cubic_two_scalar_paired_index [IsDomain R] {w a b : R}
    (hw : w ^ 2 + w + 1 = 0) (ha : a ≠ 0) (hb : b ≠ 0)
    (hu : IsUnit (cubicDiagonalDefect w a b 1))
    [Finite (R ⧸ Ideal.span {w - 1})] [Finite (R ⧸ Ideal.span {(3 : R)})] :
    let A := splitCubicLattice w
    let g := scaleCubicLabels a b 1
    let H := A ⊓ A.comap g
    H.relIndex A * (H.map g).relIndex A =
      Nat.card (R ⧸ Ideal.span {a}) * Nat.card (R ⧸ Ideal.span {b}) *
        Nat.card (R ⧸ Ideal.span {(3 : R)}) ^ 2 := by
  have hone : Nat.card (R ⧸ Ideal.span {(1 : R)}) = 1 := by
    rw [Ideal.span_singleton_one]
    apply Nat.card_eq_one_iff_unique.mpr
    refine ⟨⟨?_⟩, ⟨0⟩⟩
    intro x y
    obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨v, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact Ideal.Quotient.eq.mpr (by simp)
  simpa only [hone, mul_one] using split_cubic_diagonal_paired_index hw hu ha hb one_ne_zero

theorem split_cubic_two_scaled_paired_index [IsDomain R] {w t : R}
    (hw : w ^ 2 + w + 1 = 0) (ht₀ : t ≠ 0) (ht : IsUnit (t - 1))
    [Finite (R ⧸ Ideal.span {w - 1})] [Finite (R ⧸ Ideal.span {(3 : R)})] :
    let A := splitCubicLattice w
    let g := scaleCubicLabels t t 1
    let H := A ⊓ A.comap g
    H.relIndex A * (H.map g).relIndex A =
      Nat.card (R ⧸ Ideal.span {t}) ^ 2 * Nat.card (R ⧸ Ideal.span {(3 : R)}) ^ 2 := by
  have hu : IsUnit (cubicDiagonalDefect w t t 1) := by
    rw [cubicDiagonalDefect_two]
    simpa only [neg_sub] using ht.neg
  simpa only [pow_two] using split_cubic_two_scalar_paired_index hw ht₀ ht₀ hu

/-- Two positive local depths pay the same one congruence, even if their
scales are different. -/
theorem split_cubic_two_depths_paired_index [IsDomain R] [IsLocalRing R] {w a b : R}
    (hw : w ^ 2 + w + 1 = 0) (ha : a ≠ 0) (hb : b ≠ 0)
    (hma : a ∈ IsLocalRing.maximalIdeal R) (hmb : b ∈ IsLocalRing.maximalIdeal R)
    [Finite (R ⧸ Ideal.span {w - 1})] [Finite (R ⧸ Ideal.span {(3 : R)})] :
    let A := splitCubicLattice w
    let g := scaleCubicLabels a b 1
    let H := A ⊓ A.comap g
    H.relIndex A * (H.map g).relIndex A =
      Nat.card (R ⧸ Ideal.span {a}) * Nat.card (R ⧸ Ideal.span {b}) *
        Nat.card (R ⧸ Ideal.span {(3 : R)}) ^ 2 := by
  let m := IsLocalRing.maximalIdeal R
  have hmem : (w + 1) * b - w * a ∈ m :=
    m.sub_mem (m.mul_mem_left _ hmb) (m.mul_mem_left _ hma)
  have hu := IsLocalRing.isUnit_one_sub_self_of_mem_nonunits ((w + 1) * b - w * a)
    ((IsLocalRing.mem_maximalIdeal _).mp hmem)
  apply split_cubic_two_scalar_paired_index hw ha hb
  convert hu using 1
  unfold cubicDiagonalDefect
  ring

/-- Preserving the lattice removes the extra factor from the paired
index, leaving only the diagonal scaling index. -/
theorem split_cubic_preserving_paired_index [IsDomain R] {w a b c : R}
    (hw : w ^ 2 + w + 1 = 0) (h : (a, b, c) ∈ splitCubicLattice w)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    [Finite (R ⧸ Ideal.span {w - 1})] [Finite (R ⧸ Ideal.span {(3 : R)})] :
    let A := splitCubicLattice w
    let g := scaleCubicLabels a b c
    let H := A ⊓ A.comap g
    H.relIndex A * (H.map g).relIndex A =
      Nat.card (R ⧸ Ideal.span {a}) * Nat.card (R ⧸ Ideal.span {b}) *
        Nat.card (R ⧸ Ideal.span {c}) := by
  let A := splitCubicLattice w
  let g := scaleCubicLabels a b c
  have hA : A.index ≠ 0 := by
    rw [split_cubic_lattice_index]
    exact mul_ne_zero Nat.card_pos.ne' Nat.card_pos.ne'
  have hinf : A ⊓ A.comap g = A := inf_eq_left.mpr ((split_cubic_scaling_preserves_iff hw).mpr h)
  change (A ⊓ A.comap g).relIndex A * ((A ⊓ A.comap g).map g).relIndex A = _
  rw [scaling_outgoing_index A g (scaleCubicLabels_injective ha hb hc) hA, hinf,
    AddSubgroup.relIndex_self, one_mul, one_mul]
  exact scale_cubic_labels_range_index a b c

theorem split_cubic_all_scaled_paired_index [IsDomain R] {w t : R}
    (hw : w ^ 2 + w + 1 = 0) (ht : t ≠ 0)
    [Finite (R ⧸ Ideal.span {w - 1})] [Finite (R ⧸ Ideal.span {(3 : R)})] :
    let A := splitCubicLattice w
    let g := scaleCubicLabels t t t
    let H := A ⊓ A.comap g
    H.relIndex A * (H.map g).relIndex A = Nat.card (R ⧸ Ideal.span {t}) ^ 3 := by
  have h : (t, t, t) ∈ splitCubicLattice w := (split_cubic_lattice_mem w _).mpr (by simp)
  simpa only [pow_succ, pow_zero, one_mul] using split_cubic_preserving_paired_index hw h ht ht ht

end SuperZetaResearch.LiuComparison

#print axioms SuperZetaResearch.LiuComparison.split_cubic_diagonal_mem_iff
#print axioms SuperZetaResearch.LiuComparison.split_cubic_diagonal_incoming_index
#print axioms SuperZetaResearch.LiuComparison.scale_cubic_labels_range_index
#print axioms SuperZetaResearch.LiuComparison.split_cubic_diagonal_paired_index
#print axioms SuperZetaResearch.LiuComparison.split_cubic_scaling_preserves_iff
#print axioms SuperZetaResearch.LiuComparison.split_cubic_two_scaled_mem_iff
#print axioms SuperZetaResearch.LiuComparison.split_cubic_two_outgoing_zero_third
#print axioms SuperZetaResearch.LiuComparison.split_cubic_two_scaled_coset_iff
#print axioms SuperZetaResearch.LiuComparison.split_cubic_two_scaled_paired_index
#print axioms SuperZetaResearch.LiuComparison.split_cubic_two_depths_paired_index
#print axioms SuperZetaResearch.LiuComparison.split_cubic_preserving_paired_index
#print axioms SuperZetaResearch.LiuComparison.split_cubic_all_scaled_paired_index
