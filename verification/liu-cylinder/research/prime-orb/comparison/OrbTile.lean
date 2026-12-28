import OrbErasure

/-!
# A separator on a prescribed rectangle

Use one restricted copy per pair of tags. Calls to the separator
are simultaneous. Once a tag detects the target, transport just
that portion of the witness, with the original height bound.
The transport generalizes CylinderRectangle.place to a partial map.
-/
noncomputable section
namespace PrimeOrb.Tile
open Finset FieldTarget FieldTarget.CylinderTest FieldTarget.AxisTables
open OAI.NumberTheory.Transcendence.Tensor.Diagonal.Crossing
open scoped Classical
set_option maxHeartbeats 1900000
set_option maxRecDepth 6000

variable {C D w k l : ℕ}

structure Code (w k : ℕ) where
  tag : Label w → Fin k
  val : Label w → Label w
  inj : ∀ ⦃x y⦄, tag x = tag y → val x = val y → x = y

theorem encode (A : Finset (Label w)) (h : 2^w ≤ k*A.card) :
    ∃ a : Code w k, ∀ x, a.val x ∈ A := by
  have n : Fintype.card (Label w) ≤ Fintype.card (Fin k × ↥A) := by
    simpa [Label] using h
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le n
  refine ⟨⟨fun x => (e x).1,fun x => (e x).2.val,?_⟩,fun x => (e x).2.property⟩
  intro x y ht hv
  exact e.injective (Prod.ext ht (Subtype.ext hv))

variable (a : Code w k) (b : Code w l)

abbrev Index (k l : ℕ) := Fin k × Fin l

def tag (p : Pair w) : Index k l := (a.tag p.1,b.tag p.2)
def val (p : Pair w) : Pair w := (a.val p.1,b.val p.2)
def dest (x : Quad w) : Quad w := (val a b x.1,val a b x.2)
def onTile (i : Index k l) (x : Quad w) : Prop := tag a b x.1 = i ∧ tag a b x.2 = i

theorem same {p q : Pair w} (h : tag a b p = tag a b q) :
    val a b p = val a b q ↔ p = q := by
  constructor
  · intro e
    exact Prod.ext (a.inj (congrArg Prod.fst h) (congrArg Prod.fst e))
      (b.inj (congrArg Prod.snd h) (congrArg Prod.snd e))
  · rintro rfl; rfl

theorem inject {i : Index k l} {x y : Quad w}
    (hx : onTile a b i x) (hy : onTile a b i y) (e : dest a b x = dest a b y) : x = y :=
  Prod.ext ((same a b (hx.1.trans hy.1.symm)).mp (congrArg Prod.fst e))
    ((same a b (hx.2.trans hy.2.symm)).mp (congrArg Prod.snd e))

theorem diagonal (x : Quad w) : target x =
    ∑ i, if onTile a b i x then target (dest a b x) else 0 := by
  have test (y : Quad w) : target y = if y.1 = y.2 then 1 else 0 := by
    simp [target,Prod.ext_iff]
  by_cases h : tag a b x.1 = tag a b x.2
  · simp [onTile,← h,test,dest,same a b h]
  · have n : x.1 ≠ x.2 := fun e => h (congrArg (tag a b) e)
    have z (i) : ¬ onTile a b i x := fun p => h (p.1.trans p.2.symm)
    simp [z,test,n]

def restrict (t : Term w) (i : Index k l) : Term w :=
  ⟨t.u,t.v,t.width,
    fun x p q => if a.tag x = i.1 then t.t₁ (a.val x) p q else 0,
    fun x p q => if b.tag x = i.2 then t.t₂ (b.val x) p q else 0,
    fun x p q => if a.tag x = i.1 then t.t₃ (a.val x) p q else 0,
    fun x p q => if b.tag x = i.2 then t.t₄ (b.val x) p q else 0,t.e⟩

theorem signed (t : Term w) (ht : Binary t) (i : Index k l) :
    Binary (restrict a b t i) := by
  rcases ht with ⟨h₁,h₂,h₃,h₄⟩
  simp only [Binary,restrict]
  refine ⟨?_,?_,?_,?_⟩ <;> intro x p q <;> split <;>
    first | apply h₁ | apply h₂ | apply h₃ | apply h₄ | norm_num

theorem column (t : Term w) (i : Index k l) (x : Quad w) :
    read (restrict a b t i) x = if onTile a b i x then read t (dest a b x) else 0 := by
  by_cases h₁ : a.tag x.1.1 = i.1
  · by_cases h₂ : b.tag x.1.2 = i.2
    · by_cases h₃ : a.tag x.2.1 = i.1
      · by_cases h₄ : b.tag x.2.2 = i.2 <;>
          simp [CylinderTest.read,restrict,Term.contract,onTile,tag,dest,val,Prod.ext_iff,h₁,h₂,h₃,h₄]
        rfl
      · simp [CylinderTest.read,restrict,Term.contract,onTile,tag,Prod.ext_iff,h₃]
    · simp [CylinderTest.read,restrict,Term.contract,onTile,tag,Prod.ext_iff,h₂]
  · simp [CylinderTest.read,restrict,Term.contract,onTile,tag,Prod.ext_iff,h₁]

def send (i : Index k l) (f : Quad w → ℤ) (y : Quad w) : ℤ :=
  ∑ x, if onTile a b i x ∧ dest a b x = y then f x else 0

theorem height (i : Index k l) (f : Quad w → ℤ) (hf : ∀ x, |f x| ≤ 2^(C*w))
    (y : Quad w) : |send a b i f y| ≤ 2^(C*w) := by
  unfold send
  by_cases h : ∃ x, onTile a b i x ∧ dest a b x = y
  · obtain ⟨x,hx,rfl⟩ := h
    rw [sum_eq_single x]
    · simpa [hx] using hf x
    · intro z _ ne
      exact ite_eq_right fun p => ne (inject a b p.1 hx p.2)
    · simp
  · push Not at h
    have z (x) : ¬ (onTile a b i x ∧ dest a b x = y) := fun p => h x p.1 p.2
    simp [z]

theorem pair (i : Index k l) (f Y : Quad w → ℤ) :
    ∑ y, send a b i f y * Y y =
      ∑ x, f x * (if onTile a b i x then Y (dest a b x) else 0) := by
  simp only [send,sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  by_cases h : onTile a b i x <;> simp [h]

def inside (A B : Finset (Label w)) (x : Quad w) : Prop :=
  x.1.1 ∈ A ∧ x.1.2 ∈ B ∧ x.2.1 ∈ A ∧ x.2.2 ∈ B

theorem rectangle {ι : Type} [Fintype ι] (tests : Tests C D w)
    (A B : Finset (Label w)) (ha : 2^w ≤ k*A.card) (hb : 2^w ≤ l*B.card)
    (t : ι → Term w) (ht : ∀ j, Binary (t j))
    (cap : Fintype.card ι * (k*l) ≤ 2^(w/D)) :
    ∃ g : Quad w → ℤ, (∀ x, |g x| ≤ 2^(C*w)) ∧
      (∀ j, ∑ x, g x * read (t j) x = 0) ∧
      (∀ x, ¬ inside A B x → g x = 0) ∧ ∑ x, g x * target x ≠ 0 := by
  obtain ⟨a,va⟩ := encode A ha
  obtain ⟨b,vb⟩ := encode B hb
  let J := ι × Index k l
  have bound : Fintype.card J + (∅ : Finset (Quad w)).card ≤ 2^(w/D) := by
    simpa [J,Index] using cap
  obtain ⟨f,hf,hz,_,ne⟩ := Erasure.avoid tests
    (fun j : J => restrict a b (t j.1) j.2) (fun j => signed a b _ (ht j.1) _) ∅ bound
  have pos : ∃ i, ∑ x, send a b i f x * target x ≠ 0 := by
    by_contra! h
    apply ne
    calc
      _ = ∑ i, ∑ x, send a b i f x * target x := by
        simp_rw [pair]
        rw [sum_comm]
        apply sum_congr rfl
        intro x _
        rw [← mul_sum,← diagonal]
      _ = 0 := sum_eq_zero fun i _ => h i
  obtain ⟨i,hi⟩ := pos
  refine ⟨send a b i f,height a b i f hf,?_,?_,hi⟩
  · intro j
    rw [pair]
    simpa only [column] using hz (j,i)
  · intro y hy
    apply sum_eq_zero
    intro x _
    apply ite_eq_right
    rintro ⟨_,rfl⟩
    exact hy ⟨va _,vb _,va _,vb _⟩

end PrimeOrb.Tile
end
#print axioms PrimeOrb.Tile.encode
#print axioms PrimeOrb.Tile.diagonal
#print axioms PrimeOrb.Tile.column
#print axioms PrimeOrb.Tile.height
#print axioms PrimeOrb.Tile.pair
#print axioms PrimeOrb.Tile.rectangle
