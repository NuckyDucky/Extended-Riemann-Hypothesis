import HelixCorners

/-!
Every nonzero signed box is one face with alternating signs. A face can
be a point or the entire box. The coordinates are the three residues
of the exponents of the selected primes.
-/
noncomputable section
namespace FieldTarget.CylinderThesis.Ellipse.Corners
open Finset

abbrev Phase (d : ℕ) := Fin d → Fin 3
abbrev Label (d : ℕ) := Bool × Phase d
variable {d : ℕ}

def tone (c : Bool) : ℤ := if c then 1 else -1

def weight (r : Fin 3) (j : Bool) : ℤ := wave (r.val + j.toNat)

def picture (a : Label d) (b : Vertex d) : ℤ :=
  (∏ i, weight (a.2 i) (b i)) * tone a.1

def scan (ps : List ℕ) (n : ℤ) (b : Vertex ps.length) : ℤ :=
  Int.sign (diff (scale ps (step b) * n))

theorem tone_ne (c : Bool) : tone c ≠ 0 := by cases c <;> decide

theorem local_face : ∀ (r : Fin 3) (j : Bool),
    weight r j ≠ 0 ↔ r = 0 ∨ (r = 1 ∧ j = false) ∨ (r = 2 ∧ j = true) := by
  decide

theorem supported (a : Label d) (b : Vertex d) :
    picture a b ≠ 0 ↔ ∀ i, weight (a.2 i) (b i) ≠ 0 := by
  simp only [picture,mul_ne_zero_iff,prod_ne_zero_iff,mem_univ,forall_const]
  exact and_iff_left (tone_ne a.1)

def pick (a : Label d) (i : Fin d) : Bool := decide (a.2 i = 2)

theorem witness (a : Label d) : picture a (pick a) ≠ 0 := by
  apply (supported ..).2
  intro i
  unfold pick
  generalize a.2 i = r
  fin_cases r <;> decide

/-- The support, projected onto one axis, remembers its entire phase. -/
theorem projection (a : Label d) (i : Fin d) (j : Bool) :
    (∃ b, picture a b ≠ 0 ∧ b i = j) ↔ weight (a.2 i) j ≠ 0 := by
  constructor
  · rintro ⟨b,h,rfl⟩
    exact (supported ..).1 h i
  · intro h
    refine ⟨Function.update (pick a) i j, (supported ..).2 ?_,by simp⟩
    intro k
    by_cases hk : k = i
    · simpa [hk] using h
    · simpa [Function.update_of_ne hk] using (supported ..).1 (witness a) k

theorem decode : Function.Injective (picture (d:=d)) := by
  intro a c h
  have he : a.2 = c.2 := by
    funext i
    have eq (j : Bool) : weight (a.2 i) j ≠ 0 ↔ weight (c.2 i) j ≠ 0 := by
      rw [← projection a i j,← projection c i j,h]
    exact (show ∀ r s : Fin 3,
      (weight r false ≠ 0 ↔ weight s false ≠ 0) →
      (weight r true ≠ 0 ↔ weight s true ≠ 0) → r = s by decide)
      _ _ (eq false) (eq true)
  have hz := witness a
  have hh := congrFun h (pick a)
  unfold picture at hz hh
  rw [← he] at hh
  have hc := mul_left_cancel₀ (left_ne_zero_of_mul hz) hh
  exact Prod.ext ((show Function.Injective tone by
    intro u v
    cases u <;> cases v <;> decide) hc) he

theorem face_count (d : ℕ) :
    (Set.range (picture (d:=d))).ncard = 2 * 3^d := by
  rw [Set.ncard_range_of_injective decode]
  simp [Label,Phase]

theorem periodic (k : ℕ) (j : Bool) :
    wave (k + j.toNat) = weight (⟨k%3,by omega⟩ : Fin 3) j := by
  simp only [weight,wave]
  have eq : (k + j.toNat) % 3 = (k % 3 + j.toNat) % 3 := by omega
  rw [eq]

theorem sign_product (f : Fin d → ℤ) (h : ∀ i, Int.sign (f i) = f i)
    (s : Finset (Fin d)) : Int.sign (∏ i ∈ s, f i) = ∏ i ∈ s, f i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [prod_insert hi,Int.sign_mul,h,ih]

def residue (e : Fin d → ℕ) : Phase d := fun i => ⟨e i % 3,by omega⟩

theorem evaluate {ps : List ℕ} (hi : independent ps) {m : ℤ} (hf : free ps m)
    (e : Fin ps.length → ℕ) (b : Vertex ps.length) :
    scan ps (scale ps e*m) b =
      (∏ i, weight (residue e i) (b i)) * Int.sign (diff m) := by
  have h := (grid hi hf (fun i => e i + step b i)).1
  rw [scale_add,mul_comm (scale ps e),mul_assoc] at h
  unfold scan
  rw [h,Int.sign_mul]
  have hh (i : Fin ps.length) : wave (e i + step b i) =
      weight (residue e i) (b i) := periodic (e i) (b i)
  simp_rw [hh]
  rw [sign_product _ (fun i => ?_)]
  exact (show ∀ r j, Int.sign (weight r j) = weight r j by decide) _ _

theorem classify {ps : List ℕ} (hi : independent ps) {n : ℤ} (hn : scan ps n ≠ 0) :
    ∃! a : Label ps.length, picture a = scan ps n := by
  have hzero : n ≠ 0 := by
    intro h
    have hz := three_sum (by decide : (2:ℤ) ≠ 0) two_balance 0
    simp only [mul_zero] at hz
    have hd : diff 0 = 0 := by omega
    exact hn (by ext; simp [scan,h,hd])
  obtain ⟨m,e,hf,rfl⟩ := strip hi hzero
  have hm : diff m ≠ 0 := by
    intro h
    apply hn
    funext b
    rw [evaluate hi hf,h]
    simp
  obtain ⟨c,hc⟩ : ∃ c : Bool, tone c = Int.sign (diff m) := by
    rcases lt_or_gt_of_ne hm with h|h
    · exact ⟨false,(Int.sign_eq_neg_one_of_neg h).symm⟩
    · exact ⟨true,(Int.sign_eq_one_of_pos h).symm⟩
  have hd : picture (c,residue e) = scan ps (scale ps e*m) := by
    funext b
    rw [evaluate hi hf]
    simp [picture,hc]
  exact ⟨_,hd,fun _ h => decode (h.trans hd.symm)⟩

theorem realize {ps : List ℕ} (hi : independent ps)
    (a : Label ps.length) :
    ∃ n : ℤ, scan ps n = picture a := by
  let e := fun i => (a.2 i).val
  have he : residue e = a.2 := by
    funext i
    exact Fin.ext (Nat.mod_eq_of_lt (a.2 i).isLt)
  obtain ⟨hv,m,_,hu,hd,_⟩ := fresh hi
  obtain ⟨m,hf,hm⟩ : ∃ m, free ps m ∧ Int.sign (diff m) = tone a.1 := by
    cases a.1
    · refine ⟨m,hu,?_⟩
      rw [hd]; decide
    · refine ⟨59,hv,?_⟩
      rw [seed59.1]; decide
  exact ⟨scale ps e*m,funext fun b => by rw [evaluate hi hf,he,hm];rfl⟩

theorem all_pictures {ps : List ℕ} (hi : independent ps) :
    (Set.range (scan ps) \ {0}) = Set.range (picture (d:=ps.length)) := by
  ext f
  constructor
  · rintro ⟨⟨n,rfl⟩,h⟩
    exact (classify hi (n:=n) h).exists
  · rintro ⟨a,rfl⟩
    refine ⟨realize hi a,?_⟩
    intro h
    exact witness a (congrFun (show picture a = 0 from h) (pick a))

theorem exact_count {ps : List ℕ} (hi : independent ps) :
    (Set.range (scan ps) \ {0}).ncard = 2 * 3^ps.length := by
  rw [all_pictures hi,face_count]

theorem any_dimension (d K : ℕ) :
    ∃ ps : List ℕ, ps.length = d ∧ independent ps ∧ (∀ p ∈ ps, K < p) ∧
      (Set.range (scan ps) \ {0}).ncard = 2 * 3^d := by
  obtain ⟨ps,hl,hi,h⟩ := supply d K
  exact ⟨ps,hl,hi,h,by rw [exact_count hi,hl]⟩


/-- If both ends of a cube edge are lit, their signs are opposite. -/
theorem alternates (a : Label d) (b : Vertex d) (i : Fin d)
    (h₀ : picture a (Function.update b i false) ≠ 0)
    (h₁ : picture a (Function.update b i true) ≠ 0) :
    picture a (Function.update b i false) = -picture a (Function.update b i true) := by
  have hf := (supported ..).1 h₀ i
  have ht := (supported ..).1 h₁ i
  simp only [Function.update_self] at hf ht
  have hw : weight (a.2 i) false = -weight (a.2 i) true :=
    (show ∀ r : Fin 3, weight r false ≠ 0 → weight r true ≠ 0 →
      weight r false = -weight r true by decide) _ hf ht
  have he (x : Bool) : picture a (Function.update b i x) =
      weight (a.2 i) x * (∏ j ∈ univ.erase i, weight (a.2 j) (b j)) * tone a.1 := by
    unfold picture
    rw [← mul_prod_erase _ (fun j => weight (a.2 j) (Function.update b i x j)) (mem_univ i),
      Function.update_self]
    congr 2
    apply prod_congr rfl
    intro j hj
    rw [Function.update_of_ne (mem_erase.mp hj).1]
  rw [he,he,hw,neg_mul,neg_mul]

#print axioms alternates
#print axioms local_face
#print axioms projection
#print axioms decode
#print axioms classify
#print axioms realize
#print axioms all_pictures
#print axioms exact_count
#print axioms any_dimension
end FieldTarget.CylinderThesis.Ellipse.Corners
