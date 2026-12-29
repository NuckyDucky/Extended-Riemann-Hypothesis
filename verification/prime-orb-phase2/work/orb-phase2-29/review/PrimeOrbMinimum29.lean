import PrimeOrbPatchGap29

/-!
# The smallest single placement that enforces the width condition

The cost throughout is the polygon potential of PatchPolygon. The four
gaps, incidence laws and energy identities come from PrimeOrbPatchGap29.
The widths tested below are arbitrary natural numbers.
-/

namespace PrimeOrb.PatchGap.Minimum
open OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch

variable {N k j u v : ℕ} (q : Quad N)

/-- An update must decrease the energy by at least j. -/
def Pass (k j u v : ℕ) : Prop :=
  u * q.horiz potential + v * q.vert potential + j ≤ k * q.cross potential

/-- This single placement excludes every update of excessive width. -/
def Detects (k j : ℕ) : Prop :=
  ∀ u v : ℕ, Pass q k j u v → u + v ≤ k

theorem legal (hj : j ≤ 2*k) (h : u + v ≤ k) : Pass q k j u v := by
  exact (Nat.add_le_add_left hj _).trans (drop_two q h)

theorem test (hj : j ≤ 2*k) (h : Detects q k j) :
    Pass q k j u v ↔ u + v ≤ k :=
  ⟨h u v, legal q hj⟩

/-- It suffices to put one extra bit entirely on the cheaper pair of sides. -/
theorem cheaper :
    Detects q k j ↔ k * q.cross potential <
      (k+1) * min (q.horiz potential) (q.vert potential) + j := by
  constructor
  · intro h
    have h₁ := h (k+1) 0
    have h₂ := h 0 (k+1)
    simp only [Pass, zero_mul, add_zero, zero_add] at h₁ h₂
    rcases le_total (q.horiz potential) (q.vert potential) with e | e
    · rw [min_eq_left e]
      omega
    · rw [min_eq_right e]
      omega
  · intro h u v ok
    by_contra! big
    apply Nat.not_le_of_gt h
    refine le_trans ?_ ok
    apply Nat.add_le_add_right
    refine (Nat.mul_le_mul_right _ (show k + 1 ≤ u + v from big)).trans ?_
    rw [add_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (min_le_left _ _))
      (Nat.mul_le_mul_left _ (min_le_right _ _))

/-- Exact condition in the two opposite products of gaps. -/
theorem criterion :
    Detects q k j ↔ 2 * (k+1) * max (A q * C q) (B q * D q) <
      q.cross potential + j := by
  obtain ⟨hh,hv,_⟩ := gaps q
  let m := max (A q * C q) (B q * D q)
  have id : min (q.horiz potential) (q.vert potential) + 2*m = q.cross potential := by
    unfold m
    omega
  rw [cheaper, ← id]
  change _ ↔ 2 * (k+1) * m < _ + j
  rw [show 2 * (k+1) * m = k * (2*m)+2*m by ring, mul_add, add_mul, one_mul]
  omega

private theorem sum_bound {a b : ℕ} (ha : 0 < a) (hb : 0 < b) : a + b ≤ a*b + 1 := by
  obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ a from ha)
  obtain ⟨y,rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ b from hb)
  rw [show (1+x)*(1+y) = 1+x+y+x*y by ring]
  omega

/-- If x is short then an update can pass with one extra bit.
Here x,y are opposite sums and m the larger opposite product. -/
private theorem short {x y m : ℕ} (hm : 0 < m) (h₁ : x ≤ m+1) (h₂ : y ≤ m+1)
    (hx : x+4 ≤ 2*k) (hj : j+6 ≤ 2*k) : x*y + 2*m + j ≤ 2*(k*m) := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ m from hm)
  have a := Nat.mul_le_mul_right s hx
  rw [add_mul, mul_assoc 2 k] at a
  have b := Nat.mul_le_mul_left x h₂
  rw [show x*(1+s+1) = x*s+2*x by ring] at b
  rw [show k*(1+s) = k+k*s by ring]
  omega

/-- Both opposite sums are large whenever the square fails the test. -/
theorem opposite (h : Detects q k j) (hj : j+6 ≤ 2*k) :
    2*k ≤ A q + C q + 3 ∧ 2*k ≤ B q + D q + 3 := by
  obtain ⟨ha,hb,hc,hd⟩ := positive q
  let m := max (A q * C q) (B q * D q)
  have hac : A q * C q ≤ m := le_max_left _ _
  have hbd : B q * D q ≤ m := le_max_right _ _
  have hm := (Nat.mul_pos ha hc).trans_le hac
  have h₁ := (sum_bound ha hc).trans (Nat.add_le_add_right hac 1)
  have h₂ := (sum_bound hb hd).trans (Nat.add_le_add_right hbd 1)
  have cost : 2*(k*m) < (A q+C q)*(B q+D q) + 2*m + j := by
    obtain ⟨hh,hv,both⟩ := gaps q
    have hit : 2*(k+1)*m < q.cross potential + j := (criterion q).mp h
    rw [show 2*(k+1)*m = 2*(k*m)+2*m by ring] at hit
    omega
  constructor
  · by_contra! small
    exact (Nat.not_le_of_gt cost) (short hm h₁ h₂ (by omega) hj)
  · by_contra! small
    rw [mul_comm (A q+C q)] at cost
    exact (Nat.not_le_of_gt cost) (short hm h₂ h₁ (by omega) hj)

/-- The square suffices precisely when the residual slack is below six. -/
theorem square : Detects (placement 0) k j ↔ 2*k < j+6 := by
  rw [cheaper]
  change k * 8 < (k+1) * 6 + j ↔ _
  omega

theorem full_drop (k u v : ℕ) :
    u * (placement 0).horiz potential + v * (placement 0).vert potential + 2*k ≤
      k * (placement 0).cross potential ↔ u + v ≤ k :=
  test _ le_rfl (square.mpr (by omega))

/-- Gaps 1,1,s+1,s+1. -/
def balanced (s : ℕ) : Quad (2*s+4) :=
  ⟨0, 1, 2, s+3, by decide, by decide, by omega, by omega⟩

theorem balanced_criterion (s : ℕ) :
    Detects (balanced s) k j ↔ 2*(k+1)*(s+1) < (s+7)*(s+1)+1+j := by
  have ha : A (balanced s) = 1 := rfl
  have hb : B (balanced s) = 1 := rfl
  have hc : C (balanced s) = s+1 := by unfold C balanced; simp
  have hd : D (balanced s) = s+1 := by unfold D balanced; simp; omega
  obtain ⟨hh,hv,both⟩ := gaps (balanced s)
  rw [hb, hd, one_mul] at hh
  rw [ha, hc, one_mul] at hv
  rw [ha, hc, hb, hd] at both
  have eq : (balanced s).cross potential = (s+7)*(s+1)+1 := by
    rw [show (s+7)*(s+1)+1 = (1+(s+1))*(1+(s+1))+4*(s+1) by ring]
    omega
  rw [criterion, ha, hc, hb, hd, one_mul, max_self, eq]

def sites (k j : ℕ) := if 2*k < j+6 then 4 else 4*k-6

theorem lower (h : Detects q k j) : sites k j ≤ N := by
  have hab := q.ab
  have hbc := q.bc
  have hcd := q.cd
  have hn := q.bound
  unfold sites
  split
  · omega
  · next he =>
    obtain ⟨hx,hy⟩ := opposite q h (by omega)
    unfold A B C D at *
    omega

theorem attain (k j : ℕ) : ∃ p : Quad (sites k j), Detects p k j := by
  unfold sites
  by_cases h : 2*k < j+6
  · rw [if_pos h]
    exact ⟨placement 0, square.mpr h⟩
  · rw [if_neg h,show 4*k-6 = 2*(2*k-5)+4 by omega]
    refine ⟨balanced (2*k-5), (balanced_criterion _).mpr ?_⟩
    rw [show 2*k-5+7 = 2*(k+1) by omega]
    omega

theorem least (k j : ℕ) :
    IsLeast {n : ℕ | ∃ p : Quad n, Detects p k j} (sites k j) := by
  refine ⟨attain k j, ?_⟩
  rintro n ⟨p,hp⟩
  exact lower p hp

/-- Minimum number of sites for the bare energy comparison, including width zero. -/
theorem nonincrease (k : ℕ) :
    IsLeast {n : ℕ | ∃ p : Quad n, ∀ u v : ℕ,
      u * p.horiz potential + v * p.vert potential ≤ k * p.cross potential → u+v ≤ k}
      (max 4 (4*k-6)) := by
  have h : sites k 0 = max 4 (4*k-6) := by unfold sites; split <;> omega
  rw [← h]
  exact least k 0

private theorem ends {a b z : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hs : a+b = z+1) (hp : a*b ≤ z) :
    (a = 1 ∧ b = z) ∨ (a = z ∧ b = 1) := by
  obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ a from ha)
  obtain ⟨y,rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ b from hb)
  rw [show (1+x)*(1+y) = 1+x+y+x*y by ring] at hp
  have hz : x*y = 0 := by omega
  rcases Nat.mul_eq_zero.mp hz with hx | hy <;> omega

/-- At minimum size, if the square fails, the cyclic gaps are unique up
to rotation. In each opposite pair one gap is one and the other is 2*k-4. -/
theorem shape (hj : j+6 ≤ 2*k) (hn : N = 4*k-6) (h : Detects q k j) :
    ((A q = 1 ∧ C q = 2*k-4) ∨ (A q = 2*k-4 ∧ C q = 1)) ∧
    ((B q = 1 ∧ D q = 2*k-4) ∨ (B q = 2*k-4 ∧ D q = 1)) := by
  obtain ⟨ha,hb,hc,hd⟩ := positive q
  obtain ⟨hx,hy⟩ := opposite q h hj
  have len : A q + C q + (B q + D q) = N := by
    have := q.ab
    have := q.bc
    have := q.cd
    have := q.bound
    unfold A B C D
    omega
  let z := 2*k-4
  have sx : A q + C q = z+1 := by unfold z; omega
  have sy : B q + D q = z+1 := by unfold z; omega
  let m := max (A q * C q) (B q * D q)
  have hac : A q * C q ≤ m := le_max_left _ _
  have hbd : B q * D q ≤ m := le_max_right _ _
  have le : m ≤ z := by
    obtain ⟨hh,hv,both⟩ := gaps q
    rw [sx,sy] at both
    have hit : 2*(k+1)*m < q.cross potential + j := (criterion q).mp h
    rw [show 2*(k+1) = z+6 by unfold z; omega,
        show (z+6)*m = (z+2)*m+4*m by ring] at hit
    by_contra! too
    have big := Nat.mul_le_mul_left (z+2) (show z+1 ≤ m from too)
    rw [show (z+2)*(z+1) = (z+1)*(z+1)+(z+1) by ring] at big
    have : j ≤ z := by unfold z; omega
    omega
  exact ⟨ends ha hc sx (hac.trans le), ends hb hd sy (hbd.trans le)⟩

/-- The candidate and even its list of widths may be chosen after placement.
P can retain any conditions independent of the placement. -/
theorem adaptive {α : Type*} {ι : α → Type*} (P : α → Prop)
    (U V : (a : α) → ι a → ℕ) (hj : j ≤ 2*k) :
    (∀ {n : ℕ} (p : Quad n), ∃ a, P a ∧ ∀ i, Pass p k j (U a i) (V a i)) ↔
      ∃ a, P a ∧ ∀ i, U a i + V a i ≤ k := by
  constructor
  · intro h
    obtain ⟨p,hp⟩ := attain k j
    obtain ⟨a,ha,good⟩ := h p
    exact ⟨a,ha,fun i => hp _ _ (good i)⟩
  · rintro ⟨a,ha,good⟩ _ p
    exact ⟨a,ha,fun i => legal p hj (good i)⟩

/-- Unlike the unchanged-load comparison in load_iff, an absolute ceiling
permits an illegal update precisely when every touched site has spare capacity. -/
theorem overspend (core : ℕ → ℕ) (cap : ℕ) (hc : ∀ i, core i ≤ cap) :
    (∃ u v : ℕ, k < u+v ∧ ∀ i, core i +
        (u*q.horiz (inc i) + v*q.vert (inc i)) ≤ cap) ↔
      ∀ i, touches q i → core i + k < cap := by
  constructor
  · rintro ⟨u,v,big,good⟩ i hi
    have := (ceiling_iff q core cap hc).mp good i hi
    omega
  · intro h
    refine ⟨k+1,0,by omega,(ceiling_iff q core cap hc).mpr ?_⟩
    intro i hi
    have := h i hi
    omega

end PrimeOrb.PatchGap.Minimum

#print axioms PrimeOrb.PatchGap.Minimum.criterion
#print axioms PrimeOrb.PatchGap.Minimum.opposite
#print axioms PrimeOrb.PatchGap.Minimum.square
#print axioms PrimeOrb.PatchGap.Minimum.full_drop
#print axioms PrimeOrb.PatchGap.Minimum.least
#print axioms PrimeOrb.PatchGap.Minimum.nonincrease
#print axioms PrimeOrb.PatchGap.Minimum.shape
#print axioms PrimeOrb.PatchGap.Minimum.adaptive
#print axioms PrimeOrb.PatchGap.Minimum.overspend
