import LiuAverageAngularSieve
import Mathlib.NumberTheory.SumTwoSquares

noncomputable section
namespace FieldTarget.LiuAverage.Angular
open Finset

abbrev Point := ℕ × ℕ

def N (z : Point) := z.1^2 + z.2^2

def U (z : Point) := (z.1^2 - z.2^2)^2

def annulus (X : ℕ) := ((range (2*X+1)) ×ˢ range (2*X+1)).filter
  (fun z => z.2 ≤ z.1 ∧ X < N z ∧ N z ≤ 2*X)

theorem mem_annulus {X : ℕ} {z : Point} :
    z ∈ annulus X ↔ z.2 ≤ z.1 ∧ X < N z ∧ N z ≤ 2*X := by
  simp only [annulus,mem_filter,mem_product,mem_range]
  refine ⟨And.right, fun h => ⟨?_,h⟩⟩
  unfold N at h
  constructor <;> nlinarith [Nat.zero_le z.1,Nat.zero_le z.2]

private theorem sector_le {a b c d p : ℕ} (hp : p.Prime)
    (h₁ : a^2+b^2=p) (h₂ : c^2+d^2=p) (hd : d ≤ c) : a ≤ c := by
  by_contra! hc
  have hb : b < d := by nlinarith
  have ht : b*c < a*d :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ hc.le |>.trans_eq (Nat.mul_comm b a))
      (Nat.mul_lt_mul_of_pos_left hb (by omega))
  have hsum : a*d+b*c < p := by
    nlinarith [show d < a by omega, sq_nonneg ((b:ℤ)-c)]
  have he : (a*d-b*c)*(a*d+b*c) = p*(d^2-b^2) := by
    have hbd : b^2 ≤ d^2 := by nlinarith
    rw [Nat.sub_mul,Nat.mul_sub]
    have heq : a*d*(a*d+b*c) + p*b^2 = b*c*(a*d+b*c) + p*d^2 := by
      linear_combination d^2*h₁ - b^2*h₂
    omega
  have hv : p ∣ (a*d-b*c)*(a*d+b*c) := ⟨_,he⟩
  rcases hp.dvd_mul.mp hv with h|h <;> have := Nat.le_of_dvd (by omega) h <;> omega

theorem sector_unique {z w : Point} {p : ℕ} (hp : p.Prime)
    (hz : N z = p) (hw : N w = p) (ha : z.2 ≤ z.1) (hb : w.2 ≤ w.1) : z = w := by
  have he := le_antisymm (sector_le hp hz hw hb) (sector_le hp hw hz ha)
  unfold N at hz hw
  exact Prod.ext he (by nlinarith)

def mask (X : ℕ) (s : Point → Prop) [DecidablePred s] :=
  clean X (∏ z ∈ (annulus X).filter s, N z)

theorem mask_dvd {X p : ℕ} (hp : p.Prime) (s : Point → Prop) [DecidablePred s] :
    p ∣ mask X s ↔ ∃ z ∈ annulus X, s z ∧ N z = p := by
  unfold mask
  rw [selector _ _ (fun _ h => (mem_annulus.mp (mem_filter.mp h).1).2) hp]
  simp only [mem_filter,and_assoc]

theorem mask_at {X p : ℕ} (hp : p.Prime) (s : Point → Prop) [DecidablePred s]
    {z : Point} (hz : z ∈ annulus X) (hn : N z = p) :
    p ∣ mask X s ↔ s z := by
  rw [mask_dvd hp]
  constructor
  · rintro ⟨w,hw,hs,he⟩
    rwa [sector_unique hp hn he (mem_annulus.mp hz).1 (mem_annulus.mp hw).1]
  · exact fun hs => ⟨z,hz,hs,hn⟩

theorem split {X p : ℕ} (hp : p.Prime) (hx : X < p ∧ p ≤ 2*X) (hs : p % 4 ≠ 3) :
    ∃ z ∈ annulus X, N z = p := by
  let _ : Fact (p.Prime) := ⟨hp⟩
  obtain ⟨a,b,h⟩ := Nat.Prime.sq_add_sq hs
  rcases le_total b a with hb|ha
  · refine ⟨(a,b),mem_annulus.mpr ⟨hb,?_⟩,h⟩
    simpa only [N,h] using hx
  · rw [add_comm] at h
    refine ⟨(b,a),mem_annulus.mpr ⟨ha,?_⟩,h⟩
    simpa only [N,h] using hx

theorem inert {X p : ℕ} (hp : p.Prime) (hs : p % 4 = 3)
    (s : Point → Prop) [DecidablePred s] : ¬ p ∣ mask X s := by
  rw [mask_dvd hp]
  rintro ⟨z,_,_,rfl⟩
  have sq4 (a : ℕ) : a^2%4=0 ∨ a^2%4=1 := by
    rw [Nat.pow_mod]
    have hu := Nat.mod_lt a (by decide : 0 < 4)
    interval_cases a % 4 <;> decide
  rw [N, Nat.add_mod] at hs
  rcases sq4 z.1 with h|h <;> rcases sq4 z.2 with g|g <;> simp [h,g] at hs

end FieldTarget.LiuAverage.Angular
end
#print axioms FieldTarget.LiuAverage.Angular.mask_at
#print axioms FieldTarget.LiuAverage.Angular.split
#print axioms FieldTarget.LiuAverage.Angular.inert
