import HelixBarSet

/-! Encode the negative class by the positions of d bars among d+k visits. -/
noncomputable section
namespace FieldTarget.CylinderThesis.Ellipse.Corners.Census
open Finset ArithmeticFunction
variable {N d m t : ℕ}


variable {k : ℕ}

def runLengths (r : Mark d) (i : Fin d) : ℕ := Nat.log 3 (r.1 i)

theorem factors_of_negative {r : Mark d} (hr : r ∈ fixedClass d (3^k) 2) (i : Fin d) :
    3 ^ runLengths r i = r.1 i := by
  obtain ⟨b,hb,_⟩ := hr
  have hh : r.1 i ∣ 3^k := by
    rw [← hb]
    exact dvd_mul_of_dvd_left (dvd_prod_of_mem _ (mem_univ i)) b
  obtain ⟨j,_,he⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 3)).mp hh
  rw [runLengths,he,Nat.log_pow (by decide : 1 < 3)]

theorem sum_runs {r : Mark d} (hr : r ∈ fixedClass d (3^k) 2) :
    ∑ i, runLengths r i ≤ k := by
  have he : 3 ^ (∑ i, runLengths r i) = weight r.1 := by
    rw [← prod_pow_eq_pow_sum,weight]
    exact prod_congr rfl fun i _ => factors_of_negative hr i
  obtain ⟨b,hb,_⟩ := hr
  apply (pow_le_pow_iff_right₀ (by decide : (1:ℕ) < 3)).mp
  rw [he]
  exact Nat.le_of_dvd (by positivity) ⟨b,hb.symm⟩

theorem runs_determine {r s : Mark d} (hr : r ∈ fixedClass d (3^k) 2)
    (hs : s ∈ fixedClass d (3^k) 2) (he : runLengths r = runLengths s) : r = s := by
  have hfst : r.1 = s.1 := by
    funext i
    rw [← factors_of_negative hr i,← factors_of_negative hs i,he]
  obtain ⟨b,hb,hr⟩ := hr
  obtain ⟨c,hc,hs⟩ := hs
  rw [hfst] at hb
  have hp : 0 < weight s.1 := Nat.pos_of_mul_pos_right (show 0 < weight s.1*c by rw [hc];positivity)
  have hbc := Nat.eq_of_mul_eq_mul_left hp (hb.trans hc.symm)
  exact Prod.ext hfst (by rw [hr,hs,hbc])

/-- The d bar positions among d+k slots, starting at position 0. -/
def markBars (k : ℕ) (r : Mark d) : Finset (Fin (d+k)) :=
  if h : ∑ i, runLengths r i ≤ k then barSet (runLengths r) h else ∅

theorem neg_card {r : Mark d} (hr : r ∈ fixedClass d (3^k) 2) : (markBars k r).card = d := by
  rw [markBars,dite_eq_left (sum_runs hr),barSet_card]

theorem neg_inj (d k : ℕ) : Set.InjOn (markBars k) (fixedClass d (3^k) 2) := by
  intro r hr s hs he
  rw [markBars,markBars,dite_eq_left (sum_runs hr),dite_eq_left (sum_runs hs)] at he
  exact runs_determine hr hs (barSet_eq he)

theorem neg_image (d k : ℕ) : markBars k '' fixedClass d (3^k) 2 =
    ↑(powersetCard d (univ : Finset (Fin (d+k)))) := by
  refine Set.eq_of_subset_of_ncard_le ?_ ?_ (finite_toSet _)
  · rintro _ ⟨r,hr,rfl⟩
    exact mem_powersetCard.mpr ⟨subset_univ _,neg_card hr⟩
  · rw [(neg_inj d k).ncard_image,Set.ncard_coe_finset,card_powersetCard,
      card_univ,Fintype.card_fin,class_count _ (by positivity),
      show 3*3^k = 3^(k+1) by rw [pow_succ,mul_comm],quiet_three,lag,bin,add_comm d k]

#print axioms factors_of_negative
#print axioms sum_runs
#print axioms runs_determine
#print axioms neg_card
#print axioms neg_inj
#print axioms neg_image
end FieldTarget.CylinderThesis.Ellipse.Corners.Census
