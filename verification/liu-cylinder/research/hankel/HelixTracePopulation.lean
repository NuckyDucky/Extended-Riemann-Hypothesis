import HelixTraceTally

/-! Closed counts and the 225 distinct traces at height 220. -/
noncomputable section
namespace FieldTarget.CylinderThesis.Ellipse.Corners.Census
open Finset ArithmeticFunction
variable {N d m t : ℕ}


variable {ps : List ℕ}

/-- At odd reduced height even the ellipse label can be recovered. -/
theorem trace_odd (hi : independent ps) (k : ℕ) (hm : 0 < m) (h3 : ¬3 ∣ m) (h2 : ¬2 ∣ m) :
    ((traces ps.length k m).ncard : ℤ) = 2 * floorCount (ps.length+2) m := by
  have h := label_tally ps.length hm
  rw [label_tally_odd _ h2,add_zero] at h
  rw [trace_tally hi k hm h3,h,Nat.cast_mul,Nat.cast_ofNat,(assignment_count _ hm).2]

/-- At even reduced height each shared trace removes one label. -/
theorem trace_even (hi : independent ps) (k : ℕ) (hm : 0 < m) (h3 : ¬3 ∣ m) :
    ((traces ps.length k (2*m)).ncard : ℤ) =
      2 * floorCount (ps.length+2) (2*m) - floorCount (ps.length+2) m := by
  have hp : 0 < 2*m := by positivity
  have h := label_tally ps.length hp
  rw [label_tally_even] at h
  rw [trace_tally hi k hp (twice_coprime h3),← (assignment_count _ hm).2,
    ← (assignment_count _ hp).2,eq_sub_iff_add_eq]
  exact_mod_cast h

theorem trace_step (q : ℕ) {p a : ℕ} (hp : p.Prime) (h : p.Coprime a) :
    floorCount (q+1) (p*a) = ((q+1 : ℕ) : ℤ) * floorCount (q+1) a := by
  have hm (r : ℕ) : ((zeta : ArithmeticFunction ℤ)^r).IsMultiplicative := by
    induction r with
    | zero => rw [pow_zero];exact isMultiplicative_one
    | succ r ih => rw [pow_succ];exact ih.mul isMultiplicative_zeta.natCast
  have hf := (hm (q+1)).map_mul_of_coprime h
  have he := floor_prime hp q 1
  rw [pow_one] at he
  rw [floor_zeta,floor_zeta,floor_zeta,he] at hf
  simpa [bin,add_comm 1,Nat.choose_succ_self_right] using hf

theorem axes_2_3_29 : independent [2,3,29] := by
  have h : Prime (29:ℤ) := Nat.prime_iff_prime_int.mp (by decide : Nat.Prime 29)
  have hb : Balance 29 := other_balance (x:=2) (y:=-3) h (by decide) (by decide) (by decide)
  exact ⟨by decide,two_balance,by decide,by decide,three_balance,by decide,
    by decide,hb,by decide,trivial⟩

/-- The three-axis example persists at every height 220 times a power of three. -/
theorem trace_220 (k : ℕ) :
    (assignments 5 110).ncard = 125 ∧ (commonLabels 3 110).ncard = 25 ∧
      (traces 3 k 110).ncard = 225 := by
  have hf : floorCount 5 55 = 25 := by
    rw [show 55 = 5*11 by decide,
      trace_step 4 (by decide : Nat.Prime 5) (by decide)]
    have hy := floor_prime (by decide : Nat.Prime 11) 4 1
    rw [pow_one] at hy
    rw [hy]
    decide
  have ha : floorCount 5 110 = 125 := by
    rw [show 110 = 2*55 by decide,trace_step 4 Nat.prime_two (by decide),hf]
    decide
  have a := (assignment_count 5 (by decide : 0 < 110)).2
  have b := (assignment_count 5 (by decide : 0 < 55)).2
  have c := trace_even axes_2_3_29 k (by decide : 0 < 55) (by decide)
  change ((traces 3 k 110).ncard : ℤ) = 2 * floorCount 5 110 - floorCount 5 55 at c
  rw [ha] at a
  rw [hf] at b
  rw [ha,hf] at c
  have he : (commonLabels 3 110).ncard = (assignments 5 55).ncard := label_tally_even 3 55
  omega

#print axioms trace_odd
#print axioms trace_even
#print axioms trace_step
#print axioms axes_2_3_29
#print axioms trace_220
end FieldTarget.CylinderThesis.Ellipse.Corners.Census
