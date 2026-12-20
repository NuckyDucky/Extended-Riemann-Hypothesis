import HelixShade

/-! Move the first coordinate into the residual. This exchanges a fixed
nonzero magnitude on a larger grid for all readings of the same sign on
a smaller grid. -/
noncomputable section
namespace FieldTarget.CylinderThesis.Ellipse.Corners.Census
variable {d b T : ℕ} {e : ℤ}

def tone (e z : ℤ) : Prop := 0 < z * e

def foldAxis (e : ℤ) (r : Mark (d+1)) : Mark d :=
  (Fin.tail r.1,2*(r.1 0:ℤ)*e)

theorem tone_iff (he : e = 1 ∨ e = -1) {a c : ℕ} (ha : 0 < a) :
    tone e (2*(a:ℤ)*chi c) ↔ chi c = e := by
  unfold tone chi
  rcases he with rfl | rfl <;> split_ifs <;> simp <;> omega

theorem band_data (he : e = 1 ∨ e = -1) {r : Mark (d+1)} (hb : 0 < b)
    (hr : r ∈ subsetMarks (d+1) (b*T) (· = 2*(b:ℤ)*e)) :
    ∃ c : ℕ, weight r.1 * c = T ∧ chi c = e := by
  obtain ⟨⟨a,c,h,hc⟩,hz⟩ := hr
  have hval : 2*(a:ℤ)*chi c = 2*(b:ℤ)*e := hc.symm.trans hz
  have hab : a = b ∧ chi c = e := by
    unfold chi at *
    rcases he with rfl | rfl <;> split_ifs at * <;> simp_all <;> omega
  refine ⟨c,?_,hab.2⟩
  apply Nat.eq_of_mul_eq_mul_left hb
  rw [← hab.1,← mul_assoc,mul_comm a,h,hab.1]

theorem fold_inj (he : e = 1 ∨ e = -1) :
    Set.InjOn (foldAxis e) (subsetMarks (d+1) (b*T) (· = 2*(b:ℤ)*e)) := by
  intro r hr s hs h
  have ht : Fin.tail r.1 = Fin.tail s.1 := congrArg Prod.fst h
  have hp : 2*(r.1 0:ℤ)*e = 2*(s.1 0:ℤ)*e := congrArg Prod.snd h
  have hz : r.1 0 = s.1 0 := by
    rcases he with rfl | rfl <;> simp at hp <;> omega
  exact Prod.ext (by rw [← Fin.cons_self_tail r.1,← Fin.cons_self_tail s.1,hz,ht]) (hr.2.trans hs.2.symm)

theorem fold_image (he : e = 1 ∨ e = -1) (hb : 0 < b) (ht : 0 < T) :
    foldAxis e '' subsetMarks (d+1) (b*T) (· = 2*(b:ℤ)*e) = subsetMarks d T (tone e) := by
  ext q
  constructor
  · rintro ⟨r,hr,rfl⟩
    obtain ⟨c,hc,h⟩ := band_data he hb hr
    have hp := (size_of_mark (by positivity : 0 < b*T) hr.1 0).1
    have hw : weight r.1 = weight (Fin.tail r.1) * r.1 0 := by
      rw [weight,Fin.prod_univ_succ,mul_comm]
      rfl
    refine ⟨⟨r.1 0,c,by rw [hw] at hc;exact hc,by rw [h];rfl⟩,?_⟩
    change tone e (2*(r.1 0:ℤ)*e)
    rcases he with rfl | rfl <;> simp [tone,hp]
  · rintro ⟨⟨a,c,h,hq⟩,hz⟩
    have ha : 0 < a := Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_right
      (show 0 < weight q.1 * a * c from h.symm ▸ ht))
    rw [hq,tone_iff he ha] at hz
    refine ⟨(Fin.cons a q.1,2*(b:ℤ)*e),⟨⟨b,c,?_,by simp [hz]⟩,rfl⟩,?_⟩
    · have hw : weight (Fin.cons a q.1) = a * weight q.1 := by
        simp [weight,Fin.prod_univ_succ]
      change weight (Fin.cons a q.1) * b * c = b*T
      rw [hw,← h]
      ring
    · rw [hz] at hq
      simp [foldAxis,Prod.ext_iff,hq]

#print axioms band_data
#print axioms fold_inj
#print axioms fold_image
end FieldTarget.CylinderThesis.Ellipse.Corners.Census
