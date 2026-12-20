import HelixOmit

/-! A fixed schedule at height 4 times a power of 3. There is no charge
for choosing the schedule and no dependence on the observed counts. -/
noncomputable section
namespace FieldTarget.CylinderThesis.Ellipse.Corners.Census
open Crossing
variable {d : ℕ}

def determines (ps : List ℕ) (N : ℕ) {ι : Type} (q : ι → Fin ps.length → ℕ) : Prop :=
  ∀ g ∈ grids ps N, ∀ h ∈ grids ps N, (∀ i, g (q i) = h (q i)) → g = h

theorem fixed_visits {ps : List ℕ} (hi : independent ps) (k : ℕ) :
    determines ps (2*3^k) visit := by
  have hn : 0 < 2*3^k := by positivity
  intro g hg h hh hs
  rw [grids_image hi hn] at hg hh
  obtain ⟨r,hr,rfl⟩ := hg
  obtain ⟨s,ht,rfl⟩ := hh
  obtain ⟨a,e,_,ha,ma,rfl⟩ := from_mark hi hn hr
  obtain ⟨b,f,_,hb,mb,rfl⟩ := from_mark hi hn ht
  simp only [draw_eq hi ha e ma,draw_eq hi hb f mb] at hs
  have h₁ : mass a ≠ 0 := by
    have hm : height e * mass a = 2*((2*3^k:ℕ):ℤ) := (grid hi ha e).2.symm.trans ma
    exact right_ne_zero_of_mul (show height e * mass a ≠ 0 by rw [hm]; positivity)
  have h₂ (j : Option (Fin ps.length)) :
      height (fun i => e i + visit j i) * mass a =
      height (fun i => f i + visit j i) * mass b := by
    rw [← (after hi ha e (visit j)).2,← (after hi hb f (visit j)).2]
    exact (same_channels (hs j)).1
  obtain ⟨rfl,_⟩ := recover_heights h₁ e f h₂
  obtain ⟨u,v,hv,_⟩ := hr
  have hd : weight (liftExp e) ∣ 2*3^k :=
    ⟨u*v,by rw [← hv,mul_assoc]; rfl⟩
  obtain ⟨j,hj⟩ := visit_live hd
  have h₃ := (same_channels (hs j)).2
  rw [(after hi ha e _).1,(after hi hb e _).1] at h₃
  exact congrArg (draw _) (Prod.ext rfl (mul_left_cancel₀ hj h₃))

theorem fixed_heights {ps : List ℕ} (hi : independent ps) (k : ℕ) {x y : ℤ}
    (hx : 0 < x) (hy : 0 < y) (mx : mass x = 4*3^k) (my : mass y = 4*3^k)
    (hs : ∀ j : Option (Fin ps.length), observe ps x (visit j) = observe ps y (visit j)) :
    observe ps x = observe ps y := by
  have he : 4*(3:ℤ)^k = 2*((2*3^k:ℕ):ℤ) := by push_cast;ring
  exact fixed_visits hi k _ ⟨x,hx,mx.trans he,rfl⟩ _ ⟨y,hy,my.trans he,rfl⟩ hs

#print axioms fixed_visits
#print axioms fixed_heights
end FieldTarget.CylinderThesis.Ellipse.Corners.Census
