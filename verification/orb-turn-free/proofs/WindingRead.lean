import WindingMin
noncomputable section
namespace OrbWinding
open OrbCarry OrbSplit OrbAudit.Torus

/-- No hypothesis on the other two planes. -/
theorem read_shell {p : ℕ} [Fact p.Prime] (ho : Odd p)
    (a b : ℤ) (hp : (p:ℤ)=OrbWinding.B a b) (w : V ℤ) (i : Fin 3)
    (hs : H2 (w i) = 2*(p:ℤ)) :
    let r := read (delta p : ZMod p) (fun j k => (w j k : ZMod p))
    r.1 i = 0 ∧ r.2 i ≠ 0 ∧
    ∀ d : ZMod p, 4*(w i 0:ZMod p)+(3-d)*w i 1=0 ↔ d=delta p := by
  have he : Q (w i 0) (w i 1) = 2*(p:ℤ) := hs
  have hpos : 0 < (p:ℤ) := by exact_mod_cast (Fact.out : p.Prime).pos
  obtain ⟨ha,hb,_⟩ := shells ho a b hp (w i 0) (w i 1)
    (by rw [he]; exact dvd_mul_left _ _) (by omega) he.le
  have hz := hb.mpr he
  have hn : ¬ line p (delta p) (w i 0) (w i 1) := fun h => by have := ha.mp h; omega
  unfold line at hz hn
  rw [← sub_eq_add_neg] at hz
  refine ⟨hz,hn,?_⟩
  have hv : (w i 1:ZMod p) ≠ 0 := by
    intro h
    apply hn
    simpa only [h, mul_zero, add_zero] using hz
  intro d
  constructor
  · intro h
    apply mul_right_cancel₀ hv
    linear_combination hz - h
  · rintro rfl
    exact hz

#print axioms read_shell
end OrbWinding
