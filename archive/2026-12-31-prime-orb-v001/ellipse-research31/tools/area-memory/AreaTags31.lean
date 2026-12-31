import AreaMemory31

noncomputable section
namespace E31.PairedArea
open S3Windows FieldTarget.CylinderThesis.Ellipse FieldTarget.CylinderThesis.Ellipse.Product

theorem sixth_classes {p : ℕ} (hp : p.Prime) (h : p ≠ 23) :
    M (-1) (p^6) 1 = 4*Real.log p ∧
    det (-1) (p^6) = -16*(Real.log p)^2 ∧
    M (-1) (p^6) 2 =
      (if coeff true p = 0 then 40 else if coeff true p = -1 then 52 else 64) *
        (Real.log p)^2 := by
  refine ⟨by rw [sixth_first (-1) hp h]; ring, by rw [sixth_det (-1) hp h]; ring, ?_⟩
  obtain ⟨g,hg⟩ := regular hp h
  rw [sixth_memory hp h, tilt_read (-1/2) (by norm_num) (by norm_num),
    prime_lam false hp, prime_lam true hp, (first_regular hp hg).1, (first_regular hp hg).2]
  rcases joint_values g with ⟨he,hm⟩|⟨he,hm⟩|⟨he,hm⟩ <;>
    norm_num [he,hm] <;> ring

theorem sixth_decode {p : ℕ} (hp : p.Prime) (h : p ≠ 23) :
    Real.sqrt (negArea (-1/2) p) =
      (M (-1) (p^6) 2 - 40*(Real.log p)^2) / (8*Real.log p) := by
  have hl : 0 < Real.log (p:ℝ) := Real.log_pos (by exact_mod_cast hp.one_lt)
  rw [sixth_memory hp h, eq_div_iff (by positivity)]
  ring

end E31.PairedArea

#print axioms E31.PairedArea.sixth_classes
#print axioms E31.PairedArea.sixth_decode
