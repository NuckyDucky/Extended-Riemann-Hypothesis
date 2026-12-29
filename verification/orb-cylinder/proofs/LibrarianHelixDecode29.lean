import LibrarianHelixEstimate29
import LibrarianHelixExact29
import HelixColorBound

noncomputable section
namespace FieldTarget.CylinderThesis.Ellipse.Corners.Census.Forward
open Finset ArithmeticFunction
variable {d m : ℕ} {ps : List ℕ}

theorem color_error {a u V L B C : ℤ}
    (ha : 0 < a) (ha' : a ≤ 12) (hu : |u| ≤ 24)
    (hl : 0 ≤ L) (hb : 512*L ≤ B)
    (he : |V*L-B*(L+C)| * 512 ≤ 7*B) :
    |(a*V+u)*L-B*(a*(L+C))| * 512 ≤ 108*B := by
  rw [show (a*V+u)*L-B*(a*(L+C)) = a*(V*L-B*(L+C))+u*L by ring]
  have h := abs_add_le (a*(V*L-B*(L+C))) (u*L)
  rw [abs_mul,abs_mul u,abs_of_pos ha,abs_of_nonneg hl] at h
  linarith only [h,he,mul_le_mul_of_nonneg_right ha' (abs_nonneg (V*L-B*(L+C))),
    mul_le_mul_of_nonneg_right hu hl,hb]

theorem rounded_unique {T B U V : ℤ} (hb : 0 < B)
    (hu : |T-B*U| * 512 ≤ 108*B) (hv : |T-B*V| * 512 ≤ 108*B) : U = V := by
  have h₁ := le_abs_self (T-B*U)
  have h₂ := neg_le_abs (T-B*U)
  have h₃ := le_abs_self (T-B*V)
  have h₄ := neg_le_abs (T-B*V)
  rcases lt_trichotomy U V with h|h|h
  · linarith [mul_le_mul_of_nonneg_left (show U+1 ≤ V by omega) hb.le]
  · exact h
  · linarith [mul_le_mul_of_nonneg_left (show V+1 ≤ U by omega) hb.le]

theorem code_small {x : Point d} (p : Profile x) (m : ℕ) :
    12*(p.code : ℤ) < (scaleNum d m : ℤ) := by
  have h : p.code ≤ 6*W d := by
    have hi := pad_bounds p.i
    have hj := pad_bounds p.j
    unfold Profile.code
    rcases p.hs with h|h|h|h|h <;> rw [h.1,h.2] <;> omega
  have hw := W_pos d
  have hr : 72 < radius d m := by
    unfold radius
    nlinarith [Nat.mul_le_mul_left (4096*(m+1)) (show 1 ≤ W d from hw)]
  have ht : 12*p.code < scaleNum d m := by
    unfold scaleNum
    have := Nat.mul_lt_mul_of_pos_left hr hw
    omega
  exact_mod_cast ht

theorem split_code {a b L C D : ℤ} (ha : 0 < a) (ha' : a ≤ 12)
    (hb : 0 < b) (hb' : b ≤ 12)
    (hc : 0 ≤ C) (hd : 0 ≤ D) (hc' : 12*C < L) (hd' : 12*D < L)
    (he : a*(L+C) = b*(L+D)) : C = D := by
  have hl : 0 ≤ L := by omega
  rcases lt_trichotomy a b with h|h|h
  · linarith [mul_le_mul_of_nonneg_right (show a+1 ≤ b by omega) hl,
      mul_le_mul_of_nonneg_right ha' hc,mul_nonneg hb.le hd]
  · subst b
    exact add_left_cancel (mul_left_cancel₀ ha.ne' he)
  · linarith [mul_le_mul_of_nonneg_right (show b+1 ≤ a by omega) hl,
      mul_le_mul_of_nonneg_right hb' hd,mul_nonneg ha.le hc]

theorem trace_code (hi : independent ps) (hd : 2 ≤ ps.length)
    {j : Point ps.length} (hj : Within (origin ps.length m) j m)
    {f : Trace ps.length} (hf : f ∈ allTraces ps 6)
    {x : Point ps.length} {a u : ℤ} (hm : model 6 x a u f) :
    ∃ (p : Profile x) (b : ℤ), 0 < b ∧ b ≤ 12 ∧
      |3*f j*scaleNum ps.length m -
        (baseline j : ℤ)*(b*((scaleNum ps.length m : ℤ)+p.code))| * 512 ≤
          108*(baseline j : ℤ) := by
  obtain ⟨y,b,v,hg,hv⟩ := bounded_trace hi (by decide : 0 < 6) hf
  have eq := (phase_information (by decide : 0 < 6) hm hg (e := 0) rfl).1
  subst y
  obtain ⟨p⟩ := profile_exists hd hm.1
  have hp : 1 ≤ (weight x : ℤ) := by
    have := Nat.pos_of_dvd_of_pos hm.1 (by decide : 0 < 6)
    omega
  have h₁ := hg.2.1
  have h₂ := hg.2.2.1
  have hb : b ≤ 12 := by
    have hb' := le_mul_of_one_le_right h₁.le hp
    norm_num at h₂
    exact hb'.trans h₂.le
  have hv' : |v| ≤ 24 := by
    norm_num at hv
    exact (le_mul_of_one_le_right (abs_nonneg v) hp).trans hv
  have hc : |chi (weight (x+j))*v| ≤ 24 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg v) (chi_bound _)).trans hv'
  obtain ⟨he,hl⟩ := profile_estimate p hj
  refine ⟨p,b,h₁,hb,?_⟩
  rw [hg.2.2.2 j,level]
  exact color_error h₁ hb hc (by positivity) hl he

theorem robust_six (hi : independent ps) (hd : 2 ≤ ps.length) (m : ℕ) :
    Robust ps 6 m (origin ps.length m) := by
  intro j hj f hf g hg he x y a b u v hx hy
  obtain ⟨p,A,ha,ha',hp⟩ := trace_code hi hd hj hf hx
  obtain ⟨q,B,hb,hb',hq⟩ := trace_code hi hd hj hg hy
  rw [he] at hp
  have h := rounded_unique (by exact_mod_cast baseline_pos j : 0 < (baseline j : ℤ)) hp hq
  have hc := split_code ha ha' hb hb' (Int.natCast_nonneg p.code) (Int.natCast_nonneg q.code)
    (code_small p m) (code_small q m) h
  exact code_unique p q (by exact_mod_cast hc)

theorem six_bounded_exact (hi : independent ps) (hd : 2 ≤ ps.length) (m e s : ℕ) :
    (∃ π : Policy ps.length, π [] = origin ps.length m ∧
        (∀ i, π [] i ≤ 262144*(m+1)*ps.length^2) ∧ ForwardOnly π ∧
        Recovers (allTraces ps 6) π m e s) ↔ 2*e+s+2 ≤ m := by
  constructor
  · rintro ⟨π,_,_,hπ,hr⟩
    exact (six_exact hi hd m e s).mp ⟨π,hπ,hr⟩
  intro hm
  obtain ⟨π,ho,hπ,hr⟩ := recover_from_box hi (by decide : 0 < 6) (robust_six hi hd m) hm
  exact ⟨π,ho,by rw [ho]; exact origin_bound hd m,hπ,hr⟩

#print axioms color_error
#print axioms rounded_unique
#print axioms code_small
#print axioms split_code
#print axioms trace_code
#print axioms robust_six
#print axioms six_bounded_exact
end FieldTarget.CylinderThesis.Ellipse.Corners.Census.Forward
end
