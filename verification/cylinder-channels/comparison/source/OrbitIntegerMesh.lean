import GlobalSquareMesh

/-!
# Ordinary integer nodes for samples above the mesh

The construction adapts SquareSeparation and GlobalSquareMesh. Once all
samples exceed the node bound, Euclid's lemma replaces parity of valuations.
The ratio estimate then loses only one power of the node bound. The prime
on the side carrying the period factor cannot divide the opposite node.
-/

namespace FieldTarget.OrbitIntegerMesh

open Real GlobalSquareMesh
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Round

theorem distinct {q a d : ℕ} {p r : Nat.Primes} (n : ℕ)
    (ha : 0 < a) (hp : a < p.val) (hne : p ≠ r) :
    p.val * d * q^n ≠ r.val * a := by
  intro he
  have hd : p.val ∣ r.val * a := by
    rw [← he, mul_assoc]
    exact dvd_mul_right _ _
  rcases p.prop.dvd_mul.mp hd with h | h
  · exact hne (Nat.Primes.coe_nat_injective ((Nat.prime_dvd_prime_iff_eq p.prop r.prop).mp h))
  · exact hp.not_ge (Nat.le_of_dvd ha h)

private theorem ordered {q : ℕ} {b U A c : ℝ} {p r : Nat.Primes} {a d : ℕ} {k l : ℤ}
    (hq : 2 ≤ q) (hb : 1 ≤ b) (hU : 0 < U) (hA : 0 < A)
    (hp : A < (p.val : ℝ)) (hpU : (p.val : ℝ) ≤ U) (hrU : (r.val : ℝ) ≤ U)
    (ha : 0 < a) (hd : 0 < d) (haA : (a : ℝ) ≤ A) (hdA : (d : ℝ) ≤ A)
    (hk : -log b ≤ (k : ℝ) * log q) (hl : (l : ℝ) * log q ≤ log b)
    (hne : p ≠ r) (hkl : k ≤ l) :
    1 / (U * A * b^2) ≤
      |(log p.val - ((log a - log c) + k * log q)) -
       (log r.val - ((log d - log c) + l * log q))| := by
  let n := (l - k).toNat
  have hn : (n : ℤ) = l - k := Int.toNat_of_nonneg (sub_nonneg.mpr hkl)
  have hn' := congrArg (fun z : ℤ => (z : ℝ)) hn
  push_cast at hn'
  have hq0 : 0 < q := by omega
  have hb0 : 0 < b := zero_lt_one.trans_le hb
  have hpow : (q : ℝ)^n ≤ b^2 := by
    rw [← log_le_log_iff (by positivity) (by positivity), log_pow, log_pow, hn']
    push_cast
    linarith only [hk, hl]
  have hleft : ((p.val * d * q^n : ℕ) : ℝ) ≤ U * A * b^2 := by
    push_cast
    exact mul_le_mul (mul_le_mul hpU hdA
      (by positivity) hU.le) hpow (by positivity) (mul_pos hU hA).le
  have hright : ((r.val * a : ℕ) : ℝ) ≤ U * A * b^2 := by
    push_cast
    exact (mul_le_mul hrU haA
      (by positivity) hU.le).trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hb))
  have hp0 := p.property.pos
  have hr0 := r.property.pos
  have h := SquareSeparation.integer_gap (Nat.mul_pos (Nat.mul_pos hp0 hd) (pow_pos hq0 n))
    (Nat.mul_pos hr0 ha) hleft hright (distinct n ha (by exact_mod_cast haA.trans_lt hp) hne)
  push_cast at h
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity), log_pow, hn'] at h
  refine h.trans_eq (congrArg abs ?_)
  ring

/-- Uniform separation for different labels, including distinct window periods. -/
theorem separated {q : ℕ} {b U A c : ℝ} {p r : Nat.Primes} {a d : ℕ} {k l : ℤ}
    (hq : 2 ≤ q) (hb : 1 ≤ b) (hU : 0 < U) (hA : 0 < A) (_hc : 0 < c)
    (hp : A < (p.val : ℝ)) (hr : A < (r.val : ℝ)) (hpU : (p.val : ℝ) ≤ U) (hrU : (r.val : ℝ) ≤ U)
    (ha : 0 < a) (hd : 0 < d) (haA : (a : ℝ) ≤ A) (hdA : (d : ℝ) ≤ A)
    (hk : |(k : ℝ) * log q| ≤ log b) (hl : |(l : ℝ) * log q| ≤ log b)
    (hne : p ≠ r) :
    1 / (U * A * b^2) ≤
      |(log p.val - ((log a - log c) + k * log q)) -
       (log r.val - ((log d - log c) + l * log q))| := by
  rcases le_total k l with hkl | hlk
  · exact ordered hq hb hU hA hp hpU hrU ha hd haA hdA
      (abs_le.mp hk).1 (abs_le.mp hl).2 hne hkl
  · rw [abs_sub_comm]
    exact ordered hq hb hU hA hr hrU hpU hd ha hdA haA
      (abs_le.mp hl).1 (abs_le.mp hk).2 hne.symm hlk

private noncomputable def node (C x : ℝ) : ℕ := ⌈C * exp x⌉₊

private theorem node_info {C x : ℝ} (hc : 0 < C) (hx : 0 ≤ x) :
    0 < node C x ∧ x ≤ (log (node C x) - log C) ∧
    (log (node C x) - log C) ≤ x + 1/C := by
  let y := C * exp x
  have hy : 0 < y := by unfold y; positivity
  have hc' : C ≤ y := by
    exact le_mul_of_one_le_right hc.le (Real.one_le_exp_iff.mpr (by positivity))
  have hl : y ≤ (node C x : ℝ) := Nat.le_ceil _
  have hu : (node C x : ℝ) < y + 1 := Nat.ceil_lt_add_one hy.le
  have ha := hy.trans_le hl
  have hlog : log y = log C + x := by unfold y; rw [log_mul hc.ne' (exp_pos _).ne', log_exp]
  have hratio := Real.log_le_sub_one_of_pos (div_pos ha hy)
  rw [Real.log_div ha.ne' hy.ne'] at hratio
  have h2 : (node C x : ℝ)/y ≤ 1 + 1/C := by
    apply le_trans (div_le_div_of_nonneg_right hu.le hy.le)
    rw [add_div, div_self hy.ne']
    exact add_le_add_right (one_div_le_one_div_of_le hc hc') _
  exact ⟨by exact_mod_cast ha, by linarith [log_le_log hy hl], by linarith⟩

theorem make {q : ℕ} {b U δ : ℝ} {N : ℕ} (hq : 2 ≤ q) (hb : 1 ≤ b)
    (hn : 0 < (N : ℝ)) (hu : 0 < U)
    (gap : 2*δ < 1 / (U * ((9:ℝ)*N*q) * b^2)) :
    ∃ g : Mesh (Real.log q) N, ∀ (P : Finset Nat.Primes) (X : ℝ),
    (∀ p ∈ P, (9:ℝ)*N*q < (p.val:ℝ) ∧ (p.val:ℝ) ≤ U) →
    Unique g P (fun p => Real.log p.val - Real.log X) (Real.log b) δ := by
  have hN : 0 < N := by exact_mod_cast hn
  have hn1 : 1 ≤ (N:ℝ) := by exact_mod_cast hN
  have hq2 : 2 ≤ (q : ℝ) := by exact_mod_cast hq
  have hq0 : 0 < (q : ℝ) := by linarith
  have hlog : 1/2 ≤ log q := by
    have h2 := one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)
    exact le_trans (by norm_num at h2; linarith : (1:ℝ)/2 ≤ log 2) (log_le_log (by norm_num) hq2)
  have hb0 : 0 < log q := by linarith
  let d := log q / N
  let C := 8 * (N:ℝ)
  have hc : 0 < C := by unfold C; positivity
  have hd : 0 < d := by unfold d; positivity
  have hdel : 1/C ≤ d/2 := by unfold C d; field_simp; linarith
  let a (i : ℕ) := node C (i*d)
  let cut (i : ℕ) : ℝ := if i < N then (log (a i) - log C) else log q
  have pos (i : ℕ) : 0 < a i := (node_info hc (by positivity : 0 ≤ (i:ℝ)*d)).1
  have near (i : ℕ) (hi : i ≤ N) : i*d ≤ cut i ∧ cut i ≤ i*d+d/2 := by
    rcases hi.lt_or_eq with hi | hi
    · simp only [cut, ite_eq_left hi]
      obtain ⟨_,hl,h⟩ := node_info hc (by positivity : 0 ≤ (i:ℝ)*d)
      exact ⟨hl,h.trans (by linarith)⟩
    · subst i
      simp only [cut, lt_self_iff_false, ite_false]
      rw [show (N:ℝ)*d = log q by unfold d; field_simp]
      exact ⟨le_rfl,le_add_of_nonneg_right (by positivity)⟩
  have width (i : Fin N) : cut (i.val+1) - cut i.val ∈ Set.Icc (d/2) (2*d) := by
    have x := near i i.isLt.le
    have y := near (i.val+1) i.isLt
    push_cast at y
    constructor <;> linarith
  have mon : Monotone cut := by
    apply monotone_nat_of_le_succ
    intro n
    by_cases h : n < N
    · have hh := (width ⟨n,h⟩).1
      exact sub_nonneg.mp ((by positivity : 0 ≤ d/2).trans hh)
    · simp [cut,h,show ¬ n+1 < N by omega]
  have hz : cut 0 = 0 := by
    have hC : ⌈C⌉₊ = 8*N := by
      rw [show C = ((8*N : ℕ):ℝ) by unfold C; push_cast; rfl, Nat.ceil_natCast]
    simp [cut,hN,a,node,hC,C]
  let g : Mesh (log q) N := ⟨hb0,hN,cut,hz,by simp [cut],mon,width⟩
  have upper (i : Fin N) : (a i.val:ℝ) ≤ (9:ℝ)*N*q := by
    have hix : (i.val:ℝ)*d ≤ log q := (mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr i.isLt.le) hd.le).trans_eq (by unfold d; field_simp)
    have hex : exp (i.val*d) ≤ q := by
      rw [← Real.le_log_iff_exp_le hq0]
      linarith
    have hva := Nat.ceil_lt_add_one (mul_nonneg hc.le (exp_pos (i.val*d)).le)
    change (a i.val:ℝ) < _ at hva
    have huq : 1 ≤ (N:ℝ)*q := one_le_mul_of_one_le_of_one_le hn1 (by linarith)
    have hm := mul_le_mul_of_nonneg_left hex hc.le
    unfold C at hm hva
    linarith only [hm,hva,huq]
  refine ⟨g,?_⟩
  intro P X h t p hp r hr' i j k l hk hl hi hj
  by_contra hne
  have sep := separated hq hb hu (by positivity : 0 < (9:ℝ)*N*q) hc
    (h p hp).1 (h r hr').1 (h p hp).2 (h r hr').2 (pos i.val) (pos j.val)
    (upper i) (upper j) hk hl hne
  have left (u : Fin N) (m : ℤ) :
      g.left u m = (log (a u.val)-log C) + m*log q := by
    simp [Mesh.left,g,cut,u.isLt]
  rw [left] at hi hj
  exact (gap.trans_le sep).not_ge (abs_le.mpr (by
    rw [abs_le] at hi hj
    constructor <;> linarith only [hi,hj]))

end FieldTarget.OrbitIntegerMesh

#print axioms FieldTarget.OrbitIntegerMesh.distinct
#print axioms FieldTarget.OrbitIntegerMesh.separated
#print axioms FieldTarget.OrbitIntegerMesh.make
