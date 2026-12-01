import SexticFrobeniusGram
import PrimeWindowDenominator
import SexticThetaWindow
import Mathlib.Algebra.CubicDiscriminant
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! The Frobenius trace test over the prime field and its common window integer. -/

namespace SuperZetaResearch.LiuComparison

private theorem code_map {K F : Type*} [Field K] [Field F] (z : K →+* F) (x : K) :
    CubicCode (z x) ↔ CubicCode x := by
  unfold CubicCode
  rw [← map_eq_zero_iff z z.injective (x := x^3-3*x^2-23)]
  simp [map_ofNat]

private theorem distinct_code_labels (K : Type*) [Field K] [IsAlgClosed K]
    (h3 : (3:K)≠0) (h23 : (23:K)≠0) :
    ∃ v : Fin 3 → K, Function.Injective v ∧ (∀ x, CubicCode x ↔ ∃ i, v i=x) ∧
      v 0+v 1+v 2=3 ∧ v 0*v 1+v 1*v 2+v 2*v 0=0 := by
  classical
  let P : Cubic K := ⟨1,-3,0,-23⟩
  let z := RingHom.id K
  have h1 : P.a ≠ 0 := one_ne_zero
  obtain ⟨a,b,c,hr⟩ := (Cubic.splits_iff_roots_eq_three (φ := z) h1).mp
    (IsAlgClosed.splits _)
  have hdisc : P.discr ≠ 0 := by
    have he : P.discr = -(3:K)^6*23 := by dsimp [P,Cubic.discr]; ring
    rw [he]
    exact mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ h3)) h23
  obtain ⟨hab,hac,hbc⟩ := (Cubic.discr_ne_zero_iff_roots_ne h1 hr).mp hdisc
  have hsum := Cubic.b_eq_three_roots h1 hr
  have hpairs := Cubic.c_eq_three_roots h1 hr
  change (-3:K) = 1 * -(a+b+c) at hsum
  change (0:K) = 1*(a*b+a*c+b*c) at hpairs
  refine ⟨![a,b,c], ?_, ?_, ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  · intro x
    have hmem := (Cubic.map z P).mem_roots_iff
      (Cubic.ne_zero_of_a_ne_zero (show (Cubic.map z P).a≠0 from one_ne_zero)) x
    rw [hr] at hmem
    change _ ↔ (1:K)*x^3+(-3)*x^2+0*x+(-23)=0 at hmem
    have he : CubicCode x ↔ x=a ∨ x=b ∨ x=c := by
      simpa [CubicCode, sub_eq_add_neg, neg_mul, add_assoc] using hmem.symm
    rw [he, Fin.exists_fin_succ, Fin.exists_fin_succ, Fin.exists_fin_one]
    simp [eq_comm]
  · change a+b+c=3
    linear_combination hsum
  · change a*b+b*c+c*a=0
    linear_combination -hpairs

private def fixedLabels (s : Fin 3 → Fin 3) : ℕ :=
  (Finset.univ.filter (fun i => s i=i)).card

private theorem six_actions : ∀ s : Fin 3 → Fin 3, Function.Injective s →
    s=![0,1,2] ∨ s=![1,2,0] ∨ s=![2,0,1] ∨
    s=![0,2,1] ∨ s=![2,1,0] ∨ s=![1,0,2] := by decide +kernel

private theorem trace_by_fixed_labels {K : Type*} [Field K]
    (v : Fin 3 → K) (q : ℕ) (s : Fin 3 → Fin 3) (hinj : Function.Injective s)
    (hF : ∀ i, (v i)^q=v (s i))
    (hr : ∀ i, CubicCode (v i)) (hs : v 0+v 1+v 2=3)
    (hp : v 0*v 1+v 1*v 2+v 2*v 0=0) (h3 : (3:K)≠0) (h23 : (23:K)≠0) :
    ((thetaTrace (q+1) : K)=0 ↔ fixedLabels s=0) ∧
    ((thetaTrace (q+1) : K)=9 ↔ fixedLabels s=3) := by
  have h9 : (9:K) ≠ 0 := by
    convert pow_ne_zero 2 h3 using 1
    norm_num
  have hd : v 0^2+v 1^2+v 2^2=9 := by
    linear_combination (v 0+v 1+v 2+3)*hs - 2*hp
  have h := thetaTrace_as_power_sum _ _ _ hs hp (hr 0) (hr 1) (hr 2) (q+1)
  simp only [pow_succ,hF] at h
  have hs1 : v 1+v 0+v 2=3 := by linear_combination hs
  have hp1 : v 1*v 0+v 0*v 2+v 2*v 1=0 := by linear_combination hp
  have hs2 : v 2+v 0+v 1=3 := by linear_combination hs
  have hp2 : v 2*v 0+v 0*v 1+v 1*v 2=0 := by linear_combination hp
  have t0 := transposition_trace _ _ _ hs hp (hr 0) h3 h23
  have t1 := transposition_trace _ _ _ hs1 hp1 (hr 1) h3 h23
  have t2 := transposition_trace _ _ _ hs2 hp2 (hr 2) h3 h23
  rcases six_actions s hinj with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp at h
  · change (_ ↔ 3=0) ∧ (_ ↔ 3=3)
    have he : (thetaTrace (q+1):K)=9 := by linear_combination h+hd
    simp [he,h9]
  · change (_ ↔ 0=0) ∧ (_ ↔ 0=3)
    have he : (thetaTrace (q+1):K)=0 := by linear_combination h+hp
    simp [he,Ne.symm h9]
  · change (_ ↔ 0=0) ∧ (_ ↔ 0=3)
    have he : (thetaTrace (q+1):K)=0 := by linear_combination h+hp
    simp [he,Ne.symm h9]
  · change (_ ↔ 1=0) ∧ (_ ↔ 1=3)
    have he : (thetaTrace (q+1):K)=3*v 0*(v 0-2) := by linear_combination h+t0.1
    simp [he,t0.2.1,t0.2.2]
  · change (_ ↔ 1=0) ∧ (_ ↔ 1=3)
    have he : (thetaTrace (q+1):K)=3*v 1*(v 1-2) := by linear_combination h+t1.1
    simp [he,t1.2.1,t1.2.2]
  · change (_ ↔ 1=0) ∧ (_ ↔ 1=3)
    have he : (thetaTrace (q+1):K)=3*v 2*(v 2-2) := by linear_combination h+t2.1
    simp [he,t2.2.1,t2.2.2]

open SuperZetaResearch.Discriminant23SplitMass

private theorem cyclic_sum_product {K : Type*} [Field K] (a b c : K)
    (hs : a+b+c=3) (hp : a*b+b*c+c*a=0) (ha : CubicCode a) :
    (a*b^2+b*c^2+c*a^2)*(a*c^2+b*a^2+c*b^2)=5382 := by
  have habc : a*b*c=23 := by
    unfold CubicCode at ha
    linear_combination ha - a^2*hs + a*hp
  calc
    _ = (a+b+c)^3*(a*b*c) + (a*b+b*c+c*a)^3 -
        6*(a+b+c)*(a*b+b*c+c*a)*(a*b*c) + 9*(a*b*c)^2 := by ring
    _ = _ := by rw [hs,hp,habc]; norm_num

private theorem twice_trace_collision {K : Type*} [Field K]
    (v : Fin 3 → K) (q : ℕ) (s : Fin 3 → Fin 3) (hinj : Function.Injective s)
    (hF : ∀ i, (v i)^q=v (s i)) (hr : ∀ i, CubicCode (v i))
    (hs : v 0+v 1+v 2=3) (hp : v 0*v 1+v 1*v 2+v 2*v 0=0)
    (hc : fixedLabels s=0) (hz : (thetaTrace (2*q+1):K)=0) : (5382:K)=0 := by
  have rotations : ∀ u : Fin 3 → Fin 3, Function.Injective u → fixedLabels u=0 →
      u=![1,2,0] ∨ u=![2,0,1] := by decide +kernel
  have h := thetaTrace_as_power_sum _ _ _ hs hp (hr 0) (hr 1) (hr 2) (2*q+1)
  rw [hz] at h
  simp only [Nat.mul_comm 2 q,pow_succ,pow_mul,hF] at h
  have product := cyclic_sum_product _ _ _ hs hp (hr 0)
  rcases rotations s hinj hc with rfl | rfl
  · simp at h
    have hzero : v 0*v 1^2+v 1*v 2^2+v 2*v 0^2=0 := by linear_combination -h
    rwa [hzero,zero_mul,eq_comm] at product
  · simp at h
    have hzero : v 0*v 2^2+v 1*v 0^2+v 2*v 1^2=0 := by linear_combination -h
    rwa [hzero,mul_zero,eq_comm] at product

private theorem sextic_trace_tests {p : ℕ} (hp : p.Prime) (hp3 : p≠3) (hp23 : p≠23) :
    (p ∣ thetaTrace (p+1) ↔ sexticPrimeCodeCount p=0) ∧
    ((thetaTrace (p+1) : ZMod p)=9 ↔ sexticPrimeCodeCount p=3) ∧
    (p ∣ thetaTrace (p+1) → p ∣ thetaTrace (2*p+1) → p ∣ 5382) := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  let K := AlgebraicClosure (ZMod p)
  let z := ZMod.castHom (dvd_refl p) K
  have good (q : ℕ) (hq : q.Prime) (hne : p≠q) : (q:K) ≠ 0 := by
    intro h
    exact hne ((Nat.prime_dvd_prime_iff_eq hp hq).mp ((CharP.cast_eq_zero_iff K p q).mp h))
  have h3 : (3:K)≠0 := good 3 Nat.prime_three hp3
  have h23 : (23:K)≠0 := good 23 (by decide) hp23
  obtain ⟨v,vinj,roots,hs,hpair⟩ := distinct_code_labels K h3 h23
  have hv (i : Fin 3) : CubicCode (v i) := (roots _).mpr ⟨i,rfl⟩
  have hf (i : Fin 3) : ∃ j, v j=(v i)^p :=
    (roots _).mp ((code_map (frobenius K p) _).mpr (hv i))
  let s (i : Fin 3) := (hf i).choose
  have hF (i : Fin 3) : (v i)^p=v (s i) := (hf i).choose_spec.symm
  have sinj : Function.Injective s := by
    intro i j h
    apply vinj
    apply (frobenius K p).injective
    exact (hF i).trans ((congrArg v h).trans (hF j).symm)
  have hRange (x : K) : (∃ y, z y=x) ↔ x^p=x := by
    change x ∈ (ZMod.castHom (dvd_refl p) K).fieldRange ↔ _
    rw [ZMod.fieldRange_castHom_eq_bot]
    exact Subfield.mem_bot_iff_pow_eq_self K p
  have index (i : {i // s i=i}) : ∃ y, z y=v i := (hRange _).mpr (by rw [hF,i.property])
  let lift (i : {i // s i=i}) := (index i).choose
  have hl (i : {i // s i=i}) : z (lift i)=v i := (index i).choose_spec
  have hnot2 (x : ZMod p) (h : CubicCode x) : x≠2 := by
    rintro rfl
    have hcode := (code_map z 2).mpr h
    rw [map_ofNat] at hcode
    unfold CubicCode at hcode
    apply pow_ne_zero 3 h3
    linear_combination -hcode
  let l (i : {i // s i=i}) : {x : ZMod p // CubicCode x ∧ x≠2} :=
    let h := (code_map z _).mp ((hl i).symm ▸ hv i)
    ⟨lift i,h,hnot2 _ h⟩
  have hfbij : Function.Bijective l := by
    constructor
    · intro i j h
      apply Subtype.ext
      apply vinj
      exact (hl i).symm.trans ((congrArg z (congrArg Subtype.val h)).trans (hl j))
    · intro x
      obtain ⟨i,hi⟩ := (roots _).mp ((code_map z _).mpr x.property.1)
      have hfix : s i=i := vinj ((hF i).symm.trans ((hRange _).mp ⟨x,hi.symm⟩))
      refine ⟨⟨i,hfix⟩,Subtype.ext (z.injective ?_)⟩
      exact (hl ⟨i,hfix⟩).trans hi
  have hc : fixedLabels s=sexticPrimeCodeCount p := by
    have he := Nat.card_congr (Equiv.ofBijective l hfbij)
    rwa [Nat.card_eq_fintype_card, Fintype.card_subtype] at he
  obtain ⟨h0,h9⟩ := trace_by_fixed_labels v p s sinj hF hv hs hpair h3 h23
  rw [hc] at h0 h9
  constructor
  · exact (CharP.cast_eq_zero_iff K p _).symm.trans h0
  constructor
  · have hmap : z (thetaTrace (p+1)) = (thetaTrace (p+1):K) := map_natCast z _
    have hr : z 9=(9:K) := map_ofNat z 9
    exact (z.injective.eq_iff.symm.trans (by rw [hmap,hr]; exact h9))
  · intro hfirst hsecond
    apply (CharP.cast_eq_zero_iff K p 5382).mp
    apply twice_trace_collision v p s sinj hF hv hs hpair
    · rw [hc]
      exact h0.mp ((CharP.cast_eq_zero_iff K p _).mpr hfirst)
    · exact (CharP.cast_eq_zero_iff K p _).mpr hsecond

/-- Both tests refer to the actual prime-field code count of the sextic. -/
theorem sextic_trace_residues {p : ℕ} (hp : p.Prime) (hp3 : p≠3) (hp23 : p≠23) :
    (p ∣ thetaTrace (p+1) ↔ sexticPrimeCodeCount p=0) ∧
    ((thetaTrace (p+1) : ZMod p)=9 ↔ sexticPrimeCodeCount p=3) :=
  ⟨(sextic_trace_tests hp hp3 hp23).1,(sextic_trace_tests hp hp3 hp23).2.1⟩

noncomputable def sexticTraceGcd (M : ℕ) := clearedWindowGcd (fun n => thetaTrace (n+1)) M

theorem sexticTraceGcd_window {p M : ℕ} (hp : p.Prime) (h3 : p≠3) (h23 : p≠23)
    (hl : p≤M) (hr : M<2*p) :
    (p ∣ sexticTraceGcd M ↔ sexticPrimeCodeCount p=0) ∧ ¬p^2 ∣ sexticTraceGcd M :=
  ⟨(clearedWindowGcd_prime_iff _ hp hl hr).trans (sextic_trace_residues hp h3 h23).1,
    clearedWindowGcd_square_free_at _ hp hl hr⟩

/-- Every prime divisor between sqrt M and M/2 divides 5382=2*3²*13*23. -/
theorem sexticTraceGcd_middle {p M : ℕ} (hp : p.Prime) (hl : 2*p≤M) (hr : M<p*p)
    (hg : p ∣ sexticTraceGcd M) : p ∣ 5382 := by
  by_cases h3 : p=3
  · subst p
    decide
  by_cases h23 : p=23
  · subst p
    decide
  have hpos := hp.pos
  apply (sextic_trace_tests hp h3 h23).2.2
  · exact clearedWindowGcd_dvd_numerator (fun i => thetaTrace (i+1)) hp hr
      (Finset.mem_Icc.mpr ⟨hpos,by omega⟩) dvd_rfl hg
  · exact clearedWindowGcd_dvd_numerator (fun i => thetaTrace (i+1)) hp hr
      (Finset.mem_Icc.mpr ⟨by omega,hl⟩) (dvd_mul_left p 2) hg

#print axioms sextic_trace_residues
#print axioms sexticTraceGcd_window
#print axioms sexticTraceGcd_middle

end SuperZetaResearch.LiuComparison

namespace SuperZetaResearch.Discriminant23SplitMass

open ArtinPrimitiveRootsConjecture FieldTarget Finset NumberField RampPrimeWindow
open SuperZetaResearch.LiuComparison

open scoped Classical in
noncomputable def traceCompleteSplitMass (x : ℝ) : ℝ :=
  twoCutoffPrimeMass ((relativeGoodSplitPrimes (discriminant23QuadraticSubfield : Type)
    Discriminant23GaloisField ⌊2*x⌋₊).filter
    (fun p => p≠3 ∧ (thetaTrace (p+1) : ZMod p)=9)) x

theorem traceCompleteSplitMass_eq (x : ℝ) : traceCompleteSplitMass x=classCompleteSplitMass x := by
  classical
  rw [← thetaCompleteSplitMass_eq]
  unfold traceCompleteSplitMass thetaCompleteSplitMass
  congr 1
  apply Finset.filter_congr
  intro p hp
  obtain ⟨_,hg,_⟩ := Finset.mem_filter.mp hp
  have h23 : p≠23 := by
    rintro rfl
    apply hg.2.1
    rw [discriminant23_quadratic_discriminant]
    norm_num
  by_cases h3 : p=3
  · subst p
    have hc : sexticPrimeCodeCount 3=0 := by
      rw [sexticPrimeCodeCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
      decide +kernel
    simp [hc]
  · exact (and_iff_right h3).trans (sextic_trace_residues hg.1 h3 h23).2

#print axioms traceCompleteSplitMass_eq

end SuperZetaResearch.Discriminant23SplitMass
