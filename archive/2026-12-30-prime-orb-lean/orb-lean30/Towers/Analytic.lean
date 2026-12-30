import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace OrbTowers30.ComplexFold
open Complex Filter
open scoped Topology
noncomputable section

lemma inverse_at {f : ℂ → ℂ} {x y : ℂ} (ha : AnalyticAt ℂ f x)
    (he : f x = y) (hd : deriv f x ≠ 0) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g y ∧ g y=x ∧
      (∀ᶠ z in 𝓝 x, g (f z)=z) ∧ (∀ᶠ z in 𝓝 y, f (g z)=z) := by
  subst y
  let g := ha.hasStrictDerivAt.localInverse _ _ _ hd
  have hl : ∀ᶠ z in 𝓝 x, g (f z)=z := ha.hasStrictDerivAt.eventually_left_inverse hd
  exact ⟨g,ha.analyticAt_localInverse hd,hl.self_of_nhds,hl,
    ha.hasStrictDerivAt.eventually_right_inverse hd⟩

def radiusMap (x : ℂ) := x / cos x

lemma regular (d : ℂ) (hd : cos d=d) (h0 : d≠0) (ha : 1+sin d≠0) :
    deriv radiusMap d ≠ 0 := by
  have hc : cos d ≠ 0 := by rwa [hd]
  have he := ((hasDerivAt_id' d).fun_div (Complex.hasDerivAt_cos d) hc).deriv
  unfold radiusMap
  rw [he,hd]
  apply div_ne_zero _ (pow_ne_zero _ h0)
  rw [show 1*d-d*(-sin d)=d*(1+sin d) by ring]
  exact mul_ne_zero h0 ha

lemma coord_exp (r : ℂ → ℂ) (ar : AnalyticAt ℂ r 1)
    (er : ∀ᶠ y in 𝓝 1, radiusMap (r y)=y) :
    AnalyticAt ℂ (r ∘ exp) 0 ∧ ∀ᶠ w in 𝓝 0, radiusMap (r (exp w))=exp w := by
  have ae : AnalyticAt ℂ exp (0:ℂ) := analyticAt_cexp
  have ar' : AnalyticAt ℂ r (exp 0) := by rwa [Complex.exp_zero]
  have he := ae.continuousAt.tendsto
  rw [Complex.exp_zero] at he
  exact ⟨ar'.comp ae,he.eventually er⟩

lemma recover (x w : ℂ) (h : radiusMap x=exp w) :
    x=exp w*cos x ∧ cos x ≠ 0 := by
  unfold radiusMap at h
  have hc : cos x ≠ 0 := by
    intro hh
    rw [hh,div_zero] at h
    exact Complex.exp_ne_zero w h.symm
  exact ⟨(div_eq_iff hc).mp h,hc⟩

lemma reg_ratio (d : ℂ) (h : cos d ≠ 0) : AnalyticAt ℂ radiusMap d := by
  exact (show AnalyticAt ℂ (fun t : ℂ => t) d from analyticAt_id).div Complex.analyticAt_cos h

lemma local_coordinate (d : ℂ) (hd : cos d=d) (h0 : d≠0) (ha : 1+sin d≠0) :
    ∃ x : ℂ → ℂ, AnalyticAt ℂ x 0 ∧ x 0=d ∧
      ∀ᶠ w in 𝓝 0, x w = exp w * cos (x w) ∧ cos (x w) ≠ 0 := by
  have hc : cos d ≠ 0 := by rwa [hd]
  have hr : AnalyticAt ℂ radiusMap d := reg_ratio d hc
  have hr0 : radiusMap d=1 := by rw [radiusMap,hd,div_self h0]
  obtain ⟨r,ar,r1,_,er⟩ := inverse_at hr hr0 (regular d hd h0 ha)
  obtain ⟨ax,ex⟩ := coord_exp r ar er
  let x := r ∘ exp
  have x0 : x 0=d := by rw [show x 0=r (exp 0) from rfl,Complex.exp_zero,r1]
  exact ⟨x,ax,x0,ex.mono fun w h => recover (x w) w h⟩

/-- Local implicit multiplier coordinate, with the differential identity
before rescaling by a. This works at any simple complex solution. -/
theorem local_fold (d : ℂ) (hd : cos d=d) (h0 : d≠0) (ha : 1+sin d≠0) :
    ∃ x h Z : ℂ → ℂ, AnalyticAt ℂ x 0 ∧ AnalyticAt ℂ h 0 ∧ AnalyticAt ℂ Z 0 ∧
      x 0=d ∧ h 0=sin d ∧ Z 0=0 ∧ ∀ᶠ w in 𝓝 0,
      x w = exp w * cos (x w) ∧ h w = x w * tan (x w) ∧ Z w=h w-sin d-w ∧
      (1+h w) * deriv x w = x w ∧
      (1+h w) * deriv h w = h w + exp (2*w) ∧
      (1+sin d+w+Z w) * deriv Z w = exp (2*w)-1 := by
  obtain ⟨x,ax,xd,hx⟩ := local_coordinate d hd h0 ha
  let h := fun w => exp w * sin (x w)
  let Z := fun w => h w - sin d - w
  have ah : AnalyticAt ℂ h 0 := analyticAt_cexp.mul (Complex.analyticAt_sin.comp ax)
  have az : AnalyticAt ℂ Z 0 := (ah.sub analyticAt_const).sub analyticAt_id
  have h0' : h 0=sin d := by simp [h,xd]
  have z0 : Z 0=0 := by simp [Z,h0']
  refine ⟨x,h,Z,ax,ah,az,xd,h0',z0,?_⟩
  have ee : x =ᶠ[𝓝 0] (fun w => exp w * cos (x w)) := hx.mono fun _ h => h.1
  filter_upwards [hx,ax.eventually_analyticAt,eventually_eventually_nhds.mpr ee] with w hw aw ew
  have dx := aw.differentiableAt.hasDerivAt
  have dx' := (((Complex.hasDerivAt_exp w).mul dx.ccos).congr_of_eventuallyEq ew).deriv
  have dh : HasDerivAt h (exp w * sin (x w) + exp w * (cos (x w) * deriv x w)) w := (Complex.hasDerivAt_exp w).mul dx.csin
  have dz := ((dh.sub_const (sin d)).sub (hasDerivAt_id' w)).deriv
  have ex : (1+h w) * deriv x w = x w := by
    unfold h
    linear_combination dx' - hw.1
  have es : h w ^ 2 + x w ^ 2 = exp (2*w) := by
    rw [two_mul,Complex.exp_add]
    unfold h
    calc
      _ = (exp w * sin (x w))^2 + (exp w * cos (x w))^2 := by rw [← hw.1]
      _ = _ := by linear_combination exp w^2 * Complex.sin_sq_add_cos_sq (x w)
  have eh : (1+h w) * deriv h w = h w + exp (2*w) := by
    rw [dh.deriv,← es,← mul_assoc (exp w) (cos (x w)),← hw.1]
    unfold h at ex ⊢
    linear_combination x w * ex
  refine ⟨hw.1,?_,rfl,ex,eh,?_⟩
  · unfold h
    rw [Complex.tan_eq_sin_div_cos]
    calc
      _ = (exp w * cos (x w)) * (sin (x w)/cos (x w)) := by field_simp [hw.2]
      _ = _ := by rw [← hw.1]
  · have e : deriv Z w = deriv h w - 1 := by
      rw [dh.deriv]
      exact dz
    rw [e]
    change (1+sin d+w+(h w-sin d-w)) * _ = _
    linear_combination eh

#print axioms local_coordinate
#print axioms local_fold

lemma quadratic (F : ℂ → ℂ) (hf : AnalyticAt ℂ F 0) (h0 : F 0=0)
    (h1 : deriv F 0=0) (h2 : deriv (deriv F) 0=2) :
    ∃ p : ℂ → ℂ, AnalyticAt ℂ p 0 ∧ p 0=1 ∧ ∀ z, F z=z^2*p z := by
  let g := dslope F 0
  have ag := hf.dslope 0
  have g0 : g 0=0 := by rw [show g 0=deriv F 0 from dslope_same F 0,h1]
  have eg : F = fun z => z * g z := by
    funext z
    simpa [g,smul_eq_mul,h0] using (sub_smul_dslope F 0 z).symm
  have ed : deriv F =ᶠ[𝓝 0] (fun z => 1*g z + z * deriv g z) := by
    filter_upwards [ag.eventually_analyticAt] with z hz
    rw [eg]
    exact ((hasDerivAt_id' z).mul hz.differentiableAt.hasDerivAt).deriv
  have ag' : AnalyticAt ℂ g 0 := ag
  have hd := ((ag'.differentiableAt.hasDerivAt.const_mul 1).add
    ((hasDerivAt_id' (0:ℂ)).mul ag'.deriv.differentiableAt.hasDerivAt)).congr_of_eventuallyEq ed
  have e := hd.deriv
  rw [h2] at e
  refine ⟨dslope g 0,ag'.dslope 0,?_,?_⟩
  · rw [dslope_same]
    linear_combination -e/2
  · intro z
    have he : z * dslope g 0 z = g z := by simpa [smul_eq_mul,g0] using sub_smul_dslope g 0 z
    rw [eg,pow_two,mul_assoc,he]

theorem analytic_branches (F : ℂ → ℂ) (hf : AnalyticAt ℂ F 0) (h0 : F 0=0)
    (h1 : deriv F 0=0) (h2 : deriv (deriv F) 0=2) :
    ∃ D G : ℂ → ℂ, AnalyticAt ℂ D 0 ∧ D 0=1 ∧ AnalyticAt ℂ G 0 ∧ G 0=0 ∧
      (∀ᶠ z in 𝓝 0, F z=(z*D z)^2 ∧ G (z*D z)=z) ∧
      (∀ᶠ t in 𝓝 0, G t * D (G t)=t ∧ F (G t)=t^2 ∧ F (G (-t))=t^2) := by
  obtain ⟨p,ap,p0,ep⟩ := quadratic F hf h0 h1 h2
  let sq := fun z : ℂ => z^2
  have asq : AnalyticAt ℂ sq 1 := analyticAt_id.pow 2
  have dsq : deriv sq 1 ≠ 0 := by
    unfold sq
    rw [((hasDerivAt_id' (1:ℂ)).fun_pow 2).deriv]
    norm_num
  obtain ⟨r,ar,r1,_,er⟩ := inverse_at asq (by simp [sq] : sq 1=1) dsq
  let D := r ∘ p
  have ad : AnalyticAt ℂ D 0 := (show AnalyticAt ℂ r (p 0) by rwa [p0]).comp ap
  have d0 : D 0=1 := by simp [D,p0,r1]
  have tp : Tendsto p (𝓝 0) (𝓝 1) := by simpa [p0] using ap.continuousAt.tendsto
  have e : ∀ᶠ z in 𝓝 0, F z=(z*D z)^2 := by
    filter_upwards [tp.eventually er] with z hz
    change D z ^2 = p z at hz
    rw [ep,mul_pow,hz]
  let j := fun z => z * D z
  have aj : AnalyticAt ℂ j 0 := analyticAt_id.mul ad
  have dj : deriv j 0 ≠ 0 := by
    unfold j
    rw [((hasDerivAt_id' (0:ℂ)).fun_mul ad.differentiableAt.hasDerivAt).deriv]
    simp [d0]
  obtain ⟨G,aG,g0,gl,gr⟩ := inverse_at aj (by simp [j] : j 0=0) dj
  have tg : Tendsto G (𝓝 0) (𝓝 0) := by simpa [g0] using aG.continuousAt.tendsto
  have tn : Tendsto (fun t : ℂ => -t) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_neg.continuousAt (x:=(0:ℂ))).tendsto
  have et : ∀ᶠ t in 𝓝 0, F (G t)=t^2 := by
    filter_upwards [tg.eventually e,gr] with t h h'
    exact h.trans (congrArg (·^2) h')
  refine ⟨D,G,ad,d0,aG,g0,e.and gl,?_⟩
  filter_upwards [gr,et,tn.eventually et] with t a b c
  exact ⟨a,b,by simpa using c⟩

#print axioms analytic_branches
def fold (a : ℂ) (T : ℂ → ℂ) (z : ℂ) := (1-exp (-a*T z))/a

lemma normalize (a : ℂ) (ha : a ≠ 0) (T : ℂ → ℂ)
    (at0 : AnalyticAt ℂ T 0) (ht : T 0=0)
    (he : ∀ᶠ z in 𝓝 0, (1+z+T z)*deriv T z=(exp (2*a*z)-1)/a) :
    AnalyticAt ℂ (fold a T) 0 ∧ fold a T 0=0 ∧ deriv (fold a T) 0=0 ∧
      deriv (deriv (fold a T)) 0=2 := by
  have af : AnalyticAt ℂ (fold a T) 0 :=
    (analyticAt_const.sub (analyticAt_const.mul at0).cexp').div analyticAt_const ha
  have ft : fold a T 0=0 := by simp [fold,ht]
  have t1 : deriv T 0=0 := by simpa [ht] using he.self_of_nhds
  have dt := at0.differentiableAt.hasDerivAt
  have dt' := at0.deriv.differentiableAt.hasDerivAt
  have hleft := (((hasDerivAt_id' (0:ℂ)).const_add 1).add dt).mul dt'
  have hright := ((((hasDerivAt_id' (0:ℂ)).const_mul (2*a)).cexp).sub_const 1).div_const a
  have t2 : deriv (deriv T) 0=2 := by
    have e := hleft.unique (hright.congr_of_eventuallyEq he)
    simp [ht,t1] at e
    rw [e]
    field_simp
  have ef : deriv (fold a T) =ᶠ[𝓝 0] (fun z => exp (-a*T z) * deriv T z) := by
    filter_upwards [at0.eventually_analyticAt] with z az
    have dz := az.differentiableAt.hasDerivAt
    have df := ((((dz.const_mul (-a)).cexp).const_sub 1).div_const a).deriv
    unfold fold
    rw [df]
    field_simp
  have ef' := (((dt.const_mul (-a)).cexp).mul dt').congr_of_eventuallyEq ef
  exact ⟨af,ft,by simpa [t1] using ef.self_of_nhds,by simpa [ht,t1,t2] using ef'.deriv⟩

/-- Analytic branches for the actual selected logarithm coordinate around d. -/
theorem physical (d : ℂ) (hd : cos d=d) (h0 : d≠0) (ha : 1+sin d≠0) :
    let a := 1+sin d
    ∃ x T D G : ℂ → ℂ, AnalyticAt ℂ x 0 ∧ x 0=d ∧ AnalyticAt ℂ T 0 ∧ T 0=0 ∧
      (∀ᶠ z in 𝓝 0, x (a*z) = exp (a*z) * cos (x (a*z)) ∧
        a*T z = x (a*z) * tan (x (a*z)) - sin d - a*z ∧
        (1+z+T z)*deriv T z=(exp (2*a*z)-1)/a) ∧
      AnalyticAt ℂ D 0 ∧ D 0=1 ∧ AnalyticAt ℂ G 0 ∧ G 0=0 ∧
      (∀ᶠ z in 𝓝 0, fold a T z=(z*D z)^2 ∧ G (z*D z)=z) ∧
      (∀ᶠ t in 𝓝 0, G t * D (G t)=t ∧ fold a T (G t)=t^2 ∧ fold a T (G (-t))=t^2) := by
  let a := 1+sin d
  obtain ⟨x,h,Z,ax,_,az,xd,_,z0,he⟩ := local_fold d hd h0 ha
  let T := fun z => Z (a*z) / a
  have aa : a≠0 := ha
  have am : AnalyticAt ℂ (fun z => a*z) 0 := analyticAt_const.mul analyticAt_id
  have at0 : AnalyticAt ℂ T 0 :=
    ((show AnalyticAt ℂ Z (a*0) by simpa using az).comp am).div analyticAt_const aa
  have ht : T 0=0 := by simp [T,z0]
  have hm : Tendsto (fun z => a*z) (𝓝 0) (𝓝 0) := by simpa using am.continuousAt.tendsto
  have hh : ∀ᶠ z in 𝓝 0, x (a*z) = exp (a*z) * cos (x (a*z)) ∧
        a*T z = x (a*z) * tan (x (a*z)) - sin d - a*z ∧
        (1+z+T z)*deriv T z=(exp (2*a*z)-1)/a := by
    filter_upwards [hm.eventually he,hm.eventually az.eventually_analyticAt] with z e u
    obtain ⟨e1,e2,e3,_,_,e4⟩ := e
    refine ⟨e1,?_,?_⟩
    · unfold T
      rw [mul_div_cancel₀ _ aa,e3,e2]
    have dz := u.differentiableAt.hasDerivAt
    have dt : HasDerivAt T (deriv Z (a*z)* (a*1) / a) z :=
      (dz.comp z ((hasDerivAt_id' z).const_mul a)).div_const a
    change (a + a*z + Z (a*z)) * deriv Z (a*z) = exp (2*(a*z))-1 at e4
    rw [dt.deriv,mul_assoc 2 a z,← e4]
    unfold T
    field_simp
  obtain ⟨af,ft,f1,f2⟩ := normalize a aa T at0 ht (hh.mono fun _ h => h.2.2)
  obtain ⟨D,G,g⟩ := analytic_branches _ af ft f1 f2
  exact ⟨x,T,D,G,ax,xd,at0,ht,hh,g⟩

#print axioms physical

end
end OrbTowers30.ComplexFold

