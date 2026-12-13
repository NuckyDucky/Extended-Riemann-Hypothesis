import PaintedDiskComparison
import DedekindDiscriminant23DottieReading

/-! The fixed rational model from `field_model.json`, and the spire weight
frozen before the field comparison. The analytic model error is an input. -/

namespace FieldTarget.PaintedDisk

open ArtinPrimitiveRootsConjecture Complex Metric

private def modelDenominator : ℕ := 2 ^ 192

private def modelConstant : GaussianInt :=
  ⟨-205991081228591800052355334903387966897820116392838390221893,
    -11932392906672494153808012423448792879359798312564581189110⟩

private def modelTail : List GaussianInt := [
  ⟨98693171289144055813736654471072235181612462269437619360384,
    -3054967266660070073630411943087767573101148953193107418775520⟩,
  ⟨12643432104952694547011712068970261352599049600806864008856576,
    -105415942130678661211300031797945851614748925337200497784832⟩,
  ⟨2741126238026899929727151522685653610915787244539687230832640,
    -8968968871298731216568861798502943934344145321111529349873664⟩,
  ⟨175542215439713061955611253375766284885965138649994315921620992,
    5094651786972248246794979073447823980128463920194100031127552⟩,
  ⟨16917246103681473981230151601168867213789807888327481141231616,
    261327298529874803319984097673952033103766635124408049962319872⟩,
  ⟨721871733152158524866918149870496579346193118068548158800003072,
    61599185907982632896027457588663113783774793827421058179792896⟩,
  ⟨7577523225656093599889832966598987005812189671823539685031936,
    2255499593369816000426081639310447128968134969708379617693270016⟩,
  ⟨239552826094431548800964551273851103532054848843578340051779584,
    262061489902186986161759672048281816103527092267692439638114304⟩,
  ⟨-249956025479226877319449031822748894618838162302676041119825920,
    7460218890007992742214633681132783437422180582169096159840174080⟩,
  ⟨-6412584242991895286970669974404437706500075130784672723452821504,
    462762503213566303764135932959648399510120922602533172778369024⟩,
  ⟨-957455960762221082874564692791225052357948660723122749227139072,
    10771120327633090271522253153765277939266736763460843748309598208⟩,
  ⟨-20452324870669246140860493949698265239066826570438478488171184128,
    87808940404147294991840218703899993118705741495845201968627712⟩]

noncomputable section

def center203 : ℂ := ⟨129 / 256, 203⟩
def radius203 : ℚ := 31 / 8192
def frozenSlope203 : ℂ := ⟨-9 / 8, -5 / 8⟩
def frozenWeight203 : ℂ → ℂ := affineWeight I frozenSlope203 center203

def model203 (w : ℂ) : ℂ :=
  gaussianPolynomialEval (modelConstant :: modelTail) (w - center203) / (modelDenominator : ℂ)

private theorem constant_re_lt : (gaussianScaled modelConstant modelDenominator).re < -32 := by
  rw [gaussianScaled, ← Complex.ofReal_natCast, Complex.div_ofReal_re, GaussianInt.toComplex_def₂]
  change (modelConstant.re : ℝ) / (modelDenominator : ℝ) < -32
  have hPos : (0 : ℝ) < (modelDenominator : ℝ) := Nat.cast_pos.mpr (by decide)
  apply (div_lt_iff₀ hPos).mpr
  have h : modelConstant.re < (-32 : ℤ) * (modelDenominator : ℤ) := by decide +kernel
  exact_mod_cast h

private theorem constant_norm_le : ‖gaussianScaled modelConstant modelDenominator‖ ≤ 35 := by
  simpa using norm_gaussianScaled_le_of_l1 (a := modelConstant) (d := modelDenominator)
    (p := 35) (q := 1) (by decide +kernel) (by decide) (by decide +kernel)

private theorem model_variation {w : ℂ} (hw : ‖w - center203‖ ≤ (radius203 : ℝ)) :
    ‖model203 w - gaussianScaled modelConstant modelDenominator‖ ≤ 2 := by
  have hCheck : gaussianPolynomialL1Bound (0 :: modelTail) radius203 ≤
      (modelDenominator : ℚ) * 2 := by decide +kernel
  have hReal : (gaussianPolynomialL1Bound (0 :: modelTail) radius203 : ℝ) ≤
      (modelDenominator : ℝ) * 2 := by exact_mod_cast hCheck
  have hPos : (0 : ℝ) < (modelDenominator : ℝ) := by exact_mod_cast (by decide : 0 < modelDenominator)
  rw [show model203 w - gaussianScaled modelConstant modelDenominator =
      gaussianPolynomialEval (0 :: modelTail) (w - center203) / (modelDenominator : ℂ) by
    simp [model203, gaussianScaled, gaussianPolynomialEval]
    ring, norm_div, Complex.norm_natCast, div_le_iff₀ hPos, mul_comm 2]
  exact (norm_gaussianPolynomialEval_le_l1 _ hw).trans hReal

private theorem weight_cost {w : ℂ} (hw : ‖w - center203‖ ≤ (radius203 : ℝ)) :
    ‖frozenWeight203 w - I‖ ≤ 1 / 100 ∧ ‖frozenWeight203 w‖ ≤ 101 / 100 := by
  have hq : ‖frozenSlope203‖ ≤ (7 / 4 : ℝ) :=
    (norm_le_abs_re_add_abs_im _).trans (by norm_num [frozenSlope203])
  have hV : ‖frozenWeight203 w - I‖ ≤ 1 / 100 := by
    rw [show frozenWeight203 w - I = -(I * frozenSlope203 * (w - center203)) by
      unfold frozenWeight203 affineWeight
      ring, norm_neg, norm_mul, norm_mul, norm_I, one_mul]
    exact (mul_le_mul hq hw (norm_nonneg _) (by norm_num)).trans (by norm_num [radius203])
  refine ⟨hV, ?_⟩
  calc
    ‖frozenWeight203 w‖ = ‖(frozenWeight203 w - I) + I‖ := by rw [sub_add_cancel]
    _ ≤ ‖frozenWeight203 w - I‖ + ‖I‖ := norm_add_le _ _
    _ ≤ 101 / 100 := by rw [norm_I]; linarith

/-- On the whole disk the frozen nonconstant weight gives a strict signed
margin, assuming the stated uniform enclosure by the independent model. -/
theorem frozenWeight203_im_lt {F : ℂ → ℂ}
    (hError : ∀ w ∈ closedBall center203 (radius203 : ℝ), ‖F w - model203 w‖ ≤ 1 / 100) :
    ∀ w ∈ closedBall center203 (radius203 : ℝ), (frozenWeight203 w * F w).im < -29 := by
  intro w hw
  have hw' : ‖w - center203‖ ≤ (radius203 : ℝ) := by simpa only [mem_closedBall, dist_eq_norm] using hw
  obtain ⟨hWVar, hWNorm⟩ := weight_cost hw'
  let P₀ := gaussianScaled modelConstant modelDenominator
  let W := frozenWeight203 w
  have hFV : ‖F w - P₀‖ ≤ (1 / 100 : ℝ) + 2 := by
    rw [show F w - P₀ = (F w - model203 w) + (model203 w - P₀) by ring]
    exact (norm_add_le _ _).trans (add_le_add (hError w hw) (model_variation hw'))
  have hDiff : ‖W * F w - I * P₀‖ ≤ (101 / 100 : ℝ) * (1 / 100 + 2) + (1 / 100) * 35 := by
    rw [show W * F w - I * P₀ = W * (F w - P₀) + (W - I) * P₀ by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    exact add_le_add
      (mul_le_mul hWNorm hFV (norm_nonneg _) (by norm_num))
      (mul_le_mul hWVar constant_norm_le (norm_nonneg _) (by norm_num))
  have hIm := (le_abs_self ((W * F w - I * P₀).im)).trans (abs_im_le_norm _)
  rw [sub_im, I_mul_im] at hIm
  change (W * F w).im < -29
  linarith only [hIm, hDiff, constant_re_lt]

/-- The signed certificate with its only numerical input stated for the
actual scaled discriminant −23 sextic completion. -/
theorem frozenWeight203_sextic_im_lt
    (hError : ∀ w ∈ closedBall center203 (radius203 : ℝ),
      ‖(10 : ℂ) ^ 414 * mixedThetaCompletedReading Discriminant23GaloisField w - model203 w‖ ≤
        1 / 100) :
    ∀ w ∈ closedBall center203 (radius203 : ℝ),
      (frozenWeight203 w * ((10 : ℂ) ^ 414 *
        mixedThetaCompletedReading Discriminant23GaloisField w)).im < -29 :=
  frozenWeight203_im_lt hError

#print axioms frozenWeight203_im_lt
#print axioms frozenWeight203_sextic_im_lt

end
end FieldTarget.PaintedDisk
