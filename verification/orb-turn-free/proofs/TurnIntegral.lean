import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale
import TurnGeometry


/-!
Clean finite translation interchange. Adapted from ArcBand, RayCut, RayCount, WidthSwap,
WidthInterchange in orb-arithmetic27, omitting the historical import chain.
See Notes.md for the source ledger. The scale and band interfaces are from
OpenAI math, Apache-2.0, revision 0a7d702ba75db81ba09de7600adeefcd637588c1.
-/
run_cmd do
  let env ← Lean.getEnv
  let blocked := env.header.moduleNames.filter fun n =>
    let s := n.toString
    s.startsWith "OAI." && (s.contains "Tensor" || s.contains "Price")
  unless blocked.isEmpty do
    throwError "Forbidden imports {blocked}"
  Lean.logInfo m!"Checked {env.header.moduleNames.size} imported modules for OAI Tensor and Price paths."

noncomputable section
open Filter Real Finset MeasureTheory
open OAI.NumberTheory.ExtendedRiemannHypothesis Primes
open scoped Classical Topology ENNReal
set_option maxHeartbeats 1000000
set_option maxRecDepth 6000

namespace OrbArithmetic.Points

def logs (B : Band) := exp ⁻¹' B.carrier

lemma logs_measurable (B : Band) : MeasurableSet (logs B) :=
  B.isCompact.measurableSet.preimage continuous_exp.measurable

lemma logLength_nonneg (B : Band) : 0 ≤ B.logLength :=
  Finset.sum_nonneg fun i hi => sub_nonneg.mpr
    (log_le_log (B.pos i hi) (B.lt i hi).le)

theorem volume_logs (B : Band) : volume (logs B) = ENNReal.ofReal B.logLength := by
  let R := fun i : ℝ × ℝ => Set.Icc (log i.1) (log i.2)
  let U := fun i : ℝ × ℝ => Set.Ioc (log i.1) (log i.2)
  have dis : (B.intervals : Set (ℝ × ℝ)).PairwiseDisjoint U := by
    intro i hi j hj hne
    apply Set.disjoint_left.mpr
    intro y hy hz
    rcases B.separated i hi j hj hne with h|h
    · exact hz.1.not_ge (hy.2.trans (log_le_log ((B.pos i hi).trans (B.lt i hi)) h))
    · exact hy.1.not_ge (hz.2.trans (log_le_log ((B.pos j hj).trans (B.lt j hj)) h))
  have eq : logs B = ⋃ i ∈ B.intervals, R i := by
    ext x
    simp only [logs,Set.mem_preimage,Band.mem_carrier,Set.mem_iUnion,exists_prop]
    refine exists_congr fun i => and_congr_right fun hi => ?_
    rw [Set.mem_Icc,← log_le_iff_le_exp (B.pos i hi),
      ← le_log_iff_exp_le ((B.pos i hi).trans (B.lt i hi))]
    rfl
  have sh : (⋃ i ∈ B.intervals, U i) ⊆ logs B := by
    rw [eq]
    exact Set.iUnion₂_mono fun _ _ => Set.Ioc_subset_Icc_self
  rw [Band.logLength,ENNReal.ofReal_sum_of_nonneg
    (fun i hi => sub_nonneg.mpr (log_le_log (B.pos i hi) (B.lt i hi).le))]
  apply le_antisymm
  · rw [eq]
    simpa only [R,Real.volume_Icc] using measure_biUnion_finset_le (μ := volume) B.intervals R
  · have hh := measure_mono (μ := volume) sh
    rw [measure_biUnion_finset dis (fun i _ => measurableSet_Ioc)] at hh
    simpa only [U,Real.volume_Ioc] using hh

#print axioms volume_logs
end OrbArithmetic.Points

namespace OrbArithmetic.Peak
open OrbArithmetic.Points
variable {A B : Set ℝ}

lemma finite_logs (T : Band) : volume (logs T) ≠ ⊤ := by
  rw [volume_logs]
  exact ENNReal.ofReal_ne_top

lemma real_logs (T : Band) : volume.real (logs T) = T.logLength := by
  rw [measureReal_def,volume_logs,ENNReal.toReal_ofReal (logLength_nonneg T)]

def translate (A : Set ℝ) (a : ℝ) := (fun x : ℝ => x+a) ⁻¹' A

lemma meas (h : MeasurableSet A) (a : ℝ) : MeasurableSet (translate A a) :=
  h.preimage (measurable_id.add_const a)

lemma swap_one (a w : ℝ) (ha : MeasurableSet A) (hb : MeasurableSet B) :
    (∫ x in A, (translate B a).indicator (fun _ => w) x) =
    ∫ y in B, (translate A (-a)).indicator (fun _ => w) y := by
  rw [setIntegral_indicator (meas hb _),setIntegral_indicator (meas ha _),
    setIntegral_const,setIntegral_const]
  have eq : A ∩ translate B a = (fun x : ℝ => x+a) ⁻¹' (B ∩ translate A (-a)) := by
    ext x
    simp only [translate,Set.mem_inter_iff,Set.mem_preimage,add_neg_cancel_right,and_comm]
  rw [eq,measureReal_def,measure_preimage_add_right,measureReal_def]

def readMass (P : Finset Nat.Primes) (w shift : Nat.Primes → ℝ) (B : Set ℝ) (x : ℝ) :=
  ∑ p ∈ P, (translate B (shift p)).indicator (fun _ => w p) x

lemma read_int (P : Finset Nat.Primes) (w shift : Nat.Primes → ℝ)
    (fa : volume A ≠ ⊤) (hb : MeasurableSet B) : IntegrableOn (readMass P w shift B) A := by
  exact integrable_finsetSum _ (fun p _ => (integrableOn_const fa).indicator (meas hb _))

theorem swap (P : Finset Nat.Primes) (w shift : Nat.Primes → ℝ)
    (ha : MeasurableSet A) (hb : MeasurableSet B) (fa : volume A ≠ ⊤)
    (fb : volume B ≠ ⊤) :
    (∫ x in A, readMass P w shift B x) =
      ∫ y in B, readMass P w (fun p => -shift p) A y := by
  unfold readMass
  rw [integral_finsetSum P (fun p _ => (integrableOn_const fa).indicator (meas hb _)),
    integral_finsetSum P (fun p _ => (integrableOn_const fb).indicator (meas ha _))]
  exact sum_congr rfl (fun _ _ => swap_one _ _ ha hb)

lemma read_eq (P : Finset Nat.Primes) (w shift : Nat.Primes → ℝ)
    (A : Set ℝ) (x : ℝ) :
    readMass P w shift A x =
      ∑ p ∈ P.filter (fun p => x + shift p ∈ A), w p := by
  rw [sum_filter]
  exact sum_congr rfl fun _ _ => rfl

#print axioms swap
#print axioms read_eq
end OrbArithmetic.Peak


namespace OrbArithmetic.Sharp
def cut (w : Weight) (t : ℝ) := ∑ p ∈ lower t, w p
lemma cut_mono {w : Weight} (hw : ∀ p, 0 ≤ w p) : Monotone (cut w) := by
  intro x y le
  exact sum_le_sum_of_subset_of_nonneg (fun _ h => mem_lower.mpr ((mem_lower.mp h).trans_le le))
    (fun _ _ _ => hw _)

variable {X Y : ℝ}
lemma between_sum (w : Weight) (x : 0 < X) (xy : X ≤ Y) :
    ∑ p ∈ betweenPrimes X Y, w p = cut w (log Y)-cut w (log X) :=
  sum_sdiff_eq_sub fun _ h => mem_lower.mpr ((mem_lower.mp h).trans_le (log_le_log x xy))

end OrbArithmetic.Sharp

namespace OrbArithmetic.Peak
open OrbArithmetic.Points OrbArithmetic.Sharp
variable {l r : ℝ}
variable {T : Band} {b : ℝ}

lemma read_forward (sub : T.carrier ⊆ Set.Icc (1/b) b)
    (w : Nat.Primes → ℝ) {x : ℝ} (lo : l ≤ x) :
    readMass (upTo (log b-l)) w loc (logs T) x = T.weight (exp x) w := by
  rw [read_eq,Band.weight]
  refine sum_congr ?_ (fun _ _ => rfl)
  ext p
  have h : x + loc p ∈ logs T ↔ exp x * p.val ∈ T.carrier := by
    change exp (x+log p.val) ∈ T.carrier ↔ _
    rw [exp_add,exp_log (ppos p)]
  rw [mem_filter,mem_upTo,h,T.mem_primes]
  refine and_iff_right_of_imp fun hp => ?_
  have bound := log_le_log (mul_pos (exp_pos x) (ppos p)) (sub hp).2
  rw [log_mul (exp_pos _).ne' (ppos p).ne',log_exp] at bound
  unfold loc
  linarith only [lo,bound]

def slice (w : Nat.Primes → ℝ) (l r v : ℝ) :=
  ∑ p ∈ betweenPrimes (exp (v-r)) (exp (v-l)), w p

lemma read_back (sub : T.carrier ⊆ Set.Icc (1/b) b)
    (w : Nat.Primes → ℝ) {v : ℝ} (hv : v ∈ logs T) :
    readMass (upTo (log b-l)) w (fun p => -loc p) (Set.Ioc l r) v = slice w l r v := by
  have hi : v ≤ log b := (log_exp v).symm.trans_le (log_le_log (exp_pos v) (sub hv).2)
  rw [read_eq,slice]
  refine sum_congr ?_ (fun _ _ => rfl)
  ext p
  refine (@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).trans ?_
  rw [mem_upTo,Set.mem_Ioc,betweenPrimes,Finset.mem_sdiff,mem_lower,mem_lower,
    log_exp,log_exp,not_lt]
  constructor
  · rintro ⟨_,a,c⟩
    constructor <;> linarith only [a,c]
  · rintro ⟨a,c⟩
    refine ⟨?_,?_,?_⟩ <;> linarith only [a,c,hi]

theorem interchange (sub : T.carrier ⊆ Set.Icc (1/b) b)
    (l r : ℝ) (w : Nat.Primes → ℝ) :
    IntegrableOn (fun z => T.weight (exp z) w) (Set.Ioc l r) ∧
    IntegrableOn (slice w l r) (logs T) ∧
    (∫ z in Set.Ioc l r, T.weight (exp z) w) = ∫ v in logs T, slice w l r v := by
  let P := upTo (log b-l)
  have f : volume (Set.Ioc l r) ≠ ⊤ := by simp
  have a : Set.EqOn (readMass P w loc (logs T)) (fun z => T.weight (exp z) w) (Set.Ioc l r) :=
    fun _ hz => read_forward sub w hz.1.le
  have c : Set.EqOn (readMass P w (fun p => -loc p) (Set.Ioc l r)) (slice w l r) (logs T) :=
    fun _ hv => read_back sub w hv
  have t := logs_measurable T
  refine ⟨(read_int P w loc f t).congr_fun a measurableSet_Ioc,
    (read_int P w (fun p => -loc p) (finite_logs T) measurableSet_Ioc).congr_fun c t,?_⟩
  rw [← setIntegral_congr_fun measurableSet_Ioc a,
    ← setIntegral_congr_fun t c,swap P w loc measurableSet_Ioc t f (finite_logs T)]

#print axioms read_forward
#print axioms read_back
#print axioms interchange
end OrbArithmetic.Peak

