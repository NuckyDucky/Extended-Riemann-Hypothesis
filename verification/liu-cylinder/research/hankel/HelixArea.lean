import HelixReading
import TurnPaint

/-!
Use the actual multiplier K between readings as the horizontal scale.
The signed triangle retains all individual rises even after discarding
the real and two transverse components of the quaternion coefficient.
-/
noncomputable section
namespace FieldTarget.CylinderThesis.Ellipse.Corners
open FieldTarget.Spire.Second PrimeHorn.Planimeter Finset Crossing

/-- Horizontal coordinates are multipliers relative to the starting level. -/
def turnPath (K n : ℤ) (j : ℕ) : ℝ × ℝ := ((K^j:ℤ),mass (K^j*n))

def painted (K n : ℤ) : ℤ :=
  ⌊-(loop (turnPath K n) 2).snd.snd.imI / 2⌋

theorem painted_value (K n : ℤ) :
    painted K n = (K-1)*(K*(mass (K*n)-mass n) - (mass (K^2*n)-mass (K*n))) := by
  let w := (K-1)*(K*(mass (K*n)-mass n) - (mass (K^2*n)-mass (K*n)))
  have eq : -(loop (turnPath K n) 2).snd.snd.imI / 2 = (w:ℝ) := by
    rw [(readings _ _).2.2]
    unfold w
    norm_num [closedArea,sum_range_succ,edge,turnPath]
    ring
  rw [painted,eq,Int.floor_intCast]

theorem painted_digits {ps : List ℕ} (hi : independent ps) (n : ℤ)
    (B : ℕ) (hb : mass n < (B:ℤ)) (K : ℤ)
    (hk : K = scale ps (offset ps.length B (3*B^ps.length)))
    (hd : (B:ℤ)^ps.length ∣ K) (i : Fin ps.length) :
    digit B (painted K n / (3*(B:ℤ)^ps.length)) i.val = rises ps n i := by
  let t := 3*B^ps.length
  have ht : (t:ℤ) = 3*(B:ℤ)^ps.length := by simp [t]
  have hs : K^2 = scale ps (offset ps.length B (2*t)) := by
    have hh : offset ps.length B (2*t) =
        fun j => offset ps.length B t j + offset ps.length B t j := by
      funext j
      unfold offset
      ring
    rw [hh,scale_add,sq,hk]
  obtain ⟨v,hv⟩ := hd
  obtain ⟨z,hz⟩ := expansion hi n B t
  obtain ⟨w,hw⟩ := expansion hi n B (2*t)
  change mass (scale ps (offset ps.length B t)*n) = _ at hz
  change mass (scale ps (offset ps.length B (2*t))*n) = _ at hw
  rw [← hs,Nat.cast_mul,Nat.cast_ofNat,ht] at hw
  rw [show scale ps (offset ps.length B t) = K from hk.symm,ht] at hz
  let S := encode (B:ℤ) (rises ps n)
  let Z := (K-2)*v*S + 3*(K-1)*((K+1)*z-4*w)
  have he : painted K n = 3*(B:ℤ)^ps.length * (S + (B:ℤ)^ps.length * Z) := by
    rw [painted_value,hz,hw]
    unfold Z S
    rw [hv]
    ring
  have hp : 0 < (B:ℤ) := lt_of_le_of_lt (by unfold mass reps; positivity) hb
  rw [he,Int.mul_ediv_cancel_left _ (by positivity : 3*(B:ℤ)^ps.length ≠ 0)]
  refine digits hp _ (fun j => ?_) _ _
  have hr := rise_bounds hi n j
  unfold radix at hr
  have hm : 0 ≤ mass n := by unfold mass reps; positivity
  omega

def paintBase (ps : List ℕ) (i : Fin ps.length) (h : ℤ) : ℕ :=
  ps.get i ^ (Nat.log (ps.get i) h.toNat + 1)

theorem paint_base {ps : List ℕ} (hi : independent ps) (i : Fin ps.length) (h : ℤ) :
    let B := paintBase ps i h
    h < (B:ℤ) ∧ (B:ℤ)^ps.length ∣ scale ps (offset ps.length B (3*B^ps.length)) := by
  let p := ps.get i
  let l := Nat.log p h.toNat + 1
  let B := p^l
  have hp : 1 < p := (member hi (List.get_mem ps i)).1.one_lt
  have hb : h.toNat < B := Nat.lt_pow_succ_log_self hp _
  change h < (B:ℤ) ∧ (B:ℤ)^ps.length ∣ scale ps (offset ps.length B (3*B^ps.length))
  refine ⟨by omega,?_⟩
  have hpow : l*ps.length < B^ps.length := by
    unfold B
    rw [← pow_mul]
    exact (Nat.lt_two_pow_self).trans_le (Nat.pow_le_pow_left hp _)
  have ht : l*ps.length ≤ offset ps.length B (3*B^ps.length) i := by
    have hu : 1 ≤ B^i.val := Nat.one_le_pow _ _ (by omega)
    unfold offset
    exact le_trans (by omega : l*ps.length ≤ 3*B^ps.length) (Nat.le_mul_of_pos_right _ hu)
  refine dvd_trans ?_ (dvd_prod_of_mem (fun j => (ps.get j:ℤ)^offset ps.length B (3*B^ps.length) j)
    (mem_univ i))
  change ((p^l:ℕ):ℤ)^ps.length ∣ (p:ℤ)^offset ps.length B (3*B^ps.length) i
  rw [Nat.cast_pow,← pow_mul]
  exact pow_dvd_pow _ ht

/-- The starting height and the signed area choose the signed corner.
The area uses two further raw heights, at K and at K squared. -/
theorem painted_forecast {ps : List ℕ} (hi : independent ps) (i : Fin ps.length)
    (n : ℤ) (k : Fin ps.length → ℕ) :
    let h := mass n
    let B := paintBase ps i h
    let K := scale ps (offset ps.length B (3*B^ps.length))
    let r := fun j : Fin ps.length => digit B (painted K n / (3*(B:ℤ)^ps.length)) j.val
    predict h r (diff (scale ps (cornerAt h r)*n)) k = pair (scale ps k*n) := by
  intro h B K r
  obtain ⟨hb,hd⟩ := paint_base hi i h
  have hr : r = rises ps n := funext (painted_digits hi n B hb K rfl hd)
  rw [hr]
  exact forecast hi n k

#print axioms painted_value
#print axioms painted_digits
#print axioms paint_base
#print axioms painted_forecast
end FieldTarget.CylinderThesis.Ellipse.Corners
