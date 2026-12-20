import HelixProfiles
import HelixArea

/-!
Read the original height-108 cube with a triangle whose two later vertices
are on different walks. The multiplier 24 visits the first two axes and 58
visits the first and third.
-/
noncomputable section
namespace FieldTarget.CylinderThesis.Ellipse.Corners.Cube
open Crossing FieldTarget.Spire.Second PrimeHorn.Planimeter Finset

abbrev axes : List ℕ := [2,3,29]

theorem axes_ok : independent axes := by
  have h29 : 0 < reps B (29:ℕ) := by
    change 0 < reps B 29
    rw [boardB (by decide : (29:ℤ) ≤ 59)]
    decide +kernel
  obtain ⟨p,hp,hq,hb⟩ := divisor_of_B 29 (by decide) h29
  have he := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 29)).mp hq
  subst p
  exact ⟨by decide,two_balance,by decide,by decide,three_balance,by decide,
    by decide,hb,by decide,trivial⟩

def left : Fin 3 → ℕ := ![3,1,0]
def right : Fin 3 → ℕ := ![1,0,1]
def diagonal : Fin 3 → ℕ := fun _ => 1

theorem locations :
    scale axes left = 24 ∧ scale axes right = 58 ∧ scale axes diagonal = 174 := by
  decide +kernel

def triangle (n : ℤ) : Path := fun j =>
  if j = 0 then (1,mass n) else if j = 1 then (24,mass (24*n)) else (58,mass (58*n))

def signal (n : ℤ) : ℤ := ⌊-(loop (triangle n) 2).snd.snd.imI / 2⌋

theorem signal_eq (n : ℤ) :
    signal n = 57*(mass (24*n)-mass n) - 23*(mass (58*n)-mass n) := by
  let c := 57*(mass (24*n)-mass n) - 23*(mass (58*n)-mass n)
  have he : -(loop (triangle n) 2).snd.snd.imI / 2 = (c:ℝ) := by
    rw [(readings _ _).2.2]
    unfold c
    norm_num [closedArea,sum_range_succ,edge,triangle]
    ring
  rw [signal,he,Int.floor_intCast]

def profile (e : Fin 3 → ℕ) (u : ℕ) : Row :=
  (e 0+1,e 1+1,e 2+1,u)

def exponents (r : Row) : Fin 3 → ℕ := ![r.1-1,r.2.1-1,r.2.2.1-1]
def slopes (r : Row) (i : Fin 3) := (108:ℤ)/((exponents r i:ℤ)+1)

theorem back (e : Fin 3 → ℕ) (u : ℕ) : exponents (profile e u) = e := by
  funext i
  fin_cases i <;> simp [exponents,profile]

theorem h3 (e : Fin 3 → ℕ) : height e = ((e 0:ℤ)+1)*(e 1+1)*(e 2+1) := by
  norm_num [height,Fin.prod_univ_succ]
  ring

theorem arithmetic {m : ℤ} (hf : free axes m) (e : Fin 3 → ℕ)
    (u : ℕ) (hu : mass m = 2*(u:ℤ)) :
    let n := scale axes e*m
    mass n = 2*(((e 0:ℤ)+1)*(e 1+1)*(e 2+1)*u) ∧
    (mass n = 108 → signal n = tag (profile e u)) := by
  dsimp only
  constructor
  · rw [(grid axes_ok hf e).2,hu]
    change height e * (2*(u:ℤ)) = _
    rw [h3]
    ring
  · intro hn
    rw [signal_eq,hn,← locations.1,← locations.2.1,
        (after axes_ok hf e left).2,(after axes_ok hf e right).2,hu]
    have expand (a : Fin axes.length → ℕ) : height a =
        ((a (0:Fin 3):ℤ)+1)*(a (1:Fin 3)+1)*(a (2:Fin 3)+1) := h3 a
    rw [expand,expand]
    norm_num [left,right,tag,profile]
    ring

theorem identify {n : ℤ} (hn : 0 < n) (h : mass n = 108) :
    ∃ r ∈ rows 54, tag r = signal n ∧ slopes r = rises axes n := by
  obtain ⟨m,e,hf,rfl⟩ := strip axes_ok hn.ne'
  have hm : m ≠ 0 := right_ne_zero_of_mul hn.ne'
  obtain ⟨u,hu⟩ := even_mass hm
  obtain ⟨ha,hb⟩ := arithmetic hf e u hu
  change Fin 3 → ℕ at e
  have he : (e 0+1)*(e 1+1)*(e 2+1)*u = 54 := by
    have : ((e 0:ℤ)+1)*(e 1+1)*(e 2+1)*u = 54 := by omega
    exact_mod_cast this
  have hp : 0 < u := by by_contra! hw; rw [show u = 0 by omega,mul_zero] at he; omega
  refine ⟨profile e u,row_mem (by omega) (by omega) (by omega) hp he,(hb h).symm,?_⟩
  funext i
  have hr := axis_rise axes_ok hf e i
  unfold slopes
  rw [back,← h,← hr,Int.mul_ediv_cancel_left _ (by positivity : (e i:ℤ)+1 ≠ 0)]
  rfl

theorem reconstruct {n : ℤ} (hn : 0 < n) (h : mass n = 108)
    {r : Row} (hr : r ∈ rows 54) (hs : tag r = signal n) (k : Fin 3 → ℕ) :
    predict 108 (slopes r) (diff (scale axes (cornerAt 108 (slopes r))*n)) k =
      pair (scale axes k*n) := by
  obtain ⟨s,hmem,ht,hu⟩ := identify hn h
  rw [unique hr hmem (hs.trans ht.symm),hu,← h]
  exact forecast axes_ok _ _

theorem at_8328 {n : ℤ} (hn : 0 < n) (h : mass n = 108) (hs : signal n = 8328)
    (k : Fin 3 → ℕ) :
    predict 108 (fun _ => 36) (diff (174*n)) k = pair (scale axes k*n) := by
  obtain ⟨r,hr,ht,_⟩ := identify hn h
  have he := example_8328 hr (ht.trans hs)
  subst r
  have hsl : slopes (3,3,3,2) = fun _ => 36 := by
    funext i
    fin_cases i <;> decide
  have hc : scale axes (cornerAt 108 (slopes (3,3,3,2))) = 174 := by decide +kernel
  have hh := reconstruct hn h hr ht k
  rw [hc,hsl] at hh
  exact hh

#print axioms axes_ok
#print axioms locations
#print axioms signal_eq
#print axioms identify
#print axioms reconstruct
#print axioms at_8328
end FieldTarget.CylinderThesis.Ellipse.Corners.Cube
