import HelixRealize
import HelixCutoff

/-! A finite parameter set for the infinite grids in any dimension. -/
noncomputable section
namespace FieldTarget.CylinderThesis.Ellipse.Corners.Census
open Crossing Finset
variable {d N : ℕ}

abbrev Mark (d : ℕ) := (Fin d → ℕ) × ℤ
abbrev GridRead (d : ℕ) := (Fin d → ℕ) → ℤ × ℤ

def weight (x : Fin d → ℕ) := ∏ i, x i

def marks (d N : ℕ) : Set (Mark d) :=
  {r | ∃ b c : ℕ, weight r.1*b*c = N ∧ r.2 = 2*(b:ℤ)*chi c}

def grids (ps : List ℕ) (N : ℕ) : Set (GridRead ps.length) :=
  {f | ∃ n : ℤ, 0 < n ∧ mass n = 2*(N:ℤ) ∧ observe ps n = f}

def liftExp (e : Fin d → ℕ) : Fin d → ℕ := fun i => e i + 1

def mark (e : Fin d → ℕ) (m : ℤ) : Mark d := (liftExp e,diff m)

def exps (r : Mark d) : Fin d → ℕ := fun i => r.1 i - 1

theorem exp_mark (e : Fin d → ℕ) (m : ℤ) : exps (mark e m) = e := by
  funext i
  simp [exps,mark,liftExp]

theorem weight_lift (e : Fin d → ℕ) : (weight (liftExp e):ℤ) = height e := by
  simp [weight,liftExp,height]

theorem size_of_mark {r : Mark d} (hN : 0 < N) (hr : r ∈ marks d N) (i : Fin d) :
    0 < r.1 i ∧ r.1 i ≤ N := by
  obtain ⟨b,c,h,_⟩ := hr
  have hdiv : r.1 i ∣ N := by
    rw [← h]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_prod_of_mem _ (mem_univ i)) _) _
  exact ⟨Nat.pos_of_dvd_of_pos hdiv hN,Nat.le_of_dvd hN hdiv⟩

theorem finite_marks (d : ℕ) (hN : 0 < N) : (marks d N).Finite := by
  let f : ((Fin d → Fin (N+1)) × Fin (N+1) × Fin (N+1)) → Mark d :=
    fun t => (fun i => (t.1 i).val, 2*(t.2.1.val:ℤ)*chi t.2.2.val)
  refine (Set.finite_range f).subset ?_
  intro r hr
  have hs := size_of_mark hN hr
  obtain ⟨b,c,hbc,hd⟩ := hr
  have hb : b ∣ N := hbc ▸ dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have hc : c ∣ N := hbc ▸ dvd_mul_left _ _
  refine ⟨(fun i => ⟨r.1 i,Nat.lt_succ_of_le (hs i).2⟩,
    ⟨b,Nat.lt_succ_of_le (Nat.le_of_dvd hN hb)⟩,
    ⟨c,Nat.lt_succ_of_le (Nat.le_of_dvd hN hc)⟩),?_⟩
  exact Prod.ext rfl hd.symm

def draw (N : ℕ) (r : Mark d) : GridRead d := fun k =>
  let u := fun i => exps r i + k i
  let h := height u * (2*(N:ℤ)/height (exps r))
  let s := factor u * r.2
  ((h+2*s)/3,(h-s)/3)

theorem draw_eq {ps : List ℕ} (hi : independent ps) {m : ℤ} (hf : free ps m)
    (e : Fin ps.length → ℕ) (hm : mass (scale ps e*m) = 2*(N:ℤ)) :
    draw N (mark e m) = observe ps (scale ps e*m) := by
  have he : 2*(N:ℤ)/height e = mass m := by
    have h : height e * mass m = 2*(N:ℤ) := (grid hi hf e).2.symm.trans hm
    rw [← h,Int.mul_ediv_cancel_left _ (height_ne e)]
  funext k
  rw [draw,observe,← invert,(after hi hf e k).1,(after hi hf e k).2,exp_mark,he]
  rfl

theorem from_mark {ps : List ℕ} (hi : independent ps) (hN : 0 < N)
    {r : Mark ps.length} (hr : r ∈ marks ps.length N) :
    ∃ (m : ℤ) (e : Fin ps.length → ℕ), 0 < m ∧ free ps m ∧
      mass (scale ps e*m) = 2*(N:ℤ) ∧ mark e m = r := by
  have hs := size_of_mark hN hr
  obtain ⟨b,c,hbc,hd⟩ := hr
  have hpos : 0 < weight r.1*b*c := hbc.symm ▸ hN
  have hb := Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_right hpos)
  have hc := Nat.pos_of_mul_pos_left hpos
  obtain ⟨m,hm,hf,ha,hb'⟩ := realize_shape hi hb hc
  have he : liftExp (exps r) = r.1 := funext fun i => Nat.sub_add_cancel (hs i).1
  refine ⟨m,exps r,hm,hf,?_,Prod.ext he (hb'.trans hd.symm)⟩
  have hh : mass (scale ps (exps r)*m) = height (exps r) * mass m := (grid hi hf _).2
  rw [hh,ha,← weight_lift,he,← hbc]
  push_cast
  ring

theorem grids_image {ps : List ℕ} (hi : independent ps) (hN : 0 < N) :
    grids ps N = draw N '' marks ps.length N := by
  ext g
  constructor
  · rintro ⟨n,hn,hm,rfl⟩
    obtain ⟨m,e,hf,rfl⟩ := strip hi hn.ne'
    obtain ⟨b,c,hb,hc⟩ := all_shapes m (pos_of_mul_pos_right hn (scale_positive hi e).le)
    refine ⟨mark e m,⟨b,c,?_,hc⟩,draw_eq hi hf e hm⟩
    have hu : height e * mass m = 2*(N:ℤ) := (grid hi hf e).2.symm.trans hm
    rw [hb,← weight_lift] at hu
    have : (weight (liftExp e):ℤ)*b*c = N := by linarith
    exact_mod_cast this
  · rintro ⟨r,hr,rfl⟩
    obtain ⟨m,e,hm,hf,h,rfl⟩ := from_mark hi hN hr
    exact ⟨_,mul_pos (scale_positive hi e) hm,h,(draw_eq hi hf e h).symm⟩

#print axioms finite_marks
#print axioms grids_image
end FieldTarget.CylinderThesis.Ellipse.Corners.Census
