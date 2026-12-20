import HelixCube

/-!
For known initial height 108, two later heights below multiplier 58
cannot always identify the profile. The second multiplier can depend
arbitrarily on the first answer. A certificate gives a possible answer
to the first visit and a short list of indistinguishable pairs.
-/
noncomputable section
namespace FieldTarget.CylinderThesis.Ellipse.Corners.Cube

abbrev Move := ℕ × ℕ × ℕ

def multiplier (k : Move) : ℕ := 2^k.1 * 3^k.2.1 * 29^k.2.2

def valueAt (r : Row) (k : Move) : ℕ :=
  let (x,y,z,u) := r
  2*u*(x+k.1)*(y+k.2.1)*(z+k.2.2)

def valid (r : Row) := r.1 * r.2.1 * r.2.2.1 * r.2.2.2 = 54

theorem realized (r : Row) (hv : valid r) :
    r ∈ rows 54 ∧ ∃ n : ℤ, 0 < n ∧ mass n = 108 ∧ signal n = tag r ∧
      ∀ k, mass (multiplier k*n) = (valueAt r k:ℤ) := by
  obtain ⟨x,y,z,u⟩ := r
  change x*y*z*u = 54 at hv
  have hx : 0 < x := Nat.pos_of_ne_zero (by intro he; subst x; simp at hv)
  have hy : 0 < y := Nat.pos_of_ne_zero (by intro he; subst y; simp at hv)
  have hz : 0 < z := Nat.pos_of_ne_zero (by intro he; subst z; simp at hv)
  have hu : 0 < u := Nat.pos_of_ne_zero (by intro he; subst u; simp at hv)
  obtain ⟨m,hm,hf,hmass⟩ := every_even axes_ok u hu
  let e : Fin 3 → ℕ := ![x-1,y-1,z-1]
  let n := scale axes e*m
  have hp : profile e u = (x,y,z,u) := by
    simp [profile,e,Nat.sub_add_cancel hx,Nat.sub_add_cancel hy,Nat.sub_add_cancel hz]
  obtain ⟨ha,hb⟩ := arithmetic hf e u hmass
  have hn : mass n = 108 := by
    have hv' : (x:ℤ)*y*z*u = 54 := by exact_mod_cast hv
    change mass (scale axes e*m) = _
    rw [ha]
    simp [e,Nat.cast_sub hx,Nat.cast_sub hy,Nat.cast_sub hz,hv']
  refine ⟨row_mem hx hy hz hu hv,n,mul_pos (scale_positive axes_ok e) hm,hn,
          (hb hn).trans (congrArg tag hp),?_⟩
  rintro ⟨a,b,c⟩
  let k : Fin 3 → ℕ := ![a,b,c]
  have eq : (multiplier (a,b,c):ℤ) = scale axes k := by
    change _ = ∏ i : Fin 3, (axes.get i:ℤ)^k i
    norm_num [multiplier,Fin.prod_univ_succ,k,axes]
    ring
  rw [eq]
  unfold n
  rw [(after axes_ok hf e k).2,hmass]
  change height (fun i : Fin 3 => e i + k i) * _ = _
  rw [h3]
  simp [valueAt,e,k,Nat.cast_sub hx,Nat.cast_sub hy,Nat.cast_sub hz]
  ring

def short : List Move :=
  [(0,0,0),(1,0,0),(0,1,0),(2,0,0),(1,1,0),(3,0,0),(0,2,0),
   (2,1,0),(4,0,0),(1,2,0),(3,1,0),(0,3,0),(0,0,1),(5,0,0),
   (2,2,0),(4,1,0),(1,3,0)]

theorem short_mem {k : Move} (h : multiplier k < 58) : k ∈ short := by
  obtain ⟨a,b,c⟩ := k
  change 2^a * 3^b * 29^c < 58 at h
  have ha : a < 6 := by
    by_contra! h'
    have f := Nat.pow_le_pow_right (by decide : 0 < 2) h'
    have g := Nat.le_mul_of_pos_right (2^a) (by positivity : 0 < 3^b)
    exact (by decide : ¬(2:ℕ)^6 < 58) (lt_of_le_of_lt
      (f.trans (g.trans (Nat.le_mul_of_pos_right _ (by positivity)))) h)
  have hb : b < 4 := by
    by_contra! h'
    have f := Nat.pow_le_pow_right (by decide : 0 < 3) h'
    have g := Nat.le_mul_of_pos_left (3^b) (by positivity : 0 < 2^a)
    exact (by decide : ¬(3:ℕ)^4 < 58) (lt_of_le_of_lt
      (f.trans (g.trans (Nat.le_mul_of_pos_right _ (by positivity)))) h)
  have hc : c < 2 := by
    by_contra! h'
    have f := Nat.pow_le_pow_right (by decide : 0 < 29) h'
    exact (by decide : ¬(29:ℕ)^2 < 58) (lt_of_le_of_lt
      (f.trans (Nat.le_mul_of_pos_left _ (by positivity))) h)
  exact (show ∀ i : Fin 6, ∀ j : Fin 4, ∀ l : Fin 2,
      multiplier (i.val,j.val,l.val) < 58 → (i.val,j.val,l.val) ∈ short by
          intro i j l
          fin_cases i <;> fin_cases j <;> fin_cases l <;> decide +kernel)
    ⟨a,ha⟩ ⟨b,hb⟩ ⟨c,hc⟩ h

def witnessTable : ℕ → ℕ × List (Row × Row)
  | 1 => (108,[((1,1,1,54),(1,1,2,27)),((1,1,1,54),(1,2,1,27))])
  | 2 => (112,[((27,1,1,2),(27,1,2,1)),((27,1,1,2),(27,2,1,1))])
  | 3 => (112,[((1,27,1,2),(1,27,2,1)),((1,27,1,2),(2,27,1,1))])
  | 4 => (116,[((27,1,1,2),(27,1,2,1)),((27,1,1,2),(27,2,1,1))])
  | 6 => (160,[((3,9,1,2),(3,9,2,1)),((3,9,1,2),(9,3,1,2))])
  | 8 => (120,[((27,1,1,2),(27,1,2,1)),((27,1,1,2),(27,2,1,1))])
  | 9 => (116,[((1,27,1,2),(1,27,2,1)),((1,27,1,2),(2,27,1,1))])
  | 12 => (240,[((2,9,1,3),(2,9,3,1)),((2,9,1,3),(3,3,1,6))])
  | 16 => (124,[((27,1,1,2),(27,1,2,1)),((27,1,1,2),(27,2,1,1))])
  | 18 => (240,[((1,18,1,3),(1,18,3,1)),((1,18,1,3),(3,3,1,6))])
  | 24 => (216,[((6,3,1,3),(6,3,3,1)),((6,3,1,3),(9,2,1,3))])
  | 27 => (120,[((1,27,1,2),(1,27,2,1)),((1,27,1,2),(2,27,1,1))])
  | 29 => (144,[((1,1,3,18),(1,2,3,9)),((1,1,3,18),(2,1,3,9)),((1,2,3,9),(2,1,3,9)),((1,2,3,9),(3,1,3,6)),((1,3,3,6),(2,1,3,9)),((1,6,3,3),(2,3,3,3)),((2,9,3,1),(6,1,3,3)),((3,2,3,3),(6,1,3,3))])
  | 32 => (128,[((27,1,1,2),(27,1,2,1)),((27,1,1,2),(27,2,1,1))])
  | 36 => (220,[((3,9,1,2),(3,9,2,1)),((3,9,1,2),(9,3,1,2))])
  | 48 => (336,[((3,3,1,6),(3,3,2,3)),((2,27,1,1),(3,3,1,6))])
  | 54 => (216,[((2,9,1,3),(2,9,3,1)),((2,9,1,3),(3,6,1,3))])
  | _ => (0,[])

def matchesAt (k j : Move) (h : ℕ) (pair : Row × Row) : Prop :=
  let (r,s) := pair
  r ≠ s ∧ valid r ∧ valid s ∧ valueAt r k = h ∧ valueAt s k = h ∧ valueAt r j = valueAt s j

instance (r : Row) : Decidable (valid r) := by unfold valid; infer_instance
instance (k j : Move) (h : ℕ) (v : Row × Row) : Decidable (matchesAt k j h v) := by
  simp only [matchesAt]
  infer_instance

theorem exhaustive : short.all (fun k => short.all fun j =>
    (witnessTable (multiplier k)).2.any fun v =>
      decide (matchesAt k j (witnessTable (multiplier k)).1 v)) = true := by
  decide +kernel

theorem budget_lower (k : Move) (hk : multiplier k < 58)
    (next : ℤ → Move) (hb : ∀ h, multiplier (next h) < 58) :
    ∃ x y : ℤ, 0 < x ∧ 0 < y ∧ mass x = 108 ∧ mass y = 108 ∧
      mass (multiplier k*x) = mass (multiplier k*y) ∧
      mass (multiplier (next (mass (multiplier k*x)))*x) =
        mass (multiplier (next (mass (multiplier k*y)))*y) ∧
      signal x ≠ signal y := by
  let h := (witnessTable (multiplier k)).1
  let j := next (h:ℤ)
  have first := List.all_eq_true.mp exhaustive k (short_mem hk)
  have second := List.all_eq_true.mp first j (short_mem (hb _))
  obtain ⟨⟨r,s⟩,_,hv⟩ := List.any_eq_true.mp second
  have hsep : matchesAt k j h (r,s) := of_decide_eq_true hv
  obtain ⟨hneq,hr,hs,h₁,h₂,hsame⟩ := hsep
  obtain ⟨hr',x,hx,mx,sx,ax⟩ := realized r hr
  obtain ⟨hs',y,hy,my,sy,ay⟩ := realized s hs
  refine ⟨x,y,hx,hy,mx,my,?_,?_,?_⟩
  · rw [ax,ay,h₁,h₂]
  · rw [ax k,ay k,h₁,h₂,ax,ay]
    exact congrArg (Nat.cast : ℕ → ℤ) hsame
  · rw [sx,sy]
    exact fun he => hneq (unique hr' hs' he)

#print axioms realized
#print axioms short_mem
#print axioms exhaustive
#print axioms budget_lower
end FieldTarget.CylinderThesis.Ellipse.Corners.Cube
