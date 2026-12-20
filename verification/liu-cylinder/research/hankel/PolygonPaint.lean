import PaintCubic

/-!
Two products on the same closed plane polygon, computed in the original
matrix algebra with w^4=0. The exponential stroke retains the first
signed area moment. The linear stroke also retains the sum of the cubes
of the individual edge increments.
-/
noncomputable section
namespace FieldTarget.Spire.Orders.Polygon
abbrev Pt := ℝ × ℝ
def vec (p : Pt) : H := ⟨0,0,p.1,p.2⟩
def scal (a : ℝ) : H := ⟨a,0,0,0⟩
def jet (a b c : H) : RingN 4 :=
  1 + term 4 1 a + term 4 2 b + term 4 3 c

@[simp] theorem zero_term (k : ℕ) : term 4 k 0 = 0 :=
  (term_zero_iff ..).mpr (Or.inr rfl)

@[simp] theorem four (a : H) : term 4 4 a = 0 :=
  (term_zero_iff ..).mpr (Or.inl le_rfl)
@[simp] theorem five (a : H) : term 4 5 a = 0 :=
  (term_zero_iff ..).mpr (Or.inl (by decide))
@[simp] theorem six (a : H) : term 4 6 a = 0 :=
  (term_zero_iff ..).mpr (Or.inl (by decide))

theorem append (a b c x y z : H) :
    jet a b c * jet x y z = jet (a+x) (b+a*x+y) (c+b*x+a*y+z) := by
  simp only [jet,add_mul,mul_add,one_mul,mul_one,times,term_add,Nat.reduceAdd,
    four,five,six]
  abel

theorem entries (a b c : H) :
    jet a b c 0 2 = b ∧ jet a b c 0 3 = c := by
  simp [jet,term]

def r2 (v : Pt) : ℝ := v.1^2 + v.2^2
def half (d : Pt) := r2 d / 2
def mesh (d : Pt) : H := ⟨0,0,-r2 d * d.1/3,-r2 d * d.2/3⟩
def lin (d : Pt) := jet (vec d) 0 0
def expo (d : Pt) := jet (vec d) (scal (-half d))
  ⟨0,0,-r2 d * d.1/6,-r2 d * d.2/6⟩
def det (a b : Pt) := a.1*b.2-a.2*b.1
def area (a b : Pt) : H := ⟨0,det a b,0,0⟩
def moment (a b : Pt) : H :=
  ⟨0,0,2*det a b*(a.2+b.2)/3,-2*det a b*(a.1+b.1)/3⟩
def radial (a b : Pt) : H :=
  ⟨0,0,r2 b * a.1 - r2 a * b.1, r2 b * a.2 - r2 a * b.2⟩

theorem linear_stroke (d : Pt) : lin d = 1 + term 4 1 (vec d) := by
  simp [lin,jet]

theorem balance (d : Pt) (e : ℝ) (m : H) :
    lin d * jet 0 (scal e) m = jet 0 (scal (half d + e)) (mesh d + m) * expo d := by
  rw [lin,expo,append,append]
  congr 1 <;> apply Quaternion.ext <;> simp [scal,half,vec,mesh,r2] <;> ring

theorem inverse (a : Pt) : expo a * expo (-a) = 1 := by
  have h : (1 : RingN 4) = jet 0 0 0 := by simp [jet]
  rw [h,expo,expo,append]
  congr 1 <;> apply Quaternion.ext <;> simp [vec,scal,half,r2] <;> ring

theorem triangle (a b : Pt) :
    expo a * expo (b-a) * expo (-b) = jet 0 (area a b) (moment a b) := by
  rw [expo,expo,expo,append,append]
  congr 1 <;> apply Quaternion.ext <;> simp [vec,scal,half,r2,area,det,moment] <;> ring

/-- Points subdividing a straight edge leave the exponential stroke unchanged. -/
def part (t : ℝ) (d : Pt) : Pt := (t*d.1,t*d.2)
theorem split (t : ℝ) (d : Pt) : expo (part t d) * expo (part (1-t) d) = expo d := by
  rw [expo,expo,expo,append]
  congr 1 <;> apply Quaternion.ext <;> simp [part,vec,scal,half,r2] <;> ring

def walk (f : Pt → RingN 4) (a : Pt) : List Pt → RingN 4
  | [] => f (-a)
  | b :: l => f (b-a) * walk f b l

def along {T : Type} [Add T] (f : Pt → Pt → T) (a : Pt) : List Pt → T
  | [] => f a 0
  | b :: l => f a b + along f b l

def energy (a b : Pt) := half (b-a)
def step (a b : Pt) := mesh (b-a)

theorem fan (a : Pt) (l : List Pt) :
    expo a * walk expo a l = jet 0 (along area a l) (along moment a l) := by
  induction l generalizing a with
  | nil =>
    have ha : area a 0 = 0 := by apply Quaternion.ext <;> simp [area,det]
    have hb : moment a 0 = 0 := by apply Quaternion.ext <;> simp [moment,det]
    simp [walk,inverse,along,ha,hb,jet]
  | cons b l ih =>
    have hi : expo (-b) * expo b = 1 := by simpa using inverse (-b)
    rw [walk,along,along]
    calc
      _ = (expo a * expo (b-a) * expo (-b)) * (expo b * walk expo b l) := by
        simp only [mul_assoc, ← mul_assoc (expo (-b)) (expo b), hi, one_mul]
      _ = _ := by rw [triangle,ih,append]; simp

theorem correction (a : Pt) (l : List Pt) :
    walk lin a l = jet 0 (scal (along energy a l)) (along step a l) * walk expo a l := by
  induction l generalizing a with
  | nil =>
    have h : jet 0 (scal 0) 0 = 1 := by
      have h0 : scal 0 = 0 := by apply Quaternion.ext <;> simp [scal]
      simp [h0,jet]
    simpa [walk,along,energy,step,h] using balance (-a) 0 0
  | cons b l ih =>
    rw [walk,ih,← mul_assoc,balance,mul_assoc,walk,along,along]
    rfl

theorem exp_polygon (l : List Pt) :
    walk expo 0 l = jet 0 (along area 0 l) (along moment 0 l) := by
  have h : expo 0 = 1 := by
    have h' : expo 0 * expo 0 = 1 := by simpa using inverse 0
    have hz : ∀ t, part t 0 = 0 := by intro t; ext <;> simp [part]
    have h'' := split 0 0
    rw [hz,hz] at h''
    exact h''.symm.trans h'
  simpa only [h,one_mul] using fan 0 l

theorem linear_polygon (l : List Pt) :
    walk lin 0 l = jet 0 (scal (along energy 0 l) + along area 0 l)
      (along step 0 l + along moment 0 l) := by
  rw [correction,exp_polygon,append]
  simp

/-- Another description of the *linear* cubic coefficient. -/
def potential (a : Pt) : H := ⟨0,0,r2 a*a.1/3,r2 a*a.2/3⟩

theorem cell (a b : Pt) :
    step a b + moment a b = radial a b + potential a - potential b := by
  apply Quaternion.ext <;> simp [step,mesh,moment,det,radial,potential,r2] <;> ring

theorem telescope (a : Pt) (l : List Pt) :
    along step a l + along moment a l = along radial a l + potential a := by
  induction l generalizing a with
  | nil =>
    have h : potential 0 = 0 := by apply Quaternion.ext <;> simp [potential]
    rw [along,along,along,cell,h,sub_zero]
  | cons b l ih =>
    simp only [along]
    rw [add_add_add_comm,cell,ih]
    abel

theorem radial_area (l : List Pt) : walk lin 0 l 0 3 = along radial 0 l := by
  have h : potential 0 = 0 := by apply Quaternion.ext <;> simp [potential]
  rw [linear_polygon,(entries ..).2,telescope,h,add_zero]

theorem pure_moment (l : List Pt) : walk expo 0 l 0 3 = along moment 0 l := by
  rw [exp_polygon,(entries ..).2]

theorem mesh_difference (l : List Pt) :
    walk lin 0 l 0 3 - walk expo 0 l 0 3 = along step 0 l := by
  rw [linear_polygon, (entries ..).2, pure_moment,add_sub_cancel_right]

def ray (t : ℝ) : Pt := (-2*t,t)
def cubes (t : ℝ) : List ℝ → ℝ
  | [] => (-t)^3
  | u::l => (u-t)^3 + cubes u l

theorem along_line (t : ℝ) (l : List ℝ) :
    along area (ray t) (l.map ray) = 0 ∧ along moment (ray t) (l.map ray) = 0 ∧
    (along step (ray t) (l.map ray)).imK = -5/3 * cubes t l := by
  induction l generalizing t with
  | nil =>
    simp only [List.map_nil, along,cubes]
    refine ⟨?_,?_,?_⟩
    · apply Quaternion.ext <;> simp [area,det]
    · apply Quaternion.ext <;> simp [moment,det]
    · simp [step,ray,mesh,r2]; ring
  | cons u l ih =>
    have ha : area (ray t) (ray u) = 0 := by
      apply Quaternion.ext <;> simp [area,det,ray]; ring
    have hm : moment (ray t) (ray u) = 0 := by
      have hd : det (ray t) (ray u) = 0 := by simp [ray,det]; ring
      apply Quaternion.ext <;> simp [moment,hd]
    obtain ⟨hs,hr,hc⟩ := ih u
    simp only [List.map_cons,along,ha,hm,hs,hr,add_zero,true_and,cubes]
    change (step (ray t) (ray u)).imK + (along step (ray u) (l.map ray)).imK = _
    rw [hc]
    simp [step,mesh,ray,r2]
    ring

theorem crossing_polygon (l : List ℝ) :
    walk expo 0 (l.map ray) = 1 ∧
    (walk lin 0 (l.map ray) 0 3).imK = -5/3 * cubes 0 l := by
  have hz : ray 0 = 0 := by ext <;> simp [ray]
  obtain ⟨ha,hm,hc⟩ := along_line 0 l
  rw [hz] at ha hm hc
  constructor
  · rw [exp_polygon,ha,hm]
    simp [jet]
  · rw [linear_polygon,(entries ..).2,hm,add_zero,hc]

/-- The bound uses the sum of the unsigned double areas, even if the
polygon winds back and forth. -/
def width (x : Pt) := |x.1|+|x.2|
def size (v : H) := |v.imJ|+|v.imK|
def cost (a b : Pt) := |det a b|

theorem size_add (a b : H) : size (a+b) ≤ size a + size b := by
  change |a.imJ+b.imJ|+|a.imK+b.imK| ≤ _
  unfold size
  linarith [abs_add_le a.imJ b.imJ, abs_add_le a.imK b.imK]

theorem one_bound {a b : Pt} {R : ℝ} (ha : width a ≤ R) (hb : width b ≤ R) :
    size (moment a b) ≤ 4/3*R*cost a b := by
  have hh : |a.1+b.1|+|a.2+b.2| ≤ 2*R := by
    unfold width at ha hb
    linarith [abs_add_le a.1 b.1,abs_add_le a.2 b.2]
  calc
    _ = 2/3 * |det a b| * (|a.1+b.1|+|a.2+b.2|) := by
      simp [size,moment,abs_div,abs_mul]
      ring
    _ ≤ 2/3 * |det a b| * (2*R) := mul_le_mul_of_nonneg_left hh (by positivity)
    _ = _ := by unfold cost; ring

theorem total_bound {a : Pt} {R : ℝ} (l : List Pt) (ha : width a ≤ R)
    (hl : ∀ b ∈ l, width b ≤ R) :
    size (along moment a l) ≤ 4/3*R*along cost a l := by
  induction l generalizing a with
  | nil => simp [along,moment,cost,det,size]
  | cons b l ih =>
    have hb := hl b (by simp)
    rw [along,along,mul_add]
    exact (size_add ..).trans (add_le_add (one_bound ha hb)
      (ih hb (fun c hc => hl c (by simp [hc]))))

theorem moment_bound {R : ℝ} (l : List Pt) (hR : 0 ≤ R)
    (hl : ∀ b ∈ l, width b ≤ R) :
    size (walk expo 0 l 0 3) ≤ 4/3*R*along cost 0 l := by
  rw [pure_moment]
  exact total_bound l (by simpa [width] using hR) hl

#print axioms append
#print axioms linear_stroke
#print axioms triangle
#print axioms split
#print axioms fan
#print axioms correction
#print axioms exp_polygon
#print axioms linear_polygon
#print axioms radial_area
#print axioms pure_moment
#print axioms mesh_difference
#print axioms crossing_polygon
#print axioms moment_bound
end FieldTarget.Spire.Orders.Polygon
