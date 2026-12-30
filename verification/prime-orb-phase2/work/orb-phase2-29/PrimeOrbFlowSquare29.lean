import PrimeOrbFlow29

/-!
# Exact accounting on four sites

When there are just four sites, every move touches the same six edges.
The residual diagonal width is forced by the initial width and the chunk.
There is no estimate on the number of terms in this statement.
-/
noncomputable section
namespace PrimeOrb.Flow
open OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch
open scoped Classical
variable {k w J : ℕ} {A B : Quote 4} {X : Space}

def square : Quad 4 := ⟨0,1,2,3,by decide,by decide,by decide,by decide⟩

theorem unique (q : Quad 4) : q = square := by
  rcases q with ⟨a,b,c,d,ha,hb,hc,hd⟩
  have : a = 0 := by omega
  have : b = 1 := by omega
  have : c = 2 := by omega
  have : d = 3 := by omega
  subst_vars
  rfl

theorem collect (h : Flow k A B) :
    ∃ n u v : ℕ, u+v ≤ n*k ∧
      ∀ f, B f + n*k*square.cross f = A f + (u*square.horiz f + v*square.vert f) := by
  induction h with
  | refl => exact ⟨0,0,0,by simp,by simp⟩
  | step _ q r s budget eq ih =>
    obtain ⟨n,u,v,hn,hc⟩ := ih
    rw [unique q] at eq
    refine ⟨n+1,u+r,v+s,by rw [Nat.succ_mul]; omega,fun f => ?_⟩
    rw [Nat.succ_mul, add_mul, add_mul, add_mul]
    have := hc f
    have := eq f
    omega

def atEdge {N : ℕ} (e : Edge N) (z : Edge N) : ℕ := if z = e then 1 else 0

@[simp] theorem atEdge_cost {N : ℕ} (V : Web N X) (e : Edge N) :
    V.cost (atEdge e) = V.d e := by simp [Web.cost, atEdge, mul_ite]

def start (w : ℕ) : Quote 4 := fun f => w*square.cross f

def profile (u v d : ℕ) : Quote 4 :=
  fun f => d*square.cross f + (u*square.horiz f + v*square.vert f)

theorem values {V : Web 4 X} {u v d : ℕ} (h : V.cost = profile u v d) :
    V.d square.e12 = u ∧ V.d square.e34 = u ∧ V.d square.e23 = v ∧
    V.d square.e14 = v ∧ V.d square.e13 = d ∧ V.d square.e24 = d ∧
    ∀ e, e.src = e.tgt → V.d e = 0 := by
  have ht (e : Edge 4) := congrFun h (atEdge e)
  simp only [atEdge_cost, profile, Quad.cross, Quad.horiz, Quad.vert] at ht
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  all_goals try
    rw [ht]
    simp [atEdge, square, Quad.e12, Quad.e34, Quad.e23, Quad.e14, Quad.e13, Quad.e24]
  rintro ⟨a,b,hab,hb⟩ h
  change a = b at h
  subst b
  rw [ht]
  simp [atEdge, square, Quad.e12, Quad.e34, Quad.e23, Quad.e14, Quad.e13, Quad.e24]
  omega

theorem normal {V : Web 4 X} (h : Flow k (start w) V.cost) :
    ∃ n u v d : ℕ, d+n*k = w ∧ u+v ≤ n*k ∧ V.cost = profile u v d := by
  obtain ⟨n,u,v,hn,hc⟩ := collect h
  have hd := hc (atEdge square.e13)
  rw [atEdge_cost] at hd
  simp [start, Quad.cross, Quad.horiz, Quad.vert, atEdge, square, Quad.e13, Quad.e24,
    Quad.e12, Quad.e34, Quad.e23, Quad.e14] at hd
  change V.d square.e13 + n*k = w at hd
  refine ⟨n,u,v,V.d square.e13,hd,hn,funext fun f => ?_⟩
  have hf := hc f
  rw [start, ← hd, add_mul] at hf
  unfold profile
  omega

theorem residue {V : Web 4 X} (h : Flow k (start w) V.cost)
    (nc : Noncrossing (V.Fat k)) :
    ∃ u v : ℕ, u+v+w%k ≤ w ∧ V.cost = profile u v (w%k) := by
  obtain ⟨n,u,v,d,hd,hn,hv⟩ := normal h
  obtain ⟨_,_,_,_,hx,hy,_⟩ := values hv
  have hs : d < k := by
    by_contra! he
    exact nc 0 1 2 3 (by decide) (by decide) (by decide)
      ⟨square.e13,rfl,rfl,hx.symm ▸ he⟩ ⟨square.e24,rfl,rfl,hy.symm ▸ he⟩
  have hr : w%k = d := by rw [← hd, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hs]
  rw [hr]
  exact ⟨u,v,by omega,hv⟩

theorem remainder (hj : 0 < J) (hw : J*J ≤ w) : w%(w/J) = w%J := by
  have h : w%J < w/J := (Nat.mod_lt w hj).trans_le ((Nat.le_div_iff_mul_le hj).mpr hw)
  calc
    w%(w/J) = (w%J+J*(w/J))%(w/J) :=
      congrArg (fun z => z%(w/J)) (Nat.mod_add_div w J).symm
    _ = w%J := by rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h]

theorem fixed_scale {V : Web 4 X} (hj : 0 < J) (hw : J*J ≤ w)
    (h : Flow (w/J) (start w) V.cost) (nc : Noncrossing (V.Fat (w/J))) :
    ∃ u v : ℕ, u+v+w%J ≤ w ∧ V.cost = profile u v (w%J) := by
  simpa only [remainder hj hw] using residue h nc

end PrimeOrb.Flow
end

#print axioms PrimeOrb.Flow.collect
#print axioms PrimeOrb.Flow.values
#print axioms PrimeOrb.Flow.residue
#print axioms PrimeOrb.Flow.fixed_scale
