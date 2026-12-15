import ReturnClocks

noncomputable section
open Function Filter Set
open scoped Topology NNReal
namespace Dottie
variable {X : Type*} [MetricSpace X] {f : X → X} {A B C : Set X} {u v x y : X}
  {a b r n : ℕ}

structure Arc (f : X → X) (C A B : Set X) (a : ℕ) : Prop where
  positive : 0 < a
  maps : MapsTo (f^[a]) A B
  excludes : ∀ z ∈ A, ∀ i, 0 < i → i < a → f^[i] z ∉ C
  contracts : ∃ K : ℝ≥0, K < 1 ∧ LipschitzOnWith K (f^[a]) A

def Follows (f : X → X) (r : ℕ) (u x : X) :=
  Tendsto (fun k : ℕ => f^[r*k] u) atTop (𝓝 x)

theorem Follows.multiple (h : Follows f a u x) (hd : a ∣ r) (hr : 0 < r) :
    Follows f r u x := by
  obtain ⟨m,rfl⟩ := hd
  have hm : 0 < m := Nat.pos_of_mul_pos_left hr
  have ht : Tendsto (fun k : ℕ => m*k) atTop atTop :=
    tendsto_atTop_mono (fun k => Nat.le_mul_of_pos_left k hm) tendsto_id
  unfold Follows at *
  simpa only [comp_def,mul_assoc] using h.comp ht

theorem Arc.closedLoop (h : Arc f C A A a) (hc : IsComplete A) (hu : u ∈ A) :
    ∃ x ∈ A, f^[a] x = x ∧ ∀ v ∈ A, Follows f a v x := by
  obtain ⟨K,hk,hl⟩ := h.contracts
  have hh : ContractingWith K (h.maps.restrict _ _ _) :=
    ⟨hk,fun p q => hl p.property q.property⟩
  obtain ⟨z,hz,hfix,_,_⟩ := hh.exists_fixedPoint' hc h.maps hu (edist_ne_top _ _)
  refine ⟨z,hz,hfix,?_⟩
  intro v hv
  obtain ⟨w,hw,hfw,ht,_⟩ := hh.exists_fixedPoint' hc h.maps hv (edist_ne_top _ _)
  have heq : w = z := by
    by_contra he
    have d := hl.dist_le_mul w hw z hz
    rw [hfix.eq,hfw.eq] at d
    exact (not_lt_of_ge d) (mul_lt_of_lt_one_left (dist_pos.mpr he) hk)
  simpa only [Follows,iterate_mul,heq] using ht

theorem Arc.compose (h : Arc f C A B a) (k : Arc f C B A b) :
    ∃ D : Set X, Arc f D A A (a+b) := by
  obtain ⟨K,hk,hl⟩ := h.contracts
  obtain ⟨J,hj,hm⟩ := k.contracts
  refine ⟨∅,Nat.add_pos_left h.positive _,?_,fun _ _ _ _ _ => notMem_empty _,?_⟩
  · rw [Nat.add_comm,iterate_add]
    exact k.maps.comp h.maps
  · refine ⟨J*K,?_,?_⟩
    · exact lt_of_le_of_lt (mul_le_of_le_one_left (show 0 ≤ K from zero_le) hj.le) hk
    · rw [Nat.add_comm,iterate_add]
      exact hm.comp hl h.maps

/-- The marked pair approaches one phase on a positive even stride. -/
def Capture (f : X → X) (u v : X) (p : ℕ) :=
  ∃ z : X × X, minimalPeriod (pair f) z = p ∧
    ∃ N r : ℕ, 0 < r ∧ Tendsto (fun k : ℕ => (pair f)^[N+r*k] (u,v)) atTop (𝓝 z)

omit [MetricSpace X] in
theorem swap_period (f : X → X) (z : X × X) :
    minimalPeriod (pair f) z.swap = minimalPeriod (pair f) z := by
  have hs : Semiconj Prod.swap (pair f) (pair f) := fun _ => rfl
  exact minimalPeriod_eq_minimalPeriod_iff.mpr fun n =>
    ⟨fun h => h.map hs,fun h => h.map hs⟩

theorem Capture.swap (h : Capture f u v n) : Capture f v u n := by
  obtain ⟨z,hz,N,r,hr,ht⟩ := h
  refine ⟨z.swap,(swap_period f z).trans hz,N,r,hr,?_⟩
  have hs : Semiconj (@Prod.swap X X) (pair f) (pair f) := fun _ => rfl
  exact (continuous_swap.continuousAt.tendsto.comp ht).congr
    (fun k => hs.iterate_right (N+r*k) (u,v))

theorem aligned (h : Follows f r u x) (k : Follows f r v y)
    (_hr : 0 < r) (he : r % 2 = 0) :
    Tendsto (fun i : ℕ => (pair f)^[r*i] (u,v)) atTop (𝓝 (x,y)) := by
  apply (h.prodMk_nhds k).congr
  intro i
  rw [pair_iter, ite_eq_left (by rw [Nat.mul_mod,he]; simp)]

theorem even_case (h : Arc f (A ∪ B) A A a) (k : Arc f (A ∪ B) B B b)
    (ha : a % 2 = 0) (ca : IsComplete A) (cb : IsComplete B) (hu : u ∈ A) (hv : v ∈ B) :
    Capture f u v (Nat.lcm a b) := by
  obtain ⟨x,hx,ex,tx⟩ := h.closedLoop ca hu
  obtain ⟨y,hy,ey,ty⟩ := k.closedLoop cb hv
  have fx : First f (A ∪ B) x a :=
    ⟨Or.inl hx,h.positive,Or.inl (h.maps hx),h.excludes x hx⟩
  have fy : First f (A ∪ B) y b :=
    ⟨Or.inr hy,k.positive,Or.inr (k.maps hy),k.excludes y hy⟩
  have hp := Nat.lcm_pos h.positive k.positive
  have dl := Nat.dvd_lcm_left a b
  refine ⟨(x,y),separate fx fy ex ey ha,0,_,hp,?_⟩
  simp only [Nat.zero_add]
  exact aligned ((tx u hu).multiple dl hp) ((ty v hv).multiple (Nat.dvd_lcm_right _ _) hp)
    hp (Nat.mod_eq_zero_of_dvd (dvd_trans (Nat.dvd_of_mod_eq_zero ha) dl))

theorem exchange_case (h : Arc f (A ∪ B) A B a) (k : Arc f (A ∪ B) B A b)
    (ha : a % 2 = 1) (hb : b % 2 = 1) (ca : IsComplete A) (cb : IsComplete B)
    (hu : u ∈ A) (hv : v ∈ B) (hd : Disjoint A B) :
    Capture f u v (if a = b then a else a+b) := by
  obtain ⟨_,ab⟩ := h.compose k
  obtain ⟨_,ba⟩ := k.compose h
  obtain ⟨x,hx,ex,tx⟩ := ab.closedLoop ca hu
  obtain ⟨y,hy,ey,ty⟩ := ba.closedLoop cb hv
  have ee : f^[b] (f^[a] x) = x := by rw [← iterate_add_apply,Nat.add_comm,ex]
  have eq : f^[a] x = y := by
    have ef : IsPeriodicPt f (b+a) (f^[a] x) := by
      change f^[b+a] (f^[a] x) = _
      rw [Nat.add_comm,iterate_add_apply,ee]
    have tt := ty _ (h.maps hx)
    exact tendsto_nhds_unique (f:=fun i : ℕ => f^[(b+a)*i] (f^[a] x))
      (by simpa only [funext (fun i => (ef.mul_const i).eq)] using
        (tendsto_const_nhds (x:=f^[a] x) (f:=atTop (α:=ℕ)))) tt
  rw [eq] at ee
  have fx : First f (A ∪ B) x a :=
    ⟨Or.inl hx,h.positive,Or.inr (h.maps hx),h.excludes x hx⟩
  have fy : First f (A ∪ B) y b :=
    ⟨Or.inr hy,k.positive,Or.inl (k.maps hy),k.excludes y hy⟩
  refine ⟨(x,y),exchange fx fy eq ee ha hb (fun e => disjoint_left.mp hd hx (e.symm ▸ hy)),
    0,_,ab.positive,?_⟩
  simp only [Nat.zero_add]
  rw [Nat.add_comm b a] at ty
  exact aligned (tx u hu) (ty v hv) ab.positive (by omega)

theorem mixed_case (h : Arc f (A ∪ B) A A a) (k : Arc f (A ∪ B) B A b)
    (ha : a % 2 = 0) (hb : b % 2 = 1) (ca : IsComplete A)
    (hu : u ∈ A) (hv : v ∈ B) (cf : Continuous f) :
    Capture f u v (if 2*(b%a) = a then a/2 else a) := by
  obtain ⟨x,hx,ex,tx⟩ := h.closedLoop ca hu
  have fx : First f (A ∪ B) x a :=
    ⟨Or.inl hx,h.positive,Or.inl (h.maps hx),h.excludes x hx⟩
  refine ⟨(x,f^[b] x),onLoop (fx.period ex) h.positive ha hb,b,a,h.positive,?_⟩
  have tt := (cf.iterate b).continuousAt.tendsto.comp (tx u hu)
  apply ((tx _ (k.maps hv)).prodMk_nhds tt).congr
  intro i
  have hi : (b+a*i)%2 ≠ 0 := by rw [Nat.add_mod,Nat.mul_mod,ha,hb]; simp
  rw [pair_iter,ite_eq_right hi]
  exact Prod.ext (by rw [Nat.add_comm b (a*i),iterate_add_apply]) (by simp only [Function.comp_apply, iterate_add_apply])
end Dottie
