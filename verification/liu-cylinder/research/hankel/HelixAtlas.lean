import HelixPalette

/-! Count entire infinite grids of ordered lattice counts. -/
noncomputable section
namespace FieldTarget.CylinderThesis.Ellipse.Corners.Cube
open Crossing

abbrev Pattern := (Fin 3 → ℕ) → ℤ × ℤ

def layout (s : State) (k : Fin 3 → ℕ) : ℤ × ℤ :=
  let e := fun i => exponents s.1 i + k i
  let h := height e * (2*(s.1.2.2.2:ℤ))
  let d := factor e * s.2
  ((h+2*d)/3,(h-d)/3)

def carries (n : ℤ) (s : State) : Prop :=
  ∃ m : ℤ, free axes m ∧ n = scale axes (exponents s.1)*m ∧
    mass m = 2*(s.1.2.2.2:ℤ) ∧ diff m = s.2

theorem to_layout {n : ℤ} {s : State} (h : carries n s) : observe axes n = layout s := by
  obtain ⟨m,hf,rfl,hm,hd⟩ := h
  funext k
  obtain ⟨a,b⟩ := after axes_ok hf (exponents s.1) k
  rw [observe,← invert,b,a,hm,hd]
  rfl

theorem classify {n : ℤ} (hn : 0 < n) (h : mass n = 108) :
    ∃ s ∈ states, carries n s := by
  obtain ⟨m,e,hf,rfl⟩ := strip axes_ok hn.ne'
  have hp : 0 < m := pos_of_mul_pos_right hn (scale_positive axes_ok e).le
  obtain ⟨b,c,hm,hd⟩ := all_shapes m hp
  let u := b*c
  have hu : mass m = 2*(u:ℤ) := by rw [hm];simp [u,mul_assoc]
  obtain ⟨ha,_⟩ := arithmetic hf e u hu
  change Fin 3 → ℕ at e
  have he : (e 0+1)*(e 1+1)*(e 2+1)*u = 54 := by
    have : ((e 0:ℤ)+1)*(e 1+1)*(e 2+1)*u = 54 := by omega
    exact_mod_cast this
  have hpos : 0 < u := Nat.pos_of_mul_pos_left (by rw [he];decide)
  refine ⟨(profile e u,diff m),mem_states.mpr ⟨?_,?_⟩,m,hf,?_,hu,rfl⟩
  · exact row_mem (by omega) (by omega) (by omega) hpos he
  · exact (mem_colors hpos).mpr ⟨b,c,rfl,hd.symm⟩
  · simp only [back]

theorem profile_back {r : Row} (h : r ∈ rows 54) :
    profile (exponents r) r.2.2.2 = r := by
  obtain ⟨hx,hy,hz,_,_⟩ := row_data h
  simp [profile,exponents,Nat.sub_add_cancel hx,Nat.sub_add_cancel hy,Nat.sub_add_cancel hz]

theorem actual {s : State} (hs : s ∈ states) :
    ∃ n : ℤ, 0 < n ∧ mass n = 108 ∧ carries n s ∧ signal n = tag s.1 := by
  obtain ⟨hr,hc⟩ := mem_states.mp hs
  obtain ⟨hx,hy,hz,hu,hprod⟩ := row_data hr
  obtain ⟨b,c,he,hd⟩ := (mem_colors hu).mp hc
  have hbc : 0 < b*c := he.symm ▸ hu
  obtain ⟨hm,hf,h₁,h₂⟩ := core_read (Nat.pos_of_mul_pos_right hbc) (Nat.pos_of_mul_pos_left hbc)
  have hu' : mass (core b c) = 2*(s.1.2.2.2:ℤ) := by rw [h₁,← he,Nat.cast_mul,mul_assoc]
  obtain ⟨ha,hg⟩ := arithmetic hf (exponents s.1) s.1.2.2.2 hu'
  let n := scale axes (exponents s.1)*core b c
  have hh : mass n = 108 := by
    have he' : ((s.1.1:ℤ)*s.1.2.1*s.1.2.2.1*s.1.2.2.2) = 54 := by exact_mod_cast hprod
    change mass (scale axes (exponents s.1)*core b c) = _
    rw [ha]
    simp [exponents, Nat.cast_sub hx, Nat.cast_sub hy, Nat.cast_sub hz]
    linarith
  refine ⟨n,mul_pos (scale_positive axes_ok _) hm,hh,⟨core b c,hf,rfl,hu',h₂.trans hd⟩,?_⟩
  exact (hg hh).trans (congrArg tag (profile_back hr))

theorem signal_of_layout {x y : ℤ} (h : observe axes x = observe axes y) :
    signal x = signal y := by
  have f (k : Fin 3 → ℕ) := (same_channels (congrFun h k)).1
  have hz := f (fun _ => 0)
  have hl := f left
  have hr := f right
  simp [scale] at hz
  rw [locations.1] at hl
  rw [locations.2.1] at hr
  rw [signal_eq,signal_eq,hz,hl,hr]

theorem layout_injective : Set.InjOn layout {s | s ∈ states} := by
  intro s hs t ht he
  obtain ⟨x,_,_,hx,h₁⟩ := actual hs
  obtain ⟨y,_,_,hy,h₂⟩ := actual ht
  have hyx := (to_layout hx).trans (he.trans (to_layout hy).symm)
  have hr := unique (mem_states.mp hs).1 (mem_states.mp ht).1
    (h₁.symm.trans ((signal_of_layout hyx).trans h₂))
  refine Prod.ext hr ?_
  obtain ⟨a,ha,rfl,_,hda⟩ := hx
  obtain ⟨b,hb,rfl,_,hdb⟩ := hy
  rw [hr] at hyx
  let e := exponents t.1
  let k := step (chooseStep e)
  have hd := (same_channels (congrFun hyx k)).2
  rw [(after axes_ok ha e k).1,(after axes_ok hb e k).1,hda,hdb] at hd
  have hn : factor (fun i => e i + k i) ≠ 0 := by
    intro hf
    have := recover_sign e
    rw [hf] at this
    norm_num at this
  exact mul_left_cancel₀ hn hd

def patterns : Set Pattern := {g | ∃ n : ℤ, 0 < n ∧ mass n = 108 ∧ observe axes n = g}

theorem pattern_image : patterns = layout '' {s | s ∈ states} := by
  ext g
  constructor
  · rintro ⟨n,hn,hm,rfl⟩
    obtain ⟨s,hs,h⟩ := classify hn hm
    exact ⟨s,hs,(to_layout h).symm⟩
  · rintro ⟨s,hs,rfl⟩
    obtain ⟨n,hn,hm,h,_⟩ := actual hs
    exact ⟨n,hn,hm,to_layout h⟩

theorem exactly140 : patterns.ncard = 140 := by
  rw [pattern_image,layout_injective.ncard_image]
  have he : {s | s ∈ states} = (states.toFinset : Set State) := by ext; simp
  rw [he,Set.ncard_coe_finset,List.toFinset_card_of_nodup state_unique,state_count]

#print axioms classify
#print axioms actual
#print axioms layout_injective
#print axioms exactly140
end FieldTarget.CylinderThesis.Ellipse.Corners.Cube
