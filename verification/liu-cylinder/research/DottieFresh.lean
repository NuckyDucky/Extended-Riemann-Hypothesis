import Mathlib.NumberTheory.Transcendental.Lindemann.Basic
import DottieTriplets
import Mathlib.RingTheory.Algebraic.Defs
noncomputable section
namespace FieldTarget.Spire.Wind.Fresh
open Polynomial

/-- The newest visit is the outermost constructor. True is +. -/
inductive History where
  | start (turn : ℤ)
  | visit (past : History) (plus : Bool) (turn : ℤ)

abbrev P := Polynomial ℤ
abbrev Triple := P × P × P
def digit (m : ℤ) := 1+4*m
def signed {R : Type} [Neg R] (b : Bool) (p : R) : R := if b then p else -p

def encode : History → Triple
  | .start m => (C (digit m),0,0)
  | .visit h b m =>
    let v := encode h
    (C (digit m) - X*v.2.2, signed b v.1, -signed b v.2.1)

def top (p : P) := constantCoeff p

theorem first (h : History) : ∃ m, top (encode h).1 = digit m := by
  cases h with
  | start m => exact ⟨m,by simp [encode,top]⟩
  | visit h b m => exact ⟨m,by simp [encode,top]⟩

theorem second (h : History) (b : Bool) :
    ∃ k, top (signed b (encode h).1) = signed b (digit k) := by
  obtain ⟨k,hk⟩ := first h
  refine ⟨k,?_⟩
  cases b <;> simp [signed,top] at hk ⊢ <;> omega

theorem present (h : History) (b : Bool) : signed b (encode h).1 ≠ 0 := by
  intro e
  obtain ⟨m,hm⟩ := second h b
  rw [e] at hm
  cases b <;> simp [top,signed,digit] at hm <;> omega

theorem injective : Function.Injective encode := by
  intro a
  induction a with
  | start m =>
    rintro (⟨n⟩|⟨g,c,n⟩) e
    · have h := congrArg (fun v : Triple => top v.1) e
      simp [encode,top,digit] at h
      congr 1
    · exact False.elim (present g c (congrArg (fun v : Triple => v.2.1) e).symm)
  | visit h b m ih =>
    rintro (⟨n⟩|⟨g,c,n⟩) e
    · exact False.elim (present h b (congrArg (fun v : Triple => v.2.1) e))
    have e1 := congrArg (fun v : Triple => top v.1) e
    simp [encode,top,digit] at e1
    have mn : m = n := by omega
    subst n
    have e2 : signed b (encode h).1 = signed c (encode g).1 :=
      congrArg (fun v : Triple => v.2.1) e
    obtain ⟨k,hk⟩ := second h b
    obtain ⟨l,hl⟩ := second g c
    rw [e2,hl] at hk
    have bc : b = c := by
      cases b <;> cases c <;> simp [signed,digit] at hk ⊢ <;> omega
    subst c
    have e3 : -signed b (encode h).2.1 = -signed b (encode g).2.1 :=
      congrArg (fun v : Triple => v.2.2) e
    have e4 : C (digit m)-X*(encode h).2.2 = C (digit m)-X*(encode g).2.2 :=
      congrArg Prod.fst e
    have last := mul_left_cancel₀ (X_ne_zero (R := ℤ)) (sub_right_injective e4)
    have hg : h = g := by
      apply ih
      cases b <;> simp [signed] at e2 e3 <;> exact Prod.ext e2 (Prod.ext e3 last)
    rw [hg]

def evaluate (t : ℝ) (h : History) : ℝ × ℝ × ℝ :=
  let p := encode h
  (aeval t p.1,aeval t p.2.1,aeval t p.2.2)

theorem recover_all (t : ℝ) (ht : Transcendental ℤ t) :
    Function.Injective (evaluate t) := by
  have h (p q : P) (e : aeval t p = aeval t q) : p = q := by
    apply sub_eq_zero.mp
    apply (transcendental_iff.mp ht)
    rw [map_sub,e,sub_self]
  intro x y e
  exact injective (Prod.ext (h _ _ (Prod.mk.inj e).1)
    (Prod.ext (h _ _ (Prod.mk.inj (Prod.mk.inj e).2).1)
      (h _ _ (Prod.mk.inj (Prod.mk.inj e).2).2)))

def dir (b : Bool) : ℝ := signed b 1
def stamp (m : ℤ) (z : D) : D :=
  box z.fst (z.snd + (⟨-quarter * (digit m : ℝ),0,0,0⟩ : H))

def run : History → D
  | .start m => stamp m (plain axisJ)
  | .visit h b m => stamp m (edge (dir b) (run h))

def frame (j : Bool) (b : ℝ) (v : ℝ × ℝ × ℝ) : D :=
  (if j then J else K) b (-quarter*v.1) (-quarter*v.2.1)
    (-quarter^2*b*v.2.2) 0

theorem frame_step (j : Bool) (b : ℝ) (hb : sign b) (h : History) (c : Bool) (m : ℤ) :
    let a := quarter^2
    stamp m (edge (dir c) (frame j b (evaluate a h))) =
      frame (!j) (if j then dir c*b else -(dir c*b)) (evaluate a (.visit h c m)) := by
  have hc : sign (dir c) := by cases c <;> simp [dir,sign,signed]
  intro a
  cases j
  · simp only [frame, Bool.false_eq_true, ite_false, Bool.not_false, ite_true,fromK hb hc]
    apply TrivSqZeroExt.ext
    · rfl
    · rcases hb with rfl|rfl <;> cases c <;> apply Quaternion.ext <;>
        simp [stamp,J,box,evaluate,encode,dir,signed,a] <;> ring
  · simp only [frame, Bool.false_eq_true, ite_false, Bool.not_true, ite_true,fromJ hb hc]
    apply TrivSqZeroExt.ext
    · rfl
    · rcases hb with rfl|rfl <;> cases c <;> apply Quaternion.ext <;>
        simp [stamp,K,box,evaluate,encode,dir,signed,a] <;> ring

theorem frame_exists (h : History) :
    ∃ j b, sign b ∧ run h = frame j b (evaluate (quarter^2) h) := by
  induction h with
  | start m =>
    refine ⟨true,1,Or.inl rfl,?_⟩
    apply TrivSqZeroExt.ext
    · rfl
    · apply Quaternion.ext <;> simp [run,stamp,plain,frame,box,J,evaluate,encode]
  | visit h c m ih =>
    obtain ⟨j,b,hb,h⟩ := ih
    have hc : sign (dir c) := by cases c <;> simp [dir,sign,signed]
    refine ⟨!j, if j then dir c*b else -(dir c*b),?_,?_⟩
    · split
      · exact hc.mul hb
      · exact (hc.mul hb).neg
    rw [run,h,frame_step j b hb]

def observe (z : D) : ℝ × ℝ × ℝ :=
  (z.snd.re/(-quarter),z.snd.imI/(-quarter),
    (z.fst.imJ*z.snd.imJ+z.fst.imK*z.snd.imK)/(-quarter^2))

theorem observe_run (h : History) : observe (run h) = evaluate (quarter^2) h := by
  obtain ⟨j,b,hb,he⟩ := frame_exists h
  rw [he]
  have ha : quarter ≠ 0 := by unfold quarter; positivity
  rcases hb with rfl|rfl <;> cases j <;> simp [observe,frame,K,J,box] <;> field_simp

theorem quarter_injective (ht : Transcendental ℤ (quarter^2)) :
    Function.Injective run := by
  intro h g e
  apply recover_all _ ht
  rw [← observe_run,← observe_run,e]

/-- At the actual quarter-turn, Mathlib's transcendence theorem supplies the
evaluation hypothesis. The history uses a fresh mark at every step. -/
theorem run_injective : Function.Injective run := by
  apply quarter_injective
  apply Transcendental.pow _ (by decide)
  intro ha
  apply Real.transcendental_pi
  have hd : quarter + quarter = Real.pi := by unfold quarter; ring
  rw [← hd]
  exact ha.add ha

/-- Real-coordinate representatives of the recorded turnRotor and -i times it. -/
def rotor (s : ℝ) : H := ⟨1/2,s/2,s/2,-1/2⟩

def axisFrame (ρ x y z : ℝ) : H := ⟨0,x,-quarter*z/ρ,-ρ*y⟩

theorem third_power {s : ℝ} (hs : sign s) : rotor s ^ 3 = -1 := by
  rcases hs with rfl|rfl <;> apply Quaternion.ext <;> norm_num [rotor,pow_succ]

theorem axis_turn {s : ℝ} (hs : sign s) (ρ x y z : ℝ)
    (hρ : 0 < ρ) (hc : ρ^3 = quarter^2) :
    axisFrame ρ (-quarter*z) (s*x) (-s*quarter*y) =
      ρ • (rotor s * axisFrame ρ x y z * star (rotor s)) := by
  have ha : 0 < quarter := by unfold quarter; positivity
  rcases hs with rfl|rfl <;> apply Quaternion.ext <;>
    simp [rotor,axisFrame] <;> field_simp <;> ring_nf <;> simp [hc, mul_comm]

end FieldTarget.Spire.Wind.Fresh
end
#print axioms FieldTarget.Spire.Wind.Fresh.injective
#print axioms FieldTarget.Spire.Wind.Fresh.quarter_injective
#print axioms FieldTarget.Spire.Wind.Fresh.axis_turn
#print axioms FieldTarget.Spire.Wind.Fresh.third_power
#print axioms FieldTarget.Spire.Wind.Fresh.run_injective
