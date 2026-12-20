import HelixCountCodes

/-! A checkable certificate for the upper bound. -/
noncomputable section
namespace FieldTarget.CylinderThesis.Ellipse.Corners.Census
open Finset ArithmeticFunction
variable {N d m t : ℕ}


def codeValue (r : CountCode) (e : List ℕ) : ℤ :=
  let t := (List.zipWith (· + ·) r.1 e).prod
  r.2.1 * t + chi t * r.2.2

theorem zipped_weight (x e : Fin d → ℕ) :
    (List.zipWith (· + ·) (List.ofFn x) (List.ofFn e)).prod = weight (x+e) := by
  induction d with
  | zero => simp [weight]
  | succ d ih =>
    rw [List.ofFn_succ,List.ofFn_succ,List.zipWith_cons_cons,List.prod_cons,ih]
    rw [weight,weight,Fin.prod_univ_succ]
    rfl

variable {ps : List ℕ}

/-- The code evaluates to three times a count. No rounding or division
is needed to compare two evaluations. -/
theorem has_countCode (hi : independent ps) (hn : 0 < N) {f : Trace ps.length}
    (hf : f ∈ allTraces ps N) : ∃ r ∈ countCodes ps.length N,
      ∀ e, codeValue r (List.ofFn e) = 3*f e := by
  have rep : ∃ g ∈ grids ps N, ∃ c : ℤ, (c = 2 ∨ c = -1) ∧ ∀ j,
      3*f j = pairMass (g j) + c * pairDiff (g j) := by
    rcases hf with ⟨g,hg,rfl⟩|⟨g,hg,rfl⟩
    · exact ⟨g,hg,2,Or.inl rfl,fun j => by simp only [pairMass,pairDiff]; ring⟩
    · exact ⟨g,hg,-1,Or.inr rfl,fun j => by simp only [pairMass,pairDiff]; ring⟩
  obtain ⟨g,hg,c,hc,he⟩ := rep
  rw [grids_image hi hn] at hg
  obtain ⟨r,hr,rfl⟩ := hg
  obtain ⟨b,t,h,hs⟩ := hr
  refine ⟨_,countCodes_mem hn h hc,fun e => ?_⟩
  have hh : r ∈ marks ps.length N := ⟨b,t,h,hs⟩
  obtain ⟨h₁,h₂⟩ := read_shift hi hn hh e
  have hp : 0 < weight r.1 := Nat.pos_of_dvd_of_pos (show weight r.1 ∣ N from
    ⟨b*t,by rw [← mul_assoc,h]⟩) hn
  have hm : pairMass (draw N r e) = 2*(↑(b*t):ℤ) * weight (r.1+e) := by
    apply mul_right_cancel₀ (show (weight r.1 : ℤ) ≠ 0 by positivity)
    rw [h₁,← h]
    push_cast
    ring
  rw [he e,hm,h₂,hs,codeValue]
  dsimp only
  rw [zipped_weight]
  ring

/-- A finite certificate for separation of functions on all offsets. -/
theorem separates_of_codes (hi : independent ps) (hn : 0 < N)
    (q : Fin m → Fin ps.length → ℕ)
    (hc : ((countCodes ps.length N).map fun r =>
      List.ofFn (fun l => codeValue r (List.ofFn (q l)))).Nodup) :
    separates ps N q := by
  intro f hf g hg h
  obtain ⟨r,hr,hf⟩ := has_countCode hi hn hf
  obtain ⟨s,hs,hg⟩ := has_countCode hi hn hg
  have eq : r = s := List.inj_on_of_nodup_map hc hr hs (by
    apply congrArg List.ofFn
    funext l
    rw [hf,hg,show f (q l) = g (q l) from congrFun h l])
  subst s
  funext e
  exact mul_left_cancel₀ (by decide : (3:ℤ) ≠ 0) ((hf e).symm.trans (hg e))

#print axioms zipped_weight
#print axioms has_countCode
#print axioms separates_of_codes
end FieldTarget.CylinderThesis.Ellipse.Corners.Census
