import OAI.NumberTheory.Transcendence.Tensor.Diagonal.PatchDecoder

/-!
Broadcast one state along a disk.  Each successive vertex consumes one
boundary signal and repeats the same label.  The root supplies its weight.
The graft is the actual one from PatchNetwork.  Equality holds on arbitrary
natural boundary signals, including out-of-range ones.
-/
open OAI.NumberTheory.Transcendence.Tensor.Diagonal
open Patch Crossing Patch.Node
open Patch.Network (left right)

noncomputable section
namespace PrimeOrb.Broadcast

variable {b s : ℕ}

private theorem box_eval {k : ℕ} (hk : k ≤ 4) (f : Label b → List Signal)
    (len : ∀ i, (f i).length = k) (hf : Function.Injective f) (x : List Signal) :
    (box f (fun _ => 1)).eval (legs k) x =
      ∑ i, if f i = x then (1 : ℤ) else 0 := by
  by_cases h : ∃ i, f i = x
  · obtain ⟨i,rfl⟩ := h
    rw [Node.eval _ _ hk len hf i]
    simp [hf.eq_iff]
  · push Not at h
    simp only [h, ite_false, Finset.sum_const_zero]
    let A := box f (fun _ => 1)
    have eq (z : A.States) : (legs k).map (A.msg z) = f (z ()) := by
      apply List.ext_getElem
      · rw [List.length_map, len (z ()), legs, List.length_take, List.length_ofFn, min_eq_left hk]
      · intro i _ hi
        simp only [List.getElem_map, legs, List.getElem_take, List.getElem_ofFn]
        change (f (z ()))[i]?.getD _ = _
        rw [List.getElem?_eq_getElem hi]
        rfl
    change A.eval (legs k) x = 0
    let _ := Fintype.ofFinite A.States
    rw [Network.eval, finsum_eq_sum_of_fintype]
    exact Finset.sum_eq_zero fun z _ =>
      ite_eq_right fun hz => h (z ()) ((eq z).symm.trans hz.boundary)

private theorem chain (f : Label b → Fin s → Signal) (fit : ∀ i j, Fits b (f i j))
    (l : List (Fin s)) :
    ∃ (V : Type) (_ : Finite V) (A : Network V) (p : Dart V) (t : List (Dart V)),
      A.Good (p::t) ∧ (∀ v, (A.rule v).Small b) ∧
      (∀ a, A.msg a p ∈ Set.range (@diag b)) ∧
      t.length = l.length ∧ Nat.card V = l.length + 1 ∧
      ∀ x : Fin s → Signal, ∀ i : Label b,
      A.eval (p::t) (diag i :: l.map x) = if l.map (f i) = l.map x then 1 else 0 := by
  induction l with
  | nil =>
    let F (i : Label b) := [diag i]
    refine ⟨Unit, inferInstance, box F (fun _ => 1), port 0, [],
      good _ _ (by decide : 1 ≤ 4), small _ _ ?_ ?_ (by simp),
      (fun a => ⟨a (),rfl⟩), rfl, by simp, fun x i => ?_⟩
    · exact le_of_eq (Nat.card_fin _)
    · intro i z hz
      simp [F] at hz
      exact hz.symm ▸ fits_diag i
    · simp only [List.map_nil, ↓reduceIte]
      exact Node.eval _ _ (by decide : 1 ≤ 4) (fun _ => rfl)
        (fun _ _ e => diag_inj (List.cons.inj e).1) i
  | cons j l ih =>
    obtain ⟨V,_,A,p,t,ha,sa,ma,ht,hn,ev⟩ := ih
    let F (i : Label b) := [diag i, f i j, diag i]
    have inj : Function.Injective F := fun _ _ e => diag_inj (List.cons.inj e).1
    let C := box F (fun _ => 1)
    let J : C.Joint A [port 0,port 1] (port 2) [] p t := ⟨good _ _ (by decide : 3 ≤ 4), ha⟩
    have sc : ∀ v, (C.rule v).Small b := by
      refine small _ _ (le_of_eq (Nat.card_fin _)) ?_ (by simp)
      intro i z hz
      simp [F] at hz
      rcases hz with rfl | rfl | rfl
      · exact fits_diag i
      · exact fit i j
      · exact fits_diag i
    have legsEq : J.legs = left (port 0) :: left (port 1) :: t.map right := by
      simp [Network.Joint.legs]
    refine ⟨_, inferInstance, J.graft, left (port 0), left (port 1) :: t.map right,
      legsEq ▸ J.good, J.small sc sa, (fun a => ⟨a (.inl ()),rfl⟩),
      by simp [ht], by simp [Nat.card_sum, hn, Nat.add_comm], fun x i => ?_⟩
    rw [← legsEq, List.map_cons, List.map_cons]
    change J.graft.eval J.legs ([diag i, x j] ++ l.map x) = _
    rw [← List.append_nil ([_,_] ++ _), J.eval_graft diag diag_inj ma rfl (by simp [ht])]
    have help (a : Label b) :
        C.eval ([port 0,port 1] ++ [port 2]) ([diag i,x j] ++ [(diag a).swap]) =
          if f i j = x j ∧ i = a then 1 else 0 := by
      change (box F (fun _ => 1)).eval (legs 3) [diag i,x j,diag a] = _
      rw [box_eval (by decide) F (fun _ => rfl) inj]
      simp [F,diag_inj.eq_iff, ite_and]
    simp only [help, ev, List.cons.injEq]
    rw [Finset.sum_eq_single i]
    · by_cases h : f i j = x j <;> simp [h]
    · intro a _ ha
      simp [Ne.symm ha]
    · simp

theorem disk (hs : 0 < s) (f : Label b → Fin s → Signal)
    (fit : ∀ i j, Fits b (f i j)) (g : Label b → ℤ) (hg : ∀ i, |g i| ≤ 1) :
    ∃ t : Piece s, t.e = 0 ∧ (∀ v, (t.rule v).Small b) ∧
      ∀ x, t.eval x = ∑ i, g i * (if f i = x then 1 else 0) := by
  obtain ⟨V,_,A,p,t,ha,sa,ma,ht,hn,ev⟩ := chain f fit (List.ofFn id)
  simp only [List.length_ofFn,List.map_ofFn,Function.comp_id,List.ofFn_inj] at ht hn ev
  let F (i : Label b) := [diag i]
  let C := box F g
  let J : C.Joint A [] (port 0) [] p t := ⟨good _ _ (by decide : 1 ≤ 4), ha⟩
  have sc : ∀ v, (C.rule v).Small b := by
    refine small _ _ (le_of_eq (Nat.card_fin _)) ?_ hg
    intro i z hz
    simp [F] at hz
    exact hz.symm ▸ fits_diag i
  have len : J.legs.length = s := by simp [Network.Joint.legs, ht]
  have size : Nat.card (Unit ⊕ V) ≤ 3*s := by simp [Nat.card_sum]; omega
  obtain ⟨u,hu,su,he⟩ := J.graft.to_piece J.good len (J.small sc sa) size 0
  refine ⟨u,hu,su,fun x => ?_⟩
  rw [he, ← List.nil_append (List.ofFn _), ← List.append_nil ([] ++ _),
    J.eval_graft diag diag_inj ma rfl (by simp [ht])]
  apply Finset.sum_congr rfl
  intro i _
  rw [ev, diag_swap]
  congr 1
  exact Node.eval _ _ (by decide : 1 ≤ 4) (fun _ => rfl)
    (fun _ _ e => diag_inj (List.cons.inj e).1) i

end PrimeOrb.Broadcast
end

#print axioms PrimeOrb.Broadcast.disk
