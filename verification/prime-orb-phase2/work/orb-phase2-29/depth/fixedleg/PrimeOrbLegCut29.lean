import PrimeOrbLegOrbits29

/-!
# Interval charge with one or two endpoints removed

Adapted from PrimeOrbCut29 and OpenAI math, Tensor/Diagonal/PatchPolygon,
revision 0a7d702ba75db81ba09de7600adeefcd637588c1 (Apache-2.0).
-/
noncomputable section
namespace PrimeOrb.Leg
open Finset Filter
open OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch
open scoped Classical
set_option linter.concreteInstances false
set_option maxHeartbeats 2200000
set_option maxRecDepth 6500

variable {N w s C a b k : ℕ} {X : Space}

def limit (N : ℕ) :=
  max (3*Cut.count (N-2)/968) (3*Cut.count (N-1)/983) + 1

theorem pos (N : ℕ) : 0 < limit N := Nat.succ_pos _

def core (N a b : ℕ) := univ.filter (fun i : Fin N => i.val ≠ a ∧ i.val ≠ b)
def pairs (N a b : ℕ) := univ.filter fun e : Edge N => Edge.cuts (band a b) e ∧
    e.src ≠ a ∧ e.src ≠ b ∧ e.tgt ≠ a ∧ e.tgt ≠ b

theorem core_two (ha : a < b) (hb : b < N) : (core N a b).card ≤ N-2 := by
  let A : Fin N := ⟨a,ha.trans hb⟩
  let B : Fin N := ⟨b,hb⟩
  have ne : B ≠ A := fun h => ha.ne' (congrArg Fin.val h)
  have h : core N a b = ((univ : Finset (Fin N)).erase A).erase B := by
    ext i
    simp [core,A,B,Fin.ext_iff,and_comm]
  rw [h,card_erase_of_mem (mem_erase.mpr ⟨ne,mem_univ _⟩),
    card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
  omega

theorem core_one (ha : a < N) : (core N a b).card ≤ N-1 := by
  let A : Fin N := ⟨a,ha⟩
  have h : core N a b ⊆ (univ : Finset (Fin N)).erase A := by
    intro i hi
    exact mem_erase.mpr ⟨fun e => (mem_filter.mp hi).2.1 (congrArg Fin.val e),mem_univ _⟩
  refine (card_le_card h).trans ?_
  rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]

theorem pair_bound {m : ℕ} (size : (core N a b).card ≤ m) :
    (pairs N a b).card ≤ Cut.count m := by
  let S := band a b
  let I := (core N a b).filter fun i => S i.val
  let J := (core N a b).filter fun i => ¬ S i.val
  let f (e : Edge N) := if S e.src then e.code else e.code.swap
  have inv (e : Edge N) : (min (f e).1 (f e).2, max (f e).1 (f e).2) = e.code := by
    have h : e.code.1 ≤ e.code.2 := e.le
    dsimp [f]
    split
    · exact Prod.ext (min_eq_left h) (max_eq_right h)
    · exact Prod.ext (min_eq_right h) (max_eq_left h)
  have inj : Function.Injective f := by
    intro e d he
    apply Edge.inj
    rw [← inv e,← inv d,he]
  have inside : Set.MapsTo f ((pairs N a b) : Set (Edge N)) (↑(I ×ˢ J) : Set (Fin N × Fin N)) := by
    intro e he
    obtain ⟨hcut,e₁,e₂,e₃,e₄⟩ := (mem_filter.mp he).2
    change (S e.src != S e.tgt) = true at hcut
    cases ha : S e.src <;> cases hb : S e.tgt <;>
      simp [ha,hb] at hcut <;> simp [I,J,f,core,ha,hb,Edge.code,e₁,e₂,e₃,e₄]
  refine (card_le_card_of_injOn f inside inj.injOn).trans ?_
  rw [card_product,Cut.count,Nat.le_div_iff_mul_le (by decide : 0 < 4)]
  have h : I.card+J.card ≤ m := (card_filter_add_card_filter_not (s := core N a b) (fun i => S i.val)).trans_le size
  refine le_trans ?_ (Nat.mul_le_mul h h)
  zify
  nlinarith only [sq_nonneg ((I.card:ℤ)-J.card)]

def charge (W : Web N X) (a b : ℕ) :=
  ∑ e, if Edge.cuts (band a b) e then W.d e else 0

theorem split_charge (W : Web N X) (h : Allowed (W.Fat k) a b) :
    charge W a b ≤ W.cost (inc a) + W.cost (inc b) + (pairs N a b).card*k := by
  suffices ∀ e, (if Edge.cuts (band a b) e then W.d e else 0)
      ≤ W.d e * inc a e + W.d e * inc b e + (if e ∈ pairs N a b then k else 0) by
    unfold charge
    refine (sum_le_sum (fun e _ => this e)).trans ?_
    rw [sum_add_distrib,sum_add_distrib,← sum_filter,sum_const,smul_eq_mul,
      filter_mem_eq_inter,univ_inter]
    exact le_rfl
  intro e
  by_cases touch : a = e.src ∨ a = e.tgt ∨ b = e.src ∨ b = e.tgt
  · have hi : 1 ≤ inc a e + inc b e := by
      rcases touch with t|t|t|t <;> unfold inc <;> rw [ite_eq_left t] <;> omega
    rw [← mul_add]
    have := Nat.le_mul_of_pos_right (W.d e) hi
    split <;> omega
  split
  next hcut =>
    have he := e.le
    have mem : e ∈ pairs N a b := by
      rw [pairs,mem_filter]
      exact ⟨mem_univ _,hcut,by omega,by omega,by omega,by omega⟩
    rw [ite_eq_left mem]
    by_cases hd : k ≤ W.d e
    · have hall := h _ _ ⟨e,rfl,rfl,hd⟩
      have : ¬((a ≤ e.src ∧ e.src < b) ↔ (a ≤ e.tgt ∧ e.tgt < b)) := by
        intro eq
        simp [Edge.cuts, band, eq] at hcut
      omega
    · omega
  next => exact Nat.zero_le _

def radius (w : ℕ) := 998*w/3

theorem radius_small (w : ℕ) : 3*radius w+2*w ≤ 1000*w := by unfold radius; omega

theorem allowance (hk : k = w/limit N) (W : Web N X)
    (load : ∀ i, W.cost (inc i) ≤ 5*w) (hall : Allowed (W.Fat k) a b) :
    charge W a b + k/3 ≤ radius w := by
  have rule (A B : ℕ) (h : 3*A+1 ≤ B*limit N) : 3*(A*k)+k ≤ B*w := by
    calc
      _ = (3*A+1)*k := by ring
      _ ≤ B*limit N*k := Nat.mul_le_mul_right _ h
      _ ≤ _ := by rw [mul_assoc,hk]; exact Nat.mul_le_mul_left _ (Nat.mul_div_le ..)
  unfold radius
  by_cases good : a < b ∧ a < N
  · have hint := split_charge W hall
    have ha := load a
    by_cases hb : b < N
    · have hc := load b
      have p := Nat.mul_le_mul_right k (pair_bound (core_two good.1 hb))
      have := rule (Cut.count (N-2)) 968 (by unfold limit; omega)
      omega
    · have hz : W.cost (inc b) = 0 := by
        refine sum_eq_zero fun e _ => ?_
        have := e.lt
        have := e.le
        simp [inc,show b ≠ e.src by omega,show b ≠ e.tgt by omega]
      have p := Nat.mul_le_mul_right k (pair_bound (b := b) (core_one good.2))
      have := rule (Cut.count (N-1)) 983 (by unfold limit; omega)
      omega
  · have hz : charge W a b = 0 := by
      refine sum_eq_zero fun e _ => ?_
      have := e.lt
      have := e.le
      simp [Edge.cuts,band,show ¬(a ≤ e.src ∧ e.src < b) by omega,
        show ¬(a ≤ e.tgt ∧ e.tgt < b) by omega]
    have kw : k ≤ w := hk.trans_le (Nat.div_le_self ..)
    omega

open Polygon
variable {P : Polygon N w s}

theorem span (h : P.Small C) (load : ∀ i, P.web.cost (inc i) ≤ 5*w)
    (hk : k = w/limit N) (hall : Allowed (P.web.Fat k) a b)
    (hsave : (2*C)*w + radius w + 2 ≤ 2^(k/3)) :
    Spanned P.eval (radius w) (interval s a b) := by
  classical
  let S := band a b
  let good (t : P.web.Tag S) z := P.web.Ok z ∧ P.web.tag S z = t
  let kernel t z := if good t z then P.g z else 0
  let part t (x : Bdy w s) := ∑ y : P.Ω.el, kernel t (x,y)
  have sep t : SeparableAt S (kernel t) :=
    (P.sep S).mask (good t) (fun _ _ => P.web.rect)
  have sp (x y : Bdy w s) :
      splice (interval s a b) x y = (terminal w s).mix S x y := by
    funext i
    change (if _ then _ else _) = if S i.val then x i else y i
    simp [mem_interval, S, band]
  refine spanned_of_decomp part ?_ (fun t x => h.sum_bound (fun y => good t (x,y)) x) ?_ ?_
  · intro x
    unfold eval part
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro y _
    by_cases hy : P.web.Ok (x,y) <;> simp [kernel,good,hy]
  · intro t x y
    rw [sp,sp]
    exact (sep t).trace x y
  · have ht : Fintype.card (P.web.Tag S) ≤
        2^(∑ e, (if Edge.cuts S e then P.web.d e else 0)) := by
      have same (α : Type) (m n : Fintype α) :
          @Fintype.card α m = @Fintype.card α n :=
        congrArg (@Fintype.card α) (Subsingleton.elim m n)
      exact ((same _ _ _).trans (Web.card_tag P.web S)).le
    refine (Nat.mul_le_mul hsave ht).trans ?_
    rw [← pow_add,add_comm (k/3)]
    exact Nat.pow_le_pow_right (by decide) (allowance hk _ load hall)

theorem thin (h : P.Small C) (load : ∀ i, P.web.cost (inc i) ≤ 5*w) (hk : k = w/limit N)
    (hs : 0 < s) (hsN : s ≤ N) (hsave : (2*C)*w + radius w + 2 ≤ 2^(k/3))
    (hplan : Noncrossing (P.web.Fat k)) :
    Thin P.eval (radius w) (List.ofFn id) := by
  refine thin_noncrossing hplan hs hsN ?_ (fun _ _ ha => span h load hk ha hsave)
  rintro _ _ ⟨e,rfl,rfl,_⟩
  exact e.lt

end PrimeOrb.Leg
end
#print axioms PrimeOrb.Leg.thin
