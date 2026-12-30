import PrimeOrbEnergy29

/-!
# Counting only strands that cross a cut

The allowed-cut and interval decompositions follow OpenAI math,
Tensor/Diagonal/PatchPolygon, revision 0a7d702ba75db81ba09de7600adeefcd637588c1
(Apache-2.0). We charge an unordered crossing only once and reserve the
width actually needed to pass through Thin.expand.
-/
noncomputable section
namespace PrimeOrb.Cut
open Finset Filter
open OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch
open scoped Classical
set_option linter.concreteInstances false
set_option maxHeartbeats 1600000

variable {N w s C a b k : ℕ} {X : Space}

def count (N : ℕ) := N*N/4
def divisor (N : ℕ) := count N / 268 + 1

theorem divisor_pos (N : ℕ) : 0 < divisor N := Nat.succ_pos _

theorem permit (N : ℕ) : count N + 1 ≤ 268 * divisor N := by
  unfold divisor
  omega

theorem cuts (N : ℕ) (S : Slice) :
    (univ.filter (fun e : Edge N => Edge.cuts S e)).card ≤ count N := by
  let I := univ.filter fun i : Fin N => S i.val
  let A := univ.filter (fun e : Edge N => Edge.cuts S e)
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
  have inside : Set.MapsTo f (A : Set (Edge N)) (↑(I ×ˢ Iᶜ) : Set (Fin N × Fin N)) := by
    intro e he
    cases ha : S e.src <;> cases hb : S e.tgt <;>
      simp [A,Edge.cuts,ha,hb] at he <;> simp [I,f,ha,hb,Edge.code]
  refine (card_le_card_of_injOn f inside inj.injOn).trans ?_
  rw [card_product,card_compl,Fintype.card_fin]
  have h : I.card ≤ N := (card_le_univ I).trans_eq (Fintype.card_fin N)
  unfold count
  rw [Nat.le_div_iff_mul_le (by decide : 0 < 4)]
  have sq (x y : ℕ) : x*y*4 ≤ (x+y)*(x+y) := by
    have h' : (x:ℤ)*y*4 ≤ (x+y)*(x+y) := by
      nlinarith only [sq_nonneg ((x:ℤ)-y)]
    exact_mod_cast h'
  simpa only [Nat.add_sub_of_le h] using sq I.card (N-I.card)

theorem tag_charge (W : Web N X) (h : Allowed (W.Fat k) a b) :
    ∑ e, (if Edge.cuts (band a b) e then W.d e else 0)
    ≤ W.cost (inc a) + W.cost (inc b) + count N * (k-1) := by
  suffices ∀ e, (if Edge.cuts (band a b) e then W.d e else 0)
      ≤ W.d e * inc a e + W.d e * inc b e +
        (if Edge.cuts (band a b) e then k-1 else 0) by
    refine (sum_le_sum (fun e _ => this e)).trans ?_
    rw [sum_add_distrib, sum_add_distrib, ← sum_filter, sum_const, smul_eq_mul]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (cuts _ _)) _
  intro e
  split
  next hcut =>
    by_cases hd : k ≤ W.d e
    · have hall := h _ _ ⟨e,rfl,rfl,hd⟩
      have he := e.le
      have touch : a = e.src ∨ a = e.tgt ∨ b = e.src ∨ b = e.tgt := by
        have : ¬((a ≤ e.src ∧ e.src < b) ↔ (a ≤ e.tgt ∧ e.tgt < b)) := by
          intro eq
          simp [Edge.cuts, band, eq] at hcut
        omega
      have hi : 1 ≤ inc a e + inc b e := by
        rcases touch with t|t|t|t <;> unfold inc <;> rw [ite_eq_left t] <;> omega
      rw [← mul_add]
      exact (Nat.le_mul_of_pos_right _ hi).trans (Nat.le_add_right ..)
    · omega
  next => exact Nat.zero_le _

theorem allowance (hk : k = w/divisor N) (W : Web N X)
    (load : ∀ i, W.cost (inc i) ≤ 32*w) (hall : Allowed (W.Fat k) a b) :
    (∑ e, (if Edge.cuts (band a b) e then W.d e else 0)) + k ≤ 332*w := by
  have cost : (count N+1)*k ≤ 268*w := by
    apply (Nat.mul_le_mul_right _ (permit _)).trans
    rw [mul_assoc,hk]
    exact Nat.mul_le_mul_left _ (Nat.mul_div_le ..)
  rw [add_mul,one_mul] at cost
  have hint := tag_charge W hall
  have gap : count N*(k-1) ≤ count N*k := Nat.mul_le_mul_left _ (Nat.sub_le ..)
  have ha := load a
  have hb := load b
  omega

open Polygon
variable {P : Polygon N w s}

theorem span (h : P.Small C)
    (hk : k = w/divisor N) (hall : Allowed (P.web.Fat k) a b)
    (hsave : (2*C)*w + 332*w + 2 ≤ 2^k) :
    Spanned P.eval (332*w) (interval s a b) := by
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
    rw [← pow_add,add_comm k]
    exact Nat.pow_le_pow_right (by decide) (allowance hk _ h.load hall)

theorem thin (h : P.Small C) (hk : k = w/divisor N)
    (hs : 0 < s) (hsN : s ≤ N) (hsave : (2*C)*w + 332*w + 2 ≤ 2^k)
    (hplan : Noncrossing (P.web.Fat k)) :
    Thin P.eval (332*w) (List.ofFn id) := by
  refine thin_noncrossing hplan hs hsN ?_ (fun _ _ ha => span h hk ha hsave)
  rintro _ _ ⟨e,rfl,rfl,_⟩
  exact e.lt

/-- A 332w-bit decoder consumes only 998w of a 1000w piece budget. -/
theorem approximate {n d b : ℕ} (h : Thin P.eval b (List.ofFn id))
    (hb : 3*b+2*w ≤ 1000*w) (hP : P.Small C) (hd : 2*C*w+1 ≤ 2^d) :
    P.Approx n d := by
  obtain ⟨t,ht,_,eq⟩ := h.expand 0 _ hP.eval_bound
  simp only [zpow_zero,one_mul] at eq
  exact ⟨_, inferInstance, t, by simpa, fun i => (ht i).mono hb,
    fun x => by rw [← eq]; exact Almost.refl ..⟩

theorem small_arity {n d : ℕ} (hP : P.Small C) (hs : 0 < s)
    (hs' : s ≤ 166) (hd : 2*C*w+1 ≤ 2^d) : P.Approx n d := by
  refine approximate (thin_wide P.eval hs) ?_ hP hd
  have := Nat.mul_le_mul_left (2*w) hs'
  omega

end PrimeOrb.Cut
end

#print axioms PrimeOrb.Cut.cuts
#print axioms PrimeOrb.Cut.tag_charge
#print axioms PrimeOrb.Cut.allowance
#print axioms PrimeOrb.Cut.thin
#print axioms PrimeOrb.Cut.approximate
#print axioms PrimeOrb.Cut.small_arity
