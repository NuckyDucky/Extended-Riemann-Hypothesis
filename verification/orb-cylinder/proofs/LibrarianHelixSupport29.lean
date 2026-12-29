import LibrarianHelixSums29
import Mathlib.Data.Nat.Factors

noncomputable section
namespace PrimeOrb.HelixSums29
open Finset FieldTarget.CylinderThesis.Ellipse
open FieldTarget.CylinderThesis.Ellipse.Corners
open FieldTarget.CylinderThesis.Ellipse.Corners.Census
variable {d N : ℕ} {ps : List ℕ}

def usable (p : Bool) (q : ℕ) : Bool := if p then decide (q%3 ≠ 1) else true
def factors (p : Bool) (N : ℕ) := N.primeFactorsList.filter (usable p)
def cost (p : Bool) (N : ℕ) := (factors p N).length
def changes (p : Bool) (t : Mask d) := univ.filter (fun i => t i ≠ p)

theorem cost_mul (p : Bool) {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    cost p (m*n) = cost p m + cost p n := by
  simpa only [cost, factors, List.filter_append, List.length_append] using
    ((Nat.perm_primeFactorsList_mul hm hn).filter (usable p)).length_eq

theorem cost_mono (p : Bool) {m n : ℕ} (hn : 0 < n) (hm : m ∣ n) :
    cost p m ≤ cost p n := by
  obtain ⟨b,rfl⟩ := hm
  obtain ⟨h1,h2⟩ := mul_ne_zero_iff.mp hn.ne'
  rw [cost_mul p h1 h2]
  omega

theorem cost_prod (p : Bool) (x : Point d) (hp : ∀ i, x i ≠ 0) (s : Finset (Fin d)) :
    cost p (∏ i ∈ s, x i) = ∑ i ∈ s, cost p (x i) := by
  induction s using Finset.induction_on with
  | empty => simp [cost, factors, Nat.primeFactorsList_one]
  | @insert i s hi ih =>
    rw [prod_insert hi, sum_insert hi, cost_mul p (hp i)
      (prod_ne_zero_iff.mpr fun j _ => hp j), ih]

private theorem residue (l : List ℕ) (h : l.filter (usable true) = []) : l.prod % 3 = 1 := by
  induction l with
  | nil => decide
  | cons q l ih =>
    have hh := List.filter_eq_nil_iff.mp h
    have hq : q%3 = 1 := by simpa [usable] using hh q (by simp)
    have hl := ih (List.filter_eq_nil_iff.mpr fun a ha => hh a (by simp [ha]))
    rw [List.prod_cons, Nat.mul_mod, hq, hl]

theorem component_cost {p t : Bool} {x : ℕ} (hx : x ≠ 0)
    (ht : t ≠ p) (hn : component p x t ≠ 0) : 1 ≤ cost p x := by
  by_contra h
  have h0 : factors p x = [] := List.length_eq_zero_iff.mp
    (show cost p x = 0 by omega)
  apply hn
  cases p
  · have ht' : t = true := by cases t <;> simp_all
    have he : x = 1 := by
      have heq : factors false x = x.primeFactorsList :=
        List.filter_eq_self.mpr fun _ _ => rfl
      have hnil : x.primeFactorsList = [] := heq.symm.trans h0
      exact ((Nat.primeFactorsList_eq_nil x).mp hnil).resolve_left hx
    subst x
    subst t
    norm_num [component,dual,axis,Fintype.sum_bool]
  · have ht' : t = false := by cases t <;> simp_all
    subst t
    have hr := residue x.primeFactorsList h0
    rw [Nat.prod_primeFactorsList hx] at hr
    have hr' : (x+1)%3 = 2 := by omega
    norm_num [component,dual,axis,Fintype.sum_bool,chi,hr,hr']

theorem support {x : Point d} (hn : 0 < N) (hx : weight x ∣ N)
    {p : Bool} {t : Mask d} (h : coef t (tensor p x) ≠ 0) :
    (changes p t).card ≤ cost p N := by
  have hp : ∀ i, x i ≠ 0 := fun i =>
    (Nat.pos_of_dvd_of_pos ((dvd_prod_of_mem x (mem_univ i)).trans hx) hn).ne'
  rw [coef_tensor] at h
  calc
    _ = ∑ _i ∈ changes p t, (1:ℕ) := by simp
    _ ≤ ∑ i ∈ changes p t, cost p (x i) := by
      refine sum_le_sum fun i hi => component_cost (hp i) (mem_filter.mp hi).2 ?_
      exact fun he => h (prod_eq_zero (mem_univ i) he)
    _ ≤ ∑ i, cost p (x i) :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (by intros; omega)
    _ = cost p (weight x) := (cost_prod p x hp univ).symm
    _ ≤ cost p N := cost_mono p hn hx

theorem changes_false (t : Mask d) : (changes false t).card = size t := by
  simp [changes,size]

theorem changes_true (t : Mask d) : size t + (changes true t).card = d := by
  simpa only [card_univ, Fintype.card_fin, changes, size] using
    card_filter_add_card_filter_not (s := (univ : Finset (Fin d))) (fun i => t i = true)

theorem recover_supported {x : Point d} (p : Bool) (hn : 0 < N) (hx : weight x ∣ N)
    (hd : cost false N + cost true N < d) :
    recover (cost false N) (tensor p x) = tensor p x := by
  funext j
  rw [recover, tensor_expand p x j]
  apply sum_congr rfl
  intro t _
  by_cases h : coef t (tensor p x) = 0
  · simp [h]
  have hb := support hn hx h
  have he : decide (cost false N < size t) = p := by
    cases p
    · rw [changes_false] at hb
      simp [not_lt.mpr hb]
    · have := changes_true t
      simp [show cost false N < size t by omega]
  rw [he]

theorem recover_all (hi : independent ps) (hn : 0 < N)
    (hd : cost false N + cost true N < ps.length)
    {f : Reading ps.length} (hf : f ∈ mixtures ps N) : recover (cost false N) f = f := by
  unfold mixtures at hf
  induction hf using Submodule.span_induction with
  | mem f h =>
    obtain ⟨g,hg,rfl⟩ := h
    obtain ⟨x,a,u,hx,he⟩ := trace_decomp hi hn hg
    change recover (cost false N) (fun j => (g j : ℝ)) = (fun j => (g j : ℝ))
    rw [he, recover_add, recover_smul, recover_smul,
      recover_supported false hn hx hd, recover_supported true hn hx hd]
  | zero => funext j; simp [recover,coef]
  | add f g _ _ hf hg => rw [recover_add,hf,hg]
  | smul r f _ hf => rw [recover_smul,hf]

theorem binary_of_lt (hi : independent ps) (hn : 0 < N)
    (hd : cost false N + cost true N < ps.length) :
    Set.InjOn (fun f : Reading ps.length => fun e : Mask ps.length => f (vertex e))
      (mixtures ps N : Set (Reading ps.length)) := by
  intro f hf g hg he
  have eq : recover (cost false N) f = recover (cost false N) g := by
    funext j
    unfold recover
    apply sum_congr rfl
    intro t _
    have hc : coef t f = coef t g :=
      sum_congr rfl fun e _ => congrArg (fun z => (∏ i, dual (t i) (e i))*z) (congrFun he e)
    rw [hc]
  exact (recover_all hi hn hd hf).symm.trans (eq.trans (recover_all hi hn hd hg))

#print axioms cost_mul
#print axioms support
#print axioms recover_supported
#print axioms recover_all
#print axioms binary_of_lt
end PrimeOrb.HelixSums29
end
