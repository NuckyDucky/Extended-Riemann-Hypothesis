import Cold
import Mathlib.LinearAlgebra.Matrix.Rank

/-! Column rank controls signed row compression on an arbitrary finite integer matrix. -/
noncomputable section
namespace PrimeOrb.Barrier
open Filter OAI.NumberTheory.Transcendence.Tensor.Diagonal
open Grammar Grammar.Params Patch Crossing
open private Patch.Piece.masked Patch.Piece.Bounds.masked Patch.mask_id
  Patch.partition_mask Patch.Legal Patch.to_bdy
  from OAI.NumberTheory.Transcendence.Tensor.Diagonal.PatchFinish
set_option maxRecDepth 6400
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 6100
set_option linter.concreteInstances false

def flatten {X Y : Type} (A : X → Y → ℤ) : Matrix X Y ℚ :=
  Matrix.of fun x y => (A x y : ℚ)

theorem signed_rank {X Y : Type} [Fintype X] [Fintype Y] (A : X → Y → ℤ)
    {b d : ℕ} (bound : ∀ x y, |A x y| ≤ 2^b)
    (small : (b+d+2)*(flatten A).rank ≤ 2^d) :
    ∃ (I : Type) (_ : Fintype I) (rep : I → X),
      Fintype.card I ≤ 2^d ∧ ∀ x, ∃ c : I → ℤ, (∀ i, |c i| ≤ 1) ∧
        ∀ y, A x y = ∑ i, A (rep i) y * c i := by
  classical
  let col := (flatten A).col
  obtain ⟨J,a,inj,spans,li⟩ := exists_linearIndependent' ℚ col
  let := Fintype.ofInjective a inj
  have card : Fintype.card J = (flatten A).rank := by
    rw [← finrank_span_eq_card li, spans]
    rfl
  obtain ⟨I,_,rep,hc,h⟩ := signed_family (fun x j => A x (a j))
    (fun x j => bound x (a j)) (d := d) (by rw [card]; exact small)
  refine ⟨I,inferInstance,rep,hc,fun x => ?_⟩
  obtain ⟨c,hc',eq⟩ := h x
  refine ⟨c,hc',fun y => ?_⟩
  have linear (f : X → ℚ) (hf : f ∈ Submodule.span ℚ (Set.range (col ∘ a))) :
      f x = ∑ i, f (rep i) * (c i : ℚ) := by
    induction hf using Submodule.span_induction with
    | mem f hf =>
      obtain ⟨j,rfl⟩ := hf
      change (A x (a j) : ℚ) = ∑ i, (A (rep i) (a j) : ℚ) * c i
      exact_mod_cast eq j
    | zero => simp
    | add f g _ _ ih jh => simp [ih,jh,add_mul,Finset.sum_add_distrib]
    | smul z f _ ih => simp [ih,Finset.mul_sum,mul_assoc]
  have z := linear (col y) (by rw [spans]; exact Submodule.subset_span ⟨y,rfl⟩)
  change (A x y : ℚ) = ∑ i, (A (rep i) y : ℚ) * c i at z
  exact_mod_cast z

variable {s w : ℕ} {p : Params}

def cut {W : ℕ} (τ : Bdy W s → ℤ) (l : List (Fin s)) :=
  flatten (fun x y => τ (splice l x y))

theorem signed_cut {W d b : ℕ} {τ : Bdy W s → ℤ} {l : List (Fin s)}
    (bound : ∀ x, |τ x| ≤ 2^b) (small : (b+d+2)*(cut τ l).rank ≤ 2^d) :
    Spanned τ d l := by
  obtain ⟨I,_,rep,hc,h⟩ := signed_rank (fun x y => τ (splice l x y))
    (fun _ _ => bound _) small
  exact spanned_of_small_family rep hc h

/-- Consecutive suffixes plus individual leaves suffice. -/
theorem comb {W d : ℕ} {τ : Bdy W s → ℤ} {l : List (Fin s)}
    (hl : l.Nodup) (pos : 0 < l.length)
    (leaves : ∀ k, Spanned τ d [k])
    (tails : ∀ n < l.length, Spanned τ d (l.drop n)) : Thin τ d l := by
  induction l with
  | nil => simp at pos
  | cons k l ih =>
    have hk := Thin.leaf k (leaves k)
    by_cases a : l = []
    · subst l; exact hk
    obtain ⟨hn,hd⟩ := List.nodup_cons.mp hl
    apply hk.fork (ih hd (List.length_pos_iff.mpr a) (fun n h => tails (n+1) (by simpa)))
      (fun _ hx => (List.mem_singleton.mp hx).symm ▸ hn)
    exact tails 0 pos

def Instance.table (x : Instance p w) (y : Bdy (patchBits w) x.s) :=
  x.G.partition x.r x.leg (encode y)

theorem Instance.bound (x : Instance p w) (y) : |x.table y| ≤ 2^(2*p.K*w) := by
  refine (Map.abs_partition_le _ _ _ _ x.small).trans (pow_le_pow_right₀ (by decide) ?_)
  rw [patchBits,mul_assoc,mul_assoc,mul_comm w]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ x.cap)

theorem Instance.thick (x : Instance p w) (hm : p.K ≤ p.M)
    (grow : 2*p.K*w+665*w+2 ≤ 2^w) :
    ¬ Thin x.table (665*w) (List.ofFn id) := by
  intro thin
  obtain ⟨t,small,exponent,eq⟩ := thin.expand 0 _ x.bound
  have narrow (i) : (t i).small (1000 * patchBits w) :=
    (small i).mono (by unfold patchBits; omega)
  have bounds (i) : (t i).Bounds p.K p.M p.L p.H (patchBits w) := by
    refine ⟨?_,?_,(narrow i).mono (Nat.mul_le_mul_right _ (by omega)),fun _ _ => narrow i⟩
    · rw [exponent,neg_mul]
      exact le_trans (neg_nonpos.mpr (by positivity)) (by positivity)
    · rw [exponent,zero_add]
      have hi : i.val ≤ 2*p.K*w := Nat.le_of_lt_succ i.isLt
      have pay : 2*p.K*w ≤ (p.H+p.M)*patchBits w := by
        rw [patchBits,← mul_assoc,mul_comm (p.H+p.M) 2]
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
      exact_mod_cast hi.trans pay
  apply x.bad
  refine ⟨_,fun i => Patch.Piece.masked (patchBits w) (t i),?_,fun i => Patch.Piece.Bounds.masked (patchBits w) (bounds i),fun z => ?_⟩
  · exact (le_trans (by omega) grow).trans (Nat.pow_le_pow_right (by decide)
      (by unfold patchBits; omega))
  · conv => lhs; rw [← Patch.mask_id (patchBits w) x.r x.leg x.small]
    simp only [Patch.Piece.masked,Piece.eval,Patch.partition_mask]
    by_cases hx : Patch.Legal (patchBits w) z
    · simp only [ite_eq_left hx]
      obtain ⟨y,rfl⟩ := Patch.to_bdy _ _ hx
      simpa only [zpow_zero,one_mul,Piece.term,Piece.eval,Instance.table] using eq y
    · simp [hx]


namespace Instance
variable (x : Instance p w)

theorem support (y) (nz : x.table y ≠ 0) :
    ∃ a : ∀ v, (x.r v).state, ∀ i, LocalRule.messages x.r a (x.leg i) = encode y i := by
  classical
  let := Fintype.ofFinite x.V
  let := Fintype.ofFinite (∀ v, (x.r v).state)
  by_contra no
  apply nz
  rw [Instance.table,Map.partition_eq]
  apply Finset.sum_eq_zero
  intro a _
  exact ite_eq_right (fun h => no ⟨a,h.leg⟩)

open scoped Classical in
def vertices (S : Finset (Fin x.s)) := S.image (fun i => (x.leg i).1)

theorem vertex_bound (S : Finset (Fin x.s)) : (x.vertices S).card ≤ S.card :=
  Finset.card_image_le

abbrev Words := Bdy (patchBits w) x.s

theorem by_support (S : Finset (Fin x.s)) (M : Matrix x.Words x.Words ℚ)
    (origin : ∀ y, M.col y ≠ 0 → ∃ z, x.table z ≠ 0 ∧ ∀ i ∈ S, y i = z i)
    (same : ∀ y z, (∀ i ∈ S, y i = z i) → M.col y = M.col z) :
    M.rank ≤ 2^(w*(x.vertices S).card) := by
  classical
  obtain ⟨J,a,inj,spans,li⟩ := exists_linearIndependent' ℚ M.col
  let := Fintype.ofInjective a inj
  have card : Fintype.card J = M.rank := by
    rw [← finrank_span_eq_card li,spans]
    rfl
  choose z nz agree using fun j => origin (a j) (li.ne_zero j)
  choose state eq using fun j => x.support (z j) (nz j)
  let encode' (j : J) (v : x.vertices S) := state j v.val
  have inj' : Function.Injective encode' := by
    intro j k h
    apply li.injective
    apply same
    intro i hi
    rw [agree j i hi,agree k i hi]
    apply send_inj
    change encode (z j) i = encode (z k) i
    rw [← eq j i, ← eq k i]
    have inside : (x.leg i).1 ∈ x.vertices S := Finset.mem_image_of_mem _ hi
    have z' : state j (x.leg i).1 = state k (x.leg i).1 := congrFun h ⟨_,inside⟩
    unfold LocalRule.messages
    rw [z']
  rw [← card,Fintype.card_eq_nat_card]
  refine (Nat.card_le_card_of_injective _ inj').trans ?_
  rw [Nat.card_pi,pow_mul]
  calc
    _ ≤ ∏ _ : x.vertices S, 2^w := Finset.prod_le_prod (fun v _ => x.states _)
    _ = _ := by simp

theorem sides (l : List (Fin x.s)) :
    (cut x.table l).rank ≤ 2^(w*(x.vertices l.toFinset).card) ∧
    (cut x.table l).rank ≤ 2^(w*(x.vertices l.toFinsetᶜ).card) := by
  classical
  constructor
  · rw [← Matrix.rank_transpose]
    apply x.by_support
    · intro y h
      by_contra! no
      apply h
      funext z
      change (x.table (splice l y z) : ℚ) = 0
      have a : x.table (splice l y z) = 0 := by
        by_contra nz
        obtain ⟨i,hi,ne⟩ := no _ nz
        exact ne (by simp [splice,List.mem_toFinset.mp hi])
      rw [a,Int.cast_zero]
    · intro y z e
      funext w'
      change (x.table (splice l y w') : ℚ) = x.table (splice l z w')
      have h : splice l y w' = splice l z w' := by
        funext i
        by_cases hi : i ∈ l
        · simp [splice,hi,e i (List.mem_toFinset.mpr hi)]
        · simp [splice,hi]
      rw [h]
  · apply x.by_support
    · intro y h
      by_contra! no
      apply h
      funext z
      change (x.table (splice l z y) : ℚ) = 0
      have a : x.table (splice l z y) = 0 := by
        by_contra nz
        obtain ⟨i,hi,ne⟩ := no _ nz
        have hi' : i ∉ l := by simpa using hi
        exact ne (by simp [splice,hi'])
      rw [a,Int.cast_zero]
    · intro y z e
      funext w'
      change (x.table (splice l w' y) : ℚ) = x.table (splice l w' z)
      have h : splice l w' y = splice l w' z := by
        funext i
        by_cases hi : i ∈ l
        · simp [splice,hi]
        · simp [splice,hi,e i (by simpa)]
      rw [h]

theorem high_rank (hm : p.K ≤ p.M) (grow : 2*p.K*w+665*w+2 ≤ 2^w) :
    ∃ n < x.s, 2^(664*w) < (cut x.table ((List.ofFn id).drop n)).rank := by
  by_contra! no
  have span (l : List (Fin x.s)) (h : (cut x.table l).rank ≤ 2^(664*w)) :
      Spanned x.table (665*w) l := by
    refine signed_cut x.bound ((Nat.mul_le_mul grow h).trans ?_)
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  apply x.thick hm grow
  apply comb (List.nodup_ofFn.mpr Function.injective_id) (by simpa using x.pos)
  · intro i
    apply span
    refine (x.sides [i]).1.trans (Nat.pow_le_pow_right (by decide) ?_)
    rw [mul_comm 664]
    exact Nat.mul_le_mul_left _ ((x.vertex_bound _).trans (by simp))
  · intro n hn
    exact span _ (no n (by simpa using hn))

theorem many_legs {l : List (Fin x.s)} (q : 2^(664*w) < (cut x.table l).rank) :
    665 ≤ (x.vertices l.toFinset).card ∧ 665 ≤ (x.vertices l.toFinsetᶜ).card ∧
    1330 ≤ x.s ∧ 3991 ≤ Nat.card x.V := by
  have lower (S : Finset (Fin x.s))
      (h : (cut x.table l).rank ≤ 2^(w*(x.vertices S).card)) :
      665 ≤ (x.vertices S).card := by
    by_contra! tooSmall
    apply q.not_ge
    rw [mul_comm 664]
    exact h.trans (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (by omega)))
  have a := lower _ (x.sides l).1
  have b := lower _ (x.sides l).2
  have n := a.trans (x.vertex_bound _)
  have m := b.trans (x.vertex_bound _)
  rw [Finset.card_compl,Fintype.card_fin] at m
  have arity : 1330 ≤ x.s := by omega
  refine ⟨a,b,arity,?_⟩
  have h : 4*p.a*(3*x.s) < 4*p.a*Nat.card x.V := by
    rw [show 4*p.a*(3*x.s) = 12*p.a*x.s by ring]
    exact (Nat.le_add_left ..).trans_lt x.dense
  have := Nat.lt_of_mul_lt_mul_left h
  omega

end Instance

theorem hard_cuts :
    ∃ p : Params, p.M = 12000*p.K+3 ∧
      ∃ᶠ w in atTop, ∃ x : Instance p w, ∃ n < x.s,
        2^(664*w) < (cut x.table ((List.ofFn id).drop n)).rank ∧
        1330 ≤ x.s ∧ 3991 ≤ Nat.card x.V := by
  obtain ⟨u,_,f⟩ := barrier
  obtain ⟨p,_,stock,m,go⟩ := repaired u
  refine ⟨p,m,?_⟩
  obtain ⟨n,b⟩ := eventually_atTop.mp (eventually_comap.mp go)
  intro away
  obtain ⟨N,hN⟩ := eventually_atTop.mp (away.and (eventually_exp (2*p.K+665) 2 1 (by decide)))
  obtain ⟨s,hs,r,hr,br⟩ := f p stock (max n N)
  obtain ⟨l,z⟩ := max_le_iff.mp hs
  have lower : N ≤ width u.t s r :=
    z.trans ((show s.T ≤ s.B 1 by rw [s.B_one]; exact Nat.lt_two_pow_self.le).trans
      ((s.B_mono (show 1 ≤ u.t+1 by omega)).trans (start_width ..)))
  obtain ⟨x⟩ := (b _ l s rfl r hr br).2
  obtain ⟨no,grow⟩ := hN _ lower
  rw [Nat.div_one,add_mul] at grow
  obtain ⟨k,hk,hq⟩ := x.high_rank (by omega) grow
  exact no ⟨x,k,hk,hq,(x.many_legs hq).2.2⟩

end PrimeOrb.Barrier
#print axioms PrimeOrb.Barrier.signed_rank
#print axioms PrimeOrb.Barrier.Instance.high_rank
#print axioms PrimeOrb.Barrier.hard_cuts
