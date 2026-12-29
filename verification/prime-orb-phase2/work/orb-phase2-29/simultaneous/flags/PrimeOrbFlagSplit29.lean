import PrimeOrbFlagSides29

/-!
# Two tilts for choosing an interior gap

The peak inequalities adapt PrimeOrbSplit29. A larger linear term
cannot reduce peak cardinality. Thus two well-spaced tilts suffice
to exclude a prescribed interval around the middle.
-/
namespace PrimeOrb.Flags
open Finset
set_option maxHeartbeats 1800000
set_option maxRecDepth 6500
variable {r w A B b c a i R : ℕ} {v : Fin r → ℕ} {S : Finset (Fin r)}

def score (v : Fin r → ℕ) (A B b : ℕ) (S : Finset (Fin r)) : ℤ :=
  (A:ℤ)*(S.card:ℤ)^2 + b*S.card - B*∑ j ∈ S, (v j:ℤ)

def Peak (v : Fin r → ℕ) (A B b : ℕ) (S : Finset (Fin r)) : Prop :=
  ∀ T, score v A B b T ≤ score v A B b S

theorem peak (v : Fin r → ℕ) (A B b : ℕ) : ∃ S, Peak v A B b S := by
  obtain ⟨S,_,hi⟩ := exists_max_image univ (score v A B b) univ_nonempty
  exact ⟨S,fun T => hi T (mem_univ _)⟩

theorem monotone {T : Finset (Fin r)} (p : Peak v A B b S) (q : Peak v A B c T)
    (inc : b < c) : S.card ≤ T.card := by
  have f := p T
  have g := q S
  unfold score at f g
  have h : (0:ℤ) < (c:ℤ)-b := by omega
  have le : (S.card:ℤ) ≤ T.card := by
    apply le_of_mul_le_mul_left _ h
    linarith only [f,g]
  exact_mod_cast le

theorem remove (p : Peak v A B b S) (T : Finset (Fin r)) (ht : T ⊆ S) :
    A * T.card^2 + B*(∑ j ∈ T, v j) ≤ (2*A*S.card+b)*T.card := by
  have h := p (S \ T)
  have u : ((S \ T).card:ℤ) = (S.card:ℤ)-T.card := by
    apply eq_sub_of_add_eq
    exact_mod_cast card_sdiff_add_card_eq_card ht
  have z : (∑ j ∈ S \ T, (v j:ℤ)) = (∑ j ∈ S, (v j:ℤ)) - ∑ j ∈ T, (v j:ℤ) :=
    eq_sub_of_add_eq (sum_sdiff ht)
  unfold score at h
  rw [u,z] at h
  have f : (A:ℤ)*(T.card:ℤ)^2 + B*(∑ j ∈ T, (v j:ℤ)) ≤
      (2*A*(S.card:ℤ)+b)*T.card := by linarith only [h]
  exact_mod_cast f

theorem insert_set (p : Peak v A B b S) (T : Finset (Fin r)) (ht : T ⊆ Sᶜ) :
    A * T.card^2 + (2*A*S.card+b)*T.card ≤ B*(∑ j ∈ T, v j) := by
  have h := p (S ∪ T)
  have hd : Disjoint S T := disjoint_left.mpr (fun _ hs hT => (mem_compl.mp (ht hT)) hs)
  unfold score at h
  rw [card_union_of_disjoint hd,sum_union hd,Nat.cast_add] at h
  have f : (A:ℤ)*(T.card:ℤ)^2 + (2*A*(S.card:ℤ)+b)*T.card ≤
      B*(∑ j ∈ T, (v j:ℤ)) := by linarith only [h]
  exact_mod_cast f

structure Split (v : Fin r → ℕ) (S : Finset (Fin r)) (A B i a : ℕ) : Prop where
  pos : 0 < a
  lt : a < B
  low : ∀ j ∈ S, v j ≤ i
  high : ∀ j ∈ Sᶜ, i+1 ≤ v j
  left : Bound S (fun j => i-v j) A B a
  right : Bound Sᶜ (fun j => v j-(i+1)) A B (B-a)

theorem split_at (p : Peak v A B b S) (e : 2*A*S.card+b = B*i+a)
    (ha : 0 < a) (hb : a < B) : Split v S A B i a := by
  have lo (j) (hj : j ∈ S) : v j ≤ i := by
    have h := remove p {j} (singleton_subset_iff.mpr hj)
    simp only [card_singleton,sum_singleton,one_pow,mul_one] at h
    by_contra! hr
    have x := Nat.mul_le_mul_left B (show i+1 ≤ v j by omega)
    rw [Nat.mul_succ] at x
    omega
  have hi (j) (hj : j ∈ Sᶜ) : i+1 ≤ v j := by
    have h := insert_set p {j} (singleton_subset_iff.mpr hj)
    simp only [card_singleton,sum_singleton,one_pow,mul_one] at h
    by_contra! hr
    have x := Nat.mul_le_mul_left B (show v j ≤ i by omega)
    omega
  refine ⟨ha,hb,lo,hi,?_,?_⟩
  · intro T ht
    have h := remove p T ht
    have z : (∑ j ∈ T, (i-v j)) + (∑ j ∈ T, v j) = T.card*i := by
      rw [← sum_add_distrib]
      exact (sum_congr rfl fun j hj => Nat.sub_add_cancel (lo j (ht hj))).trans
        (by rw [sum_const,smul_eq_mul])
    rw [e,add_mul,mul_assoc,mul_comm i,← z,mul_add] at h
    dsimp only
    omega
  · intro T ht
    have h := insert_set p T ht
    have z : (∑ j ∈ T, v j) = (∑ j ∈ T, (v j-(i+1))) + T.card*(i+1) := by
      rw [← smul_eq_mul,← sum_const,← sum_add_distrib]
      exact sum_congr rfl fun j hj => (Nat.sub_add_cancel (hi j (ht hj))).symm
    have l : (2*A*S.card+b)*T.card + (B-a)*T.card = B*(T.card*(i+1)) := by
      rw [← add_mul,e,show B*i+a+(B-a) = B*(i+1) by rw [Nat.mul_succ]; omega]
      ring
    rw [z,mul_add,← l] at h
    dsimp only
    omega

theorem reverse (h : Split v S A B i a) (hw : i < w) (hv : ∀ j, v j ≤ w) :
    Split (fun j => w-v j) Sᶜ A B (w-1-i) (B-a) := by
  have ha := h.pos
  have hb := h.lt
  constructor
  · omega
  · omega
  · intro j hj
    have := h.high j hj
    omega
  · rw [compl_compl]
    intro j hj
    have := h.low j hj
    omega
  · have eq (j : Fin r) : w-1-i-(w-v j) = v j-(i+1) := by
      have := hv j
      omega
    simpa only [eq] using h.right
  · rw [compl_compl,Nat.sub_sub_self (by omega : a ≤ B)]
    have eq (j : Fin r) : w-v j-(w-1-i+1) = i-v j := by omega
    simpa only [eq] using h.left

def p (v : Fin r → ℕ) (w i : ℕ) :=
  ∑ j ∈ univ.filter (fun j => i < v j), (4:ℕ)^(w-v j)
def q (v : Fin r → ℕ) (i : ℕ) :=
  ∑ j ∈ univ.filter (fun j => v j ≤ i), (4:ℕ)^(v j)

theorem left_cost (h : Split v S A B i a) (ha : 0 < A) (hb : 0 < B)
    (rate : Rate A B a R S (fun j => i-v j))
    (hw : 5 ≤ w) (hi : i < w) : 1000 * q v i ≤ R * 4^i := by
  have same : univ.filter (fun j => v j ≤ i) = S := by
    ext j
    simp only [mem_filter,mem_univ,true_and]
    exact ⟨fun hj => by
      by_contra ne
      have := h.high j (mem_compl.mpr ne)
      omega, h.low j⟩
  rw [q,same]
  have hi' : ∀ j ∈ S, i-v j ≤ w := fun _ _ => (Nat.sub_le ..).trans hi.le
  have g := geometric h.left rate ha hb hw hi'
  have move (j) (hj : j ∈ S) : 4^(w-(i-v j)) = 4^(v j) * (4:ℕ)^(w-i) := by
    have := h.low j hj
    rw [← pow_add,show w-(i-v j) = v j+(w-i) by omega]
  refine le_of_mul_le_mul_right ?_ (by positivity : 0 < (4:ℕ)^(w-i))
  rw [mul_assoc,mul_assoc R,← pow_add, Nat.add_sub_of_le hi.le,sum_mul]
  exact (Nat.mul_le_mul_left _ (sum_congr rfl fun j hj => (move j hj).symm).le).trans g

theorem right_cost (h : Split v S A B i a) (ha : 0 < A) (hb : 0 < B)
    (rate : Rate A B (B-a) R Sᶜ (fun j => v j-(i+1)))
    (hw : 5 ≤ w) (hi : i < w) (hv : ∀ j, v j ≤ w) :
    1000 * p v w i ≤ R * 4^(w-(i+1)) := by
  have same : univ.filter (fun j => i < v j) = Sᶜ := by
    ext j
    simp only [mem_filter,mem_univ,true_and]
    exact ⟨fun hj => mem_compl.mpr (fun hj' => (not_lt_of_ge (h.low j hj')) hj), h.high j⟩
  rw [p,same]
  have hi' : ∀ j ∈ Sᶜ, v j-(i+1) ≤ w := fun j _ => (Nat.sub_le ..).trans (hv j)
  have g := geometric h.right rate ha hb hw hi'
  have move (j) (hj : j ∈ Sᶜ) :
      4^(w-(v j-(i+1))) = 4^(w-v j) * (4:ℕ)^(i+1) := by
    have := h.high j hj
    have := hv j
    rw [← pow_add,show w-(v j-(i+1)) = w-v j+(i+1) by omega]
  refine le_of_mul_le_mul_right ?_ (by positivity : 0 < (4:ℕ)^(i+1))
  rw [mul_assoc,mul_assoc R,← pow_add, Nat.sub_add_cancel hi,sum_mul]
  exact (Nat.mul_le_mul_left _ (sum_congr rfl fun j hj => (move j hj).symm).le).trans g

end PrimeOrb.Flags
#print axioms PrimeOrb.Flags.split_at
#print axioms PrimeOrb.Flags.left_cost
#print axioms PrimeOrb.Flags.right_cost
#print axioms PrimeOrb.Flags.monotone
