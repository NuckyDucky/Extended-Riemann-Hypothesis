import PrimeOrbFlagWindow29

/-!
# An extra radius for closely balanced phases

Use five early integral radii and start the same tail certificate
at radius six. A larger phase on the same side gives a weaker
bound and permits grouping neighboring cases.
-/
namespace PrimeOrb.Flags
open Finset
open PrimeOrb.Sides (step partialMass residue)
set_option maxHeartbeats 2100000
set_option maxRecDepth 5500
variable {ι : Type} {s : Finset ι} {d : ι → ℕ} {w A B a R : ℕ}
variable {r i e u a' : ℕ} {v : Fin r → ℕ} {S : Finset (Fin r)}

theorem widen (h : Bound s d A B a) (le : a ≤ a') : Bound s d A B a' :=
  fun T hT => (h T hT).trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ le) _)

def RadiusSix (A B a R : ℕ) (s : Finset ι) (d : ι → ℕ) : Prop :=
  1000*(12*(A:ℤ)*B*residue s d 6 + adjust B a 6) ≤
    12*(A:ℤ)*B*R*4^6

theorem tailSix (hs : Bound s d A B a) (base : RadiusSix A B a R s d) (h : ℕ) (hh : 6 ≤ h) :
    1000*(12*(A:ℤ)*B*residue s d h + adjust B a h) ≤
      12*(A:ℤ)*B*R*4^h := by
  induction h,hh using Nat.le_induction with
  | base => exact base
  | succ h hh ih =>
    rw [step,pow_succ]
    unfold adjust at ih ⊢
    push_cast
    linarith only [ih,cap hs h]

theorem massSix (hs : Bound s d A B a) (base : RadiusSix A B a R s d)
    (ha : 0 < A) (hb : 0 < B) (hw : 6 ≤ w) (hd : ∀ j ∈ s, d j ≤ w) :
    1000 * (∑ j ∈ s, (4:ℕ)^(w-d j)) ≤ R * 4^w := by
  have b := tailSix hs base w hw
  have c := cap hs (w+1)
  have e : partialMass s d w = ∑ j ∈ s, (4:ℤ)^(w-d j) :=
    sum_congr rfl fun j hj => ite_eq_left (hd j hj)
  unfold residue adjust at b
  rw [e] at b
  rw [Nat.cast_succ] at c
  have z : 1000*(∑ j ∈ s, (4:ℤ)^(w-d j)) ≤ R * (4:ℤ)^w := by
    apply le_of_mul_le_mul_left _ (show 0 < 12*(A:ℤ)*B by positivity)
    linarith only [b,c,cap hs w,sq_nonneg (B:ℤ)]
  exact_mod_cast z

theorem leftSix (h : Split v S A B i a) (ha : 0 < A) (hb : 0 < B)
    (le : a ≤ a') (rate : RadiusSix A B a' R S (fun j => i-v j))
    (hw : 6 ≤ w) (hi : i < w) : 1000 * q v i ≤ R * 4^i := by
  have same : univ.filter (fun j => v j ≤ i) = S := by
    ext j
    simp only [mem_filter,mem_univ,true_and]
    exact ⟨fun hj => by
      by_contra ne
      have := h.high j (mem_compl.mpr ne)
      omega, h.low j⟩
  rw [q,same]
  have hi' : ∀ j ∈ S, i-v j ≤ w := fun _ _ => (Nat.sub_le ..).trans hi.le
  have g := massSix (widen h.left le) rate ha hb hw hi'
  have move (j) (hj : j ∈ S) : 4^(w-(i-v j)) = 4^(v j) * (4:ℕ)^(w-i) := by
    have := h.low j hj
    rw [← pow_add,show w-(i-v j) = v j+(w-i) by omega]
  refine le_of_mul_le_mul_right ?_ (by positivity : 0 < (4:ℕ)^(w-i))
  rw [mul_assoc,mul_assoc R,← pow_add, Nat.add_sub_of_le hi.le,sum_mul]
  exact (Nat.mul_le_mul_left _ (sum_congr rfl fun j hj => (move j hj).symm).le).trans g

theorem rightSix (h : Split v S A B i a) (ha : 0 < A) (hb : 0 < B)
    (le : B-a ≤ a') (rate : RadiusSix A B a' R Sᶜ (fun j => v j-(i+1)))
    (hw : 6 ≤ w) (hi : i < w) (hv : ∀ j, v j ≤ w) :
    1000 * p v w i ≤ R * 4^(w-(i+1)) := by
  have same : univ.filter (fun j => i < v j) = Sᶜ := by
    ext j
    simp only [mem_filter,mem_univ,true_and]
    exact ⟨fun hj => mem_compl.mpr (fun hj' => (not_lt_of_ge (h.low j hj')) hj), h.high j⟩
  rw [p,same]
  have hi' : ∀ j ∈ Sᶜ, v j-(i+1) ≤ w := fun j _ => (Nat.sub_le ..).trans (hv j)
  have g := massSix (widen h.right le) rate ha hb hw hi'
  have move (j) (hj : j ∈ Sᶜ) :
      4^(w-(v j-(i+1))) = 4^(w-v j) * (4:ℕ)^(i+1) := by
    have := h.high j hj
    have := hv j
    rw [← pow_add,show w-(v j-(i+1)) = w-v j+(i+1) by omega]
  refine le_of_mul_le_mul_right ?_ (by positivity : 0 < (4:ℕ)^(i+1))
  rw [mul_assoc,mul_assoc R,← pow_add, Nat.sub_add_cancel hi,sum_mul]
  exact (Nat.mul_le_mul_left _ (sum_congr rfl fun j hj => (move j hj).symm).le).trans g

theorem tilt36
    (v : Fin r → ℕ) (c : ℕ) :
    ∃ S i a, Peak v 11 36 (36*c+1) S ∧
      2*11*S.card + (36*c+1) = 36*i+a ∧ a%2=1 ∧ Split v S 11 36 i a := by
  obtain ⟨S,p⟩ := peak v 11 36 (36*c+1)
  let z := 2*11*S.card + (36*c+1)
  let i := z/36
  let a := z%36
  have h : z = 36*i+a ∧ a%2 = 1 ∧ 0 < a ∧ a < 36 := by
    unfold i a z
    omega
  exact ⟨S,i,a,p,h.1,h.2.1,split_at p h.1 h.2.2.1 h.2.2.2⟩

theorem orient36
    (v : Fin r → ℕ) (hv : ∀ j, v j ≤ w)
    (hr : 2*11*r+36*(2*e+u+1)+2 ≤ 36*w) :
    Window v w 11 36 e u ∨ Window (fun j => w-v j) w 11 36 e u := by
  obtain ⟨S,i,a,p,eq1,o,h⟩ := tilt36 v e
  obtain ⟨T,k,c,q,eq2,o',g⟩ := tilt36 v (e+u+1)
  have m := monotone p q (by omega)
  have size : T.card ≤ r := (card_le_univ T).trans_eq (Fintype.card_fin r)
  have al := h.lt
  have cl := g.lt
  have ok : e ≤ i ∧ i+u+1 ≤ k ∧ k+e+1 ≤ w ∧ (36-a)%2 = 1 := by
    omega
  by_cases top : w+u ≤ 2*k
  · exact Or.inl ⟨T,k,c,g,o',top,ok.2.2.1⟩
  exact Or.inr ⟨_,_,_,reverse h (by omega) hv,ok.2.2.2,by omega,by omega⟩

end PrimeOrb.Flags
#print axioms PrimeOrb.Flags.massSix
#print axioms PrimeOrb.Flags.leftSix
#print axioms PrimeOrb.Flags.rightSix
#print axioms PrimeOrb.Flags.orient36
