import PrimeOrbFifths29


/-!
# A necessary condition for failure of the height 33 ordered rectangle

This refines the five-angle split. The load bounds and scaling follow
PrimeOrbSides29, PrimeOrbSplit29 and PrimeOrbFifths29 on the same pin.
-/
noncomputable section
namespace PrimeOrb.RowPeak
open Sides Ordered Finset FieldTarget FieldTarget.AxisTables FieldTarget.CylinderTest
open OAI.NumberTheory.Transcendence.Tensor.Diagonal.Crossing
attribute [local instance 2000] instDecidableEqFin
set_option linter.concreteInstances false
set_option maxHeartbeats 2500000
set_option maxRecDepth 6500

variable {ι : Type} {s : Finset ι} {d : ι → ℕ} {r w b a i A B : ℕ}
  {v : Fin r → ℕ} {S : Finset (Fin r)}

def Rate (s : Finset ι) (d : ι → ℕ) (a A : ℕ) : Prop :=
  (a = 1 ∧ A = 305) ∨ (a = 3 ∧ A = 384) ∨ (a = 5 ∧ A = 672) ∨
  (a = 5 ∧ A = 405 ∧ visits s d 1 = 0) ∨ (a = 7 ∧ A = 768) ∨ (a = 9 ∧ A = 1128)

def Menu (a A B : ℕ) : Prop :=
  (a = 1 ∧ A = 305 ∧ B = 1128) ∨ (a = 3 ∧ A = 384 ∧ B = 768) ∨
  (a = 5 ∧ A = 405 ∧ B = 672) ∨ (a = 5 ∧ A = 672 ∧ B = 405) ∨
  (a = 7 ∧ A = 768 ∧ B = 384) ∨ (a = 9 ∧ A = 1128 ∧ B = 305)

def Central (v : Fin r → ℕ) (i a : ℕ) : Prop :=
  a = 5 ∧ (∃ j, v j = i) ∧ (∃ j, v j = i+1)

theorem menu (h : Split v S i a) (hn : ¬ Central v i a) :
    ∃ A B, Menu a A B ∧ Rate S (fun j => i-v j) a A ∧
      Rate Sᶜ (fun j => v j-(i+1)) (10-a) B := by
  rcases h.odd with rfl | rfl | rfl | rfl | rfl
  · exact ⟨305,1128,by simp [Rate,Menu]⟩
  · exact ⟨384,768,by simp [Rate,Menu]⟩
  · by_cases e : ∃ j, v j = i
    · have z : visits Sᶜ (fun j => v j-(i+1)) 1 = 0 := by
        refine sum_eq_zero fun j hj => ?_
        have := h.high j hj
        have ne : v j ≠ i+1 := fun he => hn ⟨rfl,e,j,he⟩
        dsimp only [Occupancy.tent]
        omega
      exact ⟨672,405,by simp [Rate,Menu,z]⟩
    · have z : visits S (fun j => i-v j) 1 = 0 := by
        refine sum_eq_zero fun j hj => ?_
        have := h.low j hj
        have ne : v j ≠ i := fun he => e ⟨j,he⟩
        dsimp only [Occupancy.tent]
        omega
      exact ⟨405,672,by simp [Rate,Menu,z]⟩
  · exact ⟨768,384,by simp [Rate,Menu]⟩
  · exact ⟨1128,305,by simp [Rate,Menu]⟩

theorem base33 (hs : Bound s d a) (ha : Rate s d a A) :
    480 * residue s d 5 + adjust a 5 ≤ A * (4:ℤ)^5 := by
  have e : residue s d 5 = 9*(64*visits s d 1 + 16*visits s d 2 +
      4*visits s d 3 + visits s d 4) := by
    have z : visits s d 0 = 0 :=
      sum_eq_zero fun j _ => by unfold Occupancy.tent; omega
    linarith only [step s d 4,step s d 3,step s d 2,step s d 1,step s d 0,start s d,z]
  have a1 := cap hs 1
  have a2 := cap hs 2
  have a3 := cap hs 3
  have a4 := cap hs 4
  have af : a ≤ 3 → visits s d 1 = 0 := fun h => head (widen hs h)
  rcases ha with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
    ⟨rfl,rfl,zero⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    norm_num [adjust] at a1 a2 a3 a4 af ⊢ <;> omega

theorem tail33 (hs : Bound s d a) (ha : Rate s d a A) (h : ℕ) (hh : 5 ≤ h) :
    480 * residue s d h + adjust a h ≤ A * (4:ℤ)^h := by
  induction h,hh using Nat.le_induction with
  | base => exact base33 hs ha
  | succ h hh ih =>
    rw [step,pow_succ]
    unfold adjust at ih ⊢
    push_cast
    linarith only [ih,cap hs h]

theorem geometric33 (hs : Bound s d a) (ha : Rate s d a A)
    (hw : 5 ≤ w) (hd : ∀ j ∈ s, d j ≤ w) :
    480 * (∑ j ∈ s, (4:ℕ)^(w-d j)) + 200 ≤ A * 4^w := by
  have b := tail33 hs ha w hw
  have c := cap hs (w+1)
  have e : partialMass s d w = ∑ j ∈ s, (4:ℤ)^(w-d j) :=
    sum_congr rfl fun j hj => ite_eq_left (hd j hj)
  unfold residue adjust at b
  rw [e] at b
  rw [Nat.cast_succ] at c
  have z : 480*(∑ j ∈ s, (4:ℤ)^(w-d j)) + 200 ≤ A * (4:ℤ)^w := by
    linarith only [b,c,cap hs w]
  exact_mod_cast z

theorem left33 (h : Split v S i a) (hw : 5 ≤ w) (hi : i < w)
    (q : Rate S (fun j => i-v j) a A) :
    480*(∑ j ∈ S, (4:ℕ)^(v j)) ≤ A * 4^i := by
  have hi' : ∀ j ∈ S, i-v j ≤ w := fun _ _ => (Nat.sub_le ..).trans hi.le
  have g := geometric33 h.left q hw hi'
  have move (j) (hj : j ∈ S) : 4^(w-(i-v j)) = 4^(v j) * (4:ℕ)^(w-i) := by
    have := h.low j hj
    rw [← pow_add,show w-(i-v j) = v j+(w-i) by omega]
  refine le_of_mul_le_mul_right ?_ (by positivity : 0 < (4:ℕ)^(w-i))
  rw [mul_assoc,mul_assoc A,← pow_add, Nat.add_sub_of_le hi.le,sum_mul]
  exact (Nat.mul_le_mul_left _ (sum_congr rfl fun j hj => (move j hj).symm).le).trans ((Nat.le_add_right _ 200).trans g)

theorem right33 (h : Split v S i a) (hw : 5 ≤ w) (hi : i < w)
    (hv : ∀ j, v j ≤ w) (q : Rate Sᶜ (fun j => v j-(i+1)) (10-a) B) :
    480*(∑ j ∈ Sᶜ, (4:ℕ)^(w-v j)) ≤ B * 4^(w-(i+1)) := by
  have hi' : ∀ j ∈ Sᶜ, v j-(i+1) ≤ w := fun j _ => (Nat.sub_le ..).trans (hv j)
  have g := geometric33 h.right q hw hi'
  have move (j) (hj : j ∈ Sᶜ) :
      4^(w-(v j-(i+1))) = 4^(w-v j) * (4:ℕ)^(i+1) := by
    have := h.high j hj
    have := hv j
    rw [← pow_add,show w-(v j-(i+1)) = w-v j+(i+1) by omega]
  refine le_of_mul_le_mul_right ?_ (by positivity : 0 < (4:ℕ)^(i+1))
  rw [mul_assoc,mul_assoc B,← pow_add, Nat.sub_add_cancel hi,sum_mul]
  exact (Nat.mul_le_mul_left _ (sum_congr rfl fun j hj => (move j hj).symm).le).trans ((Nat.le_add_right _ 200).trans g)

theorem plan (e : ℕ) (ha : Menu a A B) (hc : e = 0 → 5 ≤ a) :
    ∃ m : ℕ, 0 < m ∧ m ≤ 2*2^e ∧
      A*(2^e)^2 + B*tri m ≤ 880*2^e*m + 480*2^e := by
  rcases ha with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · by_cases small : e < 2
    · rw [show e = 1 by omega]; exact ⟨1,by decide⟩
    let x := 2^(e-2)
    have hp : 0 < x := by unfold x; positivity
    rw [show 2^e = 4*x by unfold x; rw [show 4 = 2^2 by decide,← pow_add,
      Nat.add_sub_of_le (by omega : 2 ≤ e)]]
    exact ⟨3*x,by omega,by omega,by nlinarith [twice_tri (3*x)]⟩
  · exact ⟨2^e,by positivity,by omega,by linarith only [twice_tri (2^e),Nat.zero_le (2^e),Nat.zero_le ((2^e)^2)]⟩
  · exact ⟨2^e,by positivity,by omega,by linarith only [twice_tri (2^e),Nat.zero_le (2^e),Nat.zero_le ((2^e)^2)]⟩
  · exact ⟨2^e,by positivity,by omega,by linarith only [twice_tri (2^e),Nat.zero_le (2^e),Nat.zero_le ((2^e)^2)]⟩
  · exact ⟨2*2^e,by positivity,le_rfl,by linarith only [twice_tri (2*2^e),Nat.zero_le (2^e),Nat.zero_le ((2^e)^2)]⟩
  · exact ⟨2*2^e,by positivity,le_rfl,by linarith only [twice_tri (2*2^e),Nat.zero_le (2^e),Nat.zero_le ((2^e)^2)]⟩

theorem total33 (h : Split v S i a) (hw : 5 ≤ w) (hi : i < w)
    (hv : ∀ j, v j ≤ w) (m : ℕ)
    (l : Rate S (fun j => i-v j) a A)
    (rgt : Rate Sᶜ (fun j => v j-(i+1)) (10-a) B) :
    480*(∑ j, fee w m i (v j)) ≤ A * 4^i +
      tri m * (B*4^(w-(i+1))) := by
  rw [← sum_add_sum_compl S,mul_add]
  apply Nat.add_le_add
  · have eq : (∑ j ∈ S, fee w m i (v j)) = ∑ j ∈ S, (4:ℕ)^v j :=
      sum_congr rfl fun j hj => ite_eq_left (h.low j hj)
    rw [eq]
    exact left33 h hw hi l
  · have eq : (∑ j ∈ Sᶜ, fee w m i (v j)) = tri m * ∑ j ∈ Sᶜ, (4:ℕ)^(w-v j) := by
      rw [mul_sum]
      exact sum_congr rfl fun j hj => ite_eq_right (Nat.not_le.mpr (h.high j hj))
    rw [eq,mul_left_comm]
    exact Nat.mul_le_mul_left _ (right33 h hw hi hv rgt)

theorem choose33 (hv : ∀ j, v j ≤ w) (p : Split v S i a) (hw : 5 ≤ w)
    (hi : i < w) (up : 5*w ≤ 10*i+a) (hn : ¬ Central v i a) :
    ∃ i m : ℕ, 0 < m ∧ m ≤ 2^w ∧
      12 * (2 * ∑ j, fee w m i (v j)) ≤ 11 * (2 * (2^w*m)) + 12 * 2^w := by
  obtain ⟨A,B,ha,lt,rt⟩ := menu p hn
  have odd := p.odd
  let e := 2*i+1-w
  let l := 2^e
  have el : e+w = 2*i+1 := by unfold e; omega
  have hl : 0 < l := by unfold l; positivity
  obtain ⟨m,mp,ml,rate⟩ := plan e ha (by omega)
  change A*l^2 + B*tri m ≤ 880*l*m + 480*l at rate
  refine ⟨i,m,mp,ml.trans ?_,?_⟩
  · rw [← pow_succ']
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have left : 2*l*4^i = 2^w*l^2 := by
    unfold l
    rw [show 4 = 2^2 by decide,← pow_mul,← pow_succ',← pow_add,← pow_mul,← pow_add]
    congr 1
    omega
  have right : 2*l*4^(w-(i+1)) = 2^w := by
    unfold l
    rw [show 4 = 2^2 by decide,← pow_mul,← pow_succ',← pow_add]
    congr 1
    omega
  have top : 2*l*(480*(∑ j, fee w m i (v j))) ≤
      2^w*(A*l^2 + B*tri m) := by
    refine (Nat.mul_le_mul_left (2*l) (total33 p hw hi hv m lt rt)).trans_eq ?_
    calc
      _ = A * (2*l*4^i) + B*tri m*(2*l*4^(w-(i+1))) := by ring
      _ = _ := by rw [left,right]; ring
  apply le_of_mul_le_mul_left _ (show 0 < 480*l by positivity)
  linarith only [Nat.mul_le_mul_left 12 top, Nat.mul_le_mul_left (2^w) rate]

theorem cover33 (hw : 5 ≤ w) (t : Fin r → Term w) (z : Fin (r+1) → ℕ)
    (hz : ∀ j, z j ≤ w) (hz0 : 2*z 0 ≤ w+1 ∧ w ≤ 2*z 0+1)
    (hv : ∀ j, (t j).v ≤ z j.succ) (hu : ∀ j, (t j).u+z j.succ ≤ w)
    {S : Finset (Fin (r+1))} (p : Split z S i a) (hi : i < w)
    (up : 5*w ≤ 10*i+a) (hn : ¬ Central z i a) :
    ∃ m : ℕ, 0 < m ∧ m ≤ 2^w ∧ 12 * (∑ j, rows (t j) m) ≤ 11 * (2^w*m) := by
  obtain ⟨i,m,pos,le,rate⟩ := choose33 hz p hw hi up hn
  have gift := paid (i := i) pos hz0
  have b := sum_le_sum (s := univ) (fun j _ => pays_rows (t j) _ (hv j) (hu j) m i)
  rw [Fin.sum_univ_succ] at rate
  refine ⟨m,pos,le,?_⟩
  omega

def padded (t : Fin r → Term w) : Fin (r+1) → ℕ :=
  Fin.cases (w/2) (fun j => (t j).v)

theorem forced {S : Finset (Fin (r+1))} (hw : 5 ≤ w) (t : Fin r → Term w)
    (ht : ∀ j, Binary (t j)) (bad : ¬ Separates 33 t)
    (p : Split (padded t) S i a) (hi : i < w) : Central (padded t) i a := by
  let z := padded t
  have zero : z 0 = w/2 := rfl
  have next (j : Fin r) : z j.succ = (t j).v := by simp [z,padded]
  have hz : ∀ j, z j ≤ w := by
    intro j
    cases j using Fin.cases with
    | zero => rw [zero]; omega
    | succ j => rw [next]; have := (t j).width; omega
  by_contra hn
  apply bad
  by_cases up : 5*w ≤ 10*i+a
  · obtain ⟨m,hpos,hm,fit⟩ := cover33 hw t z hz (by omega) (fun j => (next j).symm.le)
      (fun j => by rw [next]; exact (t j).width) p hi up hn
    exact binary (by omega) hm hpos t ht (by decide) (by omega)
  have opp : ¬ Central (fun j => w-z j) (w-1-i) (10-a) := by
    rintro ⟨ea,⟨j,hj⟩,⟨k,hk⟩⟩
    dsimp only at hj hk
    change ¬ Central z i a at hn
    exact hn ⟨by omega,⟨k,by have := hz k; omega⟩,⟨j,by have := hz j; omega⟩⟩
  have h : Split (fun j => w-z j) Sᶜ (w-1-i) (10-a) := Sides.reverse p hi hz
  have hv (j : Fin r) : (CylinderShop.flip (t j)).v ≤ w-z j.succ := by
    change (t j).u ≤ w-z j.succ
    rw [next]
    have := (t j).width
    omega
  have hu (j : Fin r) : (CylinderShop.flip (t j)).u+(w-z j.succ) ≤ w := by
    change (t j).v+(w-z j.succ) ≤ w
    rw [next]
    have := (t j).width
    omega
  obtain ⟨m,hpos,hm,fit⟩ := cover33 hw (fun j => CylinderShop.flip (t j))
    (fun j => w-z j) (fun _ => Nat.sub_le ..) (by omega) hv hu h (by omega) (by omega) opp
  exact Rectangle.reverse_cut t
    (binary (by omega) hm hpos _ (fun j => CylinderShop.flip_binary (ht j)) (by decide) (by omega))

theorem all_peaks {S : Finset (Fin (r+1))} (hw : 5 ≤ w) (t : Fin r → Term w)
    (ht : ∀ j, Binary (t j)) (bad : ¬ Separates 33 t)
    (hb : b % 2 = 1) (range : 8*(r+1)+b < 10*w) (hp : Peak (padded t) b S) :
    ∃ i < w, 8*S.card+b = 10*i+5 ∧
      (∃ j, padded t j = i) ∧ (∃ j, padded t j = i+1) := by
  let i := (8*S.card+b)/10
  let a := (8*S.card+b)%10
  have e : 8*S.card+b = 10*i+a := by unfold i a; omega
  have ha : a = 1 ∨ a = 3 ∨ a = 5 ∨ a = 7 ∨ a = 9 := by unfold a; omega
  have size : S.card ≤ r+1 := (card_le_univ S).trans_eq (Fintype.card_fin _)
  have hi : i < w := by omega
  obtain ⟨eq,h1,h2⟩ := forced hw t ht bad (split_at hp e ha) hi
  exact ⟨i,hi,by omega,h1,h2⟩

end PrimeOrb.RowPeak
end
#print axioms PrimeOrb.RowPeak.choose33
#print axioms PrimeOrb.RowPeak.forced
#print axioms PrimeOrb.RowPeak.all_peaks

noncomputable section
namespace PrimeOrb.RowPeak
open Sides Finset FieldTarget FieldTarget.AxisTables FieldTarget.CylinderTest
open OAI.NumberTheory.Transcendence.Tensor.Diagonal.Crossing
attribute [local instance 2000] instDecidableEqFin
set_option linter.concreteInstances false
set_option maxHeartbeats 2500000
variable {r w b : ℕ} {v : Fin r → ℕ} {S : Finset (Fin r)}

/-- Every two ordered peaks have increasing cardinalities. -/
theorem monotone_card {b' : ℕ} {T : Finset (Fin r)}
    (hp : Peak v b S) (hq : Peak v b' T) (hb : b < b') : S.card ≤ T.card := by
  have left := hp T
  have right := hq S
  unfold Sides.score at left right
  by_contra ne
  have pos := mul_pos (show (0:ℤ) < (b':ℤ)-b by omega)
    (show (0:ℤ) < (S.card:ℤ)-T.card by omega)
  linarith only [pos,left,right]

/-- Under failure the consecutive pairs of occupied padded widths are
forced along three possible translates. The offset is nondecreasing. -/
theorem runs (hw : 13 ≤ w) (t : Fin (w+2) → Term w)
    (ht : ∀ j, Binary (t j)) (bad : ¬ Separates 33 t) :
    ∃ f : ℕ → ℕ,
      (∀ m n, m ≤ n → n+13 ≤ w → f m + n ≤ f n + m) ∧
      ∀ n, n+13 ≤ w →
        (f n = n+2 ∨ f n = n+6 ∨ f n = n+10) ∧
        (∃ j, padded t j = f n) ∧ (∃ j, padded t j = f n + 1) := by
  choose P hp using fun n : ℕ => peak (padded t) (2*n+1)
  let f (n : ℕ) := (8*(P n).card + (2*n+1))/10
  have spec (n : ℕ) (hn : n+13 ≤ w) :
      8*(P n).card + (2*n+1) = 10*f n+5 ∧
      (∃ j, padded t j = f n) ∧ (∃ j, padded t j = f n + 1) := by
    obtain ⟨i,_,e,q⟩ := all_peaks (by omega) t ht bad (by omega) (by omega) (hp n)
    have eq : f n = i := by unfold f; omega
    rw [eq]
    exact ⟨e,q⟩
  have growth (m n : ℕ) (hm : m ≤ n) (hn : n+13 ≤ w) :
      f m + n ≤ f n + m := by
    induction n,hm using Nat.le_induction with
    | base => exact le_rfl
    | succ n _ ih =>
      have mono := monotone_card (hp n) (hp (n+1)) (by omega)
      have e := (spec n (by omega)).1
      have e' := (spec (n+1) hn).1
      have lower := ih (by omega)
      omega
  refine ⟨f,growth,fun n hn => ⟨?_,(spec n hn).2⟩⟩
  have e := (spec n hn).1
  have e₀ := (spec 0 (by omega)).1
  have e₁ := (spec (w-13) (by omega)).1
  have size : (P (w-13)).card ≤ w+2+1 :=
    (card_le_univ _).trans_eq (Fintype.card_fin _)
  have lower := growth 0 n (by omega) hn
  have upper := growth n (w-13) (by omega) (by omega)
  have t0 : 1 ≤ (P 0).card - f 0 := by omega
  have t1 : (P (w-13)).card ≤ f (w-13) + 3 := by omega
  have diff : (P n).card = f n + 1 ∨ (P n).card = f n + 2 ∨ (P n).card = f n + 3 :=
    by omega
  omega

end PrimeOrb.RowPeak
end
#print axioms PrimeOrb.RowPeak.runs



/-! # Three entries to the left of the gap between 2 and 3

Reverse the orientation and choose either the full rectangle or three
sixty-fourths of it. Charge the right side at the existing rate 672/480.
The left side needs just its cardinality and its three possible widths.
-/
noncomputable section
namespace PrimeOrb.Sides
open Finset Ordered FieldTarget FieldTarget.AxisTables FieldTarget.CylinderTest
open OAI.NumberTheory.Transcendence.Tensor.Diagonal.Crossing
attribute [local instance 2000] instDecidableEqFin
set_option linter.concreteInstances false
set_option maxHeartbeats 1400000
set_option maxRecDepth 6500

variable {w r : ℕ}

def edgeCost (w m z : ℕ) := min (4^(w-z)) (tri m * 4^z)

private def weight (z : ℕ) : ℕ := if z=0 then 8 else if z=1 then 4 else 1

private theorem three (z : Fin r → ℕ) (S : Finset (Fin r)) (sz : S.card=3)
    (lo : ∀ j ∈ S, z j ≤ 2) :
    (∑ j ∈ S, (4:ℕ)^z j) ≤ 18 ∨ (∑ j ∈ S, weight (z j)) ≤ 13 := by
  obtain ⟨x,y,u,xy,xu,yu,rfl⟩ := card_eq_three.mp sz
  have a := lo x (by simp)
  have b := lo y (by simp)
  have c := lo u (by simp)
  simp [xy,xu,yu]
  interval_cases z x <;> interval_cases z y <;> interval_cases z u <;> decide

private theorem full (hw : 13 ≤ w) (j : ℕ) (hj : j ≤ 2) :
    16*edgeCost w (2^w) j ≤ weight j * ((2:ℕ)^w * 2^w) + 8*2^w := by
  have h (i : ℕ) (hi : i ≤ w) : 4^i * 4^(w-i) = (2:ℕ)^w * 2^w := by
    rw [← pow_add,Nat.add_sub_of_le hi,show 4=2^2 by decide,← pow_mul, two_mul,pow_add]
  unfold edgeCost
  interval_cases j
  · have h₀ := twice_tri (2^w)
    have h₁ := min_le_right ((4:ℕ)^(w-0)) (tri (2^w)*4^0)
    change 16*_ ≤ 8*_+_
    linarith only [h₀,h₁]
  · have h₁ := min_le_left ((4:ℕ)^(w-1)) (tri (2^w)*4^1)
    change 16*_ ≤ 4*_+_
    linarith only [h₁,h 1 (by omega),Nat.zero_le (2^w)]
  · have h₁ := min_le_left ((4:ℕ)^(w-2)) (tri (2^w)*4^2)
    change 16*_ ≤ 1*_+_
    linarith only [h₁,h 2 (by omega),Nat.zero_le (2^w)]

private theorem short_arith (a l b : ℕ) (ha : 128 ≤ a)
    (hl : l ≤ tri (3*a)*18) (hb : 320*b ≤ 7*((64*a)*(64*a))) :
    (33+3)*(l+b) ≤ 33*((64*a)*(3*a)) := by
  linarith only [hl,hb,twice_tri (3*a),Nat.mul_le_mul_right a ha,Nat.zero_le a]

private theorem full_arith (n l b : ℕ) (hn : 8192 ≤ n)
    (hl : 16*l ≤ 13*(n*n)+3*(8*n)) (hb : 320*b ≤ 7*(n*n)) :
    (33+3)*(l+b) ≤ 33*(n*n) := by
  linarith only [hl,hb,Nat.mul_le_mul_right n hn,Nat.zero_le n]

/-- The middle entry need not subsidize the comparison. -/
theorem edge_plan (hw : 13 ≤ w) (z : Fin r → ℕ) (hz : ∀ j, z j ≤ w)
    (S : Finset (Fin r)) (sz : S.card=3) (p : Split z S 2 5) :
    ∃ m : ℕ, 0 < m ∧ m ≤ 2^w ∧
      (33+3)*(∑ j, edgeCost w m (z j)) ≤ 33*(2^w*m) := by
  have right (m : ℕ) : 320*(∑ j ∈ Sᶜ, edgeCost w m (z j)) ≤ 7*((2:ℕ)^w*2^w) := by
    have h := right_cost p (by omega : 5 ≤ w) (by omega) hz
    change 480*(∑ j ∈ Sᶜ, (4:ℕ)^(w-z j)) ≤ 672*4^(w-3) at h
    have eq : (2:ℕ)^w*2^w = 64*4^(w-3) := by
      rw [← pow_add,← two_mul,pow_mul,show 2^2=4 by decide,show 64=4^3 by decide,
        ← pow_add,Nat.add_sub_of_le (by omega : 3 ≤ w)]
    have h₁ : (∑ j ∈ Sᶜ, edgeCost w m (z j)) ≤ ∑ j ∈ Sᶜ, (4:ℕ)^(w-z j) :=
      sum_le_sum fun _ _ => min_le_left _ _
    rw [eq]
    omega
  rcases three z S sz p.low with small|large
  · let a := 2^(w-6)
    have ha : 128 ≤ a :=
      Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 7 ≤ w-6)
    have eq : (2:ℕ)^w = 64*a := by
      unfold a
      rw [show 64=2^6 by decide,← pow_add,Nat.add_sub_of_le (by omega : 6 ≤ w)]
    have hl : (∑ j ∈ S, edgeCost w (3*a) (z j)) ≤ tri (3*a)*18 := by
      apply le_trans _ (Nat.mul_le_mul_left _ small)
      rw [mul_sum]
      exact sum_le_sum fun _ _ => min_le_right _ _
    have hb := right (3*a)
    refine ⟨3*a,by omega,by omega,?_⟩
    rw [← sum_add_sum_compl S,eq]
    rw [eq] at hb
    exact short_arith _ _ _ ha hl hb
  · have hn : 8192 ≤ (2:ℕ)^w := Nat.pow_le_pow_right (by decide : 0 < 2) hw
    have hl := sum_le_sum (s := S) (fun j hj => full hw (z j) (p.low j hj))
    rw [← mul_sum,sum_add_distrib,← sum_mul,sum_const,sz,smul_eq_mul] at hl
    refine ⟨2^w,by positivity,le_rfl,?_⟩
    rw [← sum_add_sum_compl S]
    exact full_arith _ _ _ hn (hl.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ large) _))
      (right _)

theorem edge (hw : 13 ≤ w) (t : Fin (w+2) → Term w) (ht : ∀ j, Binary (t j))
    (z : Fin (w+2+1) → ℕ) (hz : ∀ j, z j ≤ w)
    (_hz0 : 2*z 0 ≤ w+1 ∧ w ≤ 2*z 0+1)
    (hv : ∀ j, (t j).v ≤ z j.succ) (hu : ∀ j, (t j).u+z j.succ ≤ w)
    (S : Finset (Fin (w+2+1))) (sz : S.card=3) (p : Split z S 2 5) : Separates 33 t := by
  obtain ⟨m,hm,mw,room⟩ := edge_plan hw z hz S sz p
  apply Rectangle.reverse_cut t
  apply Ordered.binary (by omega) mw hm _ (fun j => CylinderShop.flip_binary (ht j)) (by decide)
  have h (j : Fin (w+2)) : rows (CylinderShop.flip (t j)) m ≤ edgeCost w m (z j.succ) := by
    change min (2^(2*(t j).u)) (tri m * 2^(2*(t j).v)) ≤ _
    unfold edgeCost
    simp only [show 4=2^2 by decide,← pow_mul]
    have := hu j
    have := hv j
    exact min_le_min (Nat.pow_le_pow_right (by decide) (by omega))
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega)))
  rw [Fin.sum_univ_succ] at room
  have := sum_le_sum (s := univ) (fun j _ => h j)
  omega

end PrimeOrb.Sides
end
#print axioms PrimeOrb.Sides.edge_plan
#print axioms PrimeOrb.Sides.edge



/-! Once the two endpoint splittings are paid, monotone peak sizes force
the split exactly through the auxiliary middle width. -/
noncomputable section
namespace PrimeOrb.RowPeak
open Sides Ordered Finset FieldTarget FieldTarget.AxisTables FieldTarget.CylinderTest
open OAI.NumberTheory.Transcendence.Tensor.Diagonal.Crossing
attribute [local instance 2000] instDecidableEqFin
set_option linter.concreteInstances false
set_option maxHeartbeats 2500000
set_option maxRecDepth 6500
variable {w r i : ℕ}

theorem middle {S : Finset (Fin (r+1))} (hw : 5 ≤ w) (t : Fin r → Term w)
    (ht : ∀ j, Binary (t j)) (hi : i = w/2) (p : Split (padded t) S i 5) :
    Separates 33 t := by
  have hz : ∀ j, padded t j ≤ w := by
    intro j
    cases j using Fin.cases with
    | zero => change w/2 ≤ w; omega
    | succ j =>
      simp only [padded,Fin.cases_succ]
      have := (t j).width
      omega
  have bound (m : ℕ) : 480*(4^i + ∑ j, rows (t j) m) ≤
      672 * 4^i + tri m * (672*4^(w-(i+1))) := by
    have rate := Ordered.total p hw (by omega) hz m
    have zero : fee w m i (padded t 0) = 4^i := by
      change fee w m i (w/2) = _
      simp [fee,hi]
    rw [Fin.sum_univ_succ,zero] at rate
    have cost (j : Fin r) : rows (t j) m ≤ fee w m i (padded t j.succ) := by
      simp only [padded,Fin.cases_succ]
      exact pays_rows _ _ le_rfl (t j).width _ _
    exact (Nat.mul_le_mul_left _ (Nat.add_le_add_left
      (sum_le_sum (fun j _ => cost j)) _)).trans rate
  have eq : (4:ℕ)^i = 2^(2*i) := by rw [pow_mul]; rfl
  by_cases even : w = 2*i
  · have x : (2:ℕ)^w = 4^i := by rw [eq,even]
    have y : (4:ℕ)^(w-(i+1))*4 = 4^i := by
      rw [← pow_succ,show w-(i+1)+1 = i by omega]
    have b := bound 2
    rw [show tri 2 = 3 by decide] at b
    exact binary (by omega) (show 2 ≤ 2^w by
      simpa using Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (by omega : 1 ≤ w))
      (by decide) t ht (by decide) (by omega)
  have x : (2:ℕ)^w = 4^i*2 := by rw [eq,← pow_succ,show 2*i+1=w by omega]
  have b := bound 1
  rw [show tri 1 = 1 by decide,show w-(i+1) = i by omega] at b
  exact binary (by omega) (show 1 ≤ 2^w from Nat.succ_le_of_lt (by positivity))
    (by decide) t ht (by decide) (by omega)

def EndCase (w : ℕ) : Prop :=
  ∀ (t : Fin (w+2) → Term w), (∀ j, Binary (t j)) →
    ∀ z : Fin (w+2+1) → ℕ, (∀ j, z j ≤ w) →
    (2*z 0 ≤ w+1 ∧ w ≤ 2*z 0+1) →
    (∀ j, (t j).v ≤ z j.succ) → (∀ j, (t j).u+z j.succ ≤ w) →
    ∀ S : Finset (Fin (w+2+1)), S.card = 3 → Split z S 2 5 → Separates 33 t

theorem by_ends (hw : 13 ≤ w) (ends : EndCase w) (t : Fin (w+2) → Term w)
    (ht : ∀ j, Binary (t j)) : Separates 33 t := by
  by_contra bad
  let z := padded t
  have zero : z 0 = w/2 := rfl
  have next (j : Fin (w+2)) : z j.succ = (t j).v := by simp [z,padded]
  have hz : ∀ j, z j ≤ w := by
    intro j
    cases j using Fin.cases with
    | zero => rw [zero]; omega
    | succ j => rw [next]; have := (t j).width; omega
  choose P hp using fun n : ℕ => peak (padded t) (2*n+1)
  let f (n : ℕ) := (8*(P n).card + (2*n+1))/10
  have spec (n : ℕ) (hn : n+13 ≤ w) :
      8*(P n).card + (2*n+1) = 10*f n+5 ∧
      (∃ j, padded t j = f n) ∧ (∃ j, padded t j = f n + 1) := by
    obtain ⟨i,_,e,q⟩ := all_peaks (by omega) t ht bad (by omega) (by omega) (hp n)
    have eq : f n = i := by unfold f; omega
    rw [eq]
    exact ⟨e,q⟩
  have growth (m n : ℕ) (hm : m ≤ n) (hn : n+13 ≤ w) :
      f m + n ≤ f n + m := by
    induction n,hm using Nat.le_induction with
    | base => exact le_rfl
    | succ n _ ih =>
      have mono := monotone_card (hp n) (hp (n+1)) (by omega)
      have e := (spec n (by omega)).1
      have e' := (spec (n+1) hn).1
      have lower := ih (by omega)
      omega
  have left : 6 ≤ f 0 := by
    have e := (spec 0 (by omega)).1
    by_contra small
    have hit : f 0 = 2 := by omega
    have h := split_at (hp 0) e (by omega)
    rw [hit] at h
    exact bad (ends t ht z hz (by omega) (fun j => (next j).symm.le)
      (fun j => by rw [next]; exact (t j).width) _ (by omega) h)
  let k := w-13
  have right : f k + 7 ≤ w := by
    have e := (spec k (by unfold k; omega)).1
    have size : (P k).card ≤ w+2+1 := (card_le_univ _).trans_eq (Fintype.card_fin _)
    have ek : k+13 = w := by unfold k; omega
    by_contra high
    have hit : f k = w-3 := by omega
    have p := split_at (hp k) e (by omega)
    have q := Sides.reverse p (by omega : f k < w) hz
    rw [show w-1-f k = 2 by omega] at q
    apply bad
    apply Rectangle.reverse_cut t
    have hv (j : Fin (w+2)) : (CylinderShop.flip (t j)).v ≤ w-z j.succ := by
      change (t j).u ≤ w-z j.succ
      rw [next]
      have := (t j).width
      omega
    have hu (j : Fin (w+2)) : (CylinderShop.flip (t j)).u+(w-z j.succ) ≤ w := by
      change (t j).v+(w-z j.succ) ≤ w
      rw [next]
      have := (t j).width
      omega
    have size' : ((P k)ᶜ).card = 3 := by
      rw [card_compl,Fintype.card_fin]
      omega
    exact ends _ (fun j => CylinderShop.flip_binary (ht j)) (fun j => w-z j)
      (fun _ => Nat.sub_le ..) (by omega) hv hu (P k)ᶜ size' q
  let n := w/2-6
  have kn : n ≤ k := by unfold k n; omega
  have ek : k+13 = w := by unfold k; omega
  have a := growth 0 n (by omega) (by omega)
  have b := growth n k kn (by omega)
  have hit : f n = w/2 := by unfold n at *; omega
  exact bad (middle (by omega) t ht hit (split_at (hp n) (spec n (by omega)).1 (by omega)))

end PrimeOrb.RowPeak
end
#print axioms PrimeOrb.RowPeak.middle
#print axioms PrimeOrb.RowPeak.by_ends




namespace PrimeOrb.RowPeak
open FieldTarget FieldTarget.AxisTables FieldTarget.CylinderTest
open OAI.NumberTheory.Transcendence.Tensor.Diagonal.Crossing

/-- The full signed-table separation estimate at two columns beyond width. -/
theorem two_more {w : ℕ} (hw : 13 ≤ w) (t : Fin (w+2) → Term w)
    (ht : ∀ j, Binary (t j)) : Separates 33 t :=
  by_ends hw (Sides.edge hw) t ht

end PrimeOrb.RowPeak
#print axioms PrimeOrb.RowPeak.two_more

