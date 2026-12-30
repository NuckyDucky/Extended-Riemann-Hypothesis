import PrimeOrbKnotTransfer29

/-! All three slope changes of a prime have distinct half-integer
addresses. The two real quaternion strokes recover that prime's weight. -/
noncomputable section
namespace PrimeOrb.Knot
open Finset
open scoped Classical
set_option maxHeartbeats 1400000
set_option maxRecDepth 4500

def grid (q : ℕ) := (q : ℝ)

def sample (F : ℝ → ℝ) (t : ℝ) : ℝ := (strokePair F (t-1/2) t (t+1/2)).imI

theorem sample_eq (F : ℝ → ℝ) (t : ℝ) :
    sample F t = (F (t-1/2)+F (t+1/2))/2 - F t := by
  rw [sample,oriented,gap]
  ring

variable (S : Finset ℕ) (a : ℕ → ℝ) {p : ℕ}

theorem grid_point {b : ℝ} (hb : b ∈ breaks S grid (1/2)) :
    ∃ m : ℕ, 2*b = m := by
  obtain ⟨q,_,hq⟩ := mem_biUnion.mp hb
  simp only [mem_insert,mem_singleton,grid] at hq
  rcases hq with rfl|rfl|rfl
  · exact ⟨q,by ring⟩
  · exact ⟨2*q,by push_cast <;> ring⟩
  · exact ⟨4*q,by push_cast; ring⟩

theorem at_grid (hS : ∀ q ∈ S, 0 < q) {t : ℝ} (ht : t ∈ breaks S grid (1/2)) :
    sample (signal S grid a (1/2)) t = slopeJump S grid a (1/2) t / 4 := by
  have tight : ∀ b ∈ breaks S grid (1/2), t-1/2 < b → b < t+1/2 → b = t := by
    intro b hb h₁ h₂
    obtain ⟨m,hm⟩ := grid_point S hb
    obtain ⟨n,hn⟩ := grid_point S ht
    have l : n < m+1 := by exact_mod_cast (show (n:ℝ) < m+1 by linarith)
    have u : m < n+1 := by exact_mod_cast (show (m:ℝ) < n+1 by linarith)
    have eq : m = n := by omega
    subst n
    linarith
  have hp : ∀ q ∈ S, 0 < grid q := fun q hq => Nat.cast_pos.mpr (hS q hq)
  rw [sample,isolated S grid a (by norm_num : (0:ℝ)<1/2) (by norm_num) hp
    (by linarith : t-1/2<t) (by linarith : t<t+1/2) ht tight]
  ring

private theorem neq_scale {q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    (p:ℝ) ≠ 2*q ∧ (p:ℝ) ≠ 4*q := by
  constructor
  · intro h
    have e : p = 2*q := by exact_mod_cast h
    exact Nat.not_prime_mul (by decide : 2 ≠ 1) hq.ne_one (e ▸ hp)
  · intro h
    have e : p = 4*q := by exact_mod_cast h
    exact Nat.not_prime_mul (by decide : 4 ≠ 1) hq.ne_one (e ▸ hp)

theorem recover (hS : ∀ q ∈ S, q.Prime) (hp : p ∈ S) :
    let F := signal S grid a (1/2)
    sample F (p/2) = a p / (4*p) ∧
    sample F p = -3*a p / (8*p) ∧
    sample F (2*p) = a p / (8*p) := by
  have pp := hS p hp
  have pos : 0 < (p:ℝ) := Nat.cast_pos.mpr pp.pos
  have lift : ∀ q ∈ S, 0 < q := fun q h => (hS q h).pos
  have readout (t : ℝ) (ht : t = p/2 ∨ t = p ∨ t = 2*p) :
      sample (signal S grid a (1/2)) t = changeAt (1/2) p (a p) t / 4 := by
    have atp : t ∈ breaks S grid (1/2) := by
      refine mem_biUnion.mpr ⟨p,hp,?_⟩
      simp only [grid,mem_insert,mem_singleton]
      rcases ht with h|h|h
      · exact .inl (by linarith)
      · exact .inr (.inl h)
      · exact .inr (.inr (by linarith))
    rw [at_grid S a lift atp, slopeJump, Finset.sum_eq_single_of_mem p hp]
    · rfl
    intro q hq ne
    have pq : (p:ℝ) ≠ q := by exact_mod_cast Ne.symm ne
    have ⟨l,l'⟩ := neq_scale pp (hS q hq)
    have ⟨r,r'⟩ := neq_scale (hS q hq) pp
    have off : t ≠ 1/2*(q:ℝ) ∧ t ≠ q ∧ t ≠ (q:ℝ)/(1/2) := by
      rcases ht with h|h|h <;> refine ⟨?_,?_,?_⟩ <;> intro hj <;> first
        | exact pq (by linarith only [h,hj])
        | exact l (by linarith only [h,hj])
        | exact l' (by linarith only [h,hj])
        | exact r (by linarith only [h,hj])
        | exact r' (by linarith only [h,hj])
    unfold changeAt grid
    rw [ite_eq_right off.1,ite_eq_right off.2.1,ite_eq_right off.2.2,sub_zero,add_zero]
  dsimp only
  rw [readout _ (.inl rfl), readout _ (.inr (.inl rfl)), readout _ (.inr (.inr rfl))]
  unfold changeAt
  rw [ite_eq_left (by ring : (p:ℝ)/2 = 1/2*p),ite_eq_right (by linarith : (p:ℝ)/2 ≠ p),
      ite_eq_right (by linarith : (p:ℝ)/2 ≠ p/(1/2)),ite_eq_right (by linarith : (p:ℝ) ≠ 1/2*p),
      ite_eq_left rfl,ite_eq_right (by linarith : (p:ℝ) ≠ p/(1/2)),
      ite_eq_right (by linarith : 2*(p:ℝ) ≠ 1/2*p),ite_eq_right (by linarith : 2*(p:ℝ) ≠ p),
      ite_eq_left (by ring : 2*(p:ℝ) = p/(1/2))]
  refine ⟨?_,?_,?_⟩ <;> field_simp <;> ring

theorem signed_center (hS : ∀ q ∈ S, q.Prime) (hp : p ∈ S) :
    (0 < sample (signal S grid a (1/2)) p ↔ a p < 0) ∧
    (sample (signal S grid a (1/2)) p = 0 ↔ a p = 0) := by
  have pos : 0 < (p:ℝ) := Nat.cast_pos.mpr (hS p hp).pos
  rw [(recover S a hS hp).2.1]
  constructor
  · rw [lt_div_iff₀ (by positivity)]
    constructor <;> intro h <;> linarith
  · simp [div_eq_zero_iff,pos.ne']

theorem decode (hS : ∀ q ∈ S, q.Prime) (hp : p ∈ S) :
    let F := signal S grid a (1/2)
    a p = 8*p * ((F (2*p-1/2)+F (2*p+1/2))/2-F (2*p)) := by
  have pos : 0 < (p:ℝ) := Nat.cast_pos.mpr (hS p hp).pos
  dsimp only
  rw [← sample_eq, (recover S a hS hp).2.2]
  field_simp

end PrimeOrb.Knot
end
#print axioms PrimeOrb.Knot.sample_eq
#print axioms PrimeOrb.Knot.at_grid
#print axioms PrimeOrb.Knot.recover
#print axioms PrimeOrb.Knot.signed_center
#print axioms PrimeOrb.Knot.decode

