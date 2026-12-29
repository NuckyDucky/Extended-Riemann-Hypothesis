import PerrinMass
import Area
import IntegralSextant

/-! The two triples selected by the signed Perrin difference. -/
noncomputable section
namespace OrbSplit
open OrbCarry Plane23.Patch23 PF Matrix
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000

abbrev V (R : Type) := Fin 3 → Fin 2 → R
abbrev C (R : Type) := Fin 3 → R

variable {R : Type} [CommRing R]

def D (v : V R) : V R := fun i =>
  ![3 * v i 0 + 8 * v i 1, -4 * v i 0 - 3 * v i 1]

theorem same_plane (v : V ℤ) (i : Fin 3) : D v i = OrbAudit.Torus.K *ᵥ (v i) := by
  ext j
  fin_cases j <;> simp [D, OrbAudit.Torus.K, mulVec, dotProduct, Fin.sum_univ_two] <;> ring

def pack (w : OrbIntegral.V) : V ℤ := ![![w.a,w.b],![w.c,w.d],![w.e,w.f]]

theorem same_lift (w : OrbIntegral.V) : D (pack w) = pack (OrbIntegral.K w) := by
  funext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem quarter (v : V R) : D (D v) = (-23:R) • v := by
  funext i j
  fin_cases j <;> simp [D] <;> ring

def read (d : R) (v : V R) : C R × C R :=
  (fun i => 4*v i 0+(3-d)*v i 1, fun i => 4*v i 0+(3+d)*v i 1)

theorem read_D (d : R) (hd : -d^2=23) (v : V R) :
    read d (D v) = (d • (read d v).1, (-d) • (read d v).2) := by
  apply Prod.ext <;> funext i <;> simp [read,D] <;> linear_combination -(v i 1)*hd

section
variable {L : Type} [Field L]

def write (d : L) (a : C L × C L) : V L := fun i =>
  ![((a.1 i+a.2 i)*d - 3*(a.2 i-a.1 i))/(8*d), (a.2 i-a.1 i)/(2*d)]

theorem undo (d : L) (hd : d ≠ 0) (h2 : (2:L) ≠ 0) :
    Function.LeftInverse (write d) (read d) ∧ Function.RightInverse (write d) (read d) := by
  have h8 : (8:L) ≠ 0 := by
    rw [show (8:L) = 2^3 by ring]
    exact pow_ne_zero _ h2
  constructor
  · intro v
    funext i j
    fin_cases j <;> simp [write, read] <;> field_simp <;> ring
  · intro a
    apply Prod.ext <;> funext i <;> simp [write, read] <;> field_simp <;> ring

def diagonal (d : L) (hd : d ≠ 0) (h2 : (2:L) ≠ 0) : V L ≃ₗ[L] (C L × C L) where
  toFun := read d
  invFun := write d
  left_inv := (undo d hd h2).1
  right_inv := (undo d hd h2).2
  map_add' v w := by apply Prod.ext <;> funext i <;> simp [read] <;> ring
  map_smul' c v := by apply Prod.ext <;> funext i <;> simp [read] <;> ring

end

variable (p : ℕ) [Fact p.Prime]

theorem turn_iff (hp : 23 < p) :
    Missing p ↔ -(delta p : ZMod p)^2 = 23 := by
  classical
  have h := constant p (Fact.out : Nat.Prime p) hp
  unfold residue at h
  constructor
  · intro hm
    rw [if_pos hm] at h
    simpa using congrArg (fun x : ℕ => (x : ZMod p)) h
  · intro hd
    by_contra h0
    rw [hd, if_neg h0, show (23:ZMod p) = ((23:ℕ) : ZMod p) by norm_num,
      ZMod.val_natCast, Nat.mod_eq_of_lt hp] at h
    contradiction

theorem split (hp : 23 < p) (hm : Missing p) :
    ∃ e : V (ZMod p) ≃ₗ[ZMod p] (C (ZMod p) × C (ZMod p)),
      ∀ v, e (D v) = ((delta p : ZMod p) • (e v).1, (-(delta p : ZMod p)) • (e v).2) := by
  have h := (turn_iff p hp).mp hm
  have h2 : (2 : ZMod p) ≠ 0 := ZMod.prime_ne_zero p 2 (by omega)
  letI : Fact (Nat.Prime 23) := ⟨by decide⟩
  have h23 : (23 : ZMod p) ≠ 0 := ZMod.prime_ne_zero p 23 hp.ne'
  have hd : (delta p : ZMod p) ≠ 0 := by
    intro e
    apply h23
    rw [← h,e]
    ring
  exact ⟨diagonal _ hd h2, read_D _ h⟩

theorem eigen_iff (hp : 23 < p) :
    Missing p ↔ ∃ v : V (ZMod p), v ≠ 0 ∧ D v = (delta p : ZMod p) • v := by
  constructor
  · intro h
    obtain ⟨e,he⟩ := split p hp h
    refine ⟨e.symm (1,0), ?_, e.injective ?_⟩
    · intro hz
      have k := congrArg e hz
      simp at k
    · rw [he, map_smul, e.apply_symm_apply]
      simp
  · rintro ⟨v,hv,he⟩
    have h := quarter v
    rw [he] at h
    have hs (a : ZMod p) : D (a • v) = a • D v := by
      funext i j
      fin_cases j <;> simp [D] <;> ring
    rw [hs, he, smul_smul] at h
    have hh := (smul_left_injective (ZMod p) hv) h
    apply (turn_iff p hp).mpr
    rw [pow_two, hh, neg_neg]

/-- The unsquared difference recovers the direction of Frobenius on a turn. -/
theorem direction {L : Type} [Field L] [CharP L p] {x y z : L}
    (h : Triple x y z) (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) (hm : Missing p) :
    46 * x^p = -23*x + (delta p : L)*(4+9*x-6*x^2) := by
  have hn := (Fact.out : Nat.Prime p).pos
  have hs := (fixed_test h).mp hm
  have sq := rotated h xy xz yz p hn (frobenius L p) (fun _ => rfl) hs
  have charge : (delta p : L)*(2*x^p+x) = -(4+9*x-6*x^2) := by
    have m : (x-y)*(x-z) = 3*x^2-1 := by linear_combination h.pairs - 2*x*h.sum
    have t : (y-z)^2 = 4-3*x^2 := by
      linear_combination (3*x+y+z)*h.sum - 4*h.pairs
    have ht : (x-y)*(x-z)*(y-z)^2 = -(4+9*x-6*x^2) := by
      rw [m,t]
      linear_combination -9*x*h.roots.1
    have moves (u : L) (hu : u^3=u+1) : u^p=x ∨ u^p=y ∨ u^p=z := by
      have e := congrArg (frobenius L p) hu
      rw [map_pow,map_add,map_one] at e
      change (u^p)^3=u^p+1 at e
      have eq := h.factor (u^p)
      rw [e,add_sub_cancel_left,sub_self] at eq
      simpa only [mul_eq_zero,sub_eq_zero,or_assoc] using eq
    have inj (a b : L) (ne : a ≠ b) : a^p ≠ b^p := (frobenius L p).injective.ne ne
    have d := inj x y xy
    have e := inj x z xz
    have g := inj y z yz
    obtain ⟨hx,hy,hz⟩ := h.roots
    rw [difference h p hn, ← ht]
    rcases moves x hx with a|a|a <;> rcases moves y hy with b|b|b <;>
      rcases moves z hz with c|c|c <;> try solve | exfalso; grind only
    all_goals
      rw [a,b,c]
      have hsum := h.sum
      have rel : x = -y-z := by linear_combination hsum
      rw [rel]
      ring
  linear_combination -(2*x^p+x)*sq - (delta p : L)*charge

#print axioms same_plane
#print axioms same_lift
#print axioms quarter
#print axioms read_D
#print axioms undo
#print axioms turn_iff
#print axioms split
#print axioms eigen_iff
#print axioms direction
end OrbSplit
