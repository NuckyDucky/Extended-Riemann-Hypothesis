import Phase
import Mathlib.Data.Nat.ModEq

/-! A complete relative phase invariant for unequal scalar periods. -/
noncomputable section
open Function SuperZeta.Reciprocal
namespace Dottie
variable {L : ℂ} {z : ℂ × ℂ} {p q : ℕ}

theorem offset (x y n : ℕ) (hn : 0 < n) :
    ∃ k : ℕ, x+k ≡ y [MOD n] := by
  have hx := Nat.le_mul_of_pos_right x hn
  refine ⟨y+x*n-x,?_⟩
  rw [show x+(y+x*n-x) = y+x*n by omega]
  simp [Nat.ModEq]

theorem Clocks.product_period (h : Clocks L z p q) (hp : 0 < p) (hq : 0 < q)
    (ne : p ≠ q) : minimalPeriod (step L) z = 2 * Nat.lcm p q := by
  have eq : ∀ n, (step L)^[n] z = z ↔
      n%2 = 0 ∧ (n/2)%p = 0 ∧ (n/2)%q = 0 := by
    intro n
    simpa only [phases,iterate_zero_apply,Prod.mk.eta,Nat.zero_mod] using h.reach hp hq ne n 0 0
  have hl := Nat.lcm_pos hp hq
  apply first_period (by omega)
  · rw [eq,show 2 * Nat.lcm p q / 2 = Nat.lcm p q by omega]
    exact ⟨by omega, Nat.mod_eq_zero_of_dvd (Nat.dvd_lcm_left _ _),
      Nat.mod_eq_zero_of_dvd (Nat.dvd_lcm_right _ _)⟩
  intro i hi hil e
  obtain ⟨he,u,v⟩ := (eq i).mp e
  have := Nat.le_of_dvd (show 0 < i/2 by omega)
    (Nat.lcm_dvd (Nat.dvd_of_mod_eq_zero u) (Nat.dvd_of_mod_eq_zero v))
  omega

/-- The point with Q advanced t steps reaches (i,j) precisely when i+t
agrees with j modulo the gcd. The modulus is in scalar steps. -/
theorem Clocks.relative (h : Clocks L z p q) (hp : 0 < p) (hq : 0 < q)
    (ne : p ≠ q) (t i j : ℕ) :
    (∃ n, (step L)^[n] (phases L z 0 t) = phases L z i j) ↔
    i+t ≡ j [MOD Nat.gcd p q] := by
  have s := h.shift hp hq 0 t
  obtain ⟨w,hw⟩ := offset t j q hq
  have congr : phases L z i j = phases L (phases L z 0 t) i w := by
    rw [phases_add,Nat.add_zero, Nat.add_comm w t]
    exact Prod.ext rfl ((residue hq h.2 j (t+w)).mpr hw.symm)
  rw [congr]
  have g := hw.of_dvd (Nat.gcd_dvd_right p q)
  constructor
  · rintro ⟨n,e⟩
    obtain ⟨_,a,b⟩ := (s.reach hp hq ne n i w).mp e
    have u := (show n/2 ≡ i [MOD p] from a).of_dvd (Nat.gcd_dvd_left p q)
    have v := (show n/2 ≡ w [MOD q] from b).of_dvd (Nat.gcd_dvd_right p q)
    rw [add_comm i t]
    exact ((u.symm.trans v).add_left t).trans g
  · intro he
    rw [add_comm i t] at he
    have e : i ≡ w [MOD Nat.gcd p q] :=
      Nat.ModEq.add_left_cancel (Nat.ModEq.refl t) (he.trans g.symm)
    obtain ⟨k,ki,kw⟩ := Nat.chineseRemainder' e
    refine ⟨2*k,?_⟩
    rw [s.reach hp hq ne, show 2*k/2=k by omega]
    exact ⟨by omega, ki, kw⟩

/-- Representatives indexed by the gcd are exhaustive and unique,
and all the resulting paired orbits have the same primitive period. -/
theorem Clocks.partition (h : Clocks L z p q) (hp : 0 < p) (hq : 0 < q)
    (ne : p ≠ q) :
    (∀ t, minimalPeriod (step L) (phases L z 0 t) = 2 * Nat.lcm p q) ∧
    ∀ i j, ∃! t : Fin (Nat.gcd p q),
      ∃ n, (step L)^[n] (phases L z 0 t.val) = phases L z i j := by
  refine ⟨fun t => (h.shift hp hq 0 t).product_period hp hq ne,?_⟩
  intro i j
  have hg : 0 < Nat.gcd p q := Nat.gcd_pos_of_pos_left q hp
  obtain ⟨k,hk⟩ := offset i j (Nat.gcd p q) hg
  let t : Fin (Nat.gcd p q) := ⟨k % Nat.gcd p q,Nat.mod_lt _ hg⟩
  have he : i+t.val ≡ j [MOD Nat.gcd p q] := by
    change (i+k%Nat.gcd p q)%Nat.gcd p q = j%Nat.gcd p q
    rw [Nat.add_mod_mod]
    exact hk
  refine ⟨t,(h.relative hp hq ne t.val i j).mpr he,?_⟩
  intro r er
  have eq : r.val ≡ t.val [MOD Nat.gcd p q] := Nat.ModEq.add_left_cancel
    (Nat.ModEq.refl i) (((h.relative hp hq ne r.val i j).mp er).trans he.symm)
  exact Fin.ext (by simpa only [Nat.ModEq,Nat.mod_eq_of_lt r.isLt,Nat.mod_eq_of_lt t.isLt] using eq)

theorem thirty_two {D : Set ℂ} {a b : ℕ} (e : Evidence L D a b)
    (h : (a=64 ∧ b=128) ∨ (a=128 ∧ b=64)) :
    ∃ w : Fin 32 → ℂ × ℂ, (∀ t, minimalPeriod (step L) (w t) = 128) ∧
      ∀ i j, i ≠ j → ∀ n, (step L)^[n] (w i) ≠ w j := by
  obtain ⟨u,_,u1,u2,_⟩ := two_clocks e (by omega) (by omega)
  have c : Clocks L u (b/2) (a/2) := ⟨u1,u2⟩
  have hp : 0 < b/2 := by omega
  have hq : 0 < a/2 := by omega
  have ne : b/2 ≠ a/2 := by omega
  have hd : Nat.gcd (b/2) (a/2) = 32 ∧ 2*Nat.lcm (b/2) (a/2) = 128 := by
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide +kernel
  refine ⟨fun t => phases L u 0 t.val, fun t => ((c.partition hp hq ne).1 t.val).trans hd.2,?_⟩
  intro i j hij n en
  have m := (c.relative hp hq ne i.val 0 j.val).mp ⟨n,en⟩
  exact hij (Fin.ext (by simpa only [Nat.zero_add,hd.1,Nat.ModEq,Nat.mod_eq_of_lt i.isLt,Nat.mod_eq_of_lt j.isLt] using m))

/-- Holding P fixed, Q can move a positive complex distance within the
same paired orbit exactly at multiples of the gcd short of full Q turns. -/
theorem Clocks.displacement (h : Clocks L z p q) (hp : 0 < p) (hq : 0 < q)
    (ne : p ≠ q) (t : ℕ) :
    ((∃ n, (step L)^[n] z = phases L z 0 t) ∧ 0 < dist (phases L z 0 t).2 z.2) ↔
    (Nat.gcd p q ∣ t ∧ ¬ q ∣ t) := by
  have a := h.relative hp hq ne 0 0 t
  rw [show phases L z 0 0 = z by simp [phases],Nat.zero_add] at a
  have b : (phases L z 0 t).2 = z.2 ↔ q ∣ t := by
    simpa only [phases,iterate_zero_apply,Nat.zero_mod,Nat.dvd_iff_mod_eq_zero] using
      residue hq h.2 t 0
  rw [a,dist_pos,Ne,not_congr b]
  change (0 % Nat.gcd p q = t % Nat.gcd p q ∧ _) ↔ _
  rw [Nat.zero_mod,eq_comm (a:=0),← Nat.dvd_iff_mod_eq_zero]

end Dottie
