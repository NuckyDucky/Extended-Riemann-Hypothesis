import HelixDelay
import HelixCrossing
import Mathlib.Tactic

/-!
A box of prime turns. Each axis has three phases. The mass and
the signed difference need separate coordinates.
-/
noncomputable section
namespace FieldTarget.CylinderThesis.Ellipse.Corners
open Finset
open Crossing

def wave (k : ℕ) : ℤ :=
  if k % 3 = 0 then 1 else if k % 3 = 1 then -1 else 0

theorem ray {q n : ℤ} (hq : q ≠ 0) (hb : Balance q) (hn : ¬q ∣ n) (k : ℕ) :
    diff (q^k*n) = wave k * diff n := by
  have h := returns_iter hq hb (q^(k%3)*n) (k/3)
  rw [← mul_assoc,← pow_mul,← pow_add,show 3*(k/3)+k%3 = k by omega] at h
  rw [h]
  unfold wave
  rcases show k%3 = 0 ∨ k%3 = 1 ∨ k%3 = 2 by omega with a|a|a
  · simp [a]
  · simp [a,negate_away hq hb hn]
  · simp [a,neutral hq hb hn]

def scale (ps : List ℕ) (e : Fin ps.length → ℕ) : ℤ :=
  ∏ i, (ps.get i : ℤ) ^ e i

def free (ps : List ℕ) (m : ℤ) : Prop := ∀ p ∈ ps, ¬ (p:ℤ) ∣ m

theorem scale_cons (p : ℕ) (ps : List ℕ) (e : Fin (p::ps).length → ℕ) :
    scale (p::ps) e = (p:ℤ)^e 0 * scale ps (fun i => e i.succ) := by
  simp [scale,Fin.prod_univ_succ]

theorem scale_add (ps : List ℕ) (e f : Fin ps.length → ℕ) :
    scale ps (fun i => e i + f i) = scale ps e * scale ps f := by
  simp only [scale,pow_add,prod_mul_distrib]

theorem no_factor {p : ℕ} (hp : Nat.Prime p) {ps : List ℕ} (hu : ¬p ∣ ps.prod)
    (e : Fin ps.length → ℕ) : ¬(p:ℤ) ∣ scale ps e := by
  induction ps with
  | nil => simpa [scale] using (Nat.prime_iff_prime_int.mp hp).not_dvd_one
  | cons r rs ih =>
    rw [scale_cons]
    intro h
    have hq := Nat.prime_iff_prime_int.mp hp
    rw [List.prod_cons] at hu
    rcases hq.dvd_or_dvd h with h|h
    · exact hu (dvd_mul_of_dvd_left (by exact_mod_cast hq.dvd_of_dvd_pow h : p ∣ r) _)
    · exact ih (fun a => hu (dvd_mul_of_dvd_right a _)) _ h

theorem grid {ps : List ℕ} (hi : independent ps) {m : ℤ} (hf : free ps m)
    (e : Fin ps.length → ℕ) :
    diff (scale ps e*m) = (∏ i, wave (e i))*diff m ∧
    mass (scale ps e*m) = (∏ i, ((e i:ℤ)+1))*mass m := by
  induction ps with
  | nil => simp [scale]
  | cons p ps ih =>
    obtain ⟨hp,hb,hu,hr⟩ := hi
    have hq := Nat.prime_iff_prime_int.mp hp
    have hv : ¬ (p:ℤ) ∣ scale ps (fun i => e i.succ)*m :=
      fun h => (hq.dvd_or_dvd h).elim (no_factor hp hu _) (hf p (by simp))
    obtain ⟨hd,hm⟩ := ih hr (fun r h => hf r (List.mem_cons_of_mem p h)) (fun i => e i.succ)
    rw [scale_cons,mul_assoc,ray hq.ne_zero hb hv,mass_ray hq.ne_zero hb hv,hd,hm]
    simp only [List.length_cons,Fin.prod_univ_succ,mul_assoc,and_self]

theorem strip {ps : List ℕ} (hi : independent ps) {n : ℤ} (hn : n ≠ 0) :
    ∃ (m : ℤ) (e : Fin ps.length → ℕ), free ps m ∧ n = scale ps e * m := by
  induction ps generalizing n with
  | nil => exact ⟨n,fun _ => 0,by simp [free],by simp [scale]⟩
  | cons p ps ih =>
    obtain ⟨hp,_,_,hr⟩ := hi
    have hu : FiniteMultiplicity (p:ℤ) n :=
      Int.finiteMultiplicity_iff.mpr ⟨by simpa using hp.ne_one,hn⟩
    obtain ⟨k,hk,hpk⟩ := hu.exists_eq_pow_mul_and_not_dvd
    obtain ⟨m,e,hf,he⟩ := ih hr (n:=k) (by rintro rfl; simp at hk; contradiction)
    refine ⟨m,Fin.cons (multiplicity (p:ℤ) n) e,?_,?_⟩
    · intro q hq
      rcases List.mem_cons.mp hq with rfl|h
      · rw [he] at hpk
        exact fun h => hpk (dvd_mul_of_dvd_right h _)
      · exact hf q h
    · rw [scale_cons]
      exact hk.trans (by simp [he,mul_assoc])

variable {d : ℕ}
abbrev Vertex (d : ℕ) := Fin d → Bool

def step (b : Vertex d) (i : Fin d) : ℕ := (b i).toNat

def hold (s : Vertex d) (i : Fin d) : ℕ := 1 + step s i

theorem single (s b : Vertex d) :
    (∏ i, wave (hold s i + step b i)) ≠ 0 ↔ s = b := by
  rw [Finset.prod_ne_zero_iff,funext_iff]
  simp only [Finset.mem_univ,forall_const]
  apply forall_congr'
  intro i
  unfold hold step
  cases s i <;> cases b i <;> decide

theorem same_pair (n k : ℤ) (hm : mass n = mass k) :
    pair n = pair k ↔ diff n = diff k := by
  unfold mass at hm
  simp only [pair,Prod.mk.injEq,diff]
  omega

theorem member {ps : List ℕ} (hi : independent ps) {p : ℕ} (hp : p ∈ ps) :
    Nat.Prime p ∧ Balance p := by
  induction ps with
  | nil => simp at hp
  | cons r rs ih =>
    obtain ⟨hr,hb,_,ht⟩ := hi
    rcases List.mem_cons.mp hp with rfl|h
    · exact ⟨hr,hb⟩
    · exact ih ht h

theorem seed_turn {p : ℕ} (hp : Nat.Prime p) (hb : Balance p) :
    diff p = -2 ∧ mass p = 4 := by
  have h := Nat.prime_iff_prime_int.mp hp
  have hd := negate_away h.ne_zero hb h.not_dvd_one
  have hm := mass_ray h.ne_zero hb h.not_dvd_one 1
  obtain ⟨ha,hc⟩ := shell_one
  norm_num [diff,mass,ha,hc] at hd hm
  exact ⟨hd,hm⟩

theorem seed59 : diff 59 = 4 ∧ mass 59 = 4 := by
  obtain ⟨_,_,a,b⟩ := seeds
  norm_num [diff,mass,a,b]

/-- One seed with each sign is available even when 13 itself is an axis. -/
theorem fresh {ps : List ℕ} (hi : independent ps) :
    free ps 59 ∧ ∃ m : ℤ, 0 < m ∧ free ps m ∧ diff m = -2 ∧ mass m = 4 := by
  constructor
  · intro p hp hd
    obtain ⟨h,hb⟩ := member hi hp
    have he : p = 59 := ((Nat.dvd_prime (by decide : Nat.Prime 59)).mp
      (by exact_mod_cast hd : p ∣ 59)).resolve_left h.ne_one
    subst p
    have a := (seed_turn h hb).1
    norm_num [seed59.1] at a
  · obtain ⟨q,hq,ha,hb⟩ := unbounded_turns ps.prod
    refine ⟨q,by exact_mod_cast ha.pos,?_,seed_turn ha hb⟩
    intro p hp hd
    have he : p = q := ((Nat.dvd_prime ha).mp
      (by exact_mod_cast hd : p ∣ q)).resolve_left (member hi hp).1.ne_one
    have := Nat.le_of_dvd (product_pos hi) (List.dvd_prod hp)
    omega

/-- Two starts agree at every other corner, including the mass. -/
theorem indispensable {ps : List ℕ} (hi : independent ps)
    {m : ℤ} (hu : free ps m) (hd : diff m = -2) (hm : mass m = 4)
    (s b : Vertex ps.length) :
    let t := scale ps (step b)
    let h := scale ps (hold s)
    pair (t*(h*m)) ≠ pair (t*(h*59)) ↔ s = b := by
  dsimp only
  let e := fun i => hold s i + step b i
  have he : scale ps e = scale ps (step b) * scale ps (hold s) :=
    (scale_add ps (hold s) (step b)).trans (mul_comm ..)
  have he' (k : ℤ) : scale ps (step b) * (scale ps (hold s)*k) = scale ps e*k := by
    rw [he,mul_assoc]
  rw [he',he']
  obtain ⟨d₁,m₁⟩ := grid hi hu e
  obtain ⟨d₂,m₂⟩ := grid hi (fresh hi).1 e
  rw [hm] at m₁
  rw [seed59.2] at m₂
  rw [ne_eq,same_pair _ _ (m₁.trans m₂.symm),d₁,d₂,hd,seed59.1,← single]
  dsimp only [e]
  omega

theorem every_corner {ps : List ℕ} (hi : independent ps) :
    ∃ m : ℤ, 0 < m ∧ ∀ s b : Vertex ps.length,
      pair (scale ps (step b)*(scale ps (hold s)*m)) ≠
      pair (scale ps (step b)*(scale ps (hold s)*59)) ↔ s = b := by
  obtain ⟨m,h,hf,hd,hm⟩ := (fresh hi).2
  exact ⟨m,h,indispensable hi hf hd hm⟩

theorem arbitrary (d K : ℕ) :
    ∃ ps : List ℕ, ps.length = d ∧ independent ps ∧ (∀ p ∈ ps, K < p) ∧
    ∃ m : ℤ, 0 < m ∧ ∀ s b : Vertex ps.length,
      pair (scale ps (step b)*(scale ps (hold s)*m)) ≠
      pair (scale ps (step b)*(scale ps (hold s)*59)) ↔ s = b := by
  obtain ⟨ps,hl,hi,h⟩ := supply d K
  exact ⟨ps,hl,hi,h,every_corner hi⟩

#print axioms fresh
#print axioms every_corner
#print axioms ray
#print axioms grid
#print axioms strip
#print axioms single
#print axioms indispensable
#print axioms arbitrary
end FieldTarget.CylinderThesis.Ellipse.Corners
