"""Assemble CapComplement.lean from PaintVolumes.lean and FrobMass.lean (single sources of truth)
plus the cap-level complement theorem. The checker compiles one file at a time without oleans."""
import re
def body(path):
    s = open(path, encoding='utf-8').read()
    s = re.sub(r'^import .*\n', '', s, count=1)
    s = '\n'.join(l for l in s.splitlines() if not l.startswith('#print'))
    return s
new = r'''
/-! # Cap-level complement on the actual Frobenius classes

Combines `PaintVolumes.neg_complement` / `fees_complement` with `FrobMass.sum_samples`:
on any paint window [l, r] whose primes are unramified, the deficit volume (and the quaternion
fee volume 𝒜) of one class's cap sample is at most the deficit volume of the rational sample plus
the excess volumes of the other classes. This is Liu's (1199)→(1200) step on the cylinder.
OpenAI marks: as in FrobMass and PaintVolumes. Tensor geometry: none. -/
noncomputable section
namespace ClassChebotarev.CapComplement
open ClassChebotarev.PaintVolumes ClassChebotarev.FrobMass
open scoped Classical

theorem neg_congr {f g : ℝ → ℝ} (n : ℕ) {a b : ℝ} (hab : a ≤ b)
    (hfg : ∀ u ∈ Set.Ioc a b, f u = g u) : neg f n a b = neg g n a b := by
  induction n generalizing a b with
  | zero =>
    show max (-((b-a)*f b)) 0 = max (-((b-a)*g b)) 0
    rcases hab.eq_or_lt with h | h
    · subst h; simp
    · rw [hfg b ⟨h, le_rfl⟩]
  | succ n ih =>
    show neg f n a ((a+b)/2) + neg f n ((a+b)/2) b = neg g n a ((a+b)/2) + neg g n ((a+b)/2) b
    rw [ih (by linarith) (fun u hu => hfg u ⟨hu.1, by linarith [hu.2]⟩),
      ih (by linarith) (fun u hu => hfg u ⟨by linarith [hu.1], hu.2⟩)]

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]

/-- The rational short Mertens sample read by the cap, with the class weights summed. -/
def ratSample (b m : ℕ) (h u : ℝ) : ℝ :=
  GreenQuatGuard.back (pool b m) OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.dLog
    (fun p => Real.log p.val - Real.log (OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Xval b m)) 0 h u - h

/-- **Cap-level complement.** -/
theorem cap_complement (g : Gal(K/ℚ)) (b m : ℕ) (h : ℝ) (n : ℕ) {l r : ℝ} (hlr : l ≤ r)
    (hp : ∀ u ∈ Set.Ioc l r, ∀ p ∈ pool b m,
      Real.log p.val - Real.log (OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Xval b m) ∈ Set.Icc (u - h) u →
        ∀ v ∈ OAI.NumberTheory.Transcendence.Arith.pPlaces K p, v.e = 1) :
    neg (GreenQuatGuard.sample g b m h) n l r ≤
      neg (ratSample b m h) n l r +
        ∑ c ∈ (Finset.univ : Finset Gal(K/ℚ)).erase g, pos (GreenQuatGuard.sample c b m h) n l r := by
  have h1 := neg_complement (Finset.univ : Finset Gal(K/ℚ)) (fun c => GreenQuatGuard.sample c b m h)
    (Finset.mem_univ g) n l r
  have h2 : neg (fun u => ∑ c ∈ (Finset.univ : Finset Gal(K/ℚ)), GreenQuatGuard.sample c b m h u) n l r =
      neg (ratSample b m h) n l r :=
    neg_congr n hlr (fun u hu => sum_samples b m h u (fun p hpool hc => hp u hu p hpool hc))
  rw [h2] at h1
  exact h1

/-- The same bound for the quaternion fee volume 𝒜 = min(P, N) of one class. -/
theorem cap_fees_complement (g : Gal(K/ℚ)) (b m : ℕ) (h : ℝ) (n : ℕ) {l r : ℝ} (hlr : l ≤ r)
    (hp : ∀ u ∈ Set.Ioc l r, ∀ p ∈ pool b m,
      Real.log p.val - Real.log (OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Xval b m) ∈ Set.Icc (u - h) u →
        ∀ v ∈ OAI.NumberTheory.Transcendence.Arith.pPlaces K p, v.e = 1) :
    (GreenQuatGuard.read (GreenQuatGuard.sample g b m h) n l r).2 ≤
      neg (ratSample b m h) n l r +
        ∑ c ∈ (Finset.univ : Finset Gal(K/ℚ)).erase g, pos (GreenQuatGuard.sample c b m h) n l r := by
  rw [fees_eq]
  exact (min_le_right _ _).trans (cap_complement g b m h n hlr hp)

end ClassChebotarev.CapComplement
end

#print axioms ClassChebotarev.CapComplement.neg_congr
#print axioms ClassChebotarev.CapComplement.cap_complement
#print axioms ClassChebotarev.CapComplement.cap_fees_complement
'''
out = ('import GreenQuatGuardPair\n\n-- ASSEMBLED by assemble_cap_complement.py from PaintVolumes.lean and FrobMass.lean. Do not edit by hand.\n'
       + body('PaintVolumes.lean') + '\n' + body('FrobMass.lean') + '\n' + new)
open('CapComplement.lean', 'w', encoding='utf-8').write(out)
print('written', len(out.splitlines()), 'lines')
