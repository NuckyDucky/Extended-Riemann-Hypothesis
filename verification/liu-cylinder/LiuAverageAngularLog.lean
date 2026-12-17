import LiuAverageAngularMidpoint

noncomputable section
namespace FieldTarget.LiuAverage.Angular
open Finset Real

def Covers (X : ℕ) (P : Finset Nat.Primes) :=
  ∀ p : Nat.Primes, p ∈ P ↔ ∃ z ∈ annulus X, N z = p.val

theorem covers_iff (X : ℕ) (P : Finset Nat.Primes) :
    Covers X P ↔ ∀ p : Nat.Primes, p ∈ P ↔ X < p.val ∧ p.val ≤ 2*X ∧ p.val % 4 ≠ 3 := by
  have he (p : Nat.Primes) :
      (∃ z ∈ annulus X, N z = p.val) ↔ X < p.val ∧ p.val ≤ 2*X ∧ p.val % 4 ≠ 3 := by
    constructor
    · rintro ⟨z,hz,hn⟩
      have hx := (mem_annulus.mp hz).2
      rw [hn] at hx
      exact ⟨hx.1,hx.2,fun h => inert (X:=X) p.property h (fun _ => True)
        ((mask_at p.property _ hz hn).mpr trivial)⟩
    · exact fun h => split p.property ⟨h.1,h.2.1⟩ h.2.2
  simp only [Covers,he]

theorem log_gate {X : ℕ} {P : Finset Nat.Primes} (hc : Covers X P)
    (M : ℕ) (s : Point → Prop) [DecidablePred s] :
    log (gate X M s : ℝ) =
    ∑ p ∈ P, log p.val * (gate X M s).factorization p.val := by
  let g := gate X M s
  have hsub : g.primeFactors ⊆ P.image (fun p => p.val) := by
    intro p hp
    have h := Nat.prime_of_mem_primeFactors hp
    obtain ⟨z,hz,_,hn⟩ := (mask_dvd h s).mp
      ((Nat.dvd_gcd_iff.mp (Nat.dvd_of_mem_primeFactors hp)).2)
    exact mem_image.mpr ⟨⟨p,h⟩,(hc _).mpr ⟨z,hz,hn⟩,rfl⟩
  have he : (∏ p ∈ P, p.val ^ g.factorization p.val) = g := by
    calc
      _ = ∏ p ∈ P.image (fun p => p.val), p^g.factorization p :=
        (prod_image (f:=fun p : ℕ => p ^ g.factorization p)
          (s:=P) (g:=fun p : Nat.Primes => p.val) (fun p _ q _ h => Subtype.ext h)).symm
      _ = ∏ p ∈ g.primeFactors, p^g.factorization p := by
        symm
        apply prod_subset hsub
        intro p _ hp
        have hh : g.factorization p = 0 := by
          rwa [← Finsupp.notMem_support_iff,Nat.support_factorization]
        rw [hh,pow_zero]
      _ = g := Nat.prod_factorization_pow_eq_self (gate_pos _ _ _).ne'
  have he' := congrArg (fun m : ℕ => log (m:ℝ)) he
  simp only [Nat.cast_prod,Nat.cast_pow] at he'
  rw [log_prod (fun p _ => pow_ne_zero _ (by exact_mod_cast p.property.ne_zero))] at he'
  refine he'.symm.trans (sum_congr rfl ?_)
  intro p _
  rw [log_pow,mul_comm]

theorem total_log {X : ℕ} {P : Finset Nat.Primes} (hc : Covers X P) :
    ∑ p ∈ P, log p.val ≤ X * log 4 := by
  have hh := clean_height X (∏ z ∈ (annulus X).filter (fun _ => True), N z)
  have hg : gate X 0 (fun _ => True) = mask X (fun _ => True) := Nat.gcd_zero_left _
  change log (mask X (fun _ => True) : ℝ) ≤ _ at hh
  rw [← hg,log_gate hc] at hh
  refine le_trans (le_of_eq (sum_congr rfl ?_)) hh
  intro p hp
  obtain ⟨z,hz,hn⟩ := (hc p).mp hp
  simp [gate_factor _ _ _ p.property,mask_at p.property _ hz hn]

def signedLog (B X M : ℕ) : ℝ :=
  (∑ j ∈ range B, (2:ℝ)^j *
    (log (gate X M (fun z => digit (code B z) j = 1) : ℝ) -
     log (gate X M (fun z => ¬ digit (code B z) j = 1) : ℝ))) / 2^B

theorem signedLog_eq {X : ℕ} {P : Finset Nat.Primes} (hc : Covers X P) (B M : ℕ) :
    signedLog B X M = ∑ p ∈ P, log p.val * signed B X M p.val := by
  unfold signedLog signed
  simp only [log_gate hc, ← sum_sub_distrib, mul_sum, ← mul_div_assoc,← sum_div]
  rw [sum_comm]
  congr 1
  apply sum_congr rfl
  intro p _
  apply sum_congr rfl
  intro j _
  ring

end FieldTarget.LiuAverage.Angular
end
#print axioms FieldTarget.LiuAverage.Angular.covers_iff
#print axioms FieldTarget.LiuAverage.Angular.total_log
#print axioms FieldTarget.LiuAverage.Angular.signedLog_eq
