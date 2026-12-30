import GreenQuatGuardPair

/-!
# The quaternion paint price is the cylinder's positive volume

Bottom-up step toward the one-J cap. `GreenQuatGuard.read` and `price`
(work/lean-night/local/quaternion, GreenQuatGuardTree 4374da68) paint a dyadic
tree of leaf readings `(b-a)·f(b)`. At each join the pure-quaternion square
measures contrast, and the fee is the cancellation. Here:

* `price_eq_pos`: the painted price equals the positive cylinder volume P,
  the sum of the positive parts of the leaves.
* `net_eq`: the signed net equals P − N.
* `fees_eq`: the accumulated fees equal 𝒜 = min(P, N), the cylinder's
  smaller volume.

So `bill = log q · P = log q · (max(P−N,0) + 𝒜)`, and the cap test `Small`
asks for this volume to be small at cofinal powers.

OPENAI MARKS: `Scale`, `primeWeight` (0a7d702b). Tensor geometry: none.
-/
noncomputable section
namespace ClassChebotarev.PaintVolumes
open GreenQuatGuard Real

/-- Positive cylinder volume of the leaves on the dyadic paint tree. -/
def pos (f : ℝ → ℝ) : ℕ → ℝ → ℝ → ℝ
  | 0, a, b => max ((b-a)*f b) 0
  | n+1, a, b => pos f n a ((a+b)/2) + pos f n ((a+b)/2) b

/-- Negative cylinder volume of the leaves. -/
def neg (f : ℝ → ℝ) : ℕ → ℝ → ℝ → ℝ
  | 0, a, b => max (-((b-a)*f b)) 0
  | n+1, a, b => neg f n a ((a+b)/2) + neg f n ((a+b)/2) b

theorem split (x : ℝ) : x = max x 0 - max (-x) 0 := by
  rcases le_total x 0 with h | h
  · rw [max_eq_right h, max_eq_left (by linarith)]; ring
  · rw [max_eq_left h, max_eq_right (by linarith)]; ring

theorem price_eq_pos (f : ℝ → ℝ) (n : ℕ) (a b : ℝ) : price f n a b = pos f n a b := by
  induction n generalizing a b with
  | zero => show max ((b-a)*f b) 0 + 0 = max ((b-a)*f b) 0; ring
  | succ n ih => rw [price_join, ih, ih]; rfl

theorem net_eq (f : ℝ → ℝ) (n : ℕ) (a b : ℝ) :
    (GreenQuatGuard.read f n a b).1 = pos f n a b - neg f n a b := by
  induction n generalizing a b with
  | zero => exact split ((b-a)*f b)
  | succ n ih =>
    show (GreenQuatGuard.read f n a ((a+b)/2)).1 + (GreenQuatGuard.read f n ((a+b)/2) b).1 =
      (pos f n a ((a+b)/2) + pos f n ((a+b)/2) b) - (neg f n a ((a+b)/2) + neg f n ((a+b)/2) b)
    rw [ih, ih]; ring

theorem fees_eq (f : ℝ → ℝ) (n : ℕ) (a b : ℝ) :
    (GreenQuatGuard.read f n a b).2 = min (pos f n a b) (neg f n a b) := by
  have h1 := price_eq_pos f n a b
  have h2 := net_eq f n a b
  unfold price at h1
  rw [h2] at h1
  rcases le_total (pos f n a b) (neg f n a b) with h | h
  · rw [min_eq_left h]; rw [max_eq_right (by linarith)] at h1; linarith
  · rw [min_eq_right h]; rw [max_eq_left (by linarith)] at h1; linarith

theorem price_net_fees (f : ℝ → ℝ) (n : ℕ) (a b : ℝ) :
    price f n a b = max (pos f n a b - neg f n a b) 0 + min (pos f n a b) (neg f n a b) := by
  rw [price, net_eq, fees_eq]

variable {K : Type} [Field K] [NumberField K]

/-- The cap's bill is log q times the positive cylinder volume of the sample. -/
theorem bill_eq (g : Gal(K/ℚ)) (P : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams)
    (q b m : ℕ) :
    bill g P q b m =
      log q * pos (sample g b m (P.c/2)) (depth P q b m) (-2*log b) (2*log b) := by
  rw [bill, price_eq_pos]

/-! ## Complement volumes (Liu's subgroup/complement step, read on the cylinder)

Liu (Hexagon 2612.04369, §117 and §1.5) proves only *upper* bounds, for a
class set and for its complement, and gets the lower bound from their sum,
the rational reading. On the cylinder this is a statement about volumes:
the deficit volume of one class is at most the total's deficit volume plus
the excess volumes of the other classes. -/

theorem max_add_le (x y : ℝ) : max (x + y) 0 ≤ max x 0 + max y 0 := by
  rcases le_total x 0 with hx | hx <;> rcases le_total y 0 with hy | hy <;>
    simp only [max_eq_left, max_eq_right, hx, hy] <;>
    first
    | (rw [max_le_iff]; constructor <;> linarith)
    | linarith [le_max_left (x+y) 0, le_max_right (x+y) 0]

theorem neg_split (x y : ℝ) : max (-x) 0 ≤ max (-(x + y)) 0 + max y 0 := by
  have := max_add_le (-(x+y)) y
  rw [show -(x+y) + y = -x by ring] at this
  exact this

/-- Excess volume is subadditive over the paint. -/
theorem pos_add (f g : ℝ → ℝ) (n : ℕ) (a b : ℝ) :
    pos (fun u => f u + g u) n a b ≤ pos f n a b + pos g n a b := by
  induction n generalizing a b with
  | zero =>
    show max ((b-a)*(f b + g b)) 0 ≤ max ((b-a)*f b) 0 + max ((b-a)*g b) 0
    rw [mul_add]; exact max_add_le _ _
  | succ n ih =>
    show pos (fun u => f u + g u) n a ((a+b)/2) + pos (fun u => f u + g u) n ((a+b)/2) b ≤
      (pos f n a ((a+b)/2) + pos f n ((a+b)/2) b) + (pos g n a ((a+b)/2) + pos g n ((a+b)/2) b)
    linarith [ih a ((a+b)/2), ih ((a+b)/2) b]

/-- A deficit is bounded by the deficit of a sum plus the excess of the added part. -/
theorem neg_le (f g : ℝ → ℝ) (n : ℕ) (a b : ℝ) :
    neg f n a b ≤ neg (fun u => f u + g u) n a b + pos g n a b := by
  induction n generalizing a b with
  | zero =>
    show max (-((b-a)*f b)) 0 ≤ max (-((b-a)*(f b + g b))) 0 + max ((b-a)*g b) 0
    rw [mul_add]; exact neg_split _ _
  | succ n ih =>
    show neg f n a ((a+b)/2) + neg f n ((a+b)/2) b ≤
      (neg (fun u => f u + g u) n a ((a+b)/2) + neg (fun u => f u + g u) n ((a+b)/2) b) +
        (pos g n a ((a+b)/2) + pos g n ((a+b)/2) b)
    linarith [ih a ((a+b)/2), ih ((a+b)/2) b]

theorem pos_zero (n : ℕ) (a b : ℝ) : pos (fun _ => (0:ℝ)) n a b = 0 := by
  induction n generalizing a b with
  | zero => show max ((b-a)*0) 0 = 0; simp
  | succ n ih =>
    show pos (fun _ => (0:ℝ)) n a ((a+b)/2) + pos (fun _ => (0:ℝ)) n ((a+b)/2) b = 0
    rw [ih, ih]; ring

/-- Excess volume of a sum of class samples is at most the sum of their excess volumes. -/
theorem pos_sum {ι : Type} (s : Finset ι) (f : ι → ℝ → ℝ) (n : ℕ) (a b : ℝ) :
    pos (fun u => ∑ c ∈ s, f c u) n a b ≤ ∑ c ∈ s, pos (f c) n a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; rw [pos_zero]
  | insert c s hc ih =>
    simp only [Finset.sum_insert hc]
    exact (pos_add (f c) (fun u => ∑ c ∈ s, f c u) n a b).trans (by linarith)

/-- **Complement volumes.** For a finite family of class samples, the deficit volume
of class `g` is at most the deficit volume of the total plus the excess volumes of
the other classes. With the rational sample as the total this is Liu's (1199)→(1200)
step on the cylinder: one-sided caps on every class give the missing lower bounds. -/
theorem neg_complement {ι : Type} [DecidableEq ι] (s : Finset ι) (f : ι → ℝ → ℝ)
    {g : ι} (hg : g ∈ s) (n : ℕ) (a b : ℝ) :
    neg (f g) n a b ≤ neg (fun u => ∑ c ∈ s, f c u) n a b +
      ∑ c ∈ s.erase g, pos (f c) n a b := by
  have hsum : (fun u => ∑ c ∈ s, f c u) = fun u => f g u + ∑ c ∈ s.erase g, f c u := by
    funext u; rw [← Finset.add_sum_erase s _ hg]
  have h1 := neg_le (f g) (fun u => ∑ c ∈ s.erase g, f c u) n a b
  have h2 := pos_sum (s.erase g) f n a b
  rw [hsum]; linarith

/-- The quaternion fees of one class (its cancellation volume 𝒜) obey the same bound. -/
theorem fees_complement {ι : Type} [DecidableEq ι] (s : Finset ι) (f : ι → ℝ → ℝ)
    {g : ι} (hg : g ∈ s) (n : ℕ) (a b : ℝ) :
    (GreenQuatGuard.read (f g) n a b).2 ≤ neg (fun u => ∑ c ∈ s, f c u) n a b +
      ∑ c ∈ s.erase g, pos (f c) n a b := by
  rw [fees_eq]
  exact (min_le_right _ _).trans (neg_complement s f hg n a b)

end ClassChebotarev.PaintVolumes
end

#print axioms ClassChebotarev.PaintVolumes.pos_sum
#print axioms ClassChebotarev.PaintVolumes.neg_complement
#print axioms ClassChebotarev.PaintVolumes.fees_complement
#print axioms ClassChebotarev.PaintVolumes.price_eq_pos
#print axioms ClassChebotarev.PaintVolumes.net_eq
#print axioms ClassChebotarev.PaintVolumes.fees_eq
#print axioms ClassChebotarev.PaintVolumes.price_net_fees
#print axioms ClassChebotarev.PaintVolumes.bill_eq
#print OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.primeWeight
