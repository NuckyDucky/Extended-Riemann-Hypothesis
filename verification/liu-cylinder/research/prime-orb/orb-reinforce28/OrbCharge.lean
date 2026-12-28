module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.ZMod.Basic
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Tactic.Choose
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith

/-! ## Reading a report in the presence of a key

This file is independent of the project arithmetic library. The cardinality
argument strengthens ResidualKey and ResidualTrade by requiring exact
preservation of the combined observation. Only the source must be finite.
The slots calculation retains the normalisation from Channel.price.
-/
@[expose] public section
noncomputable section
namespace PrimeOrb.Charge
open Real
open scoped Classical

variable {E Y X : Type} {k : ℕ}

def answers (g : E → Y) (x : E → X) (b : Y) := x '' {e | g e = b}

def Faithful (g : E → Y) (x : E → X) (c : E → Fin k) : Prop :=
  ∀ e u, g e = g u → (c e = c u ↔ x e = x u)

theorem necessary (g : E → Y) (x : E → X) {c : E → Fin k}
    (ok : ∀ e u, g e = g u → c e = c u → x e = x u) (b : Y) :
    Nat.card (answers g x b) ≤ k := by
  let D := answers g x b
  have reps (a : D) : ∃ e, g e = b ∧ x e = a.val := a.property
  choose rep key val using reps
  have inj : Function.Injective (fun a : D => c (rep a)) := by
    intro a a' h
    exact Subtype.ext ((val a).symm.trans
      ((ok _ _ ((key a).trans (key a').symm) h).trans (val a')))
  simpa only [Nat.card_fin] using Nat.card_le_card_of_injective _ inj

theorem enough [Finite E] (g : E → Y) (x : E → X)
    (cap : ∀ b, Nat.card (answers g x b) ≤ k) :
    ∃ c : E → Fin k, Faithful g x c := by
  have place (b : Y) : Nonempty (answers g x b ↪ Fin k) := by
    have fin : (answers g x b).Finite :=
      (Set.finite_range x).subset fun _ ⟨e,_,he⟩ => ⟨e,he⟩
    let := fin.fintype
    apply Function.Embedding.nonempty_of_card_le
    simpa only [Nat.card_eq_fintype_card,Fintype.card_fin] using cap b
  let book (b : Y) := Classical.choice (place b)
  let code (e : E) := book (g e) ⟨x e,e,rfl,rfl⟩
  have translate (e : E) (b : Y) (h : g e = b) :
      code e = book b ⟨x e,e,h,rfl⟩ := by subst b; rfl
  refine ⟨code,fun e u eq => ?_⟩
  rw [translate e (g u) eq,translate u (g u) rfl]
  exact ⟨fun h => congrArg Subtype.val ((book (g u)).injective h),
    fun h => congrArg (book (g u)) (Subtype.ext h)⟩

theorem alphabet [Finite E] (g : E → Y) (x : E → X) :
    (∃ c : E → Fin k, Faithful g x c) ↔ ∀ b, Nat.card (answers g x b) ≤ k := by
  refine ⟨?_,enough g x⟩
  rintro ⟨c,h⟩
  exact necessary g x (c := c) (fun e u eq => (h e u eq).mp)

theorem empty [IsEmpty E] (g : E → Y) (x : E → X) :
    ∃ c : E → Fin 0, Faithful g x c :=
  ⟨isEmptyElim,fun e => isEmptyElim e⟩

/-- The resident bit halves the required alphabet of six labels. -/
theorem six_labels (k : ℕ) :
    (∃ c : (Fin 2 × Fin 3) → Fin k, Faithful Prod.fst id c) ↔ 3 ≤ k := by
  constructor
  · rintro ⟨c,h⟩
    have inj : Function.Injective (fun a : Fin 3 => c (0,a)) := by
      intro u v eq
      exact congrArg Prod.snd ((h (0,u) (0,v) rfl).mp eq)
    simpa only [Nat.card_fin] using Nat.card_le_card_of_injective _ inj
  · intro le
    refine ⟨fun e => Fin.castLE le e.2,?_⟩
    rintro ⟨a,b⟩ ⟨c,d⟩ (e : a = c)
    subst c
    exact ⟨fun h => Prod.ext rfl (Fin.ext (congrArg (fun t : Fin k => t.val) h)),
      fun h => congrArg (fun z : Fin 2 × Fin 3 => Fin.castLE le z.2) h⟩

def amount (f : E → X) (n : ℕ) := log (Nat.card (Set.range f)) / n / 100

/-- Counting all words requires only a nonzero alphabet and a positive lane count. -/
theorem digits (q k n : ℕ) [NeZero q] [NeZero n] :
    amount (id : (Fin n → ZMod (q^k)) → _) n = k * log q / 100 := by
  have count : Nat.card (Fin n → ZMod (q^k)) = (q^k)^n := by
    rw [Nat.card_eq_fintype_card,Fintype.card_fun,Fintype.card_fin,ZMod.card]
  unfold amount
  rw [Set.range_id,Nat.card_univ,count,Nat.cast_pow,Nat.cast_pow,log_pow,log_pow,
      mul_div_cancel_left₀ _ (by exact_mod_cast (NeZero.pos n).ne' : (n:ℝ) ≠ 0)]

def first (q : ℕ) (loss : ℝ) : ℕ :=
  if loss < 0 then 0 else ⌊loss * 100 / log q⌋₊ + 1

theorem fits {q : ℕ} (hq : 1 < q) (loss : ℝ) (k : ℕ) :
    first q loss ≤ k ↔ 0 < k * log q / 100 - loss := by
  have h : 0 < log q := log_pos (by exact_mod_cast hq)
  unfold first
  split
  · rename_i hl
    exact iff_of_true (Nat.zero_le _) (sub_pos.mpr (hl.trans_le (by positivity)))
  · rename_i hl
    rw [sub_pos, lt_div_iff₀ (by norm_num : (0:ℝ) < 100),
        ← div_lt_iff₀ h, Nat.succ_le_iff, Nat.floor_lt (div_nonneg
          (mul_nonneg (le_of_not_gt hl) (by norm_num)) h.le)]

theorem positive_iff {q n : ℕ} [NeZero q] [NeZero n] (hq : 1 < q) (loss : ℝ) (k : ℕ) :
    0 < amount (id : (Fin n → ZMod (q^k)) → _) n - loss ↔ first q loss ≤ k := by
  rw [digits, fits hq]

/-- A strict inequality is needed at exact integral thresholds. -/
theorem exact_threshold {q : ℕ} (hq : 1 < q) (k : ℕ) :
    first q (k * log q / 100) = k + 1 := by
  have h : 0 < log q := log_pos (by exact_mod_cast hq)
  simp only [first,ite_eq_right (not_lt_of_ge (by positivity : 0 ≤ (k:ℝ)*log q/100))]
  rw [div_mul_cancel₀ _ (by norm_num : (100:ℝ) ≠ 0), mul_div_cancel_right₀ _ h.ne',
      Nat.floor_natCast]


/-- Shifting loss by a whole number of digit prices shifts the threshold exactly.
The lower loss must be nonnegative because the index is clipped at zero. -/
theorem translate {q : ℕ} (hq : 1 < q) {L : ℝ} (hL : 0 ≤ L) (r : ℕ) :
    first q (L + r * log q / 100) = first q L + r := by
  have h : 0 < log q := log_pos (by exact_mod_cast hq)
  have eq : (L + r * log q / 100)*100/log q = L*100/log q + r := by
    rw [add_mul,div_mul_cancel₀ _ (by norm_num : (100:ℝ) ≠ 0),add_div,
      mul_div_cancel_right₀ _ h.ne']
  have hn : 0 ≤ L + r * log q / 100 := by positivity
  have hd : 0 ≤ L * 100 / log q := by positivity
  rw [first,ite_eq_right (not_lt_of_ge hn),eq,Nat.floor_add_natCast hd,
    first,ite_eq_right (not_lt_of_ge hL),Nat.add_right_comm]

theorem monotone {q : ℕ} (hq : 1 < q) {L M : ℝ} (h : L ≤ M) :
    first q L ≤ first q M := by
  apply (fits hq L _).mpr
  exact lt_of_lt_of_le ((fits hq M _).mp le_rfl) (sub_le_sub_left h _)

/-- Only the numerical implication is used here. An arithmetic construction
must separately prove the saving in loss with the same witnesses. -/
theorem seven_logs {q : ℕ} (hq : 1 < q) {L M : ℝ} (hl : 0 ≤ L)
    (saving : L + 7 * log q ≤ M) : first q L + 700 ≤ first q M := by
  rw [← translate hq hl]
  apply monotone hq
  norm_num
  linarith only [saving]


/-- Arithmetic part of the alternative budget calculation. The comparison
of the two losses is a hypothesis. The implicit loss in a channel existence
statement alone does not supply it. -/
theorem precision_saving {q : ℕ} (hq : 1 < q) {L M I J A B : ℝ}
    (hl : 0 ≤ L) (hi : 100 ≤ I) (hj : 100 ≤ J)
    (ha : 1000 * (q:ℝ)^2 ≤ A) (hb : 1000 * (q:ℝ)^2 ≤ B)
    (drop : 3 * log q + (2-1/A)*(2*I+log q) + (2-1/B)*(2*J+log q) ≤ M-L) :
    L + 7 * log q + 799 < M ∧
    first q L + 700 + ⌊79900 / log q⌋₊ ≤ first q M := by
  have hq' : 1 < (q:ℝ) := by exact_mod_cast hq
  have lg := log_pos hq'
  have hs (D u : ℝ) (hd : 100 ≤ D) (hu : 1000 * (q:ℝ)^2 ≤ u) :
      799/2 + 2*log q < (2-1/u)*(2*D+log q) := by
    have sq : (q:ℝ) ≤ (q:ℝ)^2 := by nlinarith
    have hu' : 1 < u := by linarith only [hq',hu,sq]
    have hp : 0 < u := zero_lt_one.trans hu'
    have frac : (200 + log q)/u < 1/2 :=
      (div_lt_iff₀ hp).mpr (by
        linarith only [log_le_sub_one_of_pos (zero_lt_one.trans hq'),hu,sq,hq'])
    have mul : 0 ≤ 2-1/u := sub_nonneg.mpr ((div_le_iff₀ hp).mpr (by linarith only [hu']))
    calc
      _ < (2-1/u)*(200 + log q) := by
        rw [sub_mul,div_mul_eq_mul_div,one_mul]
        linarith only [frac]
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith only [hd]) mul
  have diff : L + 7 * log q + 799 < M := by
    linarith only [drop,hs I A hi ha,hs J B hj hb]
  refine ⟨diff,?_⟩
  let r := ⌊79900 / log q⌋₊
  have extra : (r:ℝ)*log q ≤ 79900 :=
    (le_div_iff₀ lg).mp (Nat.floor_le (by positivity))
  rw [Nat.add_assoc,← translate hq hl]
  apply monotone hq
  change L + (((700+r:ℕ):ℝ) * log q / 100) ≤ M
  rw [Nat.cast_add, Nat.cast_ofNat, add_mul]
  linarith only [diff,extra]

#print axioms precision_saving

#print axioms translate
#print axioms monotone
#print axioms seven_logs

#print axioms necessary
#print axioms enough
#print axioms alphabet
#print axioms empty
#print axioms six_labels
#print axioms digits
#print axioms fits
#print axioms positive_iff
#print axioms exact_threshold
end PrimeOrb.Charge
