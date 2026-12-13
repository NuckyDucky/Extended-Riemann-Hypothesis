import OrbitGuard

/-!
# Exact deficit of a diagonal and one correction

Uses the read, charged low and centered-price interfaces of OpenAI math,
revision 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
Compare DigitSum/Diagonal and DigitSum/Successor. Here the diagonal
copies only the actual output vector, even for a redundant alphabet.
There is just one correction and one contextual read. No hypotheses
are made on intermediate precisions or the cost of a standalone read.
-/
namespace FieldTarget.OrbitDeficit
open Real Filter NumberField
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Primes DigitSum OrbitContext

attribute [local instance] readKnowledge

noncomputable section
variable {K : Type} [Field K] [NumberField K] {Q : DigitPrime K}
variable {P : ScaleParams} {s : Scale Q.q P} {C n : ℕ} {L E ι : Type}

/-- Independent output and correction labels. The whole output vector
is copied at each anchor. Only the correction contributes low charges. -/
structure Trial (Q : DigitPrime K) (n : ℕ) (L E ι : Type) where
  r : ReadFrame
  y : L → Fin n → 𝓞 K
  W : View Plane E
  a : ι → Low Q E
  z : Fin n → E → 𝓞 K

namespace Trial
variable (p : Trial Q n L E ι)

def preView := (View.copies p.r.anchors p.y).prod p.W
def lows (i : ι) : Low Q (L × E) := (p.a i).comap Prod.snd
def out (i : Fin n) (t : L × E) := p.y t.1 i
def signal (i : Fin n) (t : L × E) := p.y t.1 i + p.z i t.2

/-- Diagonal contribution per lane, counting distinct outputs once. -/
def diagonal : ℝ :=
  log (Nat.card (Set.range p.y)) / n *
  ((Cell.hull (insert finalSite p.r.anchors)).width - (Cell.hull p.r.anchors).width)

variable [Fintype ι]

def postView := (View.copies (insert finalSite p.r.anchors) p.y).prod (p.W.withLows p.a)

theorem post_eq : p.preView.withFinal p.lows p.out = p.postView := by
  ext u x y
  simp only [preView, postView, View.withFinal, View.rel_sup, View.rel_withLows,
    View.rel_prod, View.rel_copies, View.rel_copy, lows, Low.dest_comap, Low.res_comap,
    Function.comp_apply, Finset.mem_insert, out]
  constructor
  · rintro ⟨⟨⟨ha,hw⟩,hl⟩,hf⟩
    exact ⟨fun h => h.elim hf ha, hw, hl⟩
  · rintro ⟨h,hw,hl⟩
    exact ⟨⟨⟨fun ha => h (.inr ha),hw⟩,hl⟩,fun hf => h (.inl hf)⟩

/-- All budgets and test obligations concern the single joint correction.
The tag is needed only outside the directions already covered by anchors. -/
structure Fits (s : Scale Q.q P) (C : ℕ) : Prop where
  low : LowOK p.W n p.a ((s.m : ℝ)^2 * (s.b : ℝ)^50) ((s.m : ℝ)^C)
  height (l i) : WidthLE (p.y l i) (s.m * Q.c + C * √(log s.m))
  width (i t) : WidthLE (p.signal i t) (accWidth Q s s.N)
  route {k : Type} [Field k] {A : SpectralAlgebra k s.m}
      (t : TagTest Q s A E) (ht : t.Good p.W p.a) (i : Fin n) (M : Momentum) (hs : M.s = 1) :
    (∃ u ∈ p.r.anchors, ((3 / 4 : ℝ) : EReal) < M.coord u) ∨
      (A.Pass s.m (t.eval (p.z i)) M ∧
        ∀ j, ∃ u ∈ p.r.shares j, ((3 / 4 : ℝ) : EReal) < M.coord u)

variable [Finite L] [Finite E]

/-- Net credit of the correction before the read, with all lows charged. -/
def birth (H : ColdPrice K) (J : ColdPrice (ZMod Q.q)) : ℝ :=
  (J.center (p.W.withLows p.a) - H.center p.W - charge p.a) / n

def deficitH (s : Scale Q.q P) (H : ColdPrice K) : ℝ :=
  s.N * log Q.q * p.r.F.mass -
    H.readCost p.preView (residue Q s.N p.signal) p.r.F / n

def deficitJ (s : Scale Q.q P) (J : ColdPrice (ZMod Q.q)) : ℝ :=
  s.N * log Q.q * p.r.F.mass -
    J.readCost p.postView (residue Q s.N p.signal) p.r.F / n

def margin (s : Scale Q.q P) (H : ColdPrice K) (J : ColdPrice (ZMod Q.q)) : ℝ :=
  p.diagonal + p.birth H J + p.deficitH s H - p.deficitJ s J - fee Q s

variable [Nonempty L] [Nonempty E] [NeZero n]

omit [Fintype ι] in
theorem deficitH_nonneg (s : Scale Q.q P) (H : ColdPrice K) :
    0 ≤ p.deficitH s H := by
  have hh := H.readCost_le p.preView (residue Q s.N p.signal) p.r.F
  rw [log_card_vec] at hh
  apply sub_nonneg.mpr
  rw [div_le_iff₀ (by exact_mod_cast NeZero.pos n)]
  exact hh.trans_eq (by ring)

omit [NeZero n] in
/-- Exact normalized price before sending the carry. The same baseline
occurs in the two contexts, and the full-alphabet terms cancel as well. -/
theorem normalized (s : Scale Q.q P) (H : ColdPrice K) (J : ColdPrice (ZMod Q.q)) :
    (J.center ((p.preView.withFinal p.lows p.out).read (residue Q s.N p.signal) p.r.shares) -
       H.center (p.preView.read (residue Q s.N p.signal) p.r.shares) - charge p.lows) / n =
      p.diagonal + p.birth H J + p.deficitH s H - p.deficitJ s J := by
  have base : ∀ G : Type, [AddCommGroup G] → [Finite G] →
      H.baseline G p.r.shares = J.baseline G p.r.shares := by
    intro G _ _
    rw [H.baseline_eq, J.baseline_eq]
  have he : H.center p.preView =
      (Cell.hull p.r.anchors).width * log (Nat.card (Set.range p.y)) + H.center p.W := by
    rw [preView, H.center_prod, H.center_copies_range, Cell.width_hull]
    refine congrArg (fun u => OAI.NumberTheory.Transcendence.Tensor.Flat.width u *
      log (Nat.card (Set.range p.y)) + H.center p.W) ?_
    exact Finset.ext fun _ => by simp only [Finset.mem_insert]
  have je : J.center p.postView =
      (Cell.hull (insert finalSite p.r.anchors)).width * log (Nat.card (Set.range p.y)) +
        J.center (p.W.withLows p.a) := by
    rw [postView, J.center_prod, J.center_copies_range, Cell.width_hull]
    refine congrArg (fun u => OAI.NumberTheory.Transcendence.Tensor.Flat.width u *
      log (Nat.card (Set.range p.y)) + J.center (p.W.withLows p.a)) ?_
    exact Finset.ext fun _ => by simp only [Finset.mem_insert]
  have ha : charge p.lows = charge p.a := rfl
  rw [p.post_eq, ha, diagonal, birth, deficitH, deficitJ, ReadFrame.F,
    H.readCost_mask, J.readCost_mask, Price.maskCost, Price.maskCost, base, he, je]
  ring

/-- Pull the correction tests back from the product, retaining all its
labels and lanes. The normalized margin pays the exact carry allowance. -/
theorem block (s : Scale Q.q P) (H : ColdPrice K) (J : ColdPrice (ZMod Q.q))
    (h : p.Fits s C) :
    Block Q s H J C (p.margin s H J) p.r.shares p.preView p.lows p.out p.signal := by
  have hW : p.W.comap (Prod.snd : L × E → E) ≤ p.preView.center :=
    le_sup_right.trans le_sup_left
  refine ⟨h.low.pull hW, fun i e => h.height e.1 i, h.width, ?_, ?_⟩
  · intro k _ A t ht i M hs
    rcases h.route (t.project _) (ht.project hW) i M hs with ⟨u, hu, hg⟩ | ⟨hp,hj⟩
    · exact Or.inl ⟨u,fun _ _ e => congrFun (e.1 hu) i,hg⟩
    have eq : p.signal i - p.out i = p.z i ∘ Prod.snd := by
      funext t
      exact add_sub_cancel_left _ _
    rw [eq]
    exact Or.inr ⟨hp,hj⟩
  · rw [mul_comm, ← le_div_iff₀ (by exact_mod_cast NeZero.pos n),
      p.normalized s H J, margin, sub_add_cancel]

end Trial

/-- A single diagonal alphabet with k q-adic digits per lane. -/
def vector (Q : DigitPrime K) (k n : ℕ) (t : Fin n → ZMod (Q.q ^ k)) (i : Fin n) :=
  Q.rep k (t i)

theorem vector_size (Q : DigitPrime K) (k n : ℕ) :
    log (Nat.card (Set.range (vector Q k n))) = n * (k * log Q.q) := by
  have hi : Function.Injective (vector Q k n) := by
    intro x y e
    funext i
    simpa [vector] using congrArg (Q.red k) (congrFun e i)
  rw [← Nat.card_congr (Equiv.ofInjective _ hi), log_card_vec]

theorem vector_width (Q : DigitPrime K) (k n : ℕ) (t : Fin n → ZMod (Q.q ^ k)) (i : Fin n) :
    WidthLE (vector Q k n t i) (k * Q.c + Q.C) := Q.width_rep _ _

variable {H : ColdPrice K} {J : ColdPrice (ZMod Q.q)}

/-- At each scale only the difference of the read deficits matters. -/
theorem crosses (h : ∀ᶠ s in Scale.large Q.q P,
    ∃ (n : ℕ) (_ : NeZero n) (L E ι : Type) (_ : Finite L) (_ : Nonempty L)
      (_ : Finite E) (_ : Nonempty E) (_ : Fintype ι) (p : Trial Q n L E ι),
      p.Fits s C ∧ p.deficitJ s J - p.deficitH s H - p.birth H J <
        p.diagonal - OrbitPrices.ceiling K P - fee Q s) :
    OrbitGuard.Crosses Q P H J := by
  refine ⟨C, ?_⟩
  filter_upwards [h] with s hs
  obtain ⟨n,_,L,E,ι,_,_,_,_,_,p,hp,hg⟩ := hs
  have hm : OrbitPrices.ceiling K P < p.margin s H J := by
    unfold Trial.margin
    linarith only [hg]
  exact ⟨_,L × E,inferInstance,inferInstance,ι,inferInstance,n,inferInstance,
    _,_,_,_,_,hm,p.block s H J hp⟩

/-- A simpler sufficient target drops H's nonnegative deficit. Any
positive fraction of the extra digit count covers both fixed costs
and the fourth-root carry overhead. -/
theorem calibrated {γ : ℝ} (hg : 0 < γ)
    (h : ∀ᶠ s in Scale.large Q.q P,
    ∃ (n : ℕ) (_ : NeZero n) (L E ι : Type) (_ : Finite L) (_ : Nonempty L)
      (_ : Finite E) (_ : Nonempty E) (_ : Fintype ι) (p : Trial Q n L E ι),
      p.Fits s C ∧ p.deficitJ s J - p.birth H J ≤ p.diagonal - γ * extra s.m) :
    OrbitGuard.Crosses Q P H J := by
  let d := (Module.finrank ℚ K : ℝ)
  let b := 2 + 2 * Q.C + log 3 + log 2
  have hres : ∀ᶠ m : ℕ in atTop,
      OrbitPrices.ceiling K P + 1 + d * (b + log 3) + d * slack m ≤ γ * extra m :=
    OrbitSurplus.reserve _ _ hg
  apply crosses (C := C)
  filter_upwards [h,Scale.tendsto_m.eventually hres] with s hs hm
  obtain ⟨n,_,L,E,ι,_,_,_,_,_,p,hp,he⟩ := hs
  refine ⟨n,inferInstance,L,E,ι,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,p,hp,?_⟩
  have hb : 0 ≤ b := by
    have := Q.C_pos
    unfold b
    positivity
  have hc : fee Q s ≤ d * (slack s.m + b + log 3) :=
    log_card_widthBox_le K (add_nonneg (slack_nonneg _) hb)
  linarith only [p.deficitH_nonneg s H, hm, he, hc]

end
end FieldTarget.OrbitDeficit

#print axioms FieldTarget.OrbitDeficit.Trial
#print axioms FieldTarget.OrbitDeficit.Trial.preView
#print axioms FieldTarget.OrbitDeficit.Trial.lows
#print axioms FieldTarget.OrbitDeficit.Trial.out
#print axioms FieldTarget.OrbitDeficit.Trial.signal
#print axioms FieldTarget.OrbitDeficit.Trial.diagonal
#print axioms FieldTarget.OrbitDeficit.Trial.postView
#print axioms FieldTarget.OrbitDeficit.Trial.post_eq
#print axioms FieldTarget.OrbitDeficit.Trial.Fits
#print axioms FieldTarget.OrbitDeficit.Trial.birth
#print axioms FieldTarget.OrbitDeficit.Trial.deficitH
#print axioms FieldTarget.OrbitDeficit.Trial.deficitJ
#print axioms FieldTarget.OrbitDeficit.Trial.margin
#print axioms FieldTarget.OrbitDeficit.Trial.deficitH_nonneg
#print axioms FieldTarget.OrbitDeficit.Trial.normalized
#print axioms FieldTarget.OrbitDeficit.Trial.block
#print axioms FieldTarget.OrbitDeficit.vector
#print axioms FieldTarget.OrbitDeficit.vector_size
#print axioms FieldTarget.OrbitDeficit.vector_width
#print axioms FieldTarget.OrbitDeficit.crosses
#print axioms FieldTarget.OrbitDeficit.calibrated
