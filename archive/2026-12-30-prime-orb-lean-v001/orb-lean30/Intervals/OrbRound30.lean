import OrbitDenseRound

/-!
The sampling estimate with a full logarithmic window up to two periods at
either end. The midpoint proof, finite exposure and simultaneous choice
are adapted from the Orbit sources in L37/port-source/grid435/src.
They use the OpenAI math mesh and period interface in Primes/Round.
-/
namespace PrimeOrb.Continuous.Rounding
open FieldTarget Real Finset Filter
open FieldTarget.OrbitExposure (center)
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Round
set_option maxHeartbeats 1300000
set_option maxRecDepth 6200
variable {ι : Type*} {B R U V M δ θ ε : ℝ} {N : ℕ}

/- Adapted from OrbitExposure.lean, SHA-256 5b240a0151efb2b03a4520f19d0742eb019b29844cefc1f8fc9553f3305a50dc -/
theorem locate (g : Mesh B N) (_hR : 4*B ≤ R)
    (K : Finset ℤ) (hK : ∀ k : ℤ, k ∈ K ↔ -R ≤ (k:ℝ)*B ∧ (k:ℝ)*B+B ≤ R)
    {y : ℝ} (hy : |y| ≤ R-2*B)
    (away : ¬∃ (i : Fin N) (k : ℤ), |(k:ℝ)*B| ≤ R ∧ |y - g.left i k| ≤ δ) :
    ∃ (i : Fin N) (k : ℤ), k ∈ K ∧
      (g.left i k + δ ≤ y ∧ y ≤ g.right i k - δ) ∧
      |y - (center g i + (k:ℝ)*B)| ≤ B/N := by
  obtain ⟨i,k,hl,hr⟩ := g.cover y
  obtain ⟨ha,hb⟩ := g.bounds i k
  obtain ⟨h₀,h₁⟩ := abs_le.mp hy
  have hB := g.period_pos
  have hk : k ∈ K := (hK k).mpr (by constructor <;> linarith)
  have left : δ < |y - g.left i k| :=
    lt_of_not_ge fun h => away ⟨i,k,abs_le.mpr (by constructor <;> linarith),h⟩
  have right : δ < |y - g.right i k| := by
    obtain ⟨j,l,h,he⟩ := g.right_eq_left i k
    have hl' : |(l:ℝ)*B| ≤ R := by
      rcases h with rfl|rfl <;> rw [abs_le] <;> push_cast <;> constructor <;> linarith
    rw [he]
    exact lt_of_not_ge fun h => away ⟨j,l,hl',h⟩
  rw [abs_of_nonneg (sub_nonneg.mpr hl)] at left
  rw [abs_of_nonpos (sub_nonpos.mpr hr)] at right
  refine ⟨i,k,hk,⟨by linarith,by linarith⟩,?_⟩
  have eq : center g i + (k:ℝ)*B = (g.left i k + g.right i k)/2 := by
    unfold center Mesh.left Mesh.right
    ring
  rw [eq,abs_le]
  constructor <;> linarith only [hl,hr,(g.length i k).2]

/- Adapted from OrbitDenseExposure.lean, SHA-256 e12ee14ad15bd553432e009b4e01fc991edc122f7393d85f01cba91ae9ad5a5d -/
theorem bound (g : Mesh B N) (P : Finset ι) (x w W' : ι → ℝ)
    (W : ℝ → ℝ) (hW : ∀ z, 0 ≤ W z) (hW' : ∀ z, W z ≤ 1)
    (hlip : ∀ a b, W a ≤ W b + |a-b|)
    (hM : 0 ≤ M) (hw : ∀ p ∈ P, w p ∈ Set.Icc 0 M)
    (hR : 4*B ≤ R) {C : ℝ}
    (hbulk : ∀ (t : ℝ) (S : Finset ι), S ⊆ P →
      (∀ p ∈ S, ∃ (i : Fin N) (k : ℤ), |(k:ℝ)*B| ≤ R ∧ |x p+t-g.left i k| ≤ δ) →
      (S.card:ℝ) ≤ C)
    (K : Finset ℤ) (hK : ∀ k : ℤ, k ∈ K ↔ -R ≤ (k:ℝ)*B ∧ (k:ℝ)*B+B ≤ R)
    (t : ℝ) (hread : ∀ p ∈ P, W' p = if |x p + t| ≤ R-2*B then W (x p+t) else 0) :
    (∑ p ∈ P, w p * W' p) ≤
      (∑ i, ∑ k ∈ K, W (center g i + (k:ℝ)*B) * g.score P x w δ i k t) +
      (C*M + (∑ p ∈ P, w p)*(B/N)) := by
  classical
  let bad (p : ι) := ∃ (i : Fin N) (k : ℤ), |(k:ℝ)*B| ≤ R ∧ |x p + t - g.left i k| ≤ δ
  let S := P.filter bad
  have hcount : (S.card : ℝ) ≤ C := hbulk t S (filter_subset _ _)
    (fun _ hp => (mem_filter.mp hp).2)
  have hbad : (∑ p ∈ P, if bad p then w p else 0) ≤ C*M := by
    rw [← sum_filter]
    have h := sum_le_card_nsmul S w M (fun p hp => (hw p (mem_filter.mp hp).1).2)
    rw [nsmul_eq_mul] at h
    exact h.trans (mul_le_mul_of_nonneg_right hcount hM)
  let A (p : ι) (i : Fin N) (k : ℤ) :=
    W (center g i + (k:ℝ)*B) * if g.left i k + δ ≤ x p+t ∧ x p+t ≤ g.right i k-δ then w p else 0
  have hB := g.period_pos
  have hstep (p : ι) (hp : p ∈ P) :
      w p * W' p ≤ (∑ i, ∑ k ∈ K, A p i k) +
        ((if bad p then w p else 0) + w p * (B/N)) := by
    have h0 := (hw p hp).1
    have hA (i : Fin N) (k : ℤ) : 0 ≤ A p i k :=
      mul_nonneg (hW _) (by split <;> [exact h0; exact le_rfl])
    have ha : 0 ≤ ∑ i, ∑ k ∈ K, A p i k :=
      sum_nonneg fun i _ => sum_nonneg fun k _ => hA i k
    have ht : 0 ≤ w p * (B/N) := by positivity
    rw [hread p hp]
    by_cases h : bad p
    · rw [ite_eq_left h]
      refine le_trans (mul_le_of_le_one_right h0 ?_) (by linarith only [ha,ht])
      split <;> [apply hW'; exact zero_le_one]
    rw [ite_eq_right h]
    split
    · rename_i hy
      obtain ⟨i,k,hk,hit,hd⟩ := locate g hR K hK hy h
      have row : A p i k ≤ ∑ j, ∑ l ∈ K, A p j l :=
        (single_le_sum (f := A p i) (fun l _ => hA i l) hk).trans
          (single_le_sum (f := fun j => ∑ l ∈ K, A p j l)
            (fun j _ => sum_nonneg fun l _ => hA j l) (mem_univ i))
      unfold A at row
      rw [ite_eq_left hit,mul_comm] at row
      have step := (hlip (x p+t) (center g i + (k:ℝ)*B)).trans (add_le_add le_rfl hd)
      have hwstep := mul_le_mul_of_nonneg_left step h0
      rw [mul_add] at hwstep
      linarith only [hwstep,row]
    · rw [mul_zero]
      exact add_nonneg ha (add_nonneg le_rfl ht)
  have htotal := sum_le_sum hstep
  simp only [sum_add_distrib, ← sum_mul] at htotal
  refine htotal.trans (add_le_add ?_ (add_le_add hbad le_rfl))
  rw [sum_comm]
  refine sum_le_sum fun i _ => ?_
  rw [sum_comm]
  apply sum_le_sum
  intro k _
  unfold A Mesh.score
  rw [mul_sum]

/- Adapted from OrbitDenseSample.lean, SHA-256 4a9cd49967f23995d2db55b169b18350c42cae45627edf0abdd0863631d284b5 -/
theorem simultaneous (g : Mesh B N) (P : Finset ι) (x w : ι → ℝ)
    (W : ℝ → ℝ) (hW : ∀ z, 0 ≤ W z)
    (hlip : ∀ a b, W a ≤ W b + |a-b|)
    (hprob : ∀ z (s : Finset ℤ), ∑ k ∈ s, W (z+k*B) ≤ 1)
    (hM : 0 ≤ M) (hw : ∀ p ∈ P, w p ∈ Set.Icc 0 M)
    (hR : 4*B ≤ R) {C : ℝ}
    (hbulk : ∀ (t : ℝ) (S : Finset ι), S ⊆ P →
      (∀ p ∈ S, ∃ (i : Fin N) (k : ℤ), |(k:ℝ)*B| ≤ R ∧ |x p+t-g.left i k| ≤ δ) →
      (S.card:ℝ) ≤ C)
    (hδ : 0 < δ) (hθ : 0 < θ) (hU : 0 < U)
    (hspace : ∀ p ∈ P, ∀ r ∈ P, p ≠ r → 1/U ≤ |x p - x r|)
    (hv : (2*(B/N)*U+1) * (∑ p ∈ P, (w p)^2) ≤ V) (hP : (P.card:ℝ) ≤ U)
    (hc : 2*((N:ℝ)*(2*R/B)*U)+1 ≤ exp (θ*ε - θ^2/2*V)) :
    ∃ a : Fin N → ℤ, (∀ i, -R ≤ g.left i (a i) ∧ g.right i (a i) ≤ R) ∧
      ∀ t : ℝ, (∑ p ∈ P, w p * if |x p+t| ≤ R-2*B then W (x p+t) else 0) ≤
        ((∑ i, g.score P x w δ i (a i) t) + ε) +
          (C*M + (∑ p ∈ P, w p) * (B/N)) := by
  have hB := g.period_pos
  obtain ⟨K,hK,hsize,hmem⟩ := OrbitPeriods.choose hB hR
  let u (i : Fin N) (k : ℤ) := W (OrbitExposure.center g i + k*B)
  have hcount := (OrbitPeriods.event_bound (N := N) hB (by linarith : 0 ≤ R) hsize hP).trans hc
  obtain ⟨a,ha,h⟩ := OrbitDenseSample.all_shifts g P x w K hK u (fun _ _ _ => hW _) (fun _ => hprob _ _)
    (fun p hp => (hw p hp).1) hδ hθ hU hspace hv hcount
  refine ⟨a,fun i => ?_,fun t => ?_⟩
  · obtain ⟨hl,hr⟩ := (hmem _).mp (ha i)
    exact ⟨hl.trans (g.bounds _ _).1,(g.bounds _ _).2.trans hr⟩
  · have h1 (z : ℝ) : W z ≤ 1 := by simpa using hprob z {0}
    exact (bound g P x w (fun p => if |x p+t| ≤ R-2*B then W (x p+t) else 0)
      W hW h1 hlip hM hw hR hbulk K hmem t (fun _ _ => rfl)).trans (add_le_add (h t) le_rfl)

/- Adapted from OrbitWindow.lean, SHA-256 38c57e207af8ebba8e1dc554f5a214ee49de15765388435bdf30045ea63cfc09 -/
theorem support {v X b t : ℝ} (hv : 0 < v) (hX : 0 < X) (hb : 1 < b)
    (ht : |t| ≤ log b) (h : |log v - log X + t| ≤ log b) :
    |log v - log X| ≤ 2 * log b ∧ X/b^2 ≤ v ∧ v ≤ X*b^2 := by
  have h0 := zero_lt_one.trans hb
  have hr := log_pos hb
  have ha : |log v - log X| ≤ 2 * log b := by
    have h' := abs_add_le (log v - log X + t) (-t)
    rw [← sub_eq_add_neg,add_sub_cancel_right,abs_neg] at h'
    linarith
  refine ⟨ha,?_,?_⟩
  · rw [← log_le_log_iff (by positivity) hv, log_div hX.ne' (by positivity),log_pow]
    push_cast
    linarith [(abs_le.mp ha).1]
  · rw [← log_le_log_iff hv (by positivity), log_mul hX.ne' (by positivity),log_pow]
    push_cast
    linarith [(abs_le.mp ha).2]

/- Adapted from OrbitDenseRound.lean, SHA-256 ffb0cf8d9683b55389d928bfe5cb77f8a3a97dd5a832251f2eda398b1efa9c7d -/
theorem capture {q b m N : ℕ} {δ θ ε : ℝ} (hq : 2 ≤ q)
    (h : OrbitDenseRates.Bounds q b m (Xval b m/(b:ℝ)^2) (Xval b m*(b:ℝ)^2) N δ θ ε)
    (W : ℝ → ℝ) (hW : ∀ z, 0 ≤ W z) (hlip : ∀ a b, W a ≤ W b + |a-b|)
    (hprob : ∀ z (s : Finset ℤ), ∑ k ∈ s, W (z+k*log q) ≤ 1)
    (w : Nat.Primes → ℝ) (hw : ∀ p, 0 ≤ w p) (hw' : ∀ p, w p ≤ log p.val / p.val) :
    ∃ L core, RegularL b m q L core ∧ L.card = N ∧ core.card = N ∧
      core.logLength = log q - N*(2*δ) ∧
      ∀ s : ℝ, s ∈ Set.Icc (1/(b:ℝ)) b →
      (∑' p, w p * if |log p.val - log (Xval b m) + log s| ≤ log b - 2 * log q
        then W (log p.val - log (Xval b m) + log s) else 0) ≤
      core.weight (s / Xval b m) w + 2*ε := by
  let X := Xval b m
  let U := X*(b:ℝ)^2
  let A := X/(b:ℝ)^2
  let x (p : Nat.Primes) := log p.val - log X
  let M := log U / A
  have hb := zero_lt_one.trans h.b_gt
  have hq0 : 0 < (q:ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hX : 0 < X := by
    change 0 < (m:ℝ)^2 * (b:ℝ)^100
    exact mul_pos (pow_pos h.m_pos _) (pow_pos hb _)
  have hu : 0 < U := mul_pos hX (by positivity)
  have ha : 0 < A := h.l_pos
  have hM : 0 ≤ M := (div_pos h.z_pos ha).le
  obtain ⟨P,pc,_,mem⟩ := OrbitWindow.interval ha hu
  have hp : ∀ p ∈ P, A ≤ (p.val:ℝ) ∧ (p.val:ℝ) ≤ U :=
    fun p h₀ => (mem p).mp h₀
  have hsep (p) (hp' : p ∈ P) (r) (hr : r ∈ P) (hne : p ≠ r) :
      1/U ≤ |x p - x r| := by
    unfold x
    rw [sub_sub_sub_cancel_right]
    exact SquareSeparation.integer_gap p.property.pos r.property.pos
      (hp p hp').2 (hp r hr).2 (fun e => hne (Nat.Primes.coe_nat_injective e))
  let C := OrbitDenseRates.contacts q b U N δ
  have hex : ∃ g : Mesh (log q) N, ∀ (t : ℝ) (S : Finset Nat.Primes), S ⊆ P →
      (∀ p ∈ S, ∃ (i : Fin N) (k : ℤ), |(k:ℝ)*log q| ≤ log b ∧ |x p+t-g.left i k| ≤ δ) →
      (S.card:ℝ) ≤ C := by
    unfold C OrbitDenseRates.contacts
    split
    · rename_i hgap
      obtain ⟨g,free⟩ := GlobalSquareMesh.make hq h.b_gt.le h.n_pos hu hgap
      exact ⟨g,OrbitDenseExposure.single (free P X fun p hp' =>
        ⟨by exact_mod_cast h.primes.trans_le (hp _ hp').1,(hp _ hp').2⟩)⟩
    · have hn := h.n_pos
      obtain ⟨g,_⟩ := GlobalSquareMesh.make (δ := 0) hq h.b_gt.le hn hu
        (by rw [mul_zero]; positivity)
      exact ⟨g,OrbitCrowd.strips g P x hu h.d_pos.le h.window hsep⟩
  obtain ⟨g,bulk⟩ := hex
  have hmax (p) (hp' : p ∈ P) : w p ∈ Set.Icc 0 M :=
    ⟨hw p,(hw' p).trans (OrbitWeights.point ha (le_refl (log U)) h.z_pos (hp p hp'))⟩
  have htail := OrbitWeights.tail ha (le_refl (log U)) h.z_pos hw hw' hp
  have hB := log_pos (by exact_mod_cast hq : 1 < (q:ℝ))
  have hv := mul_le_mul_of_nonneg_left htail
    (by positivity : 0 ≤ 2*(log q/N)*U + 1)
  obtain ⟨a,bounds,read⟩ := simultaneous g P x w W hW hlip hprob
    hM hmax h.window bulk h.d_pos h.angle hu hsep hv pc h.events
  have count : N ≤ m^100 := by exact_mod_cast h.count
  obtain ⟨L,core,hl,_,readCore,lc,cc,size⟩ :=
    OrbitBands.pair hb hq0 g bounds count h.d_pos h.small h.buffer h.loss
  have mass : ∑ p ∈ P, w p ≤ U * M := by
    have hv := sum_le_card_nsmul P w M (fun p hp' => (hmax p hp').2)
    rw [nsmul_eq_mul] at hv
    exact hv.trans (mul_le_mul_of_nonneg_right pc hM)
  have budget : C*M + (∑ p ∈ P, w p)*(log q/N) ≤ ε := by
    refine le_trans ?_ h.errors
    rw [← mul_assoc U M]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right mass
      (div_nonneg g.period_pos.le (Nat.cast_nonneg _)))
  refine ⟨L,core,hl,lc,cc,size,fun s hs => ?_⟩
  have hs0 := lt_of_lt_of_le (by positivity) hs.1
  have ht : |log s| ≤ log b := by
    have h1 := log_le_log (by positivity) hs.1
    rw [one_div,log_inv] at h1
    exact abs_le.mpr ⟨h1,log_le_log hs0 hs.2⟩
  rw [tsum_eq_sum (s := P)]
  · have h' := (read (log s)).trans
      (add_le_add (add_le_add (OrbitTransfer.below h.d_pos readCore P hw hs0 hX) le_rfl) budget)
    exact h'.trans_eq (by unfold X; ring)
  · intro p hp'
    rw [ite_eq_right, mul_zero]
    exact fun hh => hp' ((mem p).mpr
      (support (by exact_mod_cast p.property.pos) hX h.b_gt ht (by linarith only [hh,hB])).2)


/-- This is a single fundamental band and core for every shift s. A translation
of the test function costs no Lipschitz factor or period mass. -/
theorem translate {q b m N : ℕ} {δ θ ε a V T : ℝ} (hq : 2 ≤ q)
    (h : OrbitDenseRates.Bounds q b m (Xval b m/(b:ℝ)^2) (Xval b m*(b:ℝ)^2) N δ θ ε)
    (tid : T + 2*a = log (Xval b m)) (rad : V+|a| ≤ log b - 2*log q)
    (W : ℝ → ℝ) (hW : ∀ z, 0 ≤ W z) (hlip : ∀ a b, W a ≤ W b + |a-b|)
    (hprob : ∀ z (s : Finset ℤ), ∑ k ∈ s, W (z+k*log q) ≤ 1)
    (w : Nat.Primes → ℝ) (hw : ∀ p, 0 ≤ w p) (hw' : ∀ p, w p ≤ log p.val / p.val) :
    ∃ L core, RegularL b m q L core ∧
      ∀ s : ℝ, s ∈ Set.Icc (1/(b:ℝ)) b →
      (∑' p, w p * if |log p.val - T + (log s-a)| ≤ V
        then W (log p.val - T + (log s-a)) else 0) ≤
      core.weight (s / Xval b m) w + 2*ε := by
  have prob (z : ℝ) (S : Finset ℤ) : ∑ k ∈ S, W (z+k*log q+a) ≤ 1 := by
    have eq (k : ℤ) : z+k*log q+a = z+a+k*log q := by ring
    simp_rw [eq]
    exact hprob _ _
  obtain ⟨L,core,reg,_,_,_,read⟩ := capture hq h (fun z => W (z+a))
    (fun z => hW _) (fun x y => by simpa only [add_sub_add_right_eq_sub] using hlip (x+a) (y+a))
    prob w hw hw'
  refine ⟨L,core,reg,fun s hs => ?_⟩
  have hb := zero_lt_one.trans h.b_gt
  have hq0 : 0 ≤ log q := (log_pos (by exact_mod_cast hq : 1 < (q:ℝ))).le
  let X := Xval b m
  have hX : 0 < X := by
    change 0 < (m:ℝ)^2 * (b:ℝ)^100
    exact mul_pos (pow_pos h.m_pos _) (pow_pos hb _)
  have ht : |log s| ≤ log b := by
    have h1 := log_le_log (by positivity) hs.1
    rw [one_div,log_inv] at h1
    exact abs_le.mpr ⟨h1,log_le_log (lt_of_lt_of_le (by positivity) hs.1) hs.2⟩
  obtain ⟨P,_,_,mem⟩ := OrbitWindow.interval (show 0 < X/(b:ℝ)^2 by positivity)
    (show 0 < X*(b:ℝ)^2 by positivity)
  have id (p : Nat.Primes) : log p.val - T + (log s-a) = log p.val - log X + log s + a := by
    unfold X
    linarith only [tid]
  have imp (p : Nat.Primes) (hp : |log p.val - T + (log s-a)| ≤ V) :
      |log p.val - log X + log s| ≤ log b - 2*log q := by
    rw [id p] at hp
    have d := abs_sub (log p.val - log X + log s + a) a
    rw [add_sub_cancel_right] at d
    exact d.trans ((add_le_add_left hp |a|).trans rad)
  have inside (p : Nat.Primes) (hp : |log p.val - log X + log s| ≤ log b - 2*log q) :
      p ∈ P := (mem p).mpr (support (by exact_mod_cast p.property.pos) hX h.b_gt ht
        (by linarith only [hp,hq0])).2
  refine le_trans ?_ (read s hs)
  rw [tsum_eq_sum (s := P),tsum_eq_sum (s := P)]
  · refine Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left ?_ (hw p)
    split
    · rename_i hit
      rw [ite_eq_left (imp p hit),id p]
    · split <;> [apply hW; exact le_rfl]
  · intro p hp
    rw [ite_eq_right (fun hx => hp (inside p hx)),mul_zero]
  · intro p hp
    rw [ite_eq_right (fun hx => hp (inside p (imp p hx))),mul_zero]

end PrimeOrb.Continuous.Rounding
#print axioms PrimeOrb.Continuous.Rounding.locate
#print axioms PrimeOrb.Continuous.Rounding.bound
#print axioms PrimeOrb.Continuous.Rounding.simultaneous
#print axioms PrimeOrb.Continuous.Rounding.support
#print axioms PrimeOrb.Continuous.Rounding.capture
#print axioms PrimeOrb.Continuous.Rounding.translate
