import TurnFront

noncomputable section
namespace PrimeOrb.Pack30
open Real Finset MeasureTheory Filter
open OAI.NumberTheory.ExtendedRiemannHypothesis Primes
open OrbArithmetic OrbArithmetic.Peak OrbArithmetic.Points OrbArithmetic.Sharp
open PrimeOrb.TurnMean
open scoped Classical Topology
set_option maxRecDepth 6500
set_option maxHeartbeats 1400000

def starts (B : Set ℝ) (a : ℝ) := {x | Set.Icc x (x+a) ⊆ B}
def Pack (S : Finset ℝ) (U : Set ℝ) (a : ℝ) :=
  (∀ x ∈ S, x ∈ U) ∧ ∀ x ∈ S, ∀ y ∈ S, x < y → x+a ≤ y
variable {B U : Set ℝ} {a d R : ℝ} {S : Finset ℝ}

theorem small (ha : 0 ≤ a) : starts B a ⊆ B :=
  fun x hx => hx ⟨le_rfl,le_add_of_nonneg_right ha⟩

theorem compact (cb : IsCompact B) (ha : 0 ≤ a) : IsCompact (starts B a) := by
  refine cb.of_isClosed_subset ?_ (small ha)
  have eq : starts B a = ⋂ t : Set.Icc (0:ℝ) a, (fun x : ℝ => x+t.val) ⁻¹' B := by
    ext x
    rw [Set.mem_iInter]
    constructor
    · intro h t
      exact h ⟨by linarith [t.property.1],by linarith [t.property.2]⟩
    · intro h v hv
      have e : x+(v-x) ∈ B := h ⟨v-x,by constructor <;> linarith [hv.1,hv.2]⟩
      rwa [add_sub_cancel] at e
  rw [eq]
  exact isClosed_iInter fun _ => cb.isClosed.preimage (continuous_id.add continuous_const)

/-- Greedy cover by the first available start, allowing endpoint contact. -/
theorem greedy (cu : IsCompact U) (ha : 0 < a) (n : ℕ) (l : ℝ)
    (bounds : U ⊆ Set.Icc l (l+n*a)) :
    ∃ S, Pack S U a ∧ volume.real U ≤ S.card*a := by
  induction n generalizing U l with
  | zero =>
    have v : volume U = 0 := measure_mono_null bounds (by simp)
    exact ⟨∅,by simp [Pack],by simp [measureReal_def,v]⟩
  | succ n ih =>
    rcases U.eq_empty_or_nonempty with h|h
    · subst U
      exact ⟨∅,by simp [Pack],by simp⟩
    obtain ⟨x,hx,low⟩ := cu.exists_isLeast h
    let T := U ∩ Set.Ici (x+a)
    have ct : IsCompact T := cu.inter_right isClosed_Ici
    have sub : T ⊆ Set.Icc (x+a) (x+a+n*a) := by
      intro y hy
      have up := (bounds hy.1).2
      rw [Nat.cast_succ] at up
      exact ⟨hy.2,by linarith [(bounds hx).1]⟩
    obtain ⟨F,⟨valid,sep⟩,cost⟩ := ih ct _ sub
    have ne : x ∉ F := by
      intro r
      have bad : x+a ≤ x := (valid x r).2
      linarith
    refine ⟨insert x F,⟨?_,?_⟩,?_⟩
    · intro y hy
      rcases mem_insert.mp hy with rfl|h'
      · exact hx
      · exact (valid _ h').1
    · intro y hy z hz lt
      rcases mem_insert.mp hy with rfl|h'
      · exact (valid _ (mem_of_mem_insert_of_ne hz lt.ne.symm)).2
      · rcases mem_insert.mp hz with rfl|k
        · exact (lt.not_ge (low (valid _ h').1)).elim
        · exact sep _ h' _ k lt
    · have incl : U ⊆ Set.Icc x (x+a) ∪ T := by
        intro y hy
        rcases le_total y (x+a) with h'|h'
        · exact Or.inl ⟨low hy,h'⟩
        · exact Or.inr ⟨hy,h'⟩
      have bound := (measureReal_mono (μ := volume) incl
        ((isCompact_Icc.union ct).measure_lt_top.ne)).trans (measureReal_union_le _ _)
      rw [Real.volume_real_Icc_of_le (by linarith)] at bound
      rw [card_insert_of_notMem ne,Nat.cast_add,Nat.cast_one]
      linarith

theorem lower (cb : IsCompact B) (hd : 0 < d) (h : d < a)
    (pack : Pack S (starts B a) a) :
    (S.card:ℝ)*(a-d) ≤ volume.real (starts B d) := by
  let I := fun x : ℝ => Set.Ioc x (x+(a-d))
  have sub : (⋃ x ∈ S, I x) ⊆ starts B d := by
    intro y hy z hz
    obtain ⟨x,hx,xy⟩ := Set.mem_iUnion₂.mp hy
    exact pack.1 x hx ⟨xy.1.le.trans hz.1,by linarith [xy.2,hz.2]⟩
  have dis : Set.PairwiseDisjoint (↑S) I := by
    intro x hx y hy ne
    apply Set.disjoint_left.mpr
    intro z zx zy
    rcases lt_or_gt_of_ne ne with lt|lt
    · linarith [pack.2 _ hx _ hy lt,zx.2,zy.1]
    · linarith [pack.2 _ hy _ hx lt,zy.2,zx.1]
  have H := measureReal_mono (μ := volume) sub ((compact cb hd.le).measure_lt_top.ne)
  rw [measureReal_biUnion_finset dis (fun _ _ => measurableSet_Ioc) (fun _ _ => by simp [I])] at H
  have e (x) : volume.real (I x) = a-d := by
    rw [show I x = Set.Ioc x (x+(a-d)) from rfl,Real.volume_real_Ioc_of_le (by linarith)]
    ring
  simpa only [e,sum_const,nsmul_eq_mul] using H

#print axioms compact
#print axioms greedy
#print axioms lower
end PrimeOrb.Pack30

namespace PrimeOrb.Pack30
open Real Finset MeasureTheory Filter
open OAI.NumberTheory.ExtendedRiemannHypothesis Primes
open OrbArithmetic OrbArithmetic.Peak OrbArithmetic.Points OrbArithmetic.Sharp
open PrimeOrb.TurnMean
open scoped Classical Topology
set_option maxRecDepth 6500
set_option maxHeartbeats 1400000
variable {B U : Set ℝ} {a d R : ℝ} {S : Finset ℝ}

def grid (B : Set ℝ) (R d : ℝ) :=
  (Finset.Icc ⌈-R/d⌉ ⌊R/d⌋).filter fun j : ℤ => (j:ℝ)*d ∈ starts B d

theorem grid_lower (slab : B ⊆ Set.Icc (-R) R) (hd : 0 < d) (h : 2*d ≤ a)
    (pack : Pack S (starts B a) a) : S.card ≤ (grid B R d).card := by
  let k := fun x : ℝ => ⌈x/d⌉
  have addr (x) : x ≤ (k x:ℝ)*d ∧ (k x:ℝ)*d < x+d := by
    refine ⟨(div_le_iff₀ hd).mp (Int.le_ceil _),?_⟩
    have e := mul_lt_mul_of_pos_right (Int.ceil_lt_add_one (x/d)) hd
    rw [add_mul,div_mul_cancel₀ _ hd.ne',one_mul] at e
    exact e
  have strict {x y} (hx : x ∈ S) (hy : y ∈ S) (lt : x < y) : k x ≠ k y := by
    intro eq
    have b := (addr x).2
    rw [eq] at b
    linarith [pack.2 _ hx _ hy lt,(addr y).1]
  refine Finset.card_le_card_of_injOn k ?_ ?_
  · intro x hx
    have m : (k x:ℝ)*d ∈ starts B d := by
      intro y hy
      exact pack.1 _ hx ⟨(addr x).1.trans hy.1,by linarith [(addr x).2,hy.2]⟩
    have s := slab (small hd.le m)
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_Icc.mpr ⟨Int.ceil_le.mpr ((div_le_iff₀ hd).mpr s.1),
      Int.le_floor.mpr ((le_div_iff₀ hd).mpr s.2)⟩,m⟩
  · intro x hx y hy eq
    rcases lt_trichotomy x y with lt|lt|lt
    · exact (strict hx hy lt eq).elim
    · exact lt
    · exact (strict hy hx lt eq.symm).elim

theorem grid_upper (B : Set ℝ) (R : ℝ) (hd : 0 < d) :
    ∃ S, Pack S (starts B d) d ∧ S.card = (grid B R d).card := by
  let f := fun j : ℤ => (j:ℝ)*d
  have inj : Function.Injective f := fun i j h =>
    Int.cast_injective (mul_right_cancel₀ hd.ne' h)
  refine ⟨(grid B R d).image f,⟨?_,?_⟩,card_image_of_injective _ inj⟩
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact (mem_filter.mp hi).2
  · intro x hx y hy lt
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    have h : i < j := by exact_mod_cast (mul_lt_mul_iff_left₀ hd).mp lt
    have e : (i:ℝ)+1 ≤ j := by exact_mod_cast (show i+1 ≤ j by omega)
    simpa [f,add_mul] using mul_le_mul_of_nonneg_right e hd.le

theorem upper (cb : IsCompact B) (slab : B ⊆ Set.Icc (-R) R) (ha : 0 < a) :
    ∃ S, Pack S (starts B a) a ∧ volume.real (starts B a) ≤ S.card*a := by
  obtain ⟨n,hn⟩ := exists_nat_gt (2*R/a)
  have b := (div_lt_iff₀ ha).mp hn
  refine greedy (compact cb ha.le) ha n (-R) ?_
  intro x hx
  have e := slab (small ha.le hx)
  exact ⟨e.1,by linarith [e.2]⟩

variable {ι : Type} (F : Filter ι) (A : ι → Set ℝ) (M r : ι → ℝ)
def Sparse : Prop := ∀ a η : ℝ, 0 < a → 0 < η →
  ∀ᶠ i in F, ∀ S, Pack S (starts (A i) a) a → (S.card:ℝ) < η*M i

def SparseVolume : Prop := ∀ a η : ℝ, 0 < a → 0 < η →
  ∀ᶠ i in F, volume.real (starts (A i) a) < η*M i

def SparseGrid : Prop := ∀ k : ℕ, 0 < k → ∀ η : ℝ, 0 < η →
  ∀ᶠ i in F, ((grid (A i) (r i) ((1/2:ℝ)^k)).card:ℝ) < η*M i

theorem volume_iff (cb : ∀ i, IsCompact (A i))
    (slab : ∀ i, A i ⊆ Set.Icc (-r i) (r i)) :
    Sparse F A M ↔ SparseVolume F A M := by
  constructor
  · intro h a η ha hp
    filter_upwards [h a (η/a) ha (by positivity)] with i hi
    obtain ⟨S,pack,b⟩ := upper (cb i) (slab i) ha
    refine b.trans_lt ((mul_lt_mul_of_pos_right (hi S pack) ha).trans_eq ?_)
    rw [mul_right_comm,div_mul_cancel₀ _ ha.ne']
  · intro h a η ha hp
    filter_upwards [h (a/2) (η*(a/2)) (by positivity) (by positivity)] with i hi S pack
    have e := (lower (cb i) (by positivity : 0 < a/2) (by linarith : a/2 < a) pack).trans_lt hi
    rw [show a-a/2 = a/2 by ring,mul_right_comm η] at e
    exact (mul_lt_mul_iff_left₀ (by positivity : 0 < a/2)).mp e

theorem grid_iff (slab : ∀ i, A i ⊆ Set.Icc (-r i) (r i)) :
    Sparse F A M ↔ SparseGrid F A M r := by
  constructor
  · intro h k _ η hp
    filter_upwards [h ((1/2)^k) η (by positivity) hp] with i hi
    obtain ⟨S,pack,eq⟩ := grid_upper (A i) (r i) (by positivity : 0 < (1/2:ℝ)^k)
    rw [← eq]
    exact hi S pack
  · intro h a η ha hp
    obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one ha (by norm_num : (1/2:ℝ) < 1)
    have e : 2*(1/2:ℝ)^(k+1) ≤ a := by rw [pow_succ]; linarith
    filter_upwards [h (k+1) (by omega) η hp] with i hi S pack
    exact lt_of_le_of_lt (by exact_mod_cast grid_lower (slab i) (by positivity) e pack) hi
#print axioms grid_lower
#print axioms grid_upper
#print axioms upper
#print axioms volume_iff
#print axioms grid_iff
end PrimeOrb.Pack30


namespace PrimeOrb.Pack30
open Real Finset MeasureTheory Filter
open OAI.NumberTheory.ExtendedRiemannHypothesis Primes
open OrbArithmetic OrbArithmetic.Peak OrbArithmetic.Points OrbArithmetic.Sharp
open PrimeOrb.TurnMean
open scoped Classical Topology
set_option maxRecDepth 6500
set_option maxHeartbeats 1400000

/- Local finite-mass bound and identification on the full slab follow
Signed30.local_read and Dyadic30.slab_mass. We use the same Front pin. -/
/-- A prime missing at u remains absent on a neighborhood. Finitely many such
neighborhoods suffice, while the primes already present cannot gain weight. -/
theorem local_read (F : Finset Nat.Primes) (w shift : Nat.Primes → ℝ)
    (pw : ∀ p, 0 ≤ w p) {C : Set ℝ} (closed : IsClosed C) (u : ℝ) :
    ∀ᶠ v in 𝓝 u, readMass F w shift C v ≤ readMass F w shift C u := by
  have good : ∀ᶠ v in 𝓝 u, ∀ p ∈ F, v + shift p ∈ C → u + shift p ∈ C := by
    rw [Filter.eventually_all_finset]
    intro p _
    by_cases hp : u + shift p ∈ C
    · exact Eventually.of_forall fun _ _ => hp
    have op : IsOpen ((fun v : ℝ => v + shift p) ⁻¹' Cᶜ) :=
      closed.isOpen_compl.preimage (continuous_id.add continuous_const)
    filter_upwards [op.mem_nhds (show u ∈ (fun v : ℝ => v + shift p) ⁻¹' Cᶜ from hp)]
      with v hv using fun h => (hv h).elim
  filter_upwards [good] with v hv
  rw [read_eq,read_eq]
  apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun p _ _ => pw p)
  intro p hp
  obtain ⟨h1,h2⟩ := Finset.mem_filter.mp hp
  exact Finset.mem_filter.mpr ⟨h1,hv p h1 h2⟩


structure Data (q J : ℕ) where
  b : ℕ
  m : ℕ
  u : ℕ
  bp : 2 ≤ b
  pow : m = b^J
  eq : m = q^u
  L : Band
  T : Band
  reg : RegularL b m q L T

variable {q J : ℕ} {P : ScaleParams}

def radius (t : Data q J) := log t.b
def height (t : Data q J) := log t.m
def large (q J : ℕ) := Filter.comap (Data.b (q := q) (J := J)) atTop
def cutoff (t : Data q J) := log q + 6*(t.b:ℝ)/t.m
def X0 (t : Data q J) := (t.m:ℝ)^2*(t.b:ℝ)^100
def val (t : Data q J) (v : ℝ) :=
  readMass (upTo (log t.b - (-log t.b-log (X0 t)))) turn loc (logs t.T) (v-log (X0 t))
def bad (t : Data q J) :=
  Set.Icc (-radius t) (radius t) ∩ {x | cutoff t ≤ val t x}

theorem in_slab (t : Data q J) : bad t ⊆ Set.Icc (-radius t) (radius t) :=
  Set.inter_subset_left

theorem closed_bad (t : Data q J) : IsCompact (bad t) := by
  apply isCompact_Icc.inter_right
  rw [← isOpen_compl_iff,isOpen_iff_mem_nhds]
  intro x hx
  have lt : val t x < cutoff t := lt_of_not_ge hx
  have co : Tendsto (fun v : ℝ => v-log (X0 t)) (𝓝 x) (𝓝 (x-log (X0 t))) :=
    (continuous_id.sub continuous_const).continuousAt
  have hh := local_read (upTo (log t.b - (-log t.b-log (X0 t)))) turn loc positive_turn
    (show IsClosed (logs t.T) from t.T.isCompact.isClosed.preimage continuous_exp) (x-log (X0 t))
  change ∀ᶠ y in 𝓝 x, ¬cutoff t ≤ val t y
  filter_upwards [co.eventually hh] with y hy
  exact (lt_of_le_of_lt hy lt).not_ge

def ofScale (s : Scale q P) : Data q P.J :=
  ⟨s.b,s.m,s.u,s.b_ge,s.m_eq,s.m_pow,s.L,s.core,s.regL⟩

def mass (s : Scale q P) (v : ℝ) := s.core.weight (exp (v-log s.X)) turn
variable (s : Scale q P)
open Paper
theorem slab_mass (v : ℝ) (hv : v ≤ log s.b) :
    mass s v = Paper.turnMass s (exp v) := by
  have bp : 0 < (s.b : ℝ) := by exact_mod_cast s.b_pos
  have xp : 0 < (s.X : ℝ) := s.X_pos
  have upper := (le_log_iff_exp_le bp).mp hv
  rw [mass,exp_sub,exp_log xp,Band.weight,Paper.turnMass]
  refine Finset.sum_congr rfl fun p hp => ?_
  have lo := (s.regL.subset (s.regL.core_subset (s.core.mem_primes.mp hp))).1
  have top : s.X ≤ (s.b:ℝ)^2 * p.val := by
    have t : 1/(s.b:ℝ) ≤ s.b / s.X * p.val :=
      lo.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right upper xp.le)
        (Nat.cast_nonneg _))
    rw [div_mul_eq_mul_div,div_le_div_iff₀ bp xp] at t
    linarith
  have low : s.m^2 * s.b^98 ≤ p.val := by
    rw [s.X_eq] at top
    have c := (mul_le_mul_iff_right₀ (pow_pos bp 2)).mp
      (show (s.b:ℝ)^2 * ((s.m:ℝ)^2*(s.b:ℝ)^98) ≤ (s.b:ℝ)^2 * p.val by
        convert top using 1; ring)
    exact_mod_cast c
  have lb : 2^5 ≤ s.b^98 :=
    (Nat.pow_le_pow_left s.b_ge 5).trans (Nat.pow_le_pow_right s.b_pos (by decide))
  have h : 2^5 ≤ p.val := lb.trans ((Nat.le_mul_of_pos_left _ (pow_pos s.m_pos 2)).trans low)
  rw [turn,turn_prime p (by omega) (label p) rfl,defect_eq]


  ring

theorem bad_actual (v : ℝ) :
    v ∈ bad (ofScale s) ↔ v ∈ Set.Icc (-log s.b) (log s.b) ∧
    log q + 6*(s.b:ℝ)/s.m ≤ Paper.turnMass s (exp v) := by
  have e : X0 (ofScale s) = s.X := s.X_eq.symm
  apply and_congr_right
  intro hv
  have lo : -log s.b ≤ v := hv.1
  have hi : v ≤ log s.b := hv.2
  have eq : val (ofScale s) v = Paper.turnMass s (exp v) := by
    rw [val,e,← slab_mass s v hi,mass]
    exact read_forward (s.regL.core_subset.trans s.regL.subset) turn (show -log s.b-log s.X ≤ v-log s.X by linarith)
  change cutoff (ofScale s) ≤ val (ofScale s) v ↔ _
  rw [eq]
  rfl

#print axioms closed_bad
#print axioms bad_actual
end PrimeOrb.Pack30


namespace PrimeOrb.Pack30
open Real Finset MeasureTheory Filter
open OAI.NumberTheory.ExtendedRiemannHypothesis Primes
open OrbArithmetic OrbArithmetic.Peak OrbArithmetic.Points OrbArithmetic.Sharp
open PrimeOrb.TurnMean
open scoped Classical Topology
set_option maxRecDepth 6500
set_option maxHeartbeats 1400000
variable {B U : Set ℝ} {a d R : ℝ} {S : Finset ℝ}


theorem emit (ha : 0 < a) (pack : Pack S (starts B a) a) :
    ∃ G : Band, G.card = S.card ∧ logs G ⊆ B ∧
    ∀ i ∈ G.intervals, log i.2-log i.1 = a := by
  let f : ℝ ↪ ℝ × ℝ := ⟨fun x => (exp x,exp (x+a)),by
    intro x y h
    exact exp_injective (congrArg Prod.fst h)⟩
  let G : Band := {
    intervals := S.map f
    pos := by
      intro i hi
      obtain ⟨x,_,rfl⟩ := mem_map.mp hi
      exact exp_pos _
    lt := by
      intro i hi
      obtain ⟨x,_,rfl⟩ := mem_map.mp hi
      exact exp_lt_exp.mpr (lt_add_of_pos_right _ ha)
    separated := by
      intro i hi j hj ne
      obtain ⟨x,hx,rfl⟩ := mem_map.mp hi
      obtain ⟨y,hy,rfl⟩ := mem_map.mp hj
      rcases lt_or_gt_of_ne (fun e : x = y => ne (congrArg f e)) with lt|lt
      · exact Or.inl (exp_le_exp.mpr (pack.2 _ hx _ hy lt))
      · exact Or.inr (exp_le_exp.mpr (pack.2 _ hy _ hx lt)) }
  refine ⟨G,by change (S.map f).card = S.card; rw [card_map],?_,?_⟩
  · intro v hv
    obtain ⟨i,hi,iv⟩ := G.mem_carrier.mp (show exp v ∈ G.carrier from hv)
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hi
    exact pack.1 x hx ⟨exp_le_exp.mp iv.1,exp_le_exp.mp iv.2⟩
  · intro i hi
    obtain ⟨x,_,rfl⟩ := mem_map.mp hi
    change log (exp (x+a)) - log (exp x) = a
    rw [log_exp,log_exp]
    ring

theorem extract (G : Band) (ha : 0 < a) (all : logs G ⊆ B)
    (len : ∀ i ∈ G.intervals, a ≤ log i.2-log i.1) :
    ∃ S, Pack S (starts B a) a ∧ S.card = G.card := by
  let f := fun i : ℝ × ℝ => log i.1
  have sep (i) (hi : i ∈ G.intervals) (j) (hj : j ∈ G.intervals) (ne : i ≠ j) :
      f i+a ≤ f j ∨ f j+a ≤ f i := by
    unfold f
    rcases G.separated i hi j hj ne with e|e
    · exact Or.inl (by linarith [len _ hi,log_le_log ((G.pos _ hi).trans (G.lt _ hi)) e])
    · exact Or.inr (by linarith [len _ hj,log_le_log ((G.pos _ hj).trans (G.lt _ hj)) e])
  refine ⟨G.intervals.image f,⟨?_,?_⟩,card_image_iff.mpr ?_⟩
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    intro v hv
    apply all
    apply G.interval_subset hi
    exact ⟨(log_le_iff_le_exp (G.pos _ hi)).mp hv.1,
      (le_log_iff_exp_le ((G.pos _ hi).trans (G.lt _ hi))).mp (by
        unfold f at hv
        linarith [hv.2,len _ hi])⟩
  · intro x hx y hy lt
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    exact (sep i hi j hj (fun e => lt.ne (congrArg f e))).resolve_right (by linarith)
  · intro i hi j hj eq
    by_contra ne
    rcases sep _ hi _ hj ne with h|h <;> linarith

#print axioms emit
#print axioms extract
end PrimeOrb.Pack30


namespace PrimeOrb.Pack30
open Real Finset MeasureTheory Filter
open OAI.NumberTheory.ExtendedRiemannHypothesis Primes
open OrbArithmetic OrbArithmetic.Peak OrbArithmetic.Points OrbArithmetic.Sharp
open PrimeOrb.TurnMean
open scoped Classical Topology
set_option maxRecDepth 6500
set_option maxHeartbeats 1400000

open FieldTarget
variable {b m q J : ℕ} {G : Band} {a : ℝ}
/- The cap and choice of regularity parameter follow TurnPacking.length_cap
and sparse_iff. Here the packed starts are a finite set of real numbers. -/
theorem length_cap (bp : 2 ≤ b) (bm : b ≤ m)
    (sub : G.carrier ⊆ Set.Icc (1/(b:ℝ)) b)
    (len : ∀ i ∈ G.intervals, a ≤ log i.2 - log i.1) :
    (G.card:ℝ) * a ≤ 2 * log m := by
  have br : 1 ≤ (b:ℝ) := by exact_mod_cast (show 1 ≤ b by omega)
  have pos := zero_lt_one.trans_le br
  have shape : logs G ⊆ Set.Icc (-log b) (log b) := by
    intro v hv
    obtain ⟨lo,hi⟩ := sub (show exp v ∈ G.carrier from hv)
    rw [one_div,← exp_log pos,← exp_neg] at lo
    exact ⟨exp_le_exp.mp lo,(le_log_iff_exp_le pos).mpr hi⟩
  have bound := measureReal_mono (μ := volume) shape (by simp)
  rw [real_logs,Real.volume_real_Icc_of_le (neg_le_self (log_nonneg br))] at bound
  calc
    _ = ∑ _ ∈ G.intervals, a := by rw [Finset.sum_const,nsmul_eq_mul]; rfl
    _ ≤ G.logLength := Finset.sum_le_sum len
    _ ≤ 2 * log m := by
      linarith only [bound,log_le_log pos (show (b:ℝ) ≤ m by exact_mod_cast bm)]


def Dips (q : ℕ) := ∀ P : ScaleParams, ∀ᶠ s in Scale.large q P,
  ∃ v ∈ logs s.H, Paper.turnMass s (exp v) < log q+6*(s.b:ℝ)/s.m

def Count (q : ℕ) := ∀ J, 100000 ≤ J → Sparse (large q J) bad height
def Volume (q : ℕ) := ∀ J, 100000 ≤ J → SparseVolume (large q J) bad height
def Grid (q : ℕ) := ∀ J, 100000 ≤ J → SparseGrid (large q J) bad height radius

theorem log_slab (b : ℕ) (bp : 2 ≤ b) (G : Band) :
    logs G ⊆ Set.Icc (-log b) (log b) ↔ G.carrier ⊆ Set.Icc (1/(b:ℝ)) b := by
  have br : 0 < (b:ℝ) := by exact_mod_cast (show 0 < b by omega)
  constructor
  · intro sub v hv
    obtain ⟨i,hi,iv⟩ := G.mem_carrier.mp hv
    have pv := (G.pos i hi).trans_le iv.1
    have m := sub (show log v ∈ logs G from show exp (log v) ∈ G.carrier by rwa [exp_log pv])
    rw [Set.mem_Icc,one_div,← exp_log br,← exp_neg]
    exact ⟨(exp_le_exp.mpr m.1).trans_eq (exp_log pv),
      (exp_log pv).symm.trans_le (exp_le_exp.mpr m.2)⟩
  · intro sub v hv
    have m := sub (show exp v ∈ G.carrier from hv)
    rw [Set.mem_Icc,one_div,← exp_log br,← exp_neg] at m
    exact ⟨exp_le_exp.mp m.1,exp_le_exp.mp m.2⟩

theorem count_of_dips (h : Dips q) : Count q := by
  intro J hj a η ha he
  let c := min η (a/2)
  have cp : 0 < c := lt_min he (by positivity)
  have ca : c ≤ a/2 := min_le_right _ _
  let P : ScaleParams := ⟨J,hj,c,cp⟩
  have ev := h P
  rw [Scale.large,eventually_comap] at ev
  rw [large,eventually_comap]
  filter_upwards [ev] with b hb t ht S pack
  obtain ⟨G,card,inside,len⟩ := emit ha pack
  have sub := (log_slab t.b t.bp G).mp (inside.trans (in_slab t))
  have bm : t.b ≤ t.m := by
    rw [t.pow]
    simpa using Nat.pow_le_pow_right (by have := t.bp; omega : 0 < t.b) (by omega : 1 ≤ J)
  have lm : 0 ≤ log t.m := log_nonneg (by have := t.bp; exact_mod_cast (show 1 ≤ t.m by omega))
  by_contra! many
  have hl : c*log t.m ≤ G.card := by
    rw [card]
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _) lm).trans many
  have hu : (G.card:ℝ) ≤ c⁻¹ * log t.m := by
    rw [← div_eq_inv_mul,le_div_iff₀ cp]
    have e := mul_le_mul_of_nonneg_left ca (Nat.cast_nonneg G.card (α := ℝ))
    linarith only [e,length_cap t.bp bm sub (fun i hi => (len i hi).ge)]
  have hg : RegularH t.b t.m P.c G :=
    ⟨sub,hl,hu,fun i hi => (show c ≤ a by linarith).trans_eq (len i hi).symm⟩
  let s : Scale q P := ⟨t.b,t.m,t.u,t.bp,t.pow,t.eq,t.L,t.T,G,t.reg,hg⟩
  obtain ⟨v,hv,low⟩ := hb s ht
  exact low.not_ge ((bad_actual s v).mp (inside hv)).2
#print axioms count_of_dips
end PrimeOrb.Pack30


namespace PrimeOrb.Pack30
open Real Finset MeasureTheory Filter
open OAI.NumberTheory.ExtendedRiemannHypothesis Primes
open OrbArithmetic OrbArithmetic.Peak OrbArithmetic.Points OrbArithmetic.Sharp
open PrimeOrb.TurnMean
open scoped Classical Topology
set_option maxRecDepth 6500
set_option maxHeartbeats 1400000

variable {q : ℕ} {P : ScaleParams}
def failures (s : Scale q P) :=
  s.H.intervals.filter fun i =>
    ¬∃ v ∈ Set.Ioo (log i.1) (log i.2),
      Paper.turnMass s (exp v) < log q+6*(s.b:ℝ)/s.m

def Almost (q : ℕ) := ∀ P : ScaleParams, ∀ η : ℝ, 0 < η →
    ∀ᶠ s in Scale.large q P, ((failures s).card:ℝ) < η*log s.m

theorem almost_of_count (h : Count q) : Almost q := by
  intro P η hp
  have ev := h P.J P.J_large P.c η P.c_pos hp
  rw [large,eventually_comap] at ev
  filter_upwards [Scale.tendsto_b.eventually ev] with s hs
  have sub : failures s ⊆ s.H.intervals := Finset.filter_subset ..
  let G : Band := ⟨failures s,fun i hi => s.H.pos i (sub hi),
    fun i hi => s.H.lt i (sub hi),fun i hi j hj => s.H.separated i (sub hi) j (sub hj)⟩
  have inside : logs G ⊆ bad (ofScale s) := by
    intro v hv
    obtain ⟨i,hi,iv⟩ := G.mem_carrier.mp (show exp v ∈ G.carrier from hv)
    have lo := G.pos _ hi
    have up := lo.trans (G.lt _ hi)
    have part : Set.Ioo (log i.1) (log i.2) ⊆ bad (ofScale s) := by
      intro y hy
      have mem : y ∈ logs s.H := s.H.interval_subset (sub hi)
        ⟨(log_le_iff_le_exp lo).mp hy.1.le,(le_log_iff_exp_le up).mp hy.2.le⟩
      have m := (log_slab _ s.b_ge _).mpr s.regH.subset mem
      apply (bad_actual _ _).mpr
      refine ⟨m,le_of_not_gt ?_⟩
      intro low
      exact (mem_filter.mp (show i ∈ failures s from hi)).2 ⟨y,hy,low⟩
    have cl := closure_minimal part (closed_bad (ofScale s)).isClosed
    rw [closure_Ioo (log_lt_log lo (G.lt _ hi)).ne] at cl
    exact cl ⟨(log_le_iff_le_exp lo).mpr iv.1,(le_log_iff_exp_le up).mpr iv.2⟩
  obtain ⟨S,pack,card⟩ := extract G P.c_pos inside (fun i hi => s.regH.length i (sub hi))
  have low := hs (ofScale s) rfl S pack
  rw [card] at low
  exact low

theorem dips_of_almost (h : Almost q) : Dips q := by
  intro P
  filter_upwards [h P P.c P.c_pos] with s hs
  by_contra no
  have eq : failures s = s.H.intervals := by
    apply filter_true_of_mem
    rintro i hi ⟨v,hv,low⟩
    have lo := s.H.pos _ hi
    have up := lo.trans (s.H.lt _ hi)
    exact no ⟨v,s.H.interval_subset hi
      ⟨(log_le_iff_le_exp lo).mp hv.1.le,(le_log_iff_exp_le up).mp hv.2.le⟩,low⟩
  rw [eq] at hs
  exact hs.not_ge s.regH.le_card

theorem packing (q : ℕ) :
    (Dips q ↔ Count q) ∧ (Dips q ↔ Volume q) ∧
    (Dips q ↔ Grid q) ∧ (Dips q ↔ Almost q) := by
  have dc : Dips q ↔ Count q :=
    ⟨count_of_dips,fun h => dips_of_almost (almost_of_count h)⟩
  refine ⟨dc,dc.trans ?_,dc.trans ?_,⟨fun h => almost_of_count (dc.mp h),dips_of_almost⟩⟩
  · exact forall_congr' fun J => forall_congr' fun _ =>
      volume_iff _ _ _ _ closed_bad in_slab
  · exact forall_congr' fun J => forall_congr' fun _ =>
      grid_iff _ _ _ _ in_slab

#print axioms almost_of_count
#print axioms dips_of_almost
#print axioms packing
end PrimeOrb.Pack30

