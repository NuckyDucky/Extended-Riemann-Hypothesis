import PrimeOrbCofinal29

/-!
One failing compression instance at a scale.  No separator or panel
certificate is used to produce the obstruction between successive levels.
Endpoint constructions adapt Tensor/Diagonal/GrammarStep (OpenAI math,
0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0).
-/
noncomputable section
namespace PrimeOrb.Barrier
open Filter OAI.NumberTheory.Transcendence.Tensor.Diagonal
open Grammar Grammar.Params
open private PhaseA.p PhaseA.z PhaseA.arity_pos PhaseA.host_slab PhaseA.bus
  PhaseA.small PhaseA.near PhaseA.Comp
  from OAI.NumberTheory.Transcendence.Tensor.Diagonal.PhaseA

set_option exponentiation.threshold 6100
set_option maxRecDepth 6500
set_option maxHeartbeats 2400000
set_option linter.concreteInstances false

structure Run where
  m : ℕ
  z : ℕ
  t : ℕ
  v : ℕ
  d : ℕ
  pos : 0 < d
  room : t + 12*d + 2 ≤ v + 100

def host : Run := ⟨PhaseA.p, Two.volumeA, 100, 100, 8, by decide, by decide⟩
def recut : Run := ⟨Two.size, Recut.recutIndex, 1001, 10000, 758, by decide, by decide⟩

def Hard (u : Run) (s : Scale) :=
  ∃ (X : Type) (b : X → ℕ) (S : ∀ x, Slab (b x)),
    (∀ x, 0 < b x) ∧ (∀ x, (S x).Small (s.B u.m) (s.B u.t)) ∧
    ¬ Nonempty (Compression s u.z u.v S)

/-- Either the host slab itself has no qualifying compression, or we
    obtain an uncompressible family from an actual admissible soup. -/
theorem choice (s : Scale) : Hard host s ∨ Hard recut s := by
  let : SparseGenus := SparseGenus.assemblyStep
  let : HasMeso := @HasMeso.assemblyStep Graded.Numeric.assemblyStep
  obtain ⟨F,hfast,switch⟩ := Host.assemblyStep s
  obtain ⟨a,sa,ha⟩ := PhaseA.host_slab hfast
  by_cases fit : Nonempty (PhaseA.Comp a)
  · right
    obtain ⟨c⟩ := fit
    obtain ⟨A,small,fast,value⟩ := Loom.exists_soup ((PhaseA.small c).fast)
      ((PhaseA.bus c).regular (PhaseA.bus c).correct)
    have near (x) : Near (1/4) (F.val x) (A.val x) := by
      rw [value]; exact PhaseA.near c ha x
    obtain ⟨f⟩ := fast
    let u : Recut.Starter s := ⟨A,small,f⟩
    obtain ⟨S,hs,spec⟩ := Slots.slabs u
    have pay : s.B 1000 + 10 ≤ s.B 1001 := by diag_bound s
    refine ⟨_,_,S,Recut.terminals_pos,fun n => (hs n).mono le_rfl pay,?_⟩
    rintro ⟨q⟩
    let E : Recut.Stage u := ⟨S,spec,q⟩
    obtain ⟨x,jump⟩ := switch E.output E.small E.fast
    have near' : Near (1/4) (A.val x) (E.output.val x) := by
      rw [E.value_eq]; exact E.value_near x
    have bad := ((near x).trans near').diag jump
    norm_num at bad
  · left
    exact ⟨Unit,fun _ => s.arity,fun _ => a,fun _ => PhaseA.arity_pos s,fun _ => sa,fit⟩

def Cofinal (u : Run) := ∀ N, ∃ s : Scale, N ≤ s.T ∧ Hard u s

/-- A single phase can be fixed before any grammar parameters. -/
theorem phase : ∃ u, (u = host ∨ u = recut) ∧ Cofinal u := by
  by_cases h : Cofinal host
  · exact ⟨host,.inl rfl,h⟩
  unfold Cofinal at h
  push Not at h
  obtain ⟨n,hn⟩ := h
  refine ⟨recut,.inr rfl,fun N => ?_⟩
  obtain ⟨s,hs⟩ := Scale.exists_large (max n N)
  obtain ⟨a,b⟩ := max_le_iff.mp hs
  exact ⟨s,b,(choice s).resolve_left (hn s a)⟩

def rounds (u : Run) (s : Scale) := u.d * s.T
def left (p : Params) (u : Run) (s : Scale) (r : ℕ) :=
  Flex.left p u.z s (rounds u s) r

/-- Keep the label and charge budget separate from the initial row width. -/
def bank (p : Params) (u : Run) (s : Scale) (r : ℕ) :=
  p.cap (u.v+100) s r

variable {X : Type} {b : X → ℕ} {u : Run} {p : Params} {s : Scale}

structure Level (p : Params) (u : Run) (s : Scale)
    (S : ∀ x : X, Slab (b x)) (r : ℕ) where
  D : Type
  [finite : Finite D]
  dim_le : Nat.card D ≤ dim r
  G : CostGate D
  ok : GateOK G s.D
  U : ∀ x, Kit (b x) D
  well (x : X) : Well (U x) p.K (width u.t s r) (bank p u s r) (area u.m s r)
  invariant {I : Type} [Fintype I] (a : I → X)
      (ha : ∑ i, b (a i) ≤ terminals u.z s)
      (x : ∀ i, Fin (b (a i)) → Bool) (j : ℤ) (hj : j ≤ 0) :
    Near (err (left p u s r)) ((2:ℝ)^j * ((∏ i, (S (a i)).value (x i) : ℤ) : ℝ))
      (bundleValue (fun i => U (a i)) G x j) ∧
    Budgeted (fun i => U (a i)) G x j p.q (left p u s r)
      (if r = 0 then fun _ => True else fun v => -(s.D:ℤ) ≤ v)

attribute [instance] Level.finite

def Broken (p : Params) (u : Run) (s : Scale) (r : ℕ) :=
  ∃ (X : Type) (b : X → ℕ) (S : ∀ x, Slab (b x)),
    (∀ x, 0 < b x) ∧ (∀ x, (S x).Small (s.B u.m) (s.B u.t)) ∧
    (∀ i ≤ r, Nonempty (Level p u s S i)) ∧ ¬ Nonempty (Level p u s S (r+1))

theorem width_last (u : Run) (s : Scale) :
    width u.t s (rounds u s) = s.B (u.t+1+12*u.d) := by
  rw [width,rounds,s.B_add (u.t+1),s.B_eq (12*u.d),mul_assoc,pow_mul (2:ℕ) 12]
  rw [mul_comm]
  rfl

theorem dims (u : Run) : ∀ᶠ s in large, dim (rounds u s) ≤ s.T^2 := by
  filter_upwards [large_T (4*u.d+1)] with s h
  have := Nat.mul_le_mul_right s.T h
  rw [pow_two]
  unfold dim rounds
  rw [← mul_assoc]
  rw [add_mul,one_mul] at this
  have := s.T_pos
  omega

theorem bank_cost (p : Params) (u : Run) : Cost 5 (fun s => bank p u s (rounds u s)) := by
  simp only [bank, cap, rounds, pow_mul]
  exact (Cost.const ((p.K+2)^u.d)).powT.mul (Cost.B _)

theorem pay (u : Run) (Z C : ℕ) :
    ∀ᶠ s in large, Z + C * width u.t s (rounds u s) ≤ s.B (u.v+100) := by
  filter_upwards [large_B (Z+C)] with s h
  rw [width_last]
  refine le_trans ?_ (s.B_mono (show 1+(u.t+1+12*u.d) ≤ u.v+100 by
    have := u.room; omega))
  rw [s.B_add 1]
  refine le_trans ?_ (Nat.mul_le_mul_right _ h)
  rw [add_mul]
  exact Nat.add_le_add_right (Nat.le_mul_of_pos_right _ (s.B_pos _)) _

theorem stuck (p : Params) (u : Run) (stock : 2^u.m ≤ p.a^u.d * 2) :
    ∀ᶠ s in large, Hard u s → ∃ r < rounds u s, Broken p u s r := by
  filter_upwards [initial_slack u.m u.t, dims u, (bank_cost p u).close (by decide),
    pay u 3 (p.K+1)] with s ini dim' cap' fin hard
  obtain ⟨X,b,S,hb,hs,fail⟩ := hard
  have ok : Nonempty (Level p u s S 0) := by
    have supply : terminals u.z s * s.B u.m ≤ left p u s 0 := by
      rw [left,Flex.left,rounds,Nat.sub_zero,pow_mul,mul_left_comm,s.B_one,s.B_eq,pow_mul,
        ← mul_pow]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left stock _)
    refine ⟨{ D := Unit
              dim_le := by simp [dim]
              G := Init.gate
              ok := ⟨fun _ => by simp [Init.gate], fun _ => by simp [Init.gate], rfl, rfl⟩
              U := fun x => Init.kit (S x) (hb x) (hs x)
              well := fun x => ?_
              invariant := ?_ }⟩
    · simpa [width,area] using Init.well (K := p.K) (Z := bank p u s 0)
        (S x) (hb x) (hs x) ini
    · intro I _ a ha x j hj
      constructor
      · rw [Init.bundle _ _ _ hj]
        exact (Near.refl _).mono (err_nonneg _)
      · exact Init.budgeted _ _ _ ((Nat.mul_le_mul_right _ ha).trans supply) (by simp)
  by_contra! deny
  have prefix_ok (r) (hr : r ≤ rounds u s) : ∀ i ≤ r, Nonempty (Level p u s S i) := by
    induction r with
    | zero => simpa using ok
    | succ r ih =>
      intro i hi
      have prev := ih (by omega)
      rcases Nat.eq_or_lt_of_le hi with rfl|lt
      · by_contra no
        exact deny r hr ⟨X,b,S,hb,hs,prev,no⟩
      · exact prev i (by omega)
  obtain ⟨q⟩ := prefix_ok _ le_rfl _ le_rfl
  have last : left p u s (rounds u s) = s.N * s.B u.z * s.B 1 := Flex.left_end .. 
  have pos : 0 < rounds u s := Nat.mul_pos u.pos s.T_pos
  rw [add_comm] at fin
  apply fail
  refine ⟨{ D := q.D
            dim := q.dim_le.trans (dim'.trans (Cost.below s (by decide)).le)
            costGate := q.G
            slope := q.ok.slope
            limit := q.ok.limit
            kit := fun x => (q.U x).trim
            tiny := fun x => (q.well x).tiny_trim fin cap'
            near := ?_
            bounds := ?_ }⟩
  · intro I _ a ha x j hj
    rw [Kit.Refines.value (fun i => (q.U (a i)).trimRefines), ← last]
    exact (q.invariant a ha x j hj).1
  · intro I _ a ha x j hj c
    change q.G.Accept j (bill c) → _
    intro h
    have ht := (q.invariant a ha x j hj).2
    rw [ite_eq_right pos.ne', last] at ht
    obtain ⟨hv,hd⟩ := ht.of_proj (fun i => (q.U (a i)).trimRefines.toProj) c h
    exact ⟨(size_le_volume p.qpos c).trans hv, hd, q.ok.nonpos h⟩

theorem barrier : ∃ u, (u = host ∨ u = recut) ∧ ∀ p : Params, 2^u.m ≤ p.a^u.d * 2 →
    ∀ N, ∃ s : Scale, N ≤ s.T ∧ ∃ r < rounds u s, Broken p u s r := by
  obtain ⟨u,a,h⟩ := phase
  refine ⟨u,a,fun p q N => ?_⟩
  obtain ⟨n,hn⟩ := eventually_atTop.mp (eventually_comap.mp (stuck p u q))
  obtain ⟨s,hs,bad⟩ := h (max n N)
  exact ⟨s,(le_max_right ..).trans hs,hn _ ((le_max_left ..).trans hs) s rfl bad⟩

/-- Exact remaining obligation.  For the selected run only, and only at
    the first inaccessible level, one successful patch would suffice. -/
def Repair (u : Run) := ∃ p : Params,
    2^u.m ≤ p.a^u.d * 2 ∧ p.M = 12000*p.K+3 ∧
    ∀ᶠ s in large, ∀ r < rounds u s,
      Broken p u s r → ¬ p.CanPatch (width u.t s r)

theorem from_repair (h : ∀ u, (u = host ∨ u = recut) → Repair u) :
    PrimeOrb.Cofinal.Failure := by
  obtain ⟨u,sel,f⟩ := barrier
  obtain ⟨p,stock,m,go⟩ := h u sel
  obtain ⟨n,b⟩ := eventually_atTop.mp (eventually_comap.mp go)
  refine ⟨p.K,p.L,p.H,?_⟩
  rw [← m]
  intro contra
  obtain ⟨N,hN⟩ := eventually_atTop.mp contra
  obtain ⟨s,hs,r,hr,br⟩ := f p stock (max n N)
  obtain ⟨l,z⟩ := max_le_iff.mp hs
  have lower : N ≤ width u.t s r :=
    z.trans ((show s.T ≤ s.B 1 by rw [s.B_one]; exact Nat.lt_two_pow_self.le).trans
      ((s.B_mono (show 1 ≤ u.t+1 by omega)).trans (start_width ..)))
  exact hN (patchBits (width u.t s r)) (by unfold patchBits; omega) (b _ l s rfl r hr br)

theorem conditional_price (h : ∀ u, (u = host ∨ u = recut) → Repair u) :
    type_of% (@OrbArithmetic.price_pair) :=
  PrimeOrb.Cofinal.pair (from_repair h)

end PrimeOrb.Barrier
#print axioms PrimeOrb.Barrier.conditional_price
#print axioms PrimeOrb.Barrier.barrier
