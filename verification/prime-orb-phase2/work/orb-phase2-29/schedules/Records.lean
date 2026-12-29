import PrimeOrbEnergy29

/-!
# Counting all input strings together

A balanced nonempty Knit with at most one root has exactly one record
value at each terminal. To remember a configuration with unspecified input,
store one chosen row at each terminal and a subset of the nonterminal rows.
-/
noncomputable section
namespace PrimeOrb.Records
open OAI.NumberTheory.Transcendence.Tensor.Diagonal
open scoped Classical
set_option maxHeartbeats 1700000
set_option maxRecDepth 6500

variable {b : ℕ} {D : Type} {L : Knit b D} {m : Multiset L.R}

def Complete (L : Knit b D) (m : Multiset L.R) : Prop :=
  ∀ i, ∃! r, r ∈ m ∧ L.terminal r = some i

theorem complete (hb : Bal L.sock m) (hr : L.roots m ≤ 1) (hne : m ≠ 0) :
    L.roots m = 1 ∧ Complete L m := by
  obtain ⟨V,_,f,rfl⟩ := Multiset.exists_tab m
  obtain ⟨G,hm⟩ := bal_tab.mp hb
  have hV : Nonempty V :=
    Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero (by simpa [← Multiset.card_eq_zero] using hne))
  have hp := (L.sound hV G f hm hr).2
  refine ⟨Knit.roots_eq_of_panel hp,?_⟩
  intro i
  obtain ⟨v,hv,only⟩ := hp.each i
  refine ⟨f v,⟨Multiset.mem_tab.mpr ⟨v,rfl⟩,hv⟩,?_⟩
  rintro r ⟨h,ht⟩
  obtain ⟨u,rfl⟩ := Multiset.mem_tab.mp h
  exact congrArg f (only u ht)

/-- Bits can be computed directly from row membership. -/
def read (L : Knit b D) (m : Multiset L.R) (i : Fin b) : Bool :=
  decide (∃ r ∈ m, L.terminal r = some i ∧ L.bit r = true)

theorem read_eq (all : Complete L m) {i : Fin b} {r : L.R}
    (mem : r ∈ m) (ht : L.terminal r = some i) : read L m i = L.bit r := by
  have h : (∃ s ∈ m, L.terminal s = some i ∧ L.bit s = true) ↔ L.bit r = true := by
    constructor
    · rintro ⟨s,hs,hts,hb⟩
      rwa [← (all i).unique ⟨hs,hts⟩ ⟨mem,ht⟩]
    · exact fun eq => ⟨r,mem,ht,eq⟩
  simp [read,h]

theorem exposure (all : Complete L m) (x : Fin b → Bool) :
    L.Exposes x m ↔ x = read L m := by
  constructor
  · intro h
    funext i
    obtain ⟨r,mem,ht⟩ := (all i).exists
    exact (h r mem i ht).symm.trans (read_eq all mem ht).symm
  · rintro rfl r mem i ht
    exact (read_eq all mem ht).symm

theorem decoder (hb : Bal L.sock m) (hr : L.roots m ≤ 1) (hne : m ≠ 0) :
    ∃! x, L.Valid x m := by
  obtain ⟨root,all⟩ := complete hb hr hne
  exact ⟨read L m,⟨hb,root,(exposure all _).mpr rfl⟩,
    fun x v => (exposure all x).mp v.exposes⟩

theorem same_rows {x : Fin b → Bool} {v w : L.Cfg x}
    (h : v.rows = w.rows) : v = w := by
  cases v
  cases w
  cases h
  rfl

abbrev Total (L : Knit b D) := Σ x, L.Cfg x
abbrev Terminal (L : Knit b D) (i : Fin b) := {r : L.R // L.terminal r = some i}
abbrev Free (L : Knit b D) := {r : L.R // L.terminal r = none}
abbrev Code (L : Knit b D) := (∀ i, Terminal L i) × Finset (Free L)

theorem all_rows (z : Total L) : Complete L z.2.rows := by
  have v := z.2.valid
  refine (complete v.bal v.roots.le ?_).2
  intro h
  have a := v.roots
  simp [h,Knit.roots] at a

def pinned (z : Total L) (i : Fin b) : Terminal L i :=
  ⟨((all_rows z) i).exists.choose,((all_rows z) i).exists.choose_spec.2⟩

theorem pinned_mem (z : Total L) (i : Fin b) : (pinned z i).val ∈ z.2.rows :=
  ((all_rows z) i).exists.choose_spec.1

def code (z : Total L) : Code L := by
  letI := Fintype.ofFinite (Free L)
  exact (pinned z,Finset.univ.filter (fun r => r.val ∈ z.2.rows))

theorem code_mem (z : Total L) (r : Free L) :
    r ∈ (code z).2 ↔ r.val ∈ z.2.rows := by simp [code]

theorem code_subset (z w : Total L) (eq : code z = code w) (r : L.R) :
    r ∈ z.2.rows → r ∈ w.2.rows := by
  intro hz
  cases ht : L.terminal r with
  | none =>
    have mem := (code_mem z ⟨r,ht⟩).mpr hz
    rw [eq] at mem
    exact (code_mem w ⟨r,ht⟩).mp mem
  | some i =>
    have he : pinned z i = pinned w i := congrFun (congrArg Prod.fst eq) i
    have rr : r = (pinned z i).val :=
      (all_rows z i).unique ⟨hz,ht⟩ ⟨pinned_mem z i,(pinned z i).property⟩
    rw [rr,he]
    exact pinned_mem w i

theorem code_injective (L : Knit b D) : Function.Injective (code (L := L)) := by
  intro z w h
  have rows : z.2.rows = w.2.rows := by
    have equal : (⟨z.2.rows,z.2.valid.nodup⟩ : Finset L.R) =
        ⟨w.2.rows,w.2.valid.nodup⟩ := by
      ext r
      exact ⟨code_subset z w h r,code_subset w z h.symm r⟩
    exact congrArg Finset.val equal
  have bits : z.1 = w.1 := by
    rw [(exposure (all_rows z) _).mp z.2.valid.exposes,
        (exposure (all_rows w) _).mp w.2.valid.exposes,rows]
  rcases z with ⟨x,v⟩
  rcases w with ⟨y,u⟩
  change x = y at bits
  subst y
  exact congrArg (Sigma.mk x) (same_rows rows)

/-- This counts every input simultaneously. -/
theorem capacity (L : Knit b D) :
    Nat.card (Total L) ≤ (∏ i, Nat.card (Terminal L i)) * 2^Nat.card (Free L) := by
  let (i : Fin b) := Fintype.ofFinite (Terminal L i)
  let := Fintype.ofFinite (Free L)
  refine (Nat.card_le_card_of_injective _ (code_injective L)).trans_eq ?_
  simp only [Code,Nat.card_eq_fintype_card,Fintype.card_prod,Fintype.card_pi,Fintype.card_finset]

example : type_of% (@Knit.existsUnique_valid) := @decoder
example : type_of% (@Knit.Cfg.ext) := @same_rows


variable {s : Scale} (B : Bus s) (x : s.Input)

/-- Every processor contributes one configuration. Its input is observable
from the rows, so no extra factor for the global call is needed. -/
def pack (t : B.Deal x) (p : s.pid) : Total B.kit.toKnit :=
  ⟨s.query x t.1 p,t.2 p⟩

theorem pack_inj : Function.Injective (pack B x) := by
  intro t u eq
  have call : t.1 = u.1 := by
    apply s.query_inj x
    funext p
    exact congrArg Sigma.fst (congrFun eq p)
  rcases t with ⟨c,v⟩
  rcases u with ⟨c',w⟩
  change c = c' at call
  subst c'
  apply congrArg (Sigma.mk c)
  funext p
  apply same_rows
  exact congrArg (fun z : Total B.kit.toKnit => z.2.rows) (congrFun eq p)

theorem deal_bound :
    Nat.card (B.Deal x) ≤
      ((∏ i, Nat.card (Terminal B.kit.toKnit i)) * 2^Nat.card (Free B.kit.toKnit))^Nat.card s.pid := by
  let : Finite (Total B.kit.toKnit) := Finite.of_injective _ (code_injective B.kit.toKnit)
  refine (Nat.card_le_card_of_injective _ (pack_inj B x)).trans ?_
  rw [Nat.card_fun]
  exact Nat.pow_le_pow_left (capacity B.kit.toKnit) _

/-- Row multisets indexed by processor already recover the deal. -/
theorem erased : Function.Injective (fun t : B.Deal x => fun p => (t.2 p).rows) := by
  intro t u eq
  apply pack_inj B x
  funext p
  have rows : (t.2 p).rows = (u.2 p).rows := congrFun eq p
  have bits : s.query x t.1 p = s.query x u.1 p := by
    have left := (exposure (all_rows (pack B x t p)) _).mp (t.2 p).valid.exposes
    have right := (exposure (all_rows (pack B x u p)) _).mp (u.2 p).valid.exposes
    exact left.trans ((congrArg (read B.kit.toKnit) rows).trans right.symm)
  generalize hz : pack B x t p = z
  generalize hw : pack B x u p = w
  change (pack B x t p).2.rows = (pack B x u p).2.rows at rows
  change (pack B x t p).1 = (pack B x u p).1 at bits
  rw [hz,hw] at rows bits
  rcases z with ⟨i,v⟩
  rcases w with ⟨j,r⟩
  change i = j at bits
  subst j
  exact congrArg (Sigma.mk i) (same_rows rows)

theorem recorded : Function.Injective (B.records (x := x)) := by
  intro t u eq
  apply erased B x
  funext p
  change (t.2 p).rows = (u.2 p).rows
  rw [← B.records_rows,← B.records_rows,eq]

example : type_of% (@Bus.records_inj) := @recorded

end PrimeOrb.Records
end
#print axioms PrimeOrb.Records.decoder
#print axioms PrimeOrb.Records.capacity
#print axioms PrimeOrb.Records.deal_bound
#print axioms PrimeOrb.Records.recorded

