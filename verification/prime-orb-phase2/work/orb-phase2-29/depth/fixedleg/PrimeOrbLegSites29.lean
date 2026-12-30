import PrimeOrbDepth29
import Mathlib.Data.Finset.Sort
import Mathlib.Logic.Equiv.Fintype

/-! A terminal chosen by minimizing its total chord fee. -/
noncomputable section
namespace PrimeOrb.Leg
open OAI.NumberTheory.Transcendence.Tensor.Diagonal
open Patch Finset PrimeOrb.Depth
set_option maxHeartbeats 2400000
set_option maxRecDepth 6500
variable {K a b c d s : ℕ}

theorem chord (_ha : a < 4*K) (_hb : b < 4*K) : fee (4*K) a b ≤ 4*K^2 := by
  unfold fee
  rw [Nat.mul_sub_left_distrib,Nat.sub_le_iff_le_add]
  zify
  nlinarith only [sq_nonneg ((Nat.dist a b : ℤ)-2*K)]

theorem tangent (K d : ℕ) : d*(4*K-d) ≤ K^2+2*K*d := by
  rw [Nat.mul_sub_left_distrib,Nat.sub_le_iff_le_add]
  zify
  nlinarith only [sq_nonneg ((d:ℤ)-K)]

theorem cyclic (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) (hd : d < 4*K) :
    fee (4*K) a b + fee (4*K) b c + fee (4*K) c d + fee (4*K) a d ≤ 12*K^2 := by
  have had : a ≤ d := by omega
  unfold fee
  rw [Nat.dist_eq_sub_of_le hab, Nat.dist_eq_sub_of_le hbc,
    Nat.dist_eq_sub_of_le hcd,Nat.dist_eq_sub_of_le had]
  have last : (d-a)*(4*K-(d-a)) ≤ K^2 + 2*K*(4*K-(d-a)) := by
    have h := tangent K (4*K-(d-a))
    rw [show 4*K-(4*K-(d-a)) = d-a by omega, mul_comm (4*K-(d-a))] at h
    exact h
  have h : (b-a)+(c-b)+(d-c)+(4*K-(d-a)) = 4*K := by omega
  have h' := congrArg (fun x => (2*K)*x) h
  nlinarith only [h',last,tangent K (b-a),tangent K (c-b),tangent K (d-c)]

theorem fee_self (N a : ℕ) : fee N a a = 0 := by simp [fee,Nat.dist]

theorem fee_swap (N a b : ℕ) : fee N a b = fee N b a := by
  rw [fee,fee,Nat.dist_comm]

theorem fan4 (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) (hd : d < 4*K)
    {m : ℕ} (lo : ∀ i, i = a ∨ i = b ∨ i = c ∨ i = d →
      m ≤ fee (4*K) i a + fee (4*K) i b + fee (4*K) i c + fee (4*K) i d) :
    m ≤ 10*K^2 := by
  have ha := lo a (.inl rfl)
  have hb := lo b (.inr (.inl rfl))
  have hc := lo c (.inr (.inr (.inl rfl)))
  have hd' := lo d (.inr (.inr (.inr rfl)))
  rw [fee_self] at ha
  rw [fee_self,fee_swap _ b a] at hb
  rw [fee_self,fee_swap _ c a,fee_swap _ c b] at hc
  rw [fee_self,fee_swap _ d a,fee_swap _ d b,fee_swap _ d c] at hd'
  have := cyclic hab hbc hcd hd
  have := chord (a := a) (b := c) (K := K) (by omega) (by omega)
  have := chord (a := b) (b := d) (K := K) (by omega) hd
  omega

theorem best (hs : s ≤ 4*K) (S : Finset (Fin s)) (ne : S.Nonempty) (small : S.card ≤ 4) :
    ∃ i ∈ S, (∑ j ∈ S, fee (4*K) i.val j.val) ≤ 2*K^2*(S.card+1) := by
  let g (i : Fin s) := ∑ j ∈ S, fee (4*K) i.val j.val
  obtain ⟨i,hi,le⟩ := S.exists_min_image g ne
  refine ⟨i,hi,?_⟩
  by_cases four : S.card = 4
  · let x := S.orderEmbOfFin four
    have h (j : Fin 4) : x j ∈ S := S.orderEmbOfFin_mem four j
    have eq (u : Fin s) : g u =
        fee (4*K) u.val (x 0).val + fee (4*K) u.val (x 1).val +
        fee (4*K) u.val (x 2).val + fee (4*K) u.val (x 3).val := by
      have hS : univ.image x = S := by
        ext j
        simp only [mem_image,mem_univ,true_and]
        exact Set.ext_iff.mp (S.range_orderEmbOfFin four) j
      unfold g
      rw [← hS,sum_image x.injective.injOn]
      simp only [Fin.sum_univ_succ,add_zero,add_assoc]
      rfl
    have geo := fan4 (a := (x 0).val) (b := (x 1).val) (c := (x 2).val)
      (d := (x 3).val) (K := K)
      (x.monotone (by decide)) (x.monotone (by decide)) (x.monotone (by decide))
      ((x 3).isLt.trans_le hs) (m := g i)
    have hh : g i ≤ 10*K^2 := by
      apply geo
      rintro _ (rfl|rfl|rfl|rfl)
      · exact (le _ (h 0)).trans_eq (eq _)
      · exact (le _ (h 1)).trans_eq (eq _)
      · exact (le _ (h 2)).trans_eq (eq _)
      · exact (le _ (h 3)).trans_eq (eq _)
    rw [four,show 2*K^2*(4+1) = 10*K^2 by ring]
    exact hh
  · rw [← add_sum_erase _ _ hi,fee_self,zero_add]
    calc
      _ ≤ ∑ _ ∈ S.erase i, 4*K^2 :=
        sum_le_sum fun j _ => chord (i.isLt.trans_le hs) (j.isLt.trans_le hs)
      _ = (S.card-1)*4*K^2 := by
        rw [sum_const,card_erase_of_mem hi,smul_eq_mul,mul_assoc]
      _ ≤ _ := by
        rw [show 2*K^2*(S.card+1) = ((S.card+1)*2)*K^2 by ring]
        exact Nat.mul_le_mul_right _ (by omega)

variable {V : Type} [Fintype V] [DecidableEq V]

def group (leg : Fin s → Dart V) (v : V) := univ.filter (fun i => (leg i).1 = v)

theorem by_site (leg : Fin s → Dart V) (f : V → Fin s → ℕ) :
    ∑ v, ∑ i ∈ group leg v, f v i = ∑ i, f (leg i).1 i := by
  simp only [group,sum_filter]
  rw [sum_comm]
  simp

omit [Fintype V] in
theorem group_bound (leg : Fin s → Dart V) (hinj : Function.Injective leg) (v : V) :
    (group leg v).card ≤ 4 := by
  have hg : Function.Injective (fun i : group leg v => (leg i).2) :=
    fun i j h => Subtype.ext (hinj (Prod.ext
      (((mem_filter.mp i.property).2).trans (mem_filter.mp j.property).2.symm) h))
  simpa [Port] using Fintype.card_le_of_injective _ hg

theorem sites (hK : Nat.card V ≤ K)
    (leg : Fin s → Dart V) (hinj : Function.Injective leg) :
    ∃ pos : V → ℕ, Function.Injective pos ∧ (∀ v, pos v < 4*K) ∧
      (∀ v, (group leg v).Nonempty → ∃ i ∈ group leg v, pos v = i.val) ∧
      (∑ i, fee (4*K) (pos (leg i).1) i.val) ≤ 2*K^2*(s+Fintype.card V) := by
  classical
  have hs := leg_bound hK hinj
  let U := {v : V // (group leg v).Nonempty}
  choose f mem cheap using fun v : U => best hs _ v.property (group_bound leg hinj v.val)
  let h (v : U) : Fin (4*K) := ⟨(f v).val, (f v).isLt.trans_le hs⟩
  have inj : Function.Injective h := by
    intro v u eq
    have e : f v = f u := Fin.ext (congrArg (@Fin.val (4*K)) eq)
    have hv := (mem_filter.mp (mem v)).2
    rw [e] at hv
    exact Subtype.ext (hv.symm.trans (mem_filter.mp (mem u)).2)
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card V ≤ Fintype.card (Fin (4*K)) by
      rw [Fintype.card_fin,Fintype.card_eq_nat_card]; omega)
  obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_extending_pair (fun v : U => e v.val) h
    (e.injective.comp Subtype.val_injective) inj
  let pos (v) := (σ (e v)).val
  have site (v : U) : pos v.val = (f v).val := congrArg Fin.val (hσ v)
  refine ⟨pos,fun _ _ h => e.injective (σ.injective (Fin.ext h)),fun _ => Fin.isLt _,
    fun v hv => ⟨f ⟨v,hv⟩,mem _,site ⟨v,hv⟩⟩,?_⟩
  have hsum : ∑ v, (group leg v).card = s := by
    simpa [sum_const] using by_site leg (fun _ _ => 1)
  rw [← by_site leg (fun v i => fee (4*K) (pos v) i.val)]
  calc
    _ ≤ ∑ v, 2*K^2*((group leg v).card+1) := by
      refine sum_le_sum fun v _ => ?_
      by_cases hv : (group leg v).Nonempty
      · rw [show pos v = (f ⟨v,hv⟩).val from site ⟨v,hv⟩]
        exact cheap _
      · rw [not_nonempty_iff_eq_empty.mp hv,sum_empty]
        omega
    _ = _ := by rw [← mul_sum, sum_add_distrib,hsum,sum_const,card_univ,smul_eq_mul,mul_one]

end PrimeOrb.Leg
end

#print axioms PrimeOrb.Leg.sites
