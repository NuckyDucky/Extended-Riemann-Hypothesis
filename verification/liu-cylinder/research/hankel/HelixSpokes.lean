import HelixDictionary
import HelixComplement

/-! Each complementary pair of words supplies a whole spoke. There are
two diamonds, 2(d+1) circles and d+1 squares per spoke, for any d > 0. -/
noncomputable section
namespace FieldTarget.CylinderThesis.Ellipse.Corners.Census.Spelling
variable {ps : List ℕ} {d k : ℕ}

abbrev Badge (d : ℕ) :=
  Bool ⊕ (Fin (d+1) × Bool) ⊕ Fin (d+1)

def sheet (d k : ℕ) := (Set.univ : Set (Badge d)) ×ˢ language d k

def spoke (d k : ℕ) (u : Badge d × List Bool) : GridRead d :=
  match u.1 with
  | .inl b => encodeNegative (k+1) (parse d (grow (b,u.2)))
  | .inr (.inl (j,b)) => encodePositive (k+1) (j,parse d (grow (b,u.2)))
  | .inr (.inr j) => encodeNeutral k (j,parse d u.2)

theorem badge_count (d : ℕ) : Fintype.card (Badge d) = 3*d+5 := by
  simp [Badge]
  omega

theorem pair_runs (d k : ℕ) (h : d = k+1) :
    Set.BijOn (parse d ∘ grow) ((Set.univ : Set Bool) ×ˢ language d k) (runs d (k+1)) := by
  subst d
  exact (parser _ _).comp (balanced_pairs k)

theorem sheet_size (d k : ℕ) (h : d = k+1) :
    2*(sheet d k).ncard = (3*d+5)*d.centralBinom := by
  have he := (pair_runs d k h).ncard_eq
  rw [Set.ncard_prod,Set.ncard_univ,Nat.card_eq_fintype_card,Fintype.card_bool,
    runs_count,← h,bin_diagonal] at he
  rw [sheet,Set.ncard_prod,Set.ncard_univ,Nat.card_eq_fintype_card,badge_count,
    mul_left_comm,he]

theorem spoke_maps (hi : independent ps) (h : ps.length = k+1) :
    Set.MapsTo (spoke ps.length k) (sheet ps.length k) (grids ps (2*3^(k+1))) := by
  rintro ⟨a,w⟩ ⟨_,hw⟩
  have hp (b : Bool) := (pair_runs _ _ h).mapsTo
    (show (b,w) ∈ (Set.univ : Set Bool) ×ˢ language ps.length k from ⟨Set.mem_univ _,hw⟩)
  rcases a with b|⟨j,b⟩|j
  · exact ((diamonds hi _).mapsTo (hp b)).1
  · exact ((circles hi _).mapsTo (show (j,_) ∈ labels ps.length (k+1) from
      ⟨Set.mem_univ _,hp b⟩)).1
  · exact ((squares hi _).mapsTo (show (j,_) ∈ labels ps.length k from
      ⟨Set.mem_univ _,(parser _ _).mapsTo hw⟩)).1

theorem spoke_onto (hi : independent ps) (h : ps.length = k+1) :
    Set.SurjOn (spoke ps.length k) (sheet ps.length k) (grids ps (2*3^(k+1))) := by
  intro g hg
  rcases lt_trichotomy (color g) 0 with hn|hz|hp
  · obtain ⟨r,hr,he⟩ := (diamonds hi (k+1)).surjOn ⟨hg,hn⟩
    obtain ⟨⟨b,w⟩,⟨_,hw⟩,rfl⟩ := (pair_runs _ _ h).surjOn hr
    exact ⟨(.inl b,w),⟨Set.mem_univ _,hw⟩,he⟩
  · have he : g ∈ silent ps (2*3^(k+1)) := by
      rw [← zero_shade hi (by positivity)]
      exact ⟨hg,hz⟩
    obtain ⟨⟨j,r⟩,⟨_,hr⟩,ha⟩ := (squares hi k).surjOn he
    obtain ⟨w,hw,rfl⟩ := (parser _ _).surjOn hr
    exact ⟨(.inr (.inr j),w),⟨Set.mem_univ _,hw⟩,ha⟩
  · obtain ⟨⟨j,r⟩,⟨_,hr⟩,he⟩ := (circles hi (k+1)).surjOn ⟨hg,hp⟩
    obtain ⟨⟨b,w⟩,⟨_,hw⟩,rfl⟩ := (pair_runs _ _ h).surjOn hr
    exact ⟨(.inr (.inl (j,b)),w),⟨Set.mem_univ _,hw⟩,he⟩

theorem all_dimensions (hi : independent ps) (h : ps.length = k+1) :
    Set.BijOn (spoke ps.length k) (sheet ps.length k) (grids ps (2*3^(k+1))) := by
  have hm := spoke_maps hi h
  have hs := spoke_onto hi h
  have hc := sheet_size _ _ h
  have hg := grid_diagonal hi (by omega)
  rw [show 2*3^ps.length = 2*3^(k+1) by rw [h]] at hg
  have hl : (sheet ps.length k).ncard ≤ (grids ps (2*3^(k+1))).ncard := by omega
  have hf : (sheet ps.length k).Finite := by
    have hpos := Nat.centralBinom_pos ps.length
    exact Set.finite_of_ncard_pos (by nlinarith)
  refine ⟨hm,?_,hs⟩
  intro a ha b hb he
  exact Set.inj_on_of_surj_on_of_ncard_le (fun x _ => spoke ps.length k x)
    (fun _ hx => hm hx) (fun _ hy => by obtain ⟨u,hu,hg'⟩ := hs hy; exact ⟨u,hu,hg'⟩) hl ha hb he hf

#print axioms badge_count
#print axioms sheet_size
#print axioms spoke_onto
#print axioms all_dimensions
end FieldTarget.CylinderThesis.Ellipse.Corners.Census.Spelling
