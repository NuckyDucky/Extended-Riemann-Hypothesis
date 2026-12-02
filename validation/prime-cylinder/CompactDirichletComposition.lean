import DirichletFieldApplications

open ArtinPrimitiveRootsConjecture

namespace FieldTarget

theorem dedekindZetaRH_of_compact_dirichlet_and_samples
    (hCover : ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L],
      ¬ IsAbelianGalois ℚ L → HasDottieCompletedSamplesToSevenEighths L)
    (K : Type*) [Field K] [NumberField K] : DedekindZetaRH K :=
  dedekindZetaRH_of_dirichlet_and_nonabelian_galois_samples_to_seven_eighths
    (compactDirichlet_premise_eq ▸ publishedDirichletOnFieldPin) hCover K

#check @dedekindZetaRH_of_compact_dirichlet_and_samples
#print axioms publishedDirichletOnFieldPin
#print axioms dedekindZetaRH_of_compact_dirichlet_and_samples

end FieldTarget
