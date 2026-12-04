import CompactDirichletFieldLink
import DedekindAbelianFields
import DedekindDiscriminant23DirichletReduction

namespace FieldTarget
open ArtinPrimitiveRootsConjecture
universe u
theorem linked_abelian_result (K : Type u) [Field K] [NumberField K] [IsAbelianGalois ℚ K] :
    DedekindZetaRH K :=
  dedekindZetaRH_of_dirichlet_of_abelian
    (compactDirichlet_premise_eq ▸ publishedDirichletOnFieldPin) K

theorem linked_discriminant23_base : DedekindZetaRH (discriminant23QuadraticSubfield : Type) := by
  apply dedekindZetaRH_of_cyclotomic_embedding 23 _ discriminant23_cyclotomicEmbedding
  exact (compactDirichlet_premise_eq ▸ publishedDirichletOnFieldPin) 23

#print axioms linked_abelian_result
#print axioms linked_discriminant23_base
end FieldTarget
