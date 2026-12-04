import DedekindZetaZeroFree.Main
import AxiomDedekindStableChallenge

example : AxiomDedekindStableChallenge.statement :=
  @DedekindZetaZeroFree.dedekindZeta_ne_zero

example : AxiomDedekindStableChallenge.statement :=
  @DedekindZetaZeroFree.Quantitative.dedekindZeta_ne_zero

#check @DedekindZetaZeroFree.dedekindZeta_ne_zero
#print axioms DedekindZetaZeroFree.dedekindZeta_ne_zero
#print axioms DedekindZetaZeroFree.Quantitative.dedekindZeta_ne_zero
