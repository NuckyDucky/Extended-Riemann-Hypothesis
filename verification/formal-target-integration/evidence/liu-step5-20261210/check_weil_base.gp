\\ Q(sqrt(-23), zeta_12). Certify the class group without a GRH assumption.
default(parisizemax, 500000000);
{
  polys = polcompositum(x^2+23, polcyclo(12));
  if (#polys != 1 || poldegree(polys[1]) != 8, error("unexpected compositum"));
  K = bnfinit(polredabs(polys[1]), 1);
  if (K.disc != 23^4 * 144^2, error("incorrect base discriminant"));
  if (!bnfcertify(K), error("class group certificate failed"));
  print("WEIL_BASE_CERTIFIED disc=", K.disc, " classNumber=", K.no, " cyclicFactors=", K.cyc);
}
quit
