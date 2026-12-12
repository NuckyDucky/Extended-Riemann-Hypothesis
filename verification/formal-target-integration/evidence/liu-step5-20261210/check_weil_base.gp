\\ Q(sqrt(-23), zeta_12). Certify the class group without a GRH assumption.
default(parisizemax, 500000000);
{
  polys = polcompositum(x^2+23, polcyclo(12));
  if (#polys != 1 || poldegree(polys[1]) != 8, error("unexpected compositum"));
  K = bnfinit(polredabs(polys[1]), 1);
  if (K.disc != 23^4 * 144^2, error("incorrect base discriminant"));
  if (!bnfcertify(K), error("class group certificate failed"));
  print("WEIL_BASE_CERTIFIED disc=", K.disc, " classNumber=", K.no, " cyclicFactors=", K.cyc);
  if (K.cyc != [6], error("unexpected class group"));
  small = select(isprime, [59..853]);
  probes = concat(small, [133975921, 133976053, 134225269, 240007109]);
  for (i = 1, #probes,
    p = probes[i];
    if (!isprime(p), error("composite probe"));
    dec = idealprimedec(K, p);
    mark = 0;
    for (j = 1, #dec,
      if (dec[j].f == 1,
        coord = bnfisprincipal(K, dec[j], 0)[1] % 3;
        mark += if (coord == 0, -2, 1)
      )
    );
    expected = if (p % 12 == 1, 8*(1 - #polrootsmod(x^3-x-1, p)), 0);
    if (mark != expected, error("class mark mismatch at ", p));
    if (i > #small, print("WEIL_LATE_CLASS_MARK ", p, " ", mark))
  );
  print("WEIL_CLASS_PAINT_MATCH ", #small, " small plus ", #probes-#small, " late");
}
quit
