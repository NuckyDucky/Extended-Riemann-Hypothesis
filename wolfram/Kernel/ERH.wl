(* ERH symbolic/computational companion. Source: NuckyDucky/Extended-Riemann-Hypothesis
   main @ 02df1c622488d9d001e41480f4fab143df1f8ed7. See README.md for attribution.
   Exact finite computations are not substitutes for the universal Lean proof. *)
BeginPackage["ERHWolfram`"];
ERHSourceCommit::usage = "ERHSourceCommit — ERH Wolfram companion; see README.md.";
Dottie::usage = "Dottie — ERH Wolfram companion; see README.md.";
RootFactor::usage = "RootFactor — ERH Wolfram companion; see README.md.";
IdealPrefix::usage = "IdealPrefix — ERH Wolfram companion; see README.md.";
QuadraticIdealCount::usage = "QuadraticIdealCount — ERH Wolfram companion; see README.md.";
RootPrefix::usage = "RootPrefix — ERH Wolfram companion; see README.md.";
FieldSample::usage = "FieldSample — ERH Wolfram companion; see README.md.";
RegularizedField::usage = "RegularizedField — ERH Wolfram companion; see README.md.";
RelativeReading::usage = "RelativeReading — ERH Wolfram companion; see README.md.";
RelativeResidue::usage = "RelativeResidue — ERH Wolfram companion; see README.md.";
SpireResponse::usage = "SpireResponse — ERH Wolfram companion; see README.md.";
CylinderMatrix::usage = "CylinderMatrix — ERH Wolfram companion; see README.md.";
CylinderDual::usage = "CylinderDual — ERH Wolfram companion; see README.md.";
CylinderWord::usage = "CylinderWord — ERH Wolfram companion; see README.md.";
CylinderWordDual::usage = "CylinderWordDual — ERH Wolfram companion; see README.md.";
ReciprocalGrid::usage = "ReciprocalGrid — ERH Wolfram companion; see README.md.";
InverseRow::usage = "InverseRow — ERH Wolfram companion; see README.md.";
RecoverCoefficient::usage = "RecoverCoefficient — ERH Wolfram companion; see README.md.";
JointPacket::usage = "JointPacket — ERH Wolfram companion; see README.md.";
DecodePacket::usage = "DecodePacket — ERH Wolfram companion; see README.md.";
PolynomialReading::usage = "PolynomialReading — ERH Wolfram companion; see README.md.";
JointColumn::usage = "JointColumn — ERH Wolfram companion; see README.md.";
JointDual::usage = "JointDual — ERH Wolfram companion; see README.md.";
MatrixUnit::usage = "MatrixUnit — ERH Wolfram companion; see README.md.";
CrossingTrace::usage = "CrossingTrace — ERH Wolfram companion; see README.md.";
GridBudget::usage = "GridBudget — ERH Wolfram companion; see README.md.";
GridLoss::usage = "GridLoss — ERH Wolfram companion; see README.md.";
DyadicCertificate::usage = "DyadicCertificate — ERH Wolfram companion; see README.md.";
GridPolynomial::usage = "GridPolynomial — ERH Wolfram companion; see README.md.";
CoefficientErrorBound::usage = "CoefficientErrorBound — ERH Wolfram companion; see README.md.";
DiskTailBound::usage = "DiskTailBound — ERH Wolfram companion; see README.md.";
CompactMargin::usage = "CompactMargin — ERH Wolfram companion; see README.md.";
PrimeWeight::usage = "PrimeWeight — ERH Wolfram companion; see README.md.";
DeterminantData::usage = "DeterminantData — ERH Wolfram companion; see README.md.";
DeterminantPass::usage = "DeterminantPass — ERH Wolfram companion; see README.md.";
TermContraction::usage = "TermContraction — ERH Wolfram companion; see README.md.";
FitCheck::usage = "FitCheck — ERH Wolfram companion; see README.md.";
DiagonalParityCheck::usage = "DiagonalParityCheck — ERH Wolfram companion; see README.md.";
PackDigits::usage = "PackDigits — ERH Wolfram companion; see README.md.";
UnpackDigits::usage = "UnpackDigits — ERH Wolfram companion; see README.md.";
Gain::usage = "Gain — ERH Wolfram companion; see README.md.";
CofinalCollision::usage = "CofinalCollision — ERH Wolfram companion; see README.md.";
ProofMap::usage = "ProofMap — ERH Wolfram companion; see README.md.";
ExactTests::usage = "ExactTests — ERH Wolfram companion; see README.md.";
ExportFiniteCertificates::usage = "ExportFiniteCertificates — ERH Wolfram companion; see README.md.";
VerifyFiniteCertificates::usage = "VerifyFiniteCertificates — ERH Wolfram companion; see README.md.";
ImportERH::usage = "ImportERH — ERH Wolfram companion; see README.md.";
VerifyImportedERH::usage = "VerifyImportedERH — ERH Wolfram companion; see README.md.";
VerifyStandaloneERH::usage = "VerifyStandaloneERH — ERH Wolfram companion; see README.md.";
TypeTheoryERH::usage = "TypeTheoryERH — ERH Wolfram companion; see README.md.";
InstallPinnedLeanLink::usage = "InstallPinnedLeanLink — ERH Wolfram companion; see README.md.";
ERHProofTerm::usage = "ERHProofTerm — ERH Wolfram companion; see README.md.";
ProofTheorems::usage = "ProofTheorems — ERH Wolfram companion; see README.md.";
ImportProofTheorem::usage = "ImportProofTheorem — ERH Wolfram companion; see README.md.";
VerifyProofTheorem::usage = "VerifyProofTheorem — ERH Wolfram companion; see README.md.";
Begin["`Private`"];
ERHSourceCommit = "02df1c622488d9d001e41480f4fab143df1f8ed7";
$root = "FieldTarget.FiniteGrid.supplied_erh";
$leanVersion = "4.35.0";
$linkVersion = "1.2.15";
$failure[tag_, data_: <||>] := Failure[tag, data];
nonnegIntQ[x_] := IntegerQ[x] && x >= 0;
posIntQ[x_] := IntegerQ[x] && x > 0;
ratQ[x_] := IntegerQ[x] || Head[x] === Rational;
(* 0^0 is 1 for the zeroth polynomial monomial; avoid Mathematica Indeterminate. *)
pow[x_, j_] := If[j === 0, 1, x^j];
polyAt[c_List, h_] := Total[MapIndexed[#1 pow[h, First[#2]-1] &, c]];

(* 1. Root data, ideal counts and pole regularization. *)
Dottie[wp_: 80] := Module[{d}, d /. FindRoot[Cos[d] == d, {d, N[3/4, wp]}, WorkingPrecision -> wp]];
RootFactor[s_] := 2 Pi^(-2 s) (2^(2 s)-1);
IdealPrefix[count_, cutoff_?posIntQ, s_] := Total[Table[count[m] m^(-2 s), {m, 1, cutoff-1}]];
(* For a quadratic field of fundamental discriminant D, a_K(n)=(1*chi_D)(n).
   The caller must supply a genuine fundamental discriminant, not a polynomial discriminant. *)
QuadraticIdealCount[disc_Integer, n_?posIntQ] := Total[KroneckerSymbol[disc, #] & /@ Divisors[n]];
(* roots is a list of the FIRST N nonreal upper-branch representatives, not squared roots.
   correction is a function or callable head; branch is principal Power AFTER squaring. *)
RootPrefix[d_, roots_List, correction_, s_] := (d^2)^(-s) +
  Total[((#^2)^(-s) + Conjugate[#^2]^(-s)) & /@ roots] - correction[s];
(* Do not silently replace the root data by Zeta or evaluate an incomplete prefix. *)
FieldSample[n_?posIntQ, degree_?posIntQ, d_, roots_List, correction_, idealCounts_List] := Module[
  {cutoff, s, r, iq, ik},
  If[n < 8, Return[$failure["SampleIndexBelow8"]]];
  (* Check lengths without ever materializing 4^n for astronomical certified indices. *)
  If[Length[roots] == 0 || IntegerLength[Length[roots], 4] != n+1 ||
     Length[roots] =!= 4^n || Length[idealCounts] =!= Length[roots]-1,
     Return[$failure["IncompletePrefix", <|"Index"->n, "RootPairsProvided"->Length[roots]|>]]];
  If[!VectorQ[idealCounts, nonnegIntQ], Return[$failure["InvalidIdealCounts"]]];
  cutoff = Length[roots]; s = 1-1/n;
  r = RootPrefix[d, roots, correction, s]; iq = IdealPrefix[Function[m, 1], cutoff, s];
  ik = Total[MapIndexed[#1 First[#2]^(-2 s) &, idealCounts]];
  (r/iq)^degree (2 s-1) ik
];
(* f is the ENTIRE pole-cleared continuation, supplied independently. *)
RegularizedField[degree_?posIntQ, f_, s_] := RootFactor[s]^degree f[2 s];
(* Generic meromorphic quotient; at simultaneous zeros/pole use orders, not numerical division. *)
RelativeReading[upper_, base_, t_?posIntQ, s_] := (upper[s]/(2 s-1))/(base[s]/(2 s-1))^t;
RelativeResidue[upperOrder_Integer, baseOrder_Integer, degree_?posIntQ, t_?posIntQ] /; t > 1 :=
  (upperOrder-t baseOrder)/(degree (t-1));
(* Ideal phase response: slot numbers are 0..11; independent of actual root sampling. *)
SpireResponse[a_Integer, b_Integer] := FullSimplify[Total[Table[Exp[2 Pi I (a-b) j/12], {j, 0, 11}]]/12];

(* 2. Twelve class matrix and its exact bilinear dual. Slots are 1-based. *)
$q = {{1,1,1,-1},{1,-1,1,1},{1,1,-1,1},{1,-1,-1,-1}};
$a3 = {{1,1,-2},{1,-1,0},{1,1,1}};
$sizes = Flatten[ConstantArray[{1,3,2},4]];
CylinderMatrix[] := KroneckerProduct[$q,$a3];
CylinderDual[] := DiagonalMatrix[$sizes/24].CylinderMatrix[];
CylinderWord[slots_List] := Fold[Flatten[Outer[Times,#1,#2]] &, {1}, CylinderMatrix[][[slots]]];
CylinderWordDual[slots_List] := Fold[Flatten[Outer[Times,#1,#2]] &, {1}, CylinderDual[][[slots]]];
(* 3. Exact inverse Vandermonde and joint field packet. *)
ReciprocalGrid[k_?nonnegIntQ] := Table[pow[-1/i,j],{i,1,k+1},{j,0,k}];
InverseRow[k_?nonnegIntQ] := Last[Inverse[ReciprocalGrid[k]]];
RecoverCoefficient[u_, j_?nonnegIntQ, n_?posIntQ] := n^j (InverseRow[j].Table[u[i n], {i,1,j+1}]);
JointPacket[u_, v_, k_?nonnegIntQ, n_?posIntQ, p_:3, q_:6] /; 1<=p<=12 && 1<=q<=12 && p!=q :=
  Table[u[i n] CylinderMatrix[][[p]] + v[i n] CylinderMatrix[][[q]], {i,1,k+1}];
DecodePacket[rows_List, n_?posIntQ, slot_Integer] /; 1<=slot<=12 && Length[rows]>0 := Module[
  {samples=rows.(CylinderDual[][[slot]]), k=Length[rows]-1},
  Table[n^j (InverseRow[j].Take[samples,j+1]), {j,0,k}]
];
PolynomialReading[coeffs_List, s_] := polyAt[coeffs,s-1];
JointColumn[k_?nonnegIntQ, j_?nonnegIntQ, word_List] /; j<=k :=
  Flatten[Outer[Times,ReciprocalGrid[k][[All,j+1]],CylinderWord[word]]];
JointDual[k_?nonnegIntQ, j_?nonnegIntQ, word_List] /; j<=k :=
  Flatten[Outer[Times,Inverse[ReciprocalGrid[k]][[j+1]],CylinderWordDual[word]]];
MatrixUnit[column_List, dual_List] := Outer[Times,column,dual];
(* Use the factorized trace; avoids building an exponentially large square matrix. *)
CrossingTrace[k_?nonnegIntQ, a_List,b_List,c_List,d_List] :=
  (JointDual[k,b[[1]],b[[2]]].JointColumn[k,d[[1]],d[[2]]]) *
  (JointDual[k,c[[1]],c[[2]]].JointColumn[k,a[[1]],a[[2]]]);

(* 4. Common degree-dependent schedule and compact separation. *)
GridBudget[j_?nonnegIntQ] := (j+1)^(4(j+1)+1) Exp[j+1];
GridLoss[k_?nonnegIntQ,n_?posIntQ] := If[n>100000,
  $failure["ExponentialAllocationGuard", <|"Advice"->"Use DyadicCertificate[k] and its integer loss bound."|>],
  Total[Table[GridBudget[j] pow[k,j] (n^j 2^-n+1/n),{j,0,k}]]];
(* Exactly the dyadic sufficient index, not a claim to be Nat.find's least index. *)
DyadicCertificate[k_?nonnegIntQ] := Module[{high,ell,n},
  high=Total[Table[3^(j+1)(j+1)^(4(j+1)+1) pow[k,j],{j,0,k}]];
  ell=IntegerLength[2^(k+1) high,2];
  While[2^ell<Max[ell(k+1), k+8],ell++]; n=2^ell;
  <|"Degree"->k,"Exponent"->ell,"Index"->n,"IntegerMajorant"->high,
    "Valid"->TrueQ[n>=k+8 && n>=ell(k+1) && n>2^(k+1) high],
    "LossUpperBound"->2 high/n|>
];
GridPolynomial[u_, k_?nonnegIntQ, s_] := Module[{n=DyadicCertificate[k]["Index"]},
  PolynomialReading[Table[RecoverCoefficient[u,j,n],{j,0,k}],s]];
CoefficientErrorBound[j_?nonnegIntQ,n_?posIntQ,c_,mass_] := Module[{ell=IntegerLength[n,2]-1},
  Which[n<=100000,(c+mass) GridBudget[j](n^j 2^-n+1/n),
    n==2^ell && n>=ell(j+1),2(c+mass) GridBudget[j]/n,
    True,$failure["ExponentialAllocationGuard"]]];
DiskTailBound[k_?nonnegIntQ,massAt2R_] := 2^-k massAt2R;
(* A positive lower bound for H plus a uniform error gives a lower bound for P.
   Requires separately certified real inequalities; this does not find the bound universally. *)
CompactMargin[minimum_,error_] := FullSimplify[minimum-error];

(* 5. Arithmetic determinant at a supplied finite scale. mu(p) is the normalized place weight.
   Use factorized determinant to avoid huge integers. General rational clearing is equivalent
   to the repository's factorial common precision for the supplied rows; not its least choice. *)
PrimeWeight[p_?posIntQ,mu_] := mu (p-1)/p^2 Log[p];
DeterminantData[rows_List] := Module[{primes,coeffs,prec,exponents},
  If[rows==={},Return[<|"Precision"->1,"Factors"->{},"LogDet"->0,"Weight"->0|>]];
  If[!MatrixQ[rows] || Dimensions[rows][[2]]=!=2,Return[$failure["ExpectedPrimeAndDensityRows"]]];
  primes=rows[[All,1]];
  If[!VectorQ[primes,PrimeQ] || !DuplicateFreeQ[primes] ||
     !VectorQ[rows[[All,2]],(ratQ[#] && 0<=#<=1)&],Return[$failure["InvalidPrimeWeights"]]];
  coeffs=MapThread[#2 (#1-1)/#1^2 &,{primes,rows[[All,2]]}];
  prec=Apply[LCM,Denominator /@ coeffs]; exponents=prec coeffs;
  <|"Precision"->prec,"Factors"->Transpose[{primes,exponents}],
    "LogDet"->exponents.Log[primes],"Weight"->coeffs.Log[primes]|>
];
(* Strict pass; leaves an unresolved inequality symbolic. Do not use approximate signs as proof. *)
DeterminantPass[data_Association,q_?posIntQ,degree_?posIntQ,b_?posIntQ,m_?posIntQ] :=
  FullSimplify[data["LogDet"] < data["Precision"](Log[q]/degree+b/m)];

(* 6. Finite four-site competitors. Each term is {T1,T2,T3,T4}; each T has shape
   {2^w,2^u,2^v}. Labels a,b,c,d are 1-based. *)
TermContraction[term_List,a_Integer,b_Integer,c_Integer,d_Integer] :=
  Tr[(Transpose[term[[2,b]]].term[[1,a]]).(Transpose[term[[4,d]]].term[[3,c]])];
termOK[term_,w_] := Module[{dims},
  If[!ListQ[term] || Length[term]!=4 || !AllTrue[term,ArrayQ[#,3,IntegerQ]&],Return[False]];
  dims=Dimensions[First[term]];
  AllTrue[term,Dimensions[#]===dims&] && dims[[1]]==2^w &&
    AllTrue[Rest[dims],(#>0 && BitAnd[#, #-1]==0)&] && (Times@@Rest[dims])<=2^w &&
    AllTrue[Flatten[term],Abs[#]<=1&]
];
(* Exact test of ONE supplied competitor list against all 2^(4w) label tuples.
   Rejects oversized enumerations instead of presenting a partial test as a proof. *)
FitCheck[acc_?nonnegIntQ,rate_?posIntQ,w_?nonnegIntQ,terms_List,coeffs_List,maxInputs_:65536] := Module[
  {l=2^w, denom=2^((acc+9)w), modulus=2^(acc w), bad, diff, tol},
  If[Length[terms]!=Length[coeffs] || Length[terms]>2^Quotient[w,rate] ||
     !VectorQ[coeffs,(IntegerQ[#] && Abs[#]<=2^((2 acc+9)w))&] || !AllTrue[terms,termOK[#,w]&],
     Return[$failure["InadmissibleOffer"]]];
  If[l^4>maxInputs,Return[$failure["EnumerationLimit",<|"Inputs"->l^4|>]]];
  tol=1/modulus;
  bad=SelectFirst[Tuples[Range[l],4],Function[x,
    diff=Boole[x[[1]]==x[[3]] && x[[2]]==x[[4]]] -
       Total[MapThread[#2 (TermContraction[#1,Sequence@@x])&,{terms,coeffs}]]/denom;
    Abs[diff-modulus Round[diff/modulus]]>tol],Missing["None"]];
  <|"Fits"->MissingQ[bad],"Counterexample"->bad,"Width"->w,"InputsCheckedOrBound"->l^4|>
];
(* Core parity contradiction after the two compression phases have been justified.
   An odd integer cannot be within 1/2 of zero. *)
DiagonalParityCheck[] := Resolve[ForAll[z,Abs[1-2 z]>=1],Integers];
PackDigits[q_?posIntQ,m_?nonnegIntQ,x_?nonnegIntQ,y_?nonnegIntQ] /; q>1 && x<q^m := x+q^m y;
UnpackDigits[q_?posIntQ,m_?nonnegIntQ,z_?nonnegIntQ] /; q>1 := {Mod[z,q^m],Quotient[z,q^m]};
Gain[pq_,p0_,charge_,lanes_?posIntQ] := (pq-p0-charge)/lanes;
(* Finite witness to the logical meet, not a search for a cofinal set.
   select[k] supplies a scale already certified failing, allPass[k,scale] is its pass predicate. *)
CofinalCollision[threshold_?nonnegIntQ,power_?nonnegIntQ,select_,allPass_] := Module[{scale},
  If[power<threshold,Return[$failure["BelowThreshold"]]];
  scale=select[power]; <|"Power"->power,"Scale"->scale,"PassAtSelectedScale"->allPass[power,scale],
    "Meaning"->"Finite specialization only; cofinality and failure require Lean proofs."|>];

(* 7. Exact regression cases. These are computational checks, not universal proof objects. *)
ExactTests[] := Module[{top={3,2,5,7},base={2,-3,11,-5},n,rows,a,b,err,k,expected},
  expected={3,15,31,50,70,92,116,140,165};
  n=DyadicCertificate[3]["Index"];
  rows=JointPacket[Function[x,polyAt[top,-1/x]],Function[x,polyAt[base,-1/x]],3,n];
  a=DecodePacket[rows,n,3]; b=DecodePacket[rows,n,6];
  err=Total[Abs[a-top]]+Total[Abs[b-base]];
  <|"CylinderDual144"->(CylinderDual[].Transpose[CylinderMatrix[]]===IdentityMatrix[12]),
    "InverseRows0Through8"->And@@Table[InverseRow[k].ReciprocalGrid[k]===UnitVector[k+1,k+1],{k,0,8}],
    "GridCertificates0Through8"->And@@Table[DyadicCertificate[k]["Valid"] && DyadicCertificate[k]["Exponent"]==expected[[k+1]],{k,0,8}],
    "UpperQuadratic"->(a[[3]]===5-77/(6 n)),"BaseQuadratic"->(b[[3]]===11+55/(6 n)),
    "ExactCubics"->(a[[4]]===7 && b[[4]]===-5),
    "OtherSlotsZero"->And@@Table[DecodePacket[rows,n,k]===ConstantArray[0,4],{k,Complement[Range[12],{3,6}]}],
    "UnitDiskBound"->(err<46/10^15),"UnitDiskErrorExact"->err,
    "TraceMatch"->(CrossingTrace[1,{1,{3}},{0,{6}},{1,{3}},{0,{6}}]===1),
    "TraceMismatch"->(CrossingTrace[1,{1,{3}},{0,{6}},{0,{3}},{0,{6}}]===0),
    "PoleResidue"->(RelativeResidue[-1,-1,24,3]===1/24),
    "DigitPack"->(UnpackDigits[5,2,PackDigits[5,2,17,3]]==={17,3}),
    "Parity"->DiagonalParityCheck[],"CoefficientArrays"->{a,b}|>
];

(* 8. Generate actual finite Lean theorems from the exact Wolfram values. No native_decide,
   no sorry, no axiom. The claims concern integer certificates and the finite Gram identities. *)
leanInt[x_Integer] := If[x<0,"("<>ToString[x,InputForm]<>")",ToString[x,InputForm]];
leanSum[terms_List] := StringRiffle[terms," + "];
ExportFiniteCertificates[file_String] := Module[{m=CylinderMatrix[],out,j,k,c,prec,row,coeffs},
  out={"import Init", "namespace ERHWolfram", "-- Generated from exact Wolfram arithmetic; finite claims only."};
  Do[AppendTo[out,"theorem gram_"<>ToString[j]<>"_"<>ToString[k]<>" : ("<>
    leanSum[MapThread[leanInt[#1]<>" * "<>leanInt[#2]&,{m[[j]],m[[k]]}]]<>
    " : Int) = "<>ToString[If[j==k,24/$sizes[[j]],0],InputForm]<>" := by decide"],{j,1,12},{k,1,12}];
  Do[c=DyadicCertificate[k];
    AppendTo[out,"theorem stage_"<>ToString[k]<>" : ("<>ToString[c["Index"]]<>" : Nat) >= "<>ToString[k+8]<>
      " ∧ "<>ToString[c["Index"]]<>" >= "<>ToString[c["Exponent"](k+1)]<>
      " ∧ "<>ToString[c["Index"]]<>" > "<>ToString[2^(k+1)c["IntegerMajorant"]]<>" := by decide"],{k,0,8}];
  (* Clear denominators in each inverse-row moment before printing Lean integer equations. *)
  Do[row=InverseRow[k];Do[coeffs=MapThread[#1 pow[#2,j]&,{row,Table[-1/i,{i,1,k+1}]}];
    prec=Apply[LCM,Denominator/@coeffs];
    AppendTo[out,"theorem moment_"<>ToString[k]<>"_"<>ToString[j]<>" : ("<>
      leanSum[leanInt/@(prec coeffs)]<>" : Int) = "<>ToString[If[k==j,prec,0]]<>" := by decide"],{j,0,k}],{k,0,8}];
  AppendTo[out,"end ERHWolfram"];
  Export[file,StringRiffle[out,"\n"]<>"\n","Text",CharacterEncoding->"UTF-8"]
];

(* 9. LeanLink bridge. Use a compatible paclet; do not upgrade the repository's toolchain. *)
InstallPinnedLeanLink[] := PacletInstall["Wolfram/LeanLink"->$linkVersion];
loadLink[] := Module[{p,active,got},
  p=Quiet[Check[PacletObject["Wolfram/LeanLink"],$Failed]];
  active=Quiet[Check[p["Version"],$Failed]];
  If[active=!=$linkVersion,Return[$failure["LeanLinkVersionMismatch",<|"Expected"->$linkVersion,"Active"->active|>]]];
  got=Quiet[Check[Needs["Wolfram`LeanLink`"],$Failed]];
  If[got===$Failed,$failure["LeanLinkLoadFailed"],True]
];
VerifyFiniteCertificates[file_String,projectDir_String] := Module[{ok=loadLink[],src,env,names,ver},
  If[FailureQ[ok],Return[ok]];
  src=Import[file,"Text",CharacterEncoding->"UTF-8"];
  If[!StringQ[src],Return[$failure["CertificateReadFailed"]]];
  env=Wolfram`LeanLink`LeanImportString[src,"ProjectDir"->projectDir];
  If[Head[env]=!=Wolfram`LeanLink`LeanEnvironment,Return[$failure["CertificateImportFailed"]]];
  names=Select[Keys[env],StringStartsQ[#,"ERHWolfram."]&];
  If[Length[names]!=198,Return[$failure["UnexpectedCertificateCount",<|"Count"->Length[names]|>]]];
  ver=AssociationMap[Wolfram`LeanLink`LeanVerify[env[#]]&,names];
  <|"Environment"->env,"Results"->ver,"AllKernelAccepted"->AllTrue[Values[ver],Head[#]===Success&]|>
];
(* Built project must resolve FiniteGridERH.olean and its dependencies. The source-only
   standalone export is not an importable Lake project. Use VerifyStandaloneERH for it. *)
ImportERH[projectDir_String] := Module[{ok=loadLink[],env},
  If[FailureQ[ok],Return[ok]];
  If[!DirectoryQ[projectDir],Return[$failure["MissingProject"]]];
  env=Wolfram`LeanLink`LeanImport["FiniteGridERH","ProjectDir"->projectDir,"Filter"->$root];
  If[Head[env]=!=Wolfram`LeanLink`LeanEnvironment || !MemberQ[Keys[env],$root],
    $failure["RootNotImported",<|"Module"->"FiniteGridERH","Theorem"->$root|>],env]
];
VerifyImportedERH[env_] := Module[{term,result},
  If[Head[env]=!=Wolfram`LeanLink`LeanEnvironment || !MemberQ[Keys[env],$root],Return[$failure["InvalidEnvironment"]]];
  term=env[$root]; result=Wolfram`LeanLink`LeanVerify[term,"TimeLimit"->3600];
  <|"Theorem"->$root,"Type"->term["TypeForm"],"Axioms"->term["Axioms"],
    "LeanVerify"->result,"ModuleKernelAccepted"->(Head[result]===Success)|>
];
ERHProofTerm[env_] := If[Head[env]===Wolfram`LeanLink`LeanEnvironment && MemberQ[Keys[env],$root],
  env[$root]["Term"],$failure["InvalidEnvironment"]];
(* Exact theorem names read in the source at ERHSourceCommit. Further modules can be
   imported by name, rather than retyping their proof terms as ordinary CAS equations. *)
ProofTheorems[] := <|
 "FiniteGridERH"->{"FieldTarget.FiniteGrid.tends","FieldTarget.FiniteGrid.field_eq","FieldTarget.FiniteGrid.two_limits",
   "FieldTarget.FiniteGrid.zeros","FieldTarget.FiniteGrid.supplied_line","FieldTarget.FiniteGrid.conclusion",
   "FieldTarget.FiniteGrid.equivalence",$root},
 "RecoveryERH"->{"FieldTarget.Recovery.matrix_obstruction","FieldTarget.Recovery.control_of_matrix","FieldTarget.Recovery.supplied_erh"},
 "RecoveryPrice"->{"FieldTarget.RecoveryPrice.join","FieldTarget.RecoveryPrice.forget","FieldTarget.RecoveryPrice.equivalence"},
 "RootedPrice"->{"FieldTarget.RootedPrice.local_rule","FieldTarget.RootedPrice.cannot_buy","FieldTarget.RootedPrice.nonTree","FieldTarget.RootedPrice.plane"},
 "CylinderShop"->{"FieldTarget.CylinderShop.around","FieldTarget.CylinderShop.flip_eq","FieldTarget.CylinderShop.trace_split"},
 "FiniteGridLimit"->{"FieldTarget.FiniteGrid.exists_stage","FieldTarget.FiniteGrid.stage_spec","FieldTarget.FiniteGrid.disk","FieldTarget.FiniteGrid.convergence"},
 "GridSeparation"->{"FieldTarget.FiniteGrid.stable_iff","FieldTarget.FiniteGrid.separated_iff_erh","FieldTarget.FiniteGrid.separated"},
 "FieldTargetCheck"->{"FieldTarget.FiniteGrid.explicit_strip","FieldTarget.FiniteGrid.ordinary_rh"},
 "AxisSparse"->{"FieldTarget.PrimePairs.AxisSparse.meet","FieldTarget.PrimePairs.AxisSparse.signal","FieldTarget.PrimePairs.AxisSparse.matrices"},
 "DeterminantScale"->{"FieldTarget.PrimePairs.CylinderDet.exact_scale","FieldTarget.PrimePairs.CylinderDet.exact_scale_pass"},
 "RecoveryTower"->{"FieldTarget.Recovery.lift_of_exact","FieldTarget.Recovery.rational","FieldTarget.Recovery.lower",
   "FieldTarget.Recovery.upper","FieldTarget.Recovery.strip","FieldTarget.Recovery.line"}|>;
ImportProofTheorem[projectDir_String,module_String,name_String] := Module[{ok=loadLink[],env},
  If[FailureQ[ok],Return[ok]];
  env=Wolfram`LeanLink`LeanImport[module,"ProjectDir"->projectDir,"Filter"->name];
  If[Head[env]=!=Wolfram`LeanLink`LeanEnvironment || !MemberQ[Keys[env],name],
    $failure["TheoremNotImported",<|"Module"->module,"Name"->name|>],env]];
VerifyProofTheorem[env_,name_String] := If[Head[env]===Wolfram`LeanLink`LeanEnvironment && MemberQ[Keys[env],name],
  Wolfram`LeanLink`LeanVerify[env[name],"TimeLimit"->3600],$failure["InvalidEnvironment"]];
(* Second, independently implemented type-theory kernel. Experimental on this closure;
   a rejection, timeout, or unsupported declaration is not a successful check. *)
TypeTheoryERH[env_] := If[Head[env]===Wolfram`LeanLink`LeanEnvironment && MemberQ[Keys[env],$root],
  Wolfram`LeanLink`LeanToTypeTheory[env,$root],$failure["InvalidEnvironment"]];
(* Complete existing standalone certificate replay, using official Lean via the repo script. *)
VerifyStandaloneERH[repoDir_String,python_:"python"] := Module[{script,r,stdout,expected,pass},
  script=FileNameJoin[{ExpandFileName[repoDir],"standalone","verify.py"}];
  If[!FileExistsQ[script],Return[$failure["MissingStandaloneVerifier",<|"Path"->script|>]]];
  r=Quiet[Check[RunProcess[{python,"-I","-B",script},ProcessDirectory->ExpandFileName[repoDir]],$Failed]];
  If[!AssociationQ[r],Return[$failure["ReplayLaunchFailed"]]];
  stdout=r["StandardOutput"];
  expected={"ROOT "<>$root<>" TYPE ExtendedRiemannHypothesis.Statement","AXIOM Classical.choice","AXIOM Quot.sound","AXIOM propext",
    "Lean default kernel accepts the solution","STANDALONE_ERH_PASS "<>$root};
  pass=r["ExitCode"]===0 && AllTrue[expected,MemberQ[StringSplit[stdout,{"\r\n","\n"}],#]&];
  <|"StandaloneKernelAccepted"->pass,"ExitCode"->r["ExitCode"],"Output"->stdout,"Errors"->r["StandardError"]|>
];

(* 10. Whole argument map. Explicit dependency references, rather than treating a symbolic
   universal formula as a proved statement. Each row names the proof obligations retained in Lean. *)
ProofMap[] := Dataset[{
 <|"Step"->1,"Topic"->"Root spectrum, ideal counts, entire continuation","Wolfram"->"RootPrefix, FieldSample, RegularizedField","Lean"->"PrefixLimit.lean; SeriesData.lean; UnitSpectrum.lean","Boundary"->"Actual roots, correction, uniform analytic estimates"|>,
 <|"Step"->2,"Topic"->"Sparse uniqueness and reciprocal recovery","Wolfram"->"InverseRow, RecoverCoefficient","Lean"->"RecoveryLimit.lean; RecoverySeries.lean","Boundary"->"Entire uniqueness and convergence"|>,
 <|"Step"->3,"Topic"->"Joint class matrix and crossing","Wolfram"->"CylinderMatrix, CylinderDual, JointPacket, CrossingTrace","Lean"->"RecoveryJoint.lean; RecoveryPrice.lean","Boundary"->"All-width transfer and injectivity"|>,
 <|"Step"->4,"Topic"->"One grid and compact criterion","Wolfram"->"DyadicCertificate, GridPolynomial, CompactMargin","Lean"->"FiniteGridLimit.lean; PacketDisk.lean; GridSeparation.lean","Boundary"->"Eventual uniform bounds for every field/compact set"|>,
 <|"Step"->5,"Topic"->"Field quotient and prime excess","Wolfram"->"RelativeReading, RelativeResidue, PrimeWeight, DeterminantData","Lean"->"RecoveryChannel.lean; AxisMean.lean; DeterminantScale.lean","Boundary"->"Gaussian contour, sign, rounding and eventual excess"|>,
 <|"Step"->6,"Topic"->"Competitor obstruction and plane price","Wolfram"->"TermContraction, FitCheck, DiagonalParityCheck","Lean"->"RecoveryERH.matrix_obstruction; RootedPrice.lean","Boundary"->"Two compression phases, same host, local-to-global price"|>,
 <|"Step"->7,"Topic"->"Mirror, digits, gain, control","Wolfram"->"PackDigits, UnpackDigits, Gain","Lean"->"AxisMirror.lean; AxisCollision.lean; AxisRecurring.lean; OrbitContext.lean","Boundary"->"Unbounded gain, compatible prices and cofinal control"|>,
 <|"Step"->8,"Topic"->"Same-scale contradiction and descent","Wolfram"->"CofinalCollision, RelativeResidue","Lean"->"AxisSparse.lean; RecoveryTower.lean","Boundary"->"Rational -> degree 8 -> degree 24 -> Galois overfields; reflection"|>,
 <|"Step"->9,"Topic"->"All-field endpoint","Wolfram"->"ImportERH, VerifyImportedERH, VerifyStandaloneERH, TypeTheoryERH","Lean"->$root,"Boundary"->"Use actual proof term, not finite tests"|>
}];
End[];
EndPackage[];
