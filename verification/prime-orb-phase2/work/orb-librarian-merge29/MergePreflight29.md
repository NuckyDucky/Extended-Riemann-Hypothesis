# Signed merge preflight, Lean 4.37.0

Read-only source and existing evidence review. At the last inspection OrbFold29.log contained only the compiler and library preflight lines (196 bytes). The engine reported Fold as source. OrbMergeWidth29.log had the standard three axioms for reduced and alternative, with a shared-check receipt matching the local SHA-256 12977a054fc71133df8f5a982ede4e8d1435926550bf60dfb3dd6ca41cc1dd98. No Bit, Merge or Sharper log appeared in the directory. Existing Padding, Six, SixTurn, PolygonTerms and FourTerms logs give axiom reports for the upstream APIs. The merge project was pending, so this review supplies no graph seal or new compiler verdict.

## Contract and order

* [Six29](../orb-librarian-six29/OrbSix29.lean#L16) uses perimeter x,y,z,t = 01,12,23,03 and diagonals d,e = 02,13. The sum order is i,m,j,l on x,z,y,t. Faces use (i,l,r), (i,j,s), (m,j,r), (m,l,s). Height includes exponent zero and all four entry bounds.
* [Fold29.fold](OrbFold29.lean#L25) takes F, nonnegative M, Bounded M, a bijection ((Label p × Label q) × Fin 2) ≃ Label d and any map Fin 2 → Label e. It returns bounded A,B,C,D on I×L, I×J, K×J, K×L with I=x×p, J=y×p, K=z×q, L=t×q in label notation. Equality masks identify j.2=i.2 and l.2=m.2. Both 02 endpoints therefore read the same packed (p,q,r). The arbitrary s map may repeat values. Pairing the entire 13 sum needs the later bijection.
* [Bit29.bit](OrbBit29.lean#L24) is (A·C)(B·D)=det(A,B)det(C,D)+(A·D)(B·C). Both skew factors use (B₁,−B₀). No height growth. In merge the first padded term adds bits to I,K and the second to J,L. [Padding29.padding](../orb-librarian-padding29/OrbPadding29.lean#L60) takes capacities **I,J,K,L** but sums **I,K,J,L**. The second term sums s then r because the new J bit precedes L. This matches bit exactly. Width costs are (u+1)+v and u+(v+1), with u=max(x+p,z+q), v=max(y+p,t+q).
* [Merge29](OrbMerge29.lean#L18) Exact F M n means a single Label n family working for every external tuple. direct needs Routes with h=0 and yields Exact F M e. one uses p+q+1=d via pack and u+v+1≤w. pair_bits requires e>0 and produces two terms for each of 2^(e−1) blocks. oriented uses the four site inequalities in order 0,2,1,3 and both positive diagonals. positive uses min d e. If d<e, [turn](../orb-librarian-six29/OrbSixTurn29.lean#L41) changes the tuple to (y,z,t,x,e,d), sends (a,b,c,g) to (b,c,g,a) and exchanges the two diagonal indices. restore reverses this rotation and swaps the two term widths. All argument orders match.
* [Sharper29.account](OrbSharper29.lean#L22) uses four fixed terminal maps, Small H, site loads ≤w, and Noncrossing (Fat k). It gives at most 2^max(1,min(d,e)) terms of Small (2H), exponent zero, with the original input order. saving needs k≥2 because min(d,e)<k then implies max(1,min(d,e))≤k−1. The generic Small bound alone does not give the required site loads.

## Endpoints

Labels of width zero are singletons. The direct route works even for e=0 if it exists. For d=e=0, p=q=0 works since all four combinations of opposite perimeter maxima are bounded by the site hypotheses. Thus one term suffices in this subcase, including w=0. The advertised account cap of two remains valid. If just one diagonal vanishes, six_min with k=1 gives at most two terms and avoids indexing a bit at width zero. The [SharpBit example](../../drafts/orb-librarian-merge29/OrbSharpBit29.lean.txt#L17) illustrates why one term need not suffice in general. At d=e=1 and zero perimeter with w=1 the ordinary full route fails, but p=q=0 and the signed bit identity fit exactly. At e=1 the outer prefix is Label 0 and the bit pairing still has two entries.

## Targeted diagnostics if the gate reports problems

No confirmed type or orientation error was found. Keep the following local fixes conditional on actual diagnostics.

1. OrbBit29 lines 70–74 are the most fragile simplification. If the zero branch stays as an if, separate the outer two-term reduction before expanding the product sums. With the current local names use

       conv_rhs => rw [Fin.sum_univ_two]
       simp only [if_pos (show (0 : Fin 2) = 0 from rfl),
         if_neg (show (1 : Fin 2) ≠ 0 by decide), sx, sy]
       simp only [Fintype.sum_prod_type, Fin.sum_univ_two, ← sum_add_distrib]

   The final four sum_congr binders must be i,m,j,l. Keep the second branch in s,r order. If folding sums leaves unequal syntactic functions, use explicit sum_add_distrib rewrites one binder at a time.
2. OrbFold29 lines 56–77 use Fintype.sum_prod_type_right from Mathlib/Data/Fintype/BigOperators.lean:288, which puts the **second** coordinate outside. The expected orders are r,(p,q),h after pack, then r,h,p,q,i,m,j,l after front, sum_comm and Six29.reorder. If rw fails on front, supply its six-argument integrand explicitly. The last two single-index masks match the checked Six29.outer lines 84–96.
3. OrbMerge29 lines 45–46 infer four capacities before elaborating the functions. If inference stalls, set I,J,K,L explicitly on Bit29.merge to the four product types above and set u,v explicitly to the maxima. At lines 64–69 only the (e−1,bit) pair should expand. The inner equality is h then r before sum_comm, r then h after it.
4. OrbSharper29 lines 28–39 follow the existing [PolygonTerms29.contract](../orb-librarian-join29/OrbPolygonTerms29.lean#L39) reindexing. If inference for min or powers fails, spell out smallWidth P as min (P.web.d e02) (P.web.d e13) and use the exact Label (smallWidth P) × Label h index for E. The positive branch is already a Fin family by unfolding Label. No height cast or extra coefficient factor is needed.
