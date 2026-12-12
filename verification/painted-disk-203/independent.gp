\\ Diagnostic using PARI's number-field zeta evaluator independently of the folded theta sums.
default(realprecision, 48);
quad = lfuncreate(x^2+23);
cubic = lfuncreate(x^3-x-1);
rat = lfuncreate(1);
c = 129/256+203*I;
\\ S3 factorization: zeta_sextic = zeta_quad * (zeta_cubic/zeta_Q)^2.
\\ The analogous product of completed factors has the sextic gamma factors and conductor.
value = lfunlambda(quad,c)*(lfunlambda(cubic,c)/lfunlambda(rat,c))^2;
logder(L,s) = lfunlambda(L,s,1)/lfunlambda(L,s);
slope = logder(quad,c)+2*(logder(cubic,c)-logder(rat,c));
if(abs(value)==0 || !slope, error("center evaluation unresolved"));
print("COMPLETED_CENTER ",value);
print("COMPLETED_LOG_DERIVATIVE ",slope);
\\ Independent candidate locator; a line scan alone does not count the full strip.
eta23 = lfunetaquo([1,1;23,1]);
roots = lfunzeros(eta23,[31,32],32);
print("CLASS_LINE_CANDIDATES_31_32 ",roots);
print("CLASS_LINE_CANDIDATES_32_33 ",lfunzeros(eta23,[32,33],32));
print("CLASS_LINE_CANDIDATES_33_34 ",lfunzeros(eta23,[33,34],32));
print("PARI_DIAGNOSTIC_FINISHED");
quit;
