# Absolute words and absolute products

Take the simple inert correction at 5 in [Words](Words.md), and the fixed window and switch of [Joint](Joint.md). Let \(\mathcal U(Z)\) be the sum of the absolute values of the individual word contributions in Words (1), already coupled in the two rows. Then
\[
 \mathcal U(Z)=Z^{\beta+o(1)},\qquad
 (1+5^{1-\beta})F_0(\beta)=2,\qquad \beta>1.                      \tag{1}
\]
If only the slots 2 and 3 are permitted the exponent is still \(\beta_{23}>1\), given by \(2(2^{-\beta_{23}}+3^{-\beta_{23}})=1\). In contrast the full recombined coefficients on products \(2^a3^b\) have total variation \(Z^{o(1)}\) as an upper bound. This last bound includes **all** available slots composed of 2 and 3, including their powers and mixed products. For the full alphabet, Joint bounds the absolute variation by \(Z^{1+o(1)}\) and proves it exceeds Z by more than every fixed logarithmic power.

## Positive word mass

Put \(w(n)=|a_0(n)-5a_0(n/5)|\), omitting nonintegral arguments. The inert local table shows that \(w(5^jm)=5^{j\bmod 2}a_0(m)\) for \(5\nmid m\). Hence \(\sum_{n\ge1}w(n)n^{-s}=(1+5^{1-s})F_0(s)\) for real \(s>1\). The strictly decreasing sum over \(n\ge2\) goes from infinity to zero, which proves existence and uniqueness of \(\beta\). For any \(s>\beta\), bound the coupled color weight \(3N_+\) by \(2\prod w(n_j)\), the switch by one and \(\log d/r\) by L. Summing over ordered slots with \(d\le Z\) gives
\[
 \mathcal U(Z)\ll L Z^s\sum_{r\ge1}\Big(\sum_{n\ge2}w(n)n^{-s}\Big)^r.
\]
This proves the upper exponent.

For the lower bound take a fixed finite alphabet E of positive-weight slots containing 2 and 3. For all large Z the switches equal one there. Define \(\beta_E\) by \(\sum_{n\in E} w(n)n^{-\beta_E}=1\), probabilities \(u_n=w(n)n^{-\beta_E}\) and \(\mu=\sum_{n\in E}u_n\log n\). Start from counts \(k_n=\lfloor Lu_n/\mu\rfloor\). The resulting \(\log d-L\) is bounded. We may adjust \(k_2,k_3\) by bounded integers to put it inside a fixed interval where \(W(e^x)\ge c_0>0\). Indeed \(\log 2/\log 3\) is irrational by unique factorization. The pigeonhole principle supplies a nonzero integer combination of the two logarithms of absolute size smaller than that interval's width, and a bounded multiple suffices. Counts remain nonnegative for large Z.

Each slot 2 or 3 costs a factor \(1/2\) in absolute signed-to-mass ratio, all others at most one. Thus \(3N_+\ge(1-2^{-k_2-k_3})\prod w(n)^{k_n}\). Put \(r=\sum k_n\), so \(\log d/r\to\mu>0\). The permuted words have total log weight, up to \(O_E(\log L)\),
\[
 r\sum_{n\in E}u_n\log(w(n)/u_n)= r\beta_E\mu
        =\beta_E L+O_E(1),
\]
by the multinomial formula and Stirling's estimate. This proves the lower exponent for E. Increasing E to the full positive alphabet gives \(\beta_E\uparrow\beta\) by monotone convergence, proving (1). The finite-alphabet upper bound follows by the same geometric sum.

## Fixed prime support after recombination

If J is any fixed finite set of primes excluding 5, restrict the two short tables to J-supported products, including every available slot there. This commutes with convolution and logarithmic differentiation. At \(\sigma=1/h\), the full restricted Euler inverse has bounded norm depending only on J because it is a finite polynomial in the prime variables. To control the removed tail use instead \(\sigma=C_J\log h/h\). At \(\sigma/2\) the full series on J has absolute norm at most \(O_J(\sigma^{-2|J|})\) by the local degree-two factors. Thus the removed tail at \(\sigma\) is bounded by
\[
 O_J(H^{-\sigma/2}\sigma^{-2|J|})=o(1)
\]
if \(C_J>4|J|+2\). The geometric inverse bounds the restricted short inverse by \(O_J(1)\), and one differentiation costs at most \(O_J(h^{2|J|+1})\) using \(\log n\le\log(2H)\) on the slots. Rankin's bound now gives
\[
 \sum_{\substack{n\le Z\\p\mid n\Rightarrow p\in J}}
       |\Delta(n)|\ll_J Z^{C_J\log h/h} h^{2|J|+1}=Z^{o(1)} .
\]
The exclusion of 5 removes the extra local inverse \((1-5^{1-s})^{-1}\), which cannot be estimated this way below one.

## Finite checks

[JointCheck.py](JointCheck.py) with its [output](JointCheck.json) compares the direct triangular recurrence for each row with extraction from (2) of Joint using rational switch weights and the completely additive \(\Omega\) in place of the logarithm. It includes all multiplicity vectors of one to five primes from \(\{131,139,151\}\) and all supported small cofactors through 12,000. There were 8,855 dyadic and 4,510 inert-correction comparisons with exact equality. This checks the algebra only.

A separate binary64 calculation uses the actual logarithm and a sampled smooth bump at \(Z=524288\). With \(H=2048\), the inert-correction absolute words divided by Z gave approximately \(28\,195\,355.29\), the recombined absolute products divided by Z gave \(48.776\), and the recombined signed sum divided by Z gave \(0.98769\). The ordered-word computation uses the formal logarithm of \(1-\sum_{n\ge2}(-1)^{v_5(n)}b_i(n)n^{-s}\) and reverses the sign of its logged coefficients. The numerical root for slots 2 and 3 is \(1.6055248\) and the root using slots only through 524,288 is \(2.3747299\). These are finite diagnostics with empirical cutoffs. No transfer error or asymptotic ratio is certified by them.
