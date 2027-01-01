# The size of decision trees for the hardest halfspaces at every error level

For any allowed error, the hardest linear classifier and the equal-weight vote require the same number of leaves up to absolute factors. In odd dimensions their ratio tends to one whenever the required size grows without bound.

## Setting

Let \(d\ge 1\) be an integer and \(X\) be uniform on \(\{0,1\}^d\). All targets are functions from this cube to \(\{0,1\}\). Write \(\mathcal H_d\) for the halfspaces
\[
 f(x)=\mathbf 1\left\{\sum_{i=1}^d w_i x_i\ge\theta\right\}
 \qquad(w_1,\ldots,w_d,\theta\in\mathbb R).
\]
All weights may vanish. Write \(\mathcal R_d\) for the targets which, after permuting and possibly complementing individual input bits, are nondecreasing in every bit and satisfy the following order condition. For every \(1\le i<j\le d\), with the other bits fixed arbitrarily,
\[
 f(x_i=1,x_j=0)\ \ge\ f(x_i=0,x_j=1)
\]
in the transformed coordinates. Call any such choice of transformed coordinates an admissible order, with queries made from first to last. Constants are included. For halfspaces one may flip the negative weights and sort by nonincreasing absolute weight, breaking ties arbitrarily.

For integers \(1\le m\le d\) and \(0\le k\le m+1\), set
\[
 H_{m,k}(x)=\mathbf 1\{x_1+\cdots+x_m\ge k\},
 \qquad V_m=H_{m,\lceil m/2\rceil}.
\]
These ignore any bits beyond the first \(m\). The cases \(k=0,m+1\) are the two constants.

A tree is a finite rooted full binary tree. An internal node asks one bit and branches on its two values, with no repeated bit on a path. A leaf returns a fixed bit. A single leaf is allowed. The root has depth zero and depth counts questions already answered. A tree's depth is its largest leaf depth. An ordered tree uses the next bit in the specified order at every internal node. Let \(a_j(g)\) count the internal nodes of a tree \(g\) at depth \(j\), for integers \(0\le j<d\). Its leaf count is \(L(g)=1+\sum_{j=0}^{d-1}a_j(g)\).

A randomized tree is a probability distribution on trees, sampled independently of \(X\), including point masses. For a randomized tree \(G\) define its profile against \(f\) by
\[
 P_f(G)=\big(\Pr[G(X)\ne f(X)],\ \mathbb E a_0(G),\ldots,\mathbb E a_{d-1}(G)\big),
\]
including both sources of randomness. Profile inequalities hold coordinatewise. Equivalently, the comparison of expected node counts compares all the tail probabilities \(\Pr[\tau_G>j]\) in the same direction, for \(0\le j<d\), where \(\tau_G\) counts the queries made by \(G\) on \(X\).

## Leaf counts and the uniform size law

For real \(0\le\varepsilon<1/2\), let \(T_\varepsilon(f)\) be the least leaf count of a deterministic tree with error at most \(\varepsilon\), and \(R_\varepsilon(f)\) the least expected leaf count of a randomized tree with error at most \(\varepsilon\). Write \(T(f)=T_0(f)\). Throughout, \(\mathcal C_d\) may be either \(\mathcal H_d\) or \(\mathcal R_d\). Put
\[
 M_\varepsilon(\mathcal C_d)=\max_{f\in\mathcal C_d}T_\varepsilon(f),\qquad
 W_\varepsilon(\mathcal C_d)=\max_{f\in\mathcal C_d}R_\varepsilon(f),\qquad
 M_\varepsilon(d)=M_\varepsilon(\mathcal H_d).
\]
All results below hold for every such dimension, error and class unless further restricted. Logarithms are base two. Empty sums are zero.

### (A) Zero error

Write \(\mathrm{Thr}_k=H_{d,k}\) for \(0\le k\le d+1\). For any coordinatewise nondecreasing target \(f\), let \(\mu_j\) be the fraction of inputs with exactly \(j\) ones labeled 1, for integers \(0\le j\le d\), and put \(\mu_{-1}=0,\ \mu_{d+1}=1\). Then
\[
 T(f)\le B(f):=\sum_{j=0}^{d+1}(\mu_j-\mu_{j-1})\binom{d+1}j,
\]
with equality exactly for the functions \(\mathrm{Thr}_k\), including constants.
The maximum over all nondecreasing targets and \(M_0(\mathcal C_d)\) both equal
\(\binom{d+1}{\lfloor(d+1)/2\rfloor}\).
Among nondecreasing targets the maximizers are precisely \(\mathrm{Thr}_{(d+1)/2}\) for odd \(d\), and \(\mathrm{Thr}_{d/2},\mathrm{Thr}_{d/2+1}\) for even \(d\). In \(\mathcal C_d\) the maximizers are exactly these functions with any subset of input bits complemented, including none.

### (B) Vote size and (C) worst halfspace size

Set \(m=\lfloor d/2\rfloor,\ t=\cos^2(\pi\varepsilon),\ n=\lfloor mt\rfloor\).
For integers \(j\ge0\) put \(c_j=\binom{2j}{j}\), \(u_j=c_j/4^j\). Define \(C_m(i)=\sum_{0\le j<i}u_j u_{m-j}\) for integers \(0\le i\le m+1\), and let \(p\) be the least such \(i\) with \(C_m(i)\ge 1-2\varepsilon\). Then \(C_m(m+1)=1,\ n+1\le p\le n+2\), and
\[
 \max\{1,c_{n-1}/2\}
 \ \le\ R_\varepsilon(V_d)\ \le\ T_\varepsilon(V_d)
 \ \le\ M_\varepsilon(\mathcal C_d)\ \le\ c_p\ \le\ c_{n+2},
\]
where the left endpoint is 1 if \(n=0\). In particular there are **absolute** constants \(0<a\le A<\infty\) such that
\[
 a\,\frac{2^{td}}{\sqrt{1+td}}
 \le R_\varepsilon(V_d)\le M_\varepsilon(\mathcal C_d)
 \le A\,\frac{2^{td}}{\sqrt{1+td}} .
\]
For fixed \(0<\varepsilon<1/2\) this gives \(T_\varepsilon(V_d)=\Theta_\varepsilon(2^{td}/\sqrt d)\), with constants depending only on \(\varepsilon\). Uniformly over the entire error range,
\[
 \log_2 M_\varepsilon(\mathcal C_d)=td-\tfrac12\log_2(1+td)+O(1).
\]
The remainder is absolute. Hence \(d^{-1}\log_2 M_\varepsilon(d)\to t\) uniformly even on \([0,1/2)\), and \(\log_2 T_\varepsilon(f)\le td+o(d)\) uniformly in both \(f\in\mathcal C_d\) and \(\varepsilon\).

Equivalently for the deterministic vote problem, put \(S_j=\sum_{i=1}^j X_i\) for integers \(0\le j\le d\). Among maps \(\tau\) from inputs to \(\{0,\ldots,d\}\) for which \(\{\tau=j\}\) depends only on the first \(j\) answers, one has
\[
 T_\varepsilon(V_d)=\min\{\mathbb E 2^\tau:\ \mathbb E\min(q,1-q)\le\varepsilon\},
 \qquad q=\Pr[V_d(X)=1\mid \tau,S_\tau].
\]

## Profile theorem

Fix any \(f\in\mathcal R_d\) and any admissible order for it.

1. **Exact criterion.** For every integer \(0\le k\le d+1\), put \(h=H_{d,k}\). The following conditions are equivalent.

   * For every randomized tree \(G\) there exists a randomized ordered tree \(F\) with \(P_f(F)\le P_h(G)\).
   * The labels of \(h\) are at least as balanced as those of \(f\), meaning
     \[
       \left|\Pr[h(X)=1]-1/2\right|
          \le \left|\Pr[f(X)=1]-1/2\right|.
     \]

   In particular, the transfer holds for \(h=V_d\) and every such \(f\) when \(d\) is odd.

2. **Order within a target.** For either parity, every deterministic tree can be replaced by a deterministic ordered tree with exactly the same internal node counts at each depth and no larger error against \(f\).

## Comparison to the vote at each error

Let \(b_d=1\) for odd \(d\) and \(b_d=2\) for even \(d\). Set \(B_*=b_d R_\varepsilon(V_d)\), and let \(j\ge0\) be the least integer with \(c_j\ge 2B_*\). Then
\[
 R_\varepsilon(V_d)\le W_\varepsilon(\mathcal C_d)\le B_*,
 \qquad M_\varepsilon(\mathcal C_d)\le
 \lceil B_*\rceil+\min(d-1,2j+6).
\]
Here \(2j=\log_2 B_*+\tfrac12\log_2(1+\log_2 B_*)+O(1)\) with absolute remainder. In particular for odd \(d\),
\[
 0\le M_\varepsilon(\mathcal C_d)-T_\varepsilon(V_d)
 \le \min(d-1,2j+6).
\]
The ratio \(M_\varepsilon(\mathcal C_d)/T_\varepsilon(V_d)\) tends to one along every sequence of odd dimensions and errors with \(td\to\infty\), equivalently \(T_\varepsilon(V_d)\to\infty\). This includes uniform convergence for \(0\le\varepsilon\le e\) for any fixed \(0\le e<1/2\).

In odd dimension put \(L=T_\varepsilon(V_d)\) and let \(i\ge0\) be the least integer with \(c_i\ge L\). Some optimal deterministic vote tree has depth at most
\[
 4i+2\lceil\log_2(2i+1)\rceil+2.
\]

For every \(f\in\mathcal R_d\), \(T_\varepsilon(f)\le\lceil R_\varepsilon(f)\rceil+d-1\), with equality for \(H_{d,d}\) at \(\varepsilon=2^{-d}(1-1/d)\).
For even \(d=2m\) the randomized factor 2 is optimal uniformly in dimension and error. At \(\varepsilon=(1-u_m)/2\),
\[
 R_\varepsilon(V_d)=1,\qquad R_\varepsilon(V_{d-1})=2-1/d.
\]

## Leading factor for votes away from the endpoints

There is a positive continuous convex function \(F:\mathbb R\to(0,\infty)\) satisfying \(F(z+1)=4F(z)\) for all real \(z\). It is affine with slope 2 on some interval of length at least \(1/4\). Write \(\{y\}=y-\lfloor y\rfloor\) for real \(y\). Uniformly for \(\varepsilon\) in any compact subset of \((0,1/2)\), as \(d\to\infty\),
\[
 T_\varepsilon(V_d)
 =\frac{c_n}{b_d}
 \left[F\left(\{mt\}+\tfrac14+\tfrac t2\right)+o(1)\right].
\]
The same formula holds for \(R_\varepsilon(V_d)\), and in odd dimensions for \(M_\varepsilon(\mathcal C_d)\) and \(W_\varepsilon(\mathcal C_d)\). Thus the continuous 1-periodic function \(4^{-z}F(z)\) governing the modulation is nonconstant.

One finite specification of \(F\) uses a positive integer \(K\). For each integer \(-2K\le i\le2K\), choose a distribution on ordered binary trees of depth at most \(4K+1\) on \(4K+1\) bits, with initial margin \(2i\). Each answer 1 increases the margin by one and each answer 0 decreases it by one. Count one unit of cost for each internal node, and reward \(4^{-l}\) at each internal node of depth \(2(K+l)\) with margin zero, for integers \(-K\le l\le K\). All other rewards are zero. Sum over all nodes regardless of reach probability. Multiply the sum of the expected costs over \(i\) by \(4^{-K}\), and do the same for the rewards. Let \(Q_K(z)\) be the minimum resulting cost when the resulting reward is at least \(K+z\), with value \(+\infty\) if infeasible. For every integer \(H\ge1\), for all sufficiently large \(K\) depending only on \(H\),
\[
 \sup_{|z|\le H}|Q_K(z)-F(z)|\le A_H 2^{-K}
\]
for a finite constant \(A_H>0\) depending only on \(H\).

For every fixed \(0<\varepsilon<1/2\) the comparison of votes on \(2m\) bits, one ignoring the last bit, satisfies
\[
 \liminf_{m\to\infty}
 \frac{T_\varepsilon(V_{2m-1})}{T_\varepsilon(V_{2m})}\ge \frac{2}{1+3t},
 \qquad
 \lim_{h\to\infty}\left(\prod_{m=1}^h
 \frac{T_\varepsilon(V_{2m-1})}{T_\varepsilon(V_{2m})}\right)^{1/h}=2^{1-2t},
\]
also with \(R_\varepsilon\) throughout. Here \(h\) ranges over positive integers. In particular the vote ignoring one bit is strictly harder for all sufficiently large even dimensions if \(t<1/3\), and for infinitely many if \(\varepsilon>1/4\).

## Exact depth law for both parities

For an integer \(0\le r\le d\), let \(D_r(f)\) denote the minimum error of a deterministic tree of depth at most \(r\). For \(f\in\mathcal R_d\) it equals the error of reading the first \(r\) bits in any admissible order and returning the more likely target value given those answers, with ties returned as 1.

For \(r=d\) the worst error is zero. For \(0\le r<d\), let \(s\) be the largest odd integer at most \(d-r\), set \(a=r+s\), and let \(Z\) have the binomial distribution with \(s\) trials of success probability \(1/2\). For each integer \(0\le j\le r\), put \(p_j=\Pr[Z\ge\lceil a/2\rceil-j]\). Then
\[
 \max_{f\in\mathcal C_d} D_r(f)
 = D_r(V_a)
 = 2^{-r}\sum_{j=0}^r\binom rj\min(p_j,1-p_j).
\]
In particular the extremizer displayed here ignores one bit whenever \(d-r\) is even.

## Open questions

For odd \(d\), does \(M_\varepsilon(\mathcal C_d)=T_\varepsilon(V_d)\) always hold?
For even \(d\), we conjecture
\[
 W_\varepsilon(\mathcal C_d)=\max\{R_\varepsilon(V_d),R_\varepsilon(V_{d-1})\}.
\]
The analogous equality for \(M_\varepsilon\) and \(T_\varepsilon\) is also open here. These questions are separate from the proved bounds.
