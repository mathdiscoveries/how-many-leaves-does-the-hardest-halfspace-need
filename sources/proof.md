# Proof

On \(d\ge1\) independent fair bits, trees query one unread bit per split. Use \(T_\varepsilon,R_\varepsilon\) for the minimum deterministic and randomized expected leaf counts, respectively, at error at most \(0\le\varepsilon<1/2\). Randomization mixes deterministic trees independently of the input. The profile \(P_f\) consists of error against \(f\) followed by expected numbers of splits at depths \(0,\ldots,d-1\). The classes \(\mathcal C_d\) under consideration are the halfspaces \(\mathcal H_d\) and the ordered class \(\mathcal R_d\), with worst leaf counts denoted by \(M_\varepsilon,W_\varepsilon\), respectively for deterministic and randomized trees. Write \(H_{a,k}\) for the indicator of at least \(k\) ones among the first \(a\) bits, \(\mathrm{Thr}_k=H_{d,k}\), and \(V_a=H_{a,\lceil a/2\rceil}\).

Up to input flips and permutations, \(\mathcal R_d\) consists of coordinatewise nondecreasing functions for which moving a 1 from a later bit to an earlier zero bit cannot decrease the value. These transformations preserve the uniform measure and transport trees without changing node counts. Flipping the negative coefficients of a halfspace adds a constant to the linear form and makes its coefficients nonnegative. Sorting these coefficients gives the order condition. Thus \(\mathcal H_d\subseteq\mathcal R_d\). We work with \(f\) in transformed coordinates, where fixing any bits preserves both monotonicity and the induced order on the others. The comparator \(h\) is evaluated in its own original coordinates, as the comparison concerns two separate error probabilities.

## Zero error and the equality cases

First suppose \(f\) is nondecreasing, with no order assumption. Choose a uniformly random permutation of the bits, reading in this order until the current restriction is constant. In the complete tree for the permutation, a prefix of length less than \(d\) is internal in the pruned tree precisely when its restriction is nonconstant. Indeed all its ancestors must then be nonconstant too. The indicator is \(f(\mathrm{top})-f(\mathrm{bottom})\) on the corresponding face by monotonicity. Thus the expected number of leaves is one plus a linear functional of \(f\), invariant under coordinate permutations. It has the same value on the average of all coordinate permutations of \(f\).

That average has value \(\mu_j\), the positive fraction on the layer of weight \(j\), at each point of that layer. Set \(\mu_{-1}=0,\ \mu_{d+1}=1\). The means are nondecreasing by following the chain obtained by turning on bits in a uniformly random order. Hence this average is the convex combination of \(\mathrm{Thr}_k\) with weights \(\mu_k-\mu_{k-1}\). On a nonconstant threshold every first question gives the thresholds with parameters \(k,k-1\) on one fewer bit. Starting with one leaf for either constant, Pascal's identity gives \(\binom{d+1}k\) leaves for every pruned order and also for the optimal exact tree, by induction starting at zero bits. Consequently the expected size is \(B(f)=\sum_{k=0}^{d+1}(\mu_k-\mu_{k-1})\binom{d+1}k\), and \(T(f)\le B(f)\) with equality for thresholds.

If \(f\) is not a threshold it varies within a layer. Any two members of a layer are connected by exchanging one present and one absent coordinate at a time. On some such edge of the layer the values differ. Fix the other \(d-2\) coordinates at their common values. Monotonicity forces the resulting two-bit function to be a dictator. Choose an order reading those fixed coordinates first and the irrelevant bit of this face next. The face is reached, and the prescribed order uses four leaves on it. A local replacement asking just the relevant bit uses two. Thus at least one order has size strictly above the optimum, proving strictness in the average. Maximizing the binomial coefficients in \(B\) and using strictness gives exactly the central thresholds stated in (A). Transport by input flips and permutations proves the classification in both classes, since every transformed central threshold is a halfspace.

## Profile comparison

Every fixed node at depth \(j\) is reached with probability \(2^{-j}\), since its path prescribes values for \(j\) distinct bits. Hence \(\Pr[\tau_G>j]=2^{-j}\mathbb E a_j(G)\) by summing over internal nodes at that depth and averaging over the tree. For necessity in the criterion, take \(G\) to be a single leaf optimally labeled for \(h\). A matching \(F\) must almost surely have no internal nodes, so the best constant error for \(f\) must be at most that for \(h\). The best constant error for a target with positive-input fraction \(p\) is \(1/2-|p-1/2|\), proving necessity.

We will charge an arbitrary nonnegative price for each internal node, depending on its depth. The main issue is to construct a concave upper bound for the optimum as a function of the number of positive inputs, with equality at every equal-weight threshold. Stopping may become preferable between two successive threshold sizes. To handle those changes we prove a product inequality for two shadows of set families. It gives a supporting line at each threshold size even when the child cost has a corner at an arbitrary integer. For fixed depth a second list of threshold sizes will also account for ties.

## 1. Exchanging questions in deterministic trees

Induct on the number of available bits, allowing zero. A leaf needs no change. Suppose the first available bit is \(i\). If the root asks \(i\), apply induction to its two children. Otherwise let the root ask \(j\). By induction on each restriction, each nonleaf child can be made to ask \(i\) first. We show how to put \(i\) at the root. Once this is done, a fresh use of induction on the children finishes the ordering. Every operation preserves the counts at each depth.

If both children split, interchange the first two questions, routing to the original four subtrees according to the values of \(i,j\). If neither splits, we may choose optimal labels. These can be taken nondecreasing as a function of \(x_j\) by monotonicity. A constant prediction works unchanged. For prediction \(x_j\), replacing it by \(x_i\) does at least as well, by comparing the two equally likely mixed assignments and using \(f_{10}\ge f_{01}\), where the subscripts give \(i,j\) in that order.

Suppose exactly one child splits. By simultaneously complementing all available inputs and the target and outputs if necessary, we may take the leaf child to have label 1. This dual transformation preserves monotonicity, order and errors. We can arrange that the leaf is at \(x_j=1\). Indeed, if the predicting subtree \(g\) was at \(x_j=1\), its improvement over always predicting 1 is the conditional mean of
\(\mathbf 1\{g=0\}(1-2f)\). Moving it unchanged to \(x_j=0\) can only increase this mean, since \(g\) does not use \(j\) and \(f\) is nondecreasing in \(j\).

Now exchange \(i,j\) throughout the two questions, keeping the tree in place. On \(00\) and \(11\) the predictions are unchanged. On the two mixed assignments the old predictions for \(10,01\) were \(b,1\), with \(b\) determined by the remaining bits. They are now \(1,b\). This cannot increase total error because \(f_{10}\ge f_{01}\). Undo any dual transformation. This proves the order assertion.

## 2. The cube estimate

For an integer \(N\ge0\) identify cube vertices with subsets of \(\{1,\ldots,N\}\). Write \(N[A]\) for the closed distance-one neighborhood of a family \(A\), including \(A\) itself, where distance counts bits that differ. Order subsets by increasing size, then lexicographically within a size, with the set containing the least differing element first.

We use [Harper's vertex-isoperimetric theorem](https://arxiv.org/abs/1806.11061) in the form that the initial segment of any given cardinality minimizes \(|N[A]|\). We include the compression proof to specify the exact version needed.

The neighborhood of an initial segment is initial. Indeed, in the next layer, a set contains a member of the last occupied layer of the segment exactly when its lexicographically first subset of that size belongs to the segment. This subset is obtained by deleting the largest element, an order-preserving operation in the weak sense. Every layer up to the last occupied layer is covered, and the empty family is immediate.

Induct on \(N\), the cases \(N=0,1\) being immediate. In the two sections at a coordinate, replace each section by an initial segment of equal size in the remaining coordinates. In either section the old neighborhood is the union of that section's own neighborhood and the opposite section. After replacement these two sets are nested initial segments, and neither size increased by induction. Thus the total neighborhood does not grow. Repeat any replacement that changes the family. The sum of the positions of the members in the full order strictly decreases, since the order on a section is the induced order.

At termination any missing earlier set and present later set must be complements, since otherwise they share some coordinate value. They must be consecutive, since an intermediate set, whether present or absent, would give another inversion with one of them. There can be only one inversion, since every earlier position before the missing set must be present and every later position after its complement must be absent. Complementation reverses the order, so such an inversion is a swap of the central two positions. For \(N=2k+1\), \(k\ge1\), it removes one \(k\)-set from all layers through \(k\) and adds a \((k+1)\)-set. Every \((k+1)\)-set still has a present \(k\)-subset and all layers through \(k\) remain covered. For \(N=2k\), \(k\ge1\), the original middle layer portion was all \(k\)-sets containing 1. All layers through \(k\) remain covered by the lower layers. For \(k\ge2\) each \((k+1)\)-set containing 1 had at least two such \(k\)-subsets, so it remains covered. For \(k=1\) the swap just permutes the coordinates. Thus even the exceptional swap cannot improve on the initial segment. This proves the cube estimate.

## 3. The possible sizes of two restrictions

For integers \(n\ge0\) and \(0\le i\le n+1\) put
\[
 P_i^{(n)}=\sum_{0\le j<i}\binom nj ,
\]
where an empty sum is zero. These primary counts are the sizes of threshold families with fewer than \(i\) zeros. For \(n\ge1\) the auxiliary counts are
\[
 Q_i^{(n)}=2P_i^{(n-1)}\quad(0\le i\le n).
\]
Both lists include 0 and \(2^n\). They interlace since \(P_i^{(n)}\) is the midpoint of \(Q_{i-1}^{(n)},Q_i^{(n)}\) for \(1\le i\le n\). They are symmetric under reflection about \(2^{n-1}\), which is a primary count for odd \(n\) and an auxiliary count for even \(n\ge2\).

Fix \(n\ge2\) remaining bits. Abbreviate \(P_i=P_i^{(n)}, Q_i=Q_i^{(n)}\), and put
\[
 t_i=P_i^{(n-1)}\ (0\le i\le n),\qquad
 z_i=Q_i^{(n-1)}\ (0\le i\le n-1).
\]
Repeat endpoints by setting \(z_{-1}=z_0=0,\ z_n=z_{n-1}=2^{n-1}\) and \(t_{-1}=t_0,\ t_{n+1}=t_n\). In particular \(t_i=(z_{i-1}+z_i)/2\) for \(0\le i\le n\).

Define a pair \((a(v),b(v))\) for \(0\le v\le 2^n\) by linear interpolation of the following data on the combined grid,
\[
 P_i\longmapsto(t_{i-1},t_i)\quad(0\le i\le n+1),
 \qquad Q_i\longmapsto(z_{i-1},z_i)\quad(0\le i\le n).
 \tag{1}
\]
The endpoint prescriptions agree. Both components are nondecreasing and their sum is \(v\).

**Split bound.** If an ordered monotone target on these \(n\) bits has \(v\) positive inputs, and the numbers of positives after querying its first bit are \(x\) for answer 0 and \(y\) for answer 1, then
\[
 x\le a(v)\le b(v)\le y.
 \tag{2}
\]

Indeed, let \(A\) be the positive family for answer 0. The positive family for answer 1 contains its closed neighborhood in the remaining \(N=n-1\) bits. A change from 0 to 1 in a remaining bit follows by monotonicity, and a change from 1 to 0 follows by shifting that 1 to the queried bit. Thus \(y\ge |N[A]|\).

We check the lower boundary for \(y\) at any given \(x\). At \(x=0\) the pair \((0,0)\) suffices. At \(x=t_k\), \(1\le k\le N\), the initial segment consists of all layers below \(k\), with neighborhood size \(t_{k+1}\). At the full size the neighborhood is full. Between \(t_k\) and \(t_{k+1}\), \(1\le k\le N\), the segment adds \(k\)-sets, first those containing 1 and then those avoiding 1. The size after the first group is \(z_k\), by Pascal's identity. The neighborhood covers all layers through \(k\), plus the \((k+1)\)-sets containing at least one added set. At the end of the first group the neighborhood size is \(z_{k+1}\), with the endpoint convention above.

During the first group at least the fraction of that group already added is covered in the corresponding group of \((k+1)\)-sets containing 1. This follows by drawing a uniform such larger set and deleting a uniform element other than 1, giving a uniform smaller set in the group. During the second group the same bound holds among sets avoiding 1, by uniform deletion. A group with empty upper layer contributes zero, and empty groups can be skipped. Thus the neighborhood size is at least the linear interpolation through
\[
 (t_k,t_{k+1}),\quad (z_k,z_{k+1}),\quad(t_{k+1},t_{k+2}).
\]
Harper's estimate gives these lower bounds for every family. The listed pairs and the endpoints lie on (1), and \(x\) is an integer so no input size falls strictly between 0 and \(t_1=1\). Consequently some point of (1) has first component \(x\) and second component at most \(y\). Its parameter is at most \(x+y=v\). Monotonicity of \(a\) proves (2).

## 4. A shadow inequality

In a ground set of size \(N\ge2\), fix a layer \(1\le k<N\) of size \(C=\binom Nk\). Write \(\partial^+ A\) for the family of \((k+1)\)-sets containing a member of a family \(A\) of \(k\)-sets. Write \(\partial^- B\) for the family of \((k-1)\)-sets contained in members of a family \(B\) of \(k\)-sets. We claim
\[
 |A|+|B|\le C
 \quad\Longrightarrow\quad
 |\partial^+ A|\,|\partial^- B|\ \ge\ |A|\,|B|.
 \tag{3}
\]

By Section 2, at fixed size the upper shadow is minimized by a lexicographic initial segment. Apply the cube estimate after adjoining all sets of sizes below \(k\), so that the neighborhood consists of all sets through size \(k\) and the upper shadow. Taking complements gives the lower shadow minimum at a final segment. Thus we may replace the two families by these segments, which are disjoint.

Group the ordered pairs \((S,T)\in A\times B\) by their intersection \(I\) and union \(J\). In one nonempty group, write \(|J\setminus I|=2h\), with \(h\ge1\) by disjointness. The possible \(S\setminus I\) form a family of \(h\)-sets in this \(2h\)-set, with \(T\setminus I\) their respective complements. It has no complementary pair, since swapping \(S,T\) is impossible. Its size is therefore at most \(\binom{2h-1}{h-1}\).

Such a family has upper shadow at least its own size. Indeed, its initial segment of the same size lies among sets containing the first element. Removing that element, the layers of sizes \(h-1,h\) on the other \(2h-1\) elements have equal sizes. Uniform deletion from a uniform \(h\)-set gives a uniform \((h-1)\)-set, proving the shadow bound there and hence for the original family.

Each member \(U\) of the group's upper shadow gives the ordered pair
\[
 (I\cup U,\ I\cup((J\setminus I)\setminus U))
 \ \in\ \partial^+ A\times\partial^- B.
\]
Indeed, it moves one element from \(T\setminus S\) to \(S\), removing it from \(T\). These pairs are distinct within the group, and recover \(I,J\) by intersection and union. Summing over groups proves (3), including the trivial empty cases.

## 5. Supporting lines for arbitrary concave costs

Use \(n\ge2,\ N=n-1\) and the notation of Section 3. Call a pair of integers \(x,y\) feasible if they are the restriction counts there for some ordered monotone target. Let \(G\) be concave on \([0,2^N]\). For each primary point \(P_i\), put \(a=t_{i-1}, b=t_i\), so \(P_i=a+b\). We will show there exists a real \(\lambda\), independent of the feasible pair, such that
\[
 G(x)+G(y)\le G(a)+G(b)+\lambda(x+y-a-b).
 \tag{4}
\]

Only integer arguments of \(G\) matter. On these it is a sum of an affine function and nonnegative multiples of \(G_z(u)=\min(u,z)\) for integers \(0<z<2^N\). The coefficients are the decreases of successive unit slopes, and the affine term uses the last slope and the value at zero. Affine functions give equality with their own slope, so it suffices to treat a single \(G_z\). For \(z\le a\) use slope 0, and for \(z\ge b\) use slope 1.

In the remaining case \(a<z<b\), we have \(k=i-1\) with \(1\le k<N\), as the extreme layer sizes are 1. Write \(C=b-a=\binom Nk\), \(m=z-a\), and let \(\delta>0\) be the minimum of \(|\partial^+ A|/|A|\) over families of \(1\) through \(m\) members of the \(k\)-layer. By (3),
\[
 |\partial^- B|\ge |B|/\delta
 \quad\text{whenever } |B|\le C-m.
 \tag{5}
\]

Consider the initial segment of size \(x\) in the \(N\)-cube. Its closed neighborhood has size at most \(y\) by Sections 2 and 3.

* If \(x>a\), the segment contains all layers below \(k\) and at least \(u=\min(x-a,m)\) sets of size \(k\). Hence \(y\ge b+\delta u\). With \(G=G_z\) the left side of (4) exceeds \(G_z(a)+G_z(b)\) by \(u\), and \(x+y-a-b\ge(1+\delta)u\).
* If \(x\le a\) and \(y\ge b\), the difference on the left relative to the reference value is \(x-a\), which is at most \(\lambda(x+y-a-b)\) for any \(0\le\lambda\le1\).
* If \(x\le a\) and \(y<b\), put \(w=a-x,\ v=b-y\). Then
  \[
   w\ge \min(v,C-m)/\delta.
  \]
  Indeed if \(w\ge\binom N{k-1}\), this follows by (5) applied to any family of \(\min(v,C-m)\) sets. Otherwise the segment contains all layers below \(k-1\) and a nonempty portion of layer \(k-1\), so the neighborhood covers all layers below \(k\) (also for \(k=1\)). At least \(v\) sets of layer \(k\) are absent from it. Their lower shadow lies among the \(w\) missing \((k-1)\)-sets. Apply (5) to a subfamily of size \(\min(v,C-m)\). Thus the loss from the reference value is
  \[
   w+v-\min(v,C-m)\ \ge\ (w+v)/(1+\delta),
  \]
  since \(\delta w\ge\min(v,C-m)\) and \(v\ge\min(v,C-m)\).

These cases prove (4) with slope \(1/(1+\delta)\) for this hinge. Adding the lines proves the assertion for \(G\).

## 6. From prices to simultaneous transfer

Fix arbitrary real prices \(c_0,\ldots,c_{d-1}\ge0\). On a restriction with \(n\) bits free, minimize the **number of erroneous inputs** plus the sum of internal node prices over ordered trees, using \(c_{d-n+j}\) at local depth \(j\). At a target of size \(v\) (number of positive inputs), stopping costs \(S_n(v)=\min(v,2^n-v)\). Splitting costs \(c_{d-n}\) plus the two child optima. The smaller of the two costs is the optimum when \(n>0\).

We will bound the optimum from above by a symmetric concave function \(G_n(v)\) on \([0,2^n]\), with equality at every threshold having fewer than \(i\) zeros, of size \(P_i^{(n)}\). Symmetry means invariance under \(v\mapsto 2^n-v\). At \(n=0\) use zero, and at \(n=1\) interpolate linearly through values \(0,\min(1,c_{d-1}),0\) at \(0,1,2\). These give the assertions directly.

For \(n\ge2\) use (4) with \(G=G_{n-1}\). Take \(U\) to be the pointwise minimum of the resulting lines in \(x+y\), one per primary point, and their reflections about the interval midpoint. The reflected lines are valid too, by symmetry of \(G\) and feasibility of \((2^N-y,2^N-x)\) via duality. Thus \(U\) is symmetric, concave, and bounds \(G(x)+G(y)\) from above at every feasible pair. The threshold with fewer than \(i\) zeros has child sizes \(a,b\) from (4), with the endpoint convention for constants. Consequently \(U(P_i)=G(a)+G(b)\), by feasibility and the line through this value. Set
\[
 G_n(v)=\min\{S_n(v),\ c_{d-n}+U(v)\}.
\]
This is symmetric and concave, since the hypograph of a minimum is the intersection of the hypographs. Induction bounds the true optimum by \(G_n\), and gives equality on the indicated thresholds since both children there are thresholds. This completes the construction.

At \(n=d\) the optimum for \(f\) is therefore at most that for any threshold whose size is at least as close to the midpoint. Indeed, that size is a convex combination of the size of the target and its reflection, so concavity and symmetry give the comparison, with exactness at the threshold. For odd \(d\), the symmetric concave bound is maximized at the midpoint, the size of \(V_d\), where it too is exact. The comparators are symmetric in all bits, so Section 1 allows unrestricted trees for them.

To see why one randomized ordered tree suffices for all profile coordinates, let \(K\) be the convex hull of the finitely many profiles of deterministic ordered trees against \(f\), plus the closed nonnegative orthant. It is convex and closed, since the hull is compact. For \(p=P_h(G)\) in the statement, every nonnegative linear functional takes a value on some point of \(K\) at most its value at \(p\). For a positive error coefficient rescale to make it \(2^d\), then use the preceding price comparison and average over the comparator tree. For a zero error coefficient use a single leaf.

If \(p\notin K\), let \(q\in K\) minimize Euclidean distance to \(p\), which exists by closedness and restriction to a sufficiently large closed ball. Differentiating along segments from \(q\) gives \((q-p)\cdot(u-q)\ge0\) for all \(u\in K\). Taking positive coordinate rays shows \(q-p\) is nonnegative coordinatewise. Yet this functional is strictly larger throughout \(K\) than at \(p\), a contradiction. Thus \(p\in K\), giving the required mixture.

## 7. Rounding a randomized leaf budget

All optima exist by finiteness for deterministic trees and compactness of the probability simplex for randomized trees. For \(u\in\mathcal R_d\), fix any integer depth cap \(1\le h\le d\) under which the error requirement is feasible. Write \(R^{(h)}\) for the minimum expected leaves under this cap, so \(R^{(d)}=R_\varepsilon(u)\). Take an optimal mixture for \(R^{(h)}\). By Section 1 use a single admissible order and label every leaf optimally. View each tree as a set of internal nodes in the full ordered tree of depth \(h\). Such sets are exactly those closed under taking ancestors, including the empty set.

For a node \(v\) of the full tree let \(e(v)\) be the minimum probability of reaching \(v\) and misclassifying there with a constant prediction. For a potential internal node define
\[
 g(v)=e(v)-e(v0)-e(v1)\ge0,
\]
where \(v0,v1\) are its children. Nonnegativity follows by retaining the same label. The error of a tree with internal set \(A\) is \(e(\mathrm{root})-\sum_{v\in A}g(v)\) by telescoping. Its size is \(1+|A|\).

Let \(\pi_v\) be each node's probability of being internal in the mixture. These probabilities decrease weakly along paths. Choosing a single uniform \(t\in(0,1)\) and taking all nodes with \(\pi_v\ge t\) therefore gives a mixture on a finite chain of nested sets with the same expected size and error. We can retain at most two sets while preserving optimality. Indeed, if more than two have positive probabilities, perturb those probabilities along a nonzero vector keeping their sum and expected error fixed. Both signs are feasible for small perturbations, so the expected size is constant along this line by optimality. Move until a probability vanishes and repeat.

One set alone suffices for the claimed bound if the mixture is deterministic. Otherwise denote its sets by \(A\subsetneq B\), with weight \(\beta\in(0,1)\) on \(B\). List the \(l=|B\setminus A|\) extra nodes in preorder of the full tree, retaining only these nodes. In preorder visit a node before its descendants, finishing its 0-subtree before its 1-subtree. Put \(k=\lceil\beta l\rceil\). Among cyclic blocks of \(k\) consecutive entries some block has total gain at least
\[
 (k/l)\sum_{v\in B\setminus A}g(v)
 \ \ge\ \beta\sum_{v\in B\setminus A}g(v)
\]
by averaging. Add this block to \(A\), together with any missing ancestors of its first entry. The result is ancestor closed. For a nonwrapping portion, any required ancestor in the list preceding the portion must also be an ancestor of the first entry of that portion, by contiguity of subtrees. A wrapped portion starting at the beginning of the list already has all its required ancestors in the portion or \(A\). The first entry has at most \(h-1\) ancestors. Thus the error is at most that of the mixture and the leaf count at most
\[
 1+|A|+k+h-1=\lceil R^{(h)}\rceil+h-1.
\]

To see equality in the rounding bound, consider \(H_{d,d}\) at \(\varepsilon=2^{-d}(1-1/d)\). An error below \(2^{-d}\) requires exact computation for a deterministic tree. Its path for the all-ones input must read all \(d\) bits, forcing at least \(d+1\) leaves. Stopping at the first zero attains this. Using that exact tree with probability \(1/d\) and a constant zero otherwise achieves the specified error with two expected leaves. A mixture of expected size one is impossible because the best constant errs with probability \(2^{-d}\). Thus the ceiling of the randomized optimum is two.

## 8. Vote gains and the location of the required level

Throughout the size argument write \(c_j=\binom{2j}{j},\ u_j=4^{-j}c_j\) for integers \(j\ge0\), \(m=\lfloor d/2\rfloor\), and \(C_m(i)=\sum_{j=0}^{i-1}u_j u_{m-j}\) for \(0\le i\le m+1\). Put \(t=\cos^2(\pi\varepsilon)\), \(n=\lfloor mt\rfloor\), and let \(p\) denote the first index with \(C_m(p)\ge1-2\varepsilon\).

On a vote, any deterministic tree can use the natural order by Section 1. Such trees correspond, up to labels, to the stopping times in (B), since deciding to stop at depth \(j\) uses only the prefix. Given a reached prefix, the unread bits remain independent fair bits. The conditional probability of a positive vote depends only on the prefix length and number of ones, so the optimal error is \(\mathbb E\min(q,1-q)\) with \(q\) as stated. Each leaf at depth \(j\) contributes \(2^{-j}2^j=1\) to \(\mathbb E2^\tau\). This proves the stopping formula.

Use **advantage** \(1-2\,\mathrm{error}\), so a split adds twice its gain from Section 7. With \(l\) bits read and \(s\) ones, define the margin \(2s-l\) in odd dimension and \(2s-l+1\) in even dimension. The vote is positive when this margin plus the remaining signed sum is positive, with no possible tie. By symmetry of that sum the sign of a nonzero margin gives an optimal constant prediction, and at zero either label works. Unless the margin is zero, the two child margins have the same weak sign, so a split adds nothing. At zero there are \(2h+1\) remaining bits for some integer \(h\ge0\), and querying one gives conditional advantage \(u_h\) by the probability that the other \(2h\) bits tie. Multiply by the reach probability to get the unconditional contribution.

With \(m=\lfloor d/2\rfloor\), the following table lists all positive contributions. Level \(j\) means the indicated depth and number of ones, and capacity counts all such prefixes in the complete tree.

| Dimension | Level | Depth | Ones | Capacity | Advantage per split |
|---|---|---|---|---|---|
| \(2m+1\) | \(0\le j\le m\) | \(2j\) | \(j\) | \(c_j\) | \(4^{-j}u_{m-j}\) |
| \(2m\) | \(1\le j\le m\) | \(2j-1\) | \(j-1\) | \(c_j/2\) | \(2\cdot4^{-j}u_{m-j}\) |

In even dimension the optimal constant already has advantage \(u_m\), counted as a free level 0. In odd dimension its advantage is zero. Each full level therefore contributes \(u_j u_{m-j}\), and the complete tree gives \(C_m(m+1)=1\). Within either row the next per-split contribution is at most half the previous one since \(u_h/u_{h-1}=(2h-1)/(2h)\) for \(h\ge1\).

### A discrete quantile estimate

Let \(A(v)=(2/\pi)\arcsin\sqrt v\) for \(0\le v\le1\). We claim for \(1\le i\le m\) that
\[
 A((i-1)/m)< C_m(i)< A(i/m). \tag{6}
\]
We record the elementary central binomial estimates used here and later. For \(h\ge1\),
\[
 \frac{1}{\sqrt{\pi(h+1/2)}}< u_h < \frac{1}{\sqrt{\pi h}},
 \qquad u_h=\frac{1}{\sqrt{\pi h}}\big(1-1/(8h)+O(h^{-2})\big),
 \tag{7}
\]
with absolute constants. Indeed the integrals of \(\sin^r x\) on \([0,\pi/2]\) decrease strictly with integer \(r\). At \(r=2h-1,2h,2h+1\) they are \(1/(2hu_h),\pi u_h/2,1/((2h+1)u_h)\) by integration by parts. For \(v_h=\sqrt{\pi h}\,u_h\) these bounds give \(v_h\to1\), and \(\log_e(v_{h+1}/v_h)=1/(8h^2)+O(h^{-3})\) by expanding \(\log_e(1+1/(2h))-\tfrac12\log_e(1+1/h)\). Summation to infinity and exponentiation give (7).

For integers \(r\ge i\ge1\),
\[
 C_r(i)-C_{r+1}(i)=\frac{i u_i u_{r+1-i}}{r+1}.
 \tag{8}
\]
Both sides vanish at \(i=0\), and the increment from \(i\) to \(i+1\) is \(u_i u_{r-i}/(2(r+1-i))\) on both sides by the ratio formula. By (7) the right side of (8) is strictly less than the value at \(x=r+1\) of
\[
 H_i(x)=\frac{\sqrt i}{\pi x\sqrt{x-i}}=-\frac{d}{dx}A(i/x),\qquad x>i .
\]
This function decreases, so the integral from \(r\) to \(r+1\) is larger still, including the integrable endpoint at \(r=i\). Sum from \(r=m\) to infinity. Both tails vanish for fixed \(i\), giving the upper bound in (6). The lower follows by symmetry \(C_m(m+1-i)=1-C_m(i)\) and \(A(1-v)=1-A(v)\).

Now \(A(t)=1-2\varepsilon\). Minimality of \(p\) and (6) give \(p>mt\) and \(p-2<mt\), using \(t\le1\) for the first inequality if \(p=m+1\) and \(t>0\) for the second if \(p=1\). This includes \(m=0\). Thus \(n+1\le p\le n+2\).

### Lower bound

The required advantage strictly exceeds \(C_m(p-1)\). For \(n\ge2\), any mixture with expected split count at most the sum of the paid capacities through level \(p-2\) could achieve at most \(C_m(p-1)\). Indeed expected counts of useful splits obey each capacity, and filling earlier capacities first maximizes their weighted sum even if all ancestor constraints are dropped. The last of these capacities is at least \(c_{n-1}/2\). This proves the lower bound even for \(R_\varepsilon\), with the trivial one-leaf bound covering \(n\le1\).

## 9. Worst error at a fixed depth

Section 1 and extension to a complete tree prove the first assertion about \(D_r\), since optimal labels minimize conditional errors separately. Reading all bits is exact. Fix \(r<d\), write \(n_0=d-r\), and work with error counts. At a node with \(n\ge n_0\) free bits we will read \(n-n_0\) further bits. There are two choices of grid, kept throughout the recursion.

* For odd \(n_0\) use \(P_i^{(n)}\), with representative targets having fewer than \(i\) zeros on all \(n\) bits.
* For even \(n_0\) use \(Q_i^{(n)}\), with representatives having fewer than \(i\) zeros on the first \(n-1\) bits and ignoring the last bit.

At each \(n\), linearly interpolate the representatives' error counts on the chosen grid to obtain \(F_n\). We show it is symmetric, concave and bounds from above the error count of every ordered monotone target at its size. At \(n=n_0\) this follows because \(S_{n_0}\) has its corner on the chosen grid.

For the induction use \(n>n_0\) and Section 3 notation. Write \(G=F_{n-1}\). The restriction pair \((x,y)\) gives error count at most \(G(x)+G(y)\). At each chosen grid point its representative has the child representatives in (1), including constants. The error counts thus add exactly there. Symmetry follows from reflection, or by input and output duality.

For the primary grid, let \((a_*(v),b_*(v))\) interpolate only the primary pairs of (1). We have \(x\le a_*(v)\le b_*(v)\le y\). In fact the argument of Section 3 works with the whole \(k\)-layer as one group, by uniform deletion from \((k+1)\)-sets, giving the chord from \((t_k,t_{k+1})\) to \((t_{k+1},t_{k+2})\) as a lower bound for neighborhood size at fixed first coordinate. The last layer has no upper layer and the neighborhood is already full. At \(x=0\) use the origin as before. Since \(G\) is affine between consecutive \(t\)'s, on each primary interval
\[
 F_n(v)=G(a_*(v))+G(b_*(v)).
\]
This dominates \(G(x)+G(y)\) by concavity, since the inner pair is a pair of complementary convex combinations of \(x,y\). The slope from \(P_i\) to \(P_{i+1}\) is the chord slope of \(G\) on \([t_{i-1},t_{i+1}]\), by subtracting the sums at both ends. Both endpoints move weakly right as \(i\) increases, so the slopes are nonincreasing by concavity.

For the auxiliary grid use (2) itself. In (1) the primary pairs are the exact midpoints of consecutive auxiliary pairs, and their parameters are also midpoints. Thus \((a(v),b(v))\) interpolates the auxiliary pairs alone. Since \(G\) is affine between consecutive \(z\)'s,
\[
 F_n(v)=G(a(v))+G(b(v))\ge G(x)+G(y)
\]
by the same concavity argument. The slope from \(Q_i\) to \(Q_{i+1}\) is the chord slope of \(G\) on \([z_{i-1},z_{i+1}]\), again nonincreasing. Here \(n\ge3\), so the chord intervals have positive length even at the ends. This proves the induction.

At \(n=d\), the maximum of \(F_d\) occurs at the center. By symmetry and linear interpolation either the central grid point or both endpoints of the central grid interval attain it. The representative \(V_a\) in the statement is exactly such a target, since \(a=d\) for the primary grid and \(a=d-1\) for the auxiliary grid, and the two central thresholds in an even number of active bits are dual. This representative is a halfspace. Given \(j\) ones among the \(r\) inspected bits, its conditional probability of returning 1 is \(p_j\) as stated, since \(a-r=s\). Averaging the smaller conditional probabilities gives the formula.

## 10. Finite upper bound and the exponent

Take \(r=\min(2p-1,d)\). If \(r=d\), exact prediction suffices. Otherwise \(r\) is odd, so Section 9 selects the even vote \(V_{2m}\) for either parity of \(d\), whose depth-\(r\) advantage is \(C_m(p)\) by Section 8. Thus the worst depth-\(r\) error is at most \(\varepsilon\).

By Section 1, in transformed coordinates the optimal depth-\(r\) predictor can always be taken to be the conditional majority on the first \(r\) bits, breaking ties toward 1. This is nondecreasing as a function of those bits by averaging over the same completions. Part (A) on \(r\) bits computes that predictor exactly with at most \(\binom{r+1}{\lfloor(r+1)/2\rfloor}\le c_p\) leaves, using monotonicity of the central binomial maximum in the row index. This proves the upper bound.

By (7), \(c_j\) lies between absolute positive multiples of \(4^j/\sqrt{1+j}\) for all \(j\ge0\). Since \(0\le td-2n<3\), the finite bounds give the asserted absolute two-sided estimates, including \(n=0,1\). For fixed positive \(t\), \(1+td\) is between \(td\) and \((1+t)d\). Taking logarithms gives (B) and (C), with the normalized exponent error bounded by an absolute multiple of \((1+\log_2(1+d))/d\).

## 11. Comparing leaf budgets and controlling depth

For odd \(d\), Section 6 transfers any mixture for \(V_d\) to every \(f\in\mathcal C_d\), preserving an upper bound on expected leaves and any hard depth cap. For even \(d=2m\), extend \(f\) by an ignored last bit. This preserves the order condition. Transfer from \(V_{2m+1}\) and sample the extra bit in advance, bypassing its queries. This preserves error on average without increasing depth or size. The root question in \(V_{2m+1}\) leaves \(H_{2m,m}\) and \(H_{2m,m+1}\), dual under flipping all inputs and the output. Thus
\[
 R_\varepsilon(V_{2m+1})\le 2R_\varepsilon(V_{2m}).
 \tag{9}
\]
In fact equality holds when \(1-2\varepsilon\ge u_m\). To see this, take an optimal ordered mixture for the odd vote and label optimally. Its expected number of splits is at least one since no split contributes more than the root advantage \(u_m\). If root inclusion has probability \(1-\alpha<1\), remove expected mass \(\alpha\) of nonroot splits, always removing deepest splits first in each tree (randomize the last removal as needed). There is enough mass, and the loss is at most \(\alpha u_m/2\). Insert the root in the formerly empty trees to gain \(\alpha u_m\). This strict improvement at unchanged expected size contradicts optimality, since one could then mix in a little of the constant predictor. Thus the root is always used. Choosing either child with equal probability and undoing the duality gives a mixture for the even vote with half the expected leaf count and the same error. This proves equality.

The lower comparisons follow from inclusion of the votes. At \(\varepsilon=(1-u_m)/2\) the even vote needs one leaf. The balanced vote \(V_{2m-1}\) can use its active bits first by Section 1 and has maximum advantage per split \(u_{m-1}\). Hence it needs at least \(u_m/u_{m-1}=1-1/(2m)\) expected splits. Mixing its one-question predictor with a constant attains this, proving sharpness of the randomized factor. More generally, adjoining an ignored input preserves either optimum, by ordering it last and deleting its useless splits.

### A depth cap for the optimal mixture

Write \(D=2m+1\), equal to \(d\) or \(d+1\), and put \(B_*=R_\varepsilon(V_d)\) for odd \(d\), \(B_*=2R_\varepsilon(V_d)\) for even \(d\). Choose the least \(j\ge0\) with \(c_j\ge2B_*\). For the odd vote in dimension \(D\), minimize expected leaves at the given error, so the optimum is at most \(B_*\). We claim an optimal ordered mixture has depth at most \(2j+7\) almost surely. This is immediate if \(j>m\). Otherwise at least \(c_j/2\) of the balanced prefixes at level \(j\) are missing as splits in expectation, since the entire expected split count is below \(B_*\le c_j/2\).

Write \(g=4^{-j}u_{m-j}\). Enlarge each tree by taking the union of its internal nodes with those of the pruned exact tree for \(V_{2j+1}\) on the first \(2j+1\) bits. The union is ancestor closed, and we always relabel for \(V_D\). It adds \(a>0\) splits in expectation with \(a\le c_{j+1}-1<4c_j\), covering all missing balanced prefixes at that level. The expected advantage increases by at least \(c_jg/2\), thus by at least \(ag/8\).

Conversely, truncating the original mixture at depth \(2j+7\) removes some expected number \(b\) of splits. Every removed positive contribution has level at least \(j+4\), so the loss is at most \(bg/16\). If \(b>0\), mixing the enlarged and truncated versions in proportions \(b:a\) strictly improves advantage at the original expected size, again impossible by mixing with a constant. This proves the cap.

Use the transfer above and round by Section 7 inside depth \(\min(d,2j+7)\). This gives precisely the stated deterministic bound. For odd dimensions \(\lceil B_*\rceil\le T_\varepsilon(V_d)\). By minimality of \(j\), \(2B_*\le c_j<8B_*\). Equation (7) gives \(2j=\log_2 B_*+\tfrac12\log_2(1+j)+O(1)\), first giving \(1+j\) comparable to \(1+\log_2 B_*\) and then the expansion in the statement, with absolute constants. The ratio assertion follows since Section 10 makes divergence of vote size equivalent to \(td\to\infty\).

### Depth of a deterministic optimum

For odd \(d=2m+1\) let \(L=T_\varepsilon(V_d)\), take the least \(i\ge0\) with \(c_i\ge L\), and choose a minimum-error ordered tree among those with at most \(L\) leaves. It is optimal for the specified error. If \(i>m\), its depth is already at most \(2i-1\). Otherwise at least one balanced prefix at level \(i\) is absent from the internal set since \(L-1<c_i\). Adding it with all missing ancestors takes at most \(2i+1\) splits and gains at least \(g_i=4^{-i}u_{m-i}\) in advantage.

Put \(k=i+\lceil\log_2(2i+1)\rceil+1\). Any split at depth at least \(2k\) gains at most \(2^{-(k-i)}g_i\le g_i/(2(2i+1))\). If the tree has depth greater than \(2k+2i\), a longest path contains at least \(2i+1\) internal nodes at depths at least \(2k\). Delete \(2i+1\) deepest splits one at a time, relabeling optimally. These deletions cost at most \(g_i/2\) in advantage and leave all depths through \(2i\) intact. Adding the absent prefix and its missing ancestors now gives strictly smaller error within the same size budget, a contradiction. Thus the depth is at most \(2k+2i\), as claimed.

## 12. The limiting optimization for the leading factor

We work first in dimension \(2m+1\). In this section \(n\) can be any integer between 1 and \(m-1\), and both \(n\) and \(m-n\) tend to infinity. Use \(c_n\) as unit of split count and \(w=u_n u_{m-n}\) as unit of advantage, measuring advantage relative to \(C_m(n)\). For real \(z\) write
\[
 F_{m,n}(z)=\min\left\{\frac{\mathbb E(\text{number of splits})}{c_n}:
 \text{advantage}\ \ge C_m(n)+zw\right\}
\]
over randomized ordered trees with optimal labels, taking an infeasible minimum as \(+\infty\). For every fixed integer \(l\), the full contribution of level \(n+l\) divided by \(w\) tends to 1 by (7). Hence every bounded interval of \(z\)'s is eventually feasible and the advantage requirement is strictly positive there. These cost functions are nondecreasing and convex by mixing. They are uniformly bounded on each fixed bounded interval, since the pruned exact tree for the first \(2(n+h)-1\) bits covers all levels below \(n+h\) and costs at most \(c_{n+h}/c_n\le4^h\) for each fixed positive integer \(h\). Here and below the pruned tree means the tree computing the majority of that prefix, relabeled optimally for the full vote. It includes every balanced split through level \(n+h-1\) since neither label was forced by the prefix at such a split.

We prove locally uniform convergence to a single function \(F\) and give finite optimizations specifying it. Fix a positive integer \(K\). Keep only depths \(2(n-K)\) through \(2(n+K)\) inclusive as possible split depths, for large enough \(n,m-n\). At the starting depth take every prefix with margin \(2i\), \(-2K\le i\le2K\), as a free root of a separate tree. Other prefixes cannot reach zero margin within the window. At each root, allow every tree of depth at most \(4K+1\), including a leaf. Its cost is the number of splits. Its reward is the sum over splits with margin zero at relative depths \(2(K+l)\), \(-K\le l\le K\), each worth
\[
 4^{-l}\frac{u_{m-n-l}}{u_{m-n}}.
\]
These are precisely the actual advantage contributions multiplied by \(c_n/w\), since \(c_n=4^n u_n\). For each \(i\) take a distribution on these finitely many trees. Weight its expected cost and reward by
\[
 a_i=\binom{2(n-K)}{n-K+i}/c_n
\]
and sum over \(i\). These choices describe all achievable expected totals in the window with free roots, since one can average the distributions at identical margins, or use the same distribution at every such prefix.

Define \(Q_K(z)\) by replacing each \(a_i\) by \(4^{-K}\) and each individual reward by \(4^{-l}\), minimizing total weighted cost subject to total weighted reward at least \(K+z\). These replacements are the limits for fixed \(K\) by (7) and the adjacent binomial ratios. A full forest gives reward \(2K+1\) in the limit, since each full level contributes 1. The finite optimization before replacement with requirement \(K+z+o(1)\) has value tending to \(Q_K(z)\) whenever \(-K<z<K+1\). Indeed the product of finitely many probability simplices is compact, so any convergent subsequence of optimizers has a feasible limit. Conversely, mix a limiting optimizer with an arbitrarily small positive fraction of the full forest to get strict feasibility and then pass to the limit. The argument allows converging \(z\)'s as well.

For clarity we compare these forests to full trees on \(|z|\le H\) for any fixed integer \(H\ge1\), taking \(K>H+4\).

* For an upper bound we can include the ancestors of all free roots and every split at levels below \(n-K\) that has positive reward, along with its ancestors. The latter are covered by the pruned prefix vote of length \(2(n-K)-1\), costing at most \(c_{n-K}\) splits. At distance \(q\ge1\) above the starting depth, ancestors of the free roots have absolute margin at most \(4K+q\). Their count is at most \((8K+2q+1)\binom{2(n-K)-q}{\lfloor(2(n-K)-q)/2\rfloor}\). As the row index goes down by one from any index at least two, the central maximum shrinks by a factor at most \(2/3\), and the final step from one to zero has ratio 1. Summing the geometric bound gives an absolute constant times \((K+1)c_{n-K}\). The ancestor cost in our units thus has limsup \(O((K+1)4^{-K})\) with absolute constant. The early levels give \(C_m(n-K)\), leaving the required window reward \(K+z+o(1)\). This yields
\[
 \limsup F_{m,n}(z)\le Q_K(z)+O((K+1)4^{-K}).
 \tag{10}
\]
* For a lower bound, the levels before the window give at most \(C_m(n-K)\). After the window, each split contributes at most \(2^{-K}\) in reward per unit cost, by the gain ratios of Section 8 relative to level \(n\). The total normalized cost of an optimum is at most \(B_H=4^{H+2}\) eventually, by the prefix bound above. Discarding splits outside the window therefore gives
\[
 \liminf F_{m,n}(z)\ge Q_K(z-B_H2^{-K})
 \tag{11}
\]
for sufficiently large \(K\) depending only on \(H\).

The functions \(Q_K\) are nonnegative, nondecreasing and convex by mixing. On \([-H-1,H+1]\) they are bounded by \(4^{H+3}\) for all sufficiently large \(K\). Indeed restrict the tree for the prefix vote with \(h=H+3\) to the window, setting absent roots to leaves. This covers all window levels below \(n+h\) and has normalized cost at most \(4^h\), so the limiting forest is feasible even at \(H+1\). Convexity thus bounds slopes on \([-H-1/2,H+1/2]\) by \(2\cdot4^{H+3}\). Consequently (10) and (11) force the same limit \(F(z)=\lim_{K\to\infty}Q_K(z)\) independently of the sequence of \(m,n\). The argument works for any \(z\) varying with a limit in \([-H,H]\). By compactness this gives uniform convergence there, since \(F\) is finite and convex and hence continuous. In particular, (10) and (11) give \(\sup_{|z|\le H}|Q_K(z)-F(z)|=O_H(2^{-K})\), where the constant depends only on \(H\).

The limit is positive. For fixed \(z\), choose a positive integer \(h>1+|z|\). The levels before \(n-h\) leave at least one unit of required reward for large \(n,m-n\), and subsequent reward per unit cost is at most \(4^h\) by the level \(n-h\) formula. Also \(C_m(n+1)=C_m(n)+w\), \(c_{n+1}/c_n\to4\), and \(u_{n+1}u_{m-n-1}/w\to1\). Expressing the same optimization with origin shifted from \(n\) to \(n+1\) proves
\[
 F(1+z)=4F(z). \tag{12}
\]

### A linear interval

In the finite odd vote, maximize normalized reward minus half the normalized cost, with no reward constraint. Equivalently charge \(1/2\) per split in the individual reward units \(c_n/w\). All splits deeper than level \(n\) (depth \(2n\)) can be omitted, since their individual rewards are at most \(1/2\). Each parent at depth \(2n-1\) has zero reward and at most one child of reward 1. Such a parent and its children together yield net value at most zero. Thus there is an optimizer stopping by depth \(2n-1\).

This optimizer must include many balanced splits at level \(n-1\). Union with the pruned prefix vote of length \(2n-1\) would cost at most \(c_n/2\) in the priced objective. Each missing balanced split there would add
\(r_n=4u_{m-n+1}/u_{m-n}\to4\).
Thus the number \(N\) present satisfies
\[
 N/c_n\ge c_{n-1}/c_n-1/(2r_n)\longrightarrow 1/8
\]
where the limit refers to the lower bound. Each such split has two children of margins \(1,-1\). At each child add a split and then split its unique zero-margin child at depth \(2n\). Each two-split addition gives exactly one reward unit, leaving the priced objective unchanged. The two optimizers therefore differ by \(2N/c_n\) in normalized advantage, with liminf at least \(1/4\). Mixing them gives an affine segment of slope 2 for \(F_{m,n}\), since a smaller cost at any of these advantages would improve the priced objective.

The starting normalized advantage is at most zero and at least \(-1/2\). Indeed the prefix vote just used attains zero relative reward with normalized cost at most one, and the truncated optimizer cannot exceed \(C_m(n)\). The other endpoint is bounded as \(N\le c_{n-1}\). Pass to a converging subsequence of endpoints and use local uniform convergence. The limit \(F\) has an affine interval of slope 2 and length at least \(1/4\). Hence \(4^{-z}F(z)\), periodic by (12), cannot be constant, as a positive exponential has no linear interval.

## 13. Locating the phase and comparing the two votes

Suppose \(\varepsilon\) stays in a compact subset of \((0,1/2)\), and again take \(n=\lfloor mt\rfloor\). In this section all asymptotic error constants may depend only on that compact set. Then \(n,m-n\) are both bounded below by positive multiples of \(m\) for large \(m\). We need (6) to one more order. Summing (8) and using (7) gives
\[
 C_m(n)=\sum_{r=m+1}^{\infty} H_n(r)
 \left[1-\tfrac18\left(\frac1n+\frac1{r-n}\right)+O(m^{-2})\right].
\]
The sum of \(H_n(r)\) is bounded by its integral from \(m\). For the leading term the trapezoidal rule gives the integral from \(m\) minus \(H_n(m)/2\), with error \(O(m^{-2})\). Indeed on each unit interval the deviation from the linear interpolant is bounded by the supremum of the absolute second derivative there, by Taylor's formula. Differentiating gives \(|H_n''(x)|\le O(m^{-2})H_n(x)\) for \(x\ge m\), so these bounds sum to \(O(m^{-2})\). For the correction term the summand is decreasing and its value at \(m\) is \(O(m^{-2})\), so we can simply integrate. Since
\[
 H_n(x)(1/n+1/(x-n))=\frac{1}{\pi\sqrt n(x-n)^{3/2}},
\]
we obtain
\[
 C_m(n)=A(n/m)-\frac{1/4+n/(2m)}{\pi\sqrt{n(m-n)}}+O(m^{-2}).
\]
Using \(A'(v)=1/(\pi\sqrt{v(1-v)})\), Taylor's formula and (7) now yield
\[
 \frac{A(t)-C_m(n)}{u_nu_{m-n}}=\{mt\}+\tfrac14+\tfrac t2+O(m^{-1}).
\]
Section 12 gives the claimed leading factor for the odd randomized vote after adding one leaf to the split count. Equation (9) with equality applies eventually since \(u_m\to0\) and \(A(t)\) stays positive and bounded away from zero. This gives the even randomized formula. Rounding costs at most \(d\) additional leaves, negligible compared with \(c_n\), and Section 11 gives the odd worst-case formulas.

Write \(L_a\) for either vote optimum on \(a\) active bits at fixed error in \((0,1/2)\), using the same choice throughout. Put \(z_m=\{(m-1)t\}+1/4+t/2\). By (12) and the ratio of consecutive central coefficients,
\[
 \frac{L_{2m-1}}{L_{2m}}=\frac{2F(z_m)}{F(z_m+t)}+o(1).
\]
Indeed when the floor increases by one the coefficient ratio tends to \(1/4\) and the argument decreases by one relative to \(z_m+t\), canceling this factor. Positivity and continuity keep the denominators bounded away from zero. Convexity gives \(F(z_m+t)\le(1+3t)F(z_m)\). Also \(L_{2m+1}/L_{2m}\to2\). The product of the ratios in the statement is
\[
 \frac{L_1}{L_{2h+1}}\prod_{m=1}^h\frac{L_{2m+1}}{L_{2m}} .
\]
Take \(h\)-th roots and use Section 10 for the first factor and convergence of the averages of logarithms for the second. This proves the geometric mean limit. If \(t<1/3\) the liminf exceeds one, and if \(\varepsilon>1/4\) then \(t<1/2\) so the geometric mean limit exceeds one. These give the two strict comparisons.

## 14. Finite checks and the scope of the comparison

The proofs above are independent of computation. The exact two-vote conjecture for even dimensions concerns a single leaf budget. A stronger comparison with arbitrary depth prices fails already for the halfspace with weights \((3,3,2,2)\) and threshold 6. Charge \((3,1,0,1)\) per split in order of increasing depth and add the number of mistaken inputs. Section 1 permits the natural order. For this halfspace the two root restrictions have optimal costs 1 and 2. Indeed the low restriction has just one positive and splitting costs at least 1. The high restriction has three negatives and after its first split the two remaining targets are AND and constant 1, costing 1 and 0. Thus the optimum is \(\min(6,3+1+2)=6\). For \(V_4\) the restrictions are the majority of three bits and OR on three bits. The former costs 3 (the next split leaves AND and OR, each costing 1), the latter 1. Their sum plus the root price is 7, and stopping costs 5. For \(V_3\) ignoring the fourth bit, each root restriction costs 1 by asking the next two active bits, so the optimum is 5.

The accompanying verifier enumerates all nondecreasing targets through five bits for (A). For the ordered class it recursively combines smaller targets, requiring every positive input of the zero section to stay positive in the one section both unchanged and after clearing any one set bit. These are precisely monotonicity in the new bit and its precedence over all remaining bits.

Through five bits it minimizes error counts for each exact vector of internal node counts by trying every first query and every combination of child vectors. It repeats the calculation with the first query prescribed and checks equality. It tests the depth formula, rounding and profile comparisons. For each undominated deterministic comparator profile a rational linear program maximizes mass assigned to target profiles subject to the comparator's coordinate budgets and total mass at most one. Optimum one is equivalent to coverage by a mixture. Dominated profiles can be discarded, and arbitrary comparator mixtures follow by convexity. The script also checks the shadow product by enumerating families on each layer through ground-set size six.

For every ordered target through six bits it computes the minimum error count by leaf budget. Randomization gives the lower convex hull in the plane of error count and leaf count. It checks the proposed worst-case identities in these dimensions, including every real error by using integer counts for deterministic trees and also the crossings of the two comparator hulls for mixtures. It checks the finite size bounds for votes through ten bits, the recurrence (8) with rational arithmetic, and (6) numerically. Finally it checks the interval argument at the price in Section 12 for \(2\le m\le34\) and \(1\le n<m\) by dynamic programming over depths and margins. In units of \(4^{-m}/2\) of advantage, the price is \(c_{m-n}\) and a balanced split at level \(j\) earns \(2c_{m-j}\). Tracking both extremal sizes at price ties gives a check on the lower bound for the interval length. For the forests defining \(Q_K\), the script also checks total available reward and the reward range at price \(1/2\) through \(K=20\), using the same recursion with the limiting weights. These finite checks serve only as illustrations.
