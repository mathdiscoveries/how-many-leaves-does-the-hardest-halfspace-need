# How many leaves does the hardest halfspace need?

A Lean 4 formalization. `Challenge.lean` states 27 theorems, with `sorry` in place of each proof. The library
`UniformDecisionTreeSizeLawHardest/`, which `Solution.lean` imports, proves all 27 without extra hypotheses.

AI systems generated and checked this work. No human mathematician has yet refereed the proof.

A decision tree asks one bit of the input x in {0,1}^d at a time, and each question may depend on the earlier answers. Its
size is its number of leaves, and its error against a target f is the fraction of the 2^d inputs on which it is wrong. For an
error ε with 0 ≤ ε < 1/2, let T_ε(f) be the least size of a tree with error at most ε. A halfspace is a target that is 1
exactly if w₁x₁ + … + w_d x_d ≥ θ, for real weights and a real threshold. The vote V_d is 1 exactly if at least half of the
bits are 1. Put t = cos²(πε).

**The main result**, for all d ≥ 1 and 0 ≤ ε < 1/2:

* There is an absolute constant K with T_ε(f) ≤ K·T_ε(V_d) for every halfspace f.
* Both T_ε(V_d) and the largest T_ε(f) of a halfspace f lie between a·2^(td)/√(1 + td) and A·2^(td)/√(1 + td), with absolute
  constants 0 < a ≤ A.
* Along every sequence of odd dimensions and errors for which T_ε(V_d) tends to infinity, the ratio of the largest T_ε(f)
  of a halfspace to T_ε(V_d) tends to 1.

The other theorems contain finite bounds, the case of error zero, randomized trees, the leading factor and the trees of a
given depth. Besides the halfspaces H_d they treat a larger class R_d: the targets that, after a permutation of the bits and
after exchanging 0 and 1 in some of them, are nondecreasing in every bit and do not decrease when a 1 moves from a later bit to an
earlier bit that is 0. In the table R_ε is the least mean size of a randomized tree with error at most ε, and M_ε and W_ε are the
largest T_ε and R_ε in one of the two classes. Moreover m = ⌊d/2⌋, n = ⌊mt⌋ and c_j = binom(2j, j).

## What is proved

The table lists the 27 theorems that `Challenge.lean` states. Their proofs are in the library, in the files of the last column.

| Theorem stated in `Challenge.lean` | Content | Proof in `UniformDecisionTreeSizeLawHardest/` |
|---|---|---|
| `hardest_halfspace_size_law` | the main result: the constant factor for every halfspace, the order 2^(td)/√(1 + td) of both sizes, and the ratio in odd dimensions | `Ratio.lean` |
| `finite_size_bounds` | max(1, c_{n−1}/2) ≤ R_ε(V_d) ≤ T_ε(V_d) ≤ M_ε ≤ c_p ≤ c_{n+2}, with n + 1 ≤ p ≤ n + 2. For n = 0 the left end is 1 | `FiniteBounds.lean` |
| `uniform_size_law` | the size law for both classes, with randomized trees in the lower bound | `SizeLaw.lean` |
| `log_size_law` | the base-two logarithms of the sizes are td − ½ log₂(1 + td) + O(1), with an absolute constant | `SizeLaw.lean` |
| `uniform_exponent` | log₂ M_ε / d tends to t, uniformly in the error, and log₂ T_ε(f) ≤ td + o(d) uniformly in the error and for all targets f of either class | `SizeLaw.lean` |
| `vote_size_fixed_error` | at a fixed error in (0, 1/2) the vote has size of order 2^(td)/√d | `SizeLaw.lean` |
| `vote_stopping_formula` | T_ε(V_d) is the least E 2^τ over stopping rules τ with E min(q, 1 − q) ≤ ε, where q is the conditional probability of a positive vote when the rule stops | `Stopping.lean` |
| `zero_error_bound` | the bound B(f) for exact trees of nondecreasing targets, with equality exactly for the thresholds x₁ + … + x_d ≥ k of all d bits | `ZeroErrorMax.lean` |
| `zero_error_maximum` | the largest exact size of a nondecreasing target, and of a target in either class, is binom(d+1, ⌊(d+1)/2⌋), with all maximizers | `ZeroErrorMax.lean` |
| `profile_criterion` | a criterion for a target in R_d and a threshold of all d bits: when every randomized tree for the threshold has a counterpart for the target, a randomized tree that asks the bits in a given admissible order and whose error and mean node counts at all depths are not larger | `Transfer.lean` |
| `odd_vote_transfer` | for odd d and every target in R_d this is always possible for the vote of all bits | `Transfer.lean` |
| `exists_ordered_tree` | asking the bits in an admissible order costs nothing | `Relabel.lean` |
| `comparison_to_vote` | R_ε(V_d) ≤ W_ε ≤ B and M_ε ≤ ⌈B⌉ + min(d − 1, 2j + 6), where B is R_ε(V_d) for odd d and 2R_ε(V_d) for even d | `Comparison.lean` |
| `additive_term_expansion` | 2j = log₂ B + ½ log₂(1 + log₂ B) + O(1) | `Ratio.lean` |
| `odd_ratio_limit` | in odd dimensions the ratio M_ε / T_ε(V_d) tends to 1 as td → ∞, which is equivalent to T_ε(V_d) → ∞ | `Ratio.lean` |
| `odd_vote_depth` | a bound for the depth of some optimal tree for the odd vote | `OptimalDepth.lean` |
| `rounding_bound` | T_ε(f) ≤ ⌈R_ε(f)⌉ + d − 1 for every f in R_d | `Rounding.lean` |
| `rounding_bound_sharp` | equality at the error 2^(−d)(1 − 1/d) for the function that is 1 only if all bits are 1 | `Rounding.lean` |
| `even_factor_sharp` | no factor below 2 works for randomized trees in all even dimensions | `OptimalDepth.lean` |
| `leading_factor` | one function F gives the leading factor of T_ε(V_d) and R_ε(V_d), and for odd d also of M_ε and W_ε, for errors in a compact part of (0, 1/2), with its properties and finite approximations | `LeadingFactor.lean` |
| `vote_pair_comparison` | the votes on 2m bits with and without the last bit: a lower bound for the lower limit of the ratio, and the limit of its geometric mean | `Pairs.lean` |
| `depth_law` | the best tree of depth at most r reads the first r bits of an admissible order | `DepthLaw.lean` |
| `worst_depth_error` | the largest D_r(f), the least error of a tree of depth at most r, for f in either class, and a vote that attains it | `DepthLaw.lean` |
| `optima_attained` | the minima and maxima in the definitions exist | `Window.lean` |
| `node_counts` | leaves, node counts and the number of questions | `Relabel.lean` |
| `treeSize_eq_unrestricted` | for ε ≥ 0, asking a bit again on a path does not make T_ε(f) smaller. The Lean equality covers every real ε, and for ε < 0 both of its sides are 0, because no tree has such an error | `Relabel.lean` |
| `halfspace_admissible` | every halfspace has an admissible order | `Relabel.lean` |

The docstrings in `Challenge.lean` state every theorem in full, with the symbols p, j and F that the table does not explain.

The 27 theorems cover the results stated in `sources/target.md` and four facts behind the definitions: `optima_attained`,
`node_counts`, `treeSize_eq_unrestricted` and `halfspace_admissible`. The library file `Scope.lean` proves two further remarks of
`sources/proof.md` that are not among the 27:

* `randSize_odd_eq_of_le`: for ε ≥ 0 and m ≥ 0 with binom(2m, m)/4^m ≤ 1 − 2ε, R_ε(V_{2m+1}) = 2R_ε(V_{2m}). This is the equality
  case of inequality (9) in Section 11.
* `fourBits_dearer`: for the halfspace on four bits with weights 3, 3, 2, 2 and threshold 6, charge 3, 1, 0, 1 for an internal node at
  depth 0, 1, 2, 3 and 1 for each input on which the tree is wrong. Over the trees that ask the bits in the given order, the least
  cost is 6 for this halfspace and 5 for the vote of all four bits and for the vote of the first three. This is the example
  at the start of Section 14.

## How the proof goes

* **One order.** For a target in R_d the bits can be asked in one fixed order. Two questions are exchanged without
  changing the number of internal nodes at any depth and without a larger error.
* **Prices.** Every internal node gets a price that depends on its depth, and every mistake costs one. The least cost of a
  target in R_d is bounded by a concave function of its number of positive inputs, with equality for the thresholds of all d
  bits. The proof uses an isoperimetric bound for the two restrictions of the target and a product inequality for shadows.
  Separation of convex sets then gives one randomized tree that is good for the error and all node counts at the same time.
* **Votes.** On a vote only a question at margin zero reduces the error, by an explicit amount. The margin is the
  number of ones minus the number of zeros among the earlier answers, plus one if d is even. So the
  partial sums of the products u_j u_(m−j) with u_j = c_j/4^j, a discrete arcsine law, locate the required level: the least p for
  which the first p products have a sum of at least 1 − 2ε. This level gives upper and lower bounds for the sizes. A sharp
  comparison of these sums with (2/π) arcsin √v shows that p is n + 1 or n + 2.
* **Rounding.** An optimal randomized tree for a target in R_d can be chosen as a mixture of two nested trees. If h ≥ 1 is a
  cap on their depth, it is replaced by a single tree of depth at most h, with no larger error, whose number of leaves is at
  most the ceiling of the expected number of leaves plus h − 1. The cap h = d is always possible. For the odd vote an optimal
  randomized tree has a depth of order log T.
* **The leading factor.** The dual problems with a price for the error converge, and F is the resulting maximum over prices.

No external result is assumed. The proofs use theorems from Mathlib. `sources/lean-proof.md` compares the Lean proof with
the written one step by step. Section 14 of `sources/proof.md` describes finite checks with the program `sources/verify.py`. They
are not part of the proof and are not formalized.

## Files

* `Challenge.lean`: the definitions and the 27 statements, importing only Mathlib. Each proof in it is `sorry`.
* `Solution.lean`: imports the library, whose 27 theorems are to be compared with the statements in `Challenge.lean`.
* `UniformDecisionTreeSizeLawHardest/`: the library, with the proofs. `Defs.lean` has the definitions, and `Main.lean` lists where each theorem is
  proved.
* `UniformDecisionTreeSizeLawHardest/Sanity.lean`: tests of the definitions, and values that satisfy the hypotheses of the theorems.
* `UniformDecisionTreeSizeLawHardest/Verify.lean`: prints the axioms of each declaration explicitly listed in that file, among them the
  27 theorems.
* `sources/`: the statement, the written proof with its program, the search log, the cited places, and an account of how the
  Lean proof differs from the written one.

## Build

Lean and Mathlib are both at `v4.35.0`.

```
lake exe cache get
lake build
lake build UniformDecisionTreeSizeLawHardest.Verify
```

The theorems of the library use only the axioms `propext`, `Classical.choice` and `Quot.sound`, and the library contains no
`sorry`. The only uses of `sorry` in the package are the 27 placeholder proofs in `Challenge.lean`, which the library does not
import.

## Author and license

Tyler B. Hughes. Apache License 2.0, see `LICENSE`. Archive page: [how-many-leaves-does-the-hardest-halfspace-need](https://mathdiscoveries.org/results/how-many-leaves-does-the-hardest-halfspace-need)

## Corrections to the search log

The dated search log `sources/litsearch.md` is kept as it was written. Two of its restatements need a correction. In both,
d ≥ 1 and 0 ≤ ε < 1/2.

- **Restatement A** compares weighted sum events and regular monotone events with the vote for one fixed order of the bits. The
  bits have to be read in an order that is admissible for the target in question: an order in which the target, after exchanging
  0 and 1 in some bits, satisfies the two conditions in the definition of R_d. For a halfspace, any order in which the absolute
  weights do not increase is admissible (`halfspace_admissible`). The ratio that tends to 1, for odd d as td → ∞, is the
  worst-case ratio M_ε / T_ε(V_d), where M_ε is the largest T_ε(f) in the class. For a single target the ratio need not tend
  to 1, since a constant target needs only one leaf.
- **Restatement B** speaks of the minimum size over all linear threshold functions and regular functions. The claim is about the
  maximum of the individual minima. For each target f take the least size T_ε(f), or for randomized trees the least expected
  number of leaves R_ε(f), and then the largest value over all targets f in the class. These maxima are M_ε and W_ε. They agree
  up to absolute constant factors with T_ε(V_d) and R_ε(V_d).

## Prior Work and Antecedents

- **Räty** (2018), *"Uniqueness in Harper's vertex-isoperimetric theorem"* ([arXiv:1806.11061](https://arxiv.org/abs/1806.11061)). Theorem 1 states Harper's vertex-isoperimetric theorem for the cube: an initial segment of the simplicial order has the smallest neighborhood among all sets of its size. The written proof uses Theorem 1 and contains a proof by compression. The Lean theorem harper does not prove Theorem 1 in general. It proves only the case that is needed, the two restrictions of an ordered monotone target, by its own induction on the number of bits.
- **Harper** (1966), *"Optimal numberings and isoperimetric problems on graphs"* ([doi:10.1016/S0021-9800(66)80059-5](https://doi.org/10.1016/S0021-9800%2866%2980059-5)). The vertex-isoperimetric theorem for the cube, as quoted in Räty, Theorem 1. The original was not read. The written proof uses the theorem and contains a proof by compression. The Lean theorem harper proves only the case that is needed, the two restrictions of an ordered monotone target, by its own induction on the number of bits.
- **Hughes** (2026), *"Pure noise decides when a monotone regression tree beats every free tree: the (pi/2) log2(leaves) law"* (`mathdisc:monotone-leaf-cube-inflation-half-pi-log-law-disprove`). An earlier result of ours, about another problem. Its Lean package has two-sided estimates of the central binomial probabilities from Wallis' product and monotone sequences. The theorems centralProb_succ to centralProb_bounds in CentralBinomial.lean adapt these proofs. This result has no public address yet. The id names it, and the location is the page of the present result.
- **Chistopolskaya and Podolskii** (2022), *"On the Decision Tree Complexity of Threshold Functions"* ([doi:10.1007/s00224-022-10084-x](https://doi.org/10.1007/s00224-022-10084-x)). Lower bounds for the depth of exact trees for the majority function when a question may be a function of two bits, an AND or OR of many bits, or a parity. It is about the depth in stronger models, and the present results are about the number of leaves with single bits and a given error. Only the abstract was read.
- **Chattopadhyay, Dahiya, Mande, Radhakrishnan, and Sanyal** (2023), *"Randomized versus Deterministic Decision Tree Size"* ([doi:10.1145/3564246.3585199](https://doi.org/10.1145/3564246.3585199)). For every total Boolean function the logarithm of the deterministic size is at most the fourth power of the logarithm of the bounded-error randomized size, up to a polylogarithmic factor in the number of variables. The present results compare the two sizes for a uniform input at the same average error. Only the abstract was read.
- **Kalman and Moscovich** (2026), *"Optimized Sequential Testing for Binary Ensemble Classifiers"* ([arXiv:2606.15237](https://arxiv.org/abs/2606.15237)). Early stopping for a majority vote of base models that minimizes the number of evaluated models at a bounded rate of disagreement. The present results minimize the number of leaves, which is the mean of 2 to the power of the stopping time. The abstract and Section 2 were read.
- **Akutsu, Melkman, and Takasu** (2023), *"On the Trade-off between the Number of Nodes and the Number of Trees in a Random Forest"* ([arXiv:2312.11540](https://arxiv.org/abs/2312.11540)). Represents the majority function of n variables by a bag of T < n decision trees of polynomial size when n and T are odd and n - T is constant. The present results are about a single tree. Only the abstract was read.
- **Gross** (2022), *"Noise sensitivity from fractional query algorithms and the axis-aligned Laplacian"* ([arXiv:2201.10350](https://arxiv.org/abs/2201.10350)). Generalizes decision trees in the average case to fractional query algorithms and derives a partial differential equation for their limiting run time. It does not treat the number of leaves. Only the abstract was read.
- **Blanc, Lange, and Tan** (2019), *"Top-down induction of decision trees: rigorous guarantees and inherent limitations"* ([arXiv:1911.07375](https://arxiv.org/abs/1911.07375)). Describes the result of Fiat and Pechyony at zero error: for linear threshold functions the heuristic that asks the most influential bit builds an exact tree of optimal size. Sections 1 and 3.2 were read.
- **Fiat and Pechyony** (2004), *"Decision Trees: More Theoretical Justification for Practical Algorithms"* ([doi:10.1007/978-3-540-30215-5_13](https://doi.org/10.1007/978-3-540-30215-5_13)). Top-down trees for linear threshold functions and read-once DNF formulas at zero error, as described by Blanc, Lange, and Tan. The original was not read.
- **Wegener** (1984), *"Optimal decision trees and one-time-only branching programs for symmetric Boolean functions"* ([doi:10.1016/S0019-9958(84)80031-5](https://doi.org/10.1016/S0019-9958%2884%2980031-5)). Efficient constructions of optimal exact decision trees for symmetric functions, according to the zbMATH summary. The original was not read.
- **O'Donnell and Wimmer** (2007), *"Approximation by DNF: Examples and Counterexamples"* ([doi:10.1007/978-3-540-73420-8_19](https://doi.org/10.1007/978-3-540-73420-8_19)). Theorem 1.6 approximates the majority function at a constant error by a DNF of size exp(O(√n)), which is best possible up to the constant in the exponent. The present results are about decision trees. Section 1 was read.
- **O'Donnell** (2021), *"Analysis of Boolean Functions"* ([arXiv:2105.10386](https://arxiv.org/abs/2105.10386)). Standard notions for Boolean functions and decision trees, and Sheppard's formula, which explains the exponent. The proofs do not use it. The full text was read.

Note: `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from the audited source file to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, and `source_sha256` is the digest of the source file before reader-copy edits. A Lean file whose comments changed after an earlier audit, with its Lean code unchanged, also carries its digest at that audit. `per_file_sha256` in `receipt.json` lists only Lean files, as shipped; for the other files named in `READER_CHECKSUMS.json`, that list is the source.
