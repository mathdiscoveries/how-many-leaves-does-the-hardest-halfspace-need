# How the Lean proof works

The Lean proof follows the plan of `proof.md`. Bits are exchanged so that trees ask in one order, prices for the depths
reduce the comparison of targets to a statement about thresholds, and the votes are then computed. Several steps use another
argument, mostly because an induction over trees is easier to state than an average over orders, blocks or paths. The
table in Section 8 goes through the written proof and names the Lean theorem for each step.

All names are in the namespace `VoteTrees`. As in `proof.md`, `t = cos²(π ε)`, `m = ⌊d/2⌋`, `n = ⌊m t⌋`, `c_j = binom(2j, j)`,
`u_j = c_j / 4^j`, `C_m(i) = ∑_{j<i} u_j u_{m-j}` and `A(v) = (2/π) arcsin √v`.

## 1. Shapes (`Shapes.lean`, `Relabel.lean`, `Edge.lean`, `ShapeOrder.lean`)

An ordered tree with optimal labels is determined by its set of internal nodes. A `Shape` is such a finite set, written as a
binary tree without labels, and `Shape.loss S f` is the number of inputs on which the ordered tree of this shape with
optimal labels differs from `f`. `exists_shape` turns any tree that asks no bit twice on a path into a shape with the same
node counts and no larger loss, and `exists_tree` goes back. The exchange of questions is `exists_shape_root`: it works on
pairs of shapes for the two restrictions at an arbitrary bit, so labels never have to be moved.

Shapes of bounded depth form a finite distributive lattice, and node counts and loss are additive for unions and
intersections. `exists_edge` replaces compactness of the simplex: for finitely many alternatives with a cost and a
reward it finds a price at which two of them are optimal and whose mixture meets the requirement. With unions and
intersections the two can be chosen nested (`exists_nested_opt`).

## 2. Zero error (`ZeroError.lean`, `ZeroErrorMax.lean`)

The written proof averages over all orders of the bits. Lean averages only over the bit that is asked first and uses induction
for the two restrictions (`sizeBound_average`, `treeSize_zero_le`). If the bound is attained for `f`, it is attained for every
restriction of `f`. So all restrictions are thresholds, and for at least three bits `f` is constant on layers. Two bits
are checked separately.

## 3. The comparison (`Isoper.lean`, `Support.lean`, `Prices.lean`, `Transfer.lean`)

`shadow N k u` is the size of the upper shadow of the first `u` sets of size `k`, given by its recursion over the first
element. `harper` proves the bound of the cube estimate for the two restrictions of an ordered monotone target, by
induction on the number of bits. General families and compressions are not needed. The product inequality
(3) is `shadow_mul_shadow`, also proved by the recursion.

The conditions that follow for the two restriction sizes are collected in `Feasible`. With them `exists_line` gives the
supporting lines of Section 5 for every concave function. `exists_price_bound` constructs the concave upper bound of
Section 6. The function is not kept symmetric. The symmetry is used once in `price_compare`, where a target and its dual have the
same optimal cost. `exists_dominated` separates a point from the polytope of profiles.

## 4. Votes, quantile and finite bounds (`VoteGains.lean` to `SizeLaw.lean`)

`loss_vote_odd` and `loss_vote_even` give the loss of every shape for a vote in terms of its nodes with margin zero.

For the quantile estimate (6) Lean compares every step of (8) with a central difference of `A` (`arcMass_step`). This gives
`C_m(i) ≤ (1 - 1/(16 i²))^(-1/2) A((i - 1/4)/(m + 1/2))` (`arcMass_le`), and the symmetry `C_m(m + 1 - i) = 1 - C_m(i)` gives
the bound from the other side. Both (6) and the expansion at the start of Section 13 follow from this one estimate, so no
trapezoidal rule is needed.

The lower bound is a linear inequality between advantage and size for all shapes, `adv_le`. It is
applied to votes with an odd number of bits, and (9) gives the even ones.

The worst error at a depth comes from the price comparison with the price `0` below the depth `r` and a high price
from `r` on, on an odd number of bits (`loss_full_le_vote`). If `d` is even, the target gets one more bit
that it ignores (for odd `r`), or one question is asked at the root (for even `r > 0`). The second grid of sizes in Sections 3 and 9 is not needed.

The proof takes the constants `1/128` and `24` in the size law (`size_chain`) and `3072` for the ratio of a halfspace to the
vote (`halfspace_size_bounds`). They are not optimized.

## 5. Rounding, depth and ratio (`Rounding.lean`, `DepthCap.lean`, `Comparison.lean`, `Ratio.lean`, `OptimalDepth.lean`)

The rounding builds the tree from the root (`exists_rounds`): at each node the child with the greater gain per additional
node is filled first. This replaces cyclic blocks of a preorder list.

For the depth cap Lean compares the enlarged and the truncated tree with the optimal price. If a split is too deep, the price
is so high that every optimal tree has at least three quarters of the balanced nodes at depth `2j`, more than the budget
allows (`exists_capped_mixture`). For even dimensions the ignored bit is not drawn in advance. Lean applies the price
inequality to the target with an ignored bit (`price_bound`) and gets the mixture for the target itself from the prices.

The ratio in odd dimensions has the explicit error `17 / √T_ε(V_d)` (`ratio_bound`). For the depth of a deterministic optimum
Lean takes a shape of least loss within the budget, removes deep nodes with `Shape.exists_between` and adds the missing
balanced node with `Shape.exists_add_prefix`.

## 6. The leading factor (`Priced.lean` to `LeadF.lean`)

The written proof takes limits of the minimal costs `F_{m,n}` and `Q_K` for a required reward, by compactness. Lean takes limits of
the dual problems, with a price instead of a requirement. `best w r q` is the largest value of a shape of
depth at most `r` with the root margin `q`, if a node costs `1` and a node of depth `j` with margin zero earns `w j`.

* `windowDual K l` is `Ψ_K(l)`, the largest value of `l (reward - K) - cost` for the forests of `Q_K`.
* `oddDual n n' l` is the largest value of `l (advantage - C_m(n)) / (u_n u_{n'}) - splits / c_n` for the vote of `2m + 1`
  bits with `m = n + n'`.
* `oddDual_window` states that for large `n` and `n'` the second lies between `Ψ_K(l) - (8K + 9)/4^K - δ` and `Ψ_K(l) + δ`,
  uniformly for `0 ≤ l ≤ 2^(K+1)`. The lower bound includes the ancestors of all prefixes from which margin zero can
  still be reached, together with the nodes that earn rewards before the window (`band_le_central`).
* `limitDual l` is the limit `Ψ(l)`, and `leadF z = sup_{l ≥ 0} (l z - Ψ(l))` is the function `F`.

`randSize_limit` is the limit of `F_{m,n}`, and `windowCost_close` gives `|Q_K(z) - F(z)| ≤ 9 * 2^(-K)` for `|z| ≤ H` and all
large `K`. The interval of slope `2` comes from two optimal shapes at the price `2` of a reward, which is the price `1/2` of
a node in the written proof.

## 7. The phase and the two votes (`Phase.lean`, `LeadingFactor.lean`, `Pairs.lean`)

By the quantile estimate `C_m(n)` is close to `A(v)` with `v = (n - 1/4)/(m + 1/2)`, and `t - v` is exactly
`({m t} + 1/4 + t/2)/(m + 1/2)`. Bounds for the derivative of `A` then give the phase (`tendsto_relAdv_sub_phase`).

For the two votes Lean writes the leading term as `u_n F(m t + 1/4 + t/2) / b_d` (`lead_term`), without a fractional part. So the
ratios need no distinction between the cases in which `n` grows by one or stays the same.

## 8. The written proof step by step

"Proved" means that the Lean theorem has the content of the written step. "Replaced" means that Lean proves something
else, stated in the last column, which is enough for the results. Where the last column says "the statement in
`Challenge.lean`", the library theorem of the same name proves that statement. The proofs in `Challenge.lean` itself are
placeholders.

| Written step | Status | Lean theorem | What Lean proves |
|---|---|---|---|
| Flips and permutations keep trees, errors and node counts | proved | `exists_shape`, `exists_tree`, `treeSize_recode` | the transport of trees to the transformed coordinates and back, and the equality of `T_ε` |
| Halfspaces have admissible orders | proved | `halfspace_admissible` | the statement in `Challenge.lean`, for every order of nonincreasing absolute weights |
| Zero error, the average over all orders of the bits | replaced | `sizeBound_average`, `treeSize_zero_le` | for a target that is `0` at the lowest and `1` at the highest input, the mean over the first bit of the bounds for the two restrictions is `B(f)`, and `T(f)` is at most the sum of the sizes of the two restrictions |
| Zero error, the layer means are nondecreasing | proved | `layerMean_mono` | the statement for monotone targets |
| Zero error, thresholds have size `binom(d+1, k)` | proved | `choose_le_treeSize`, `treeSize_threshold`, `sizeBound_threshold` | the size and the bound are both `binom(d+1, k)` |
| Zero error, strictness for other targets | replaced | `eq_of_treeSize_eq`, `eq_threshold_of_res`, `threshold_of_eq` | equality passes to all restrictions, and a monotone target on at least three bits whose restrictions are all thresholds is a threshold. Two bits are treated separately |
| Zero error, the maximum and the maximizers | proved | `zero_error_maximum` | the statement in `Challenge.lean` |
| The probability of a node and `Pr[τ_G > j]` | proved | `card_asked`, `node_counts` | the identities for single and for randomized trees |
| Necessity in the profile criterion | proved | `loss_leaf_eq`, `profile_criterion` | the best constant error is `1/2 - \|p - 1/2\|`, and the criterion |
| Section 1, exchanging questions | replaced | `exists_shape_root`, `exists_shape_one`, `exists_ordered_tree` | any two shapes for the restrictions at a bit `j` can be replaced by one shape that starts with the first bit, with the same node counts and no larger loss. The result is the same |
| Section 2, Harper's theorem for all families | replaced | `harper` | only the case that is used: the positive families of the two restrictions of an ordered monotone target. The second is at least as large as the neighborhood of the initial segment with the size of the first |
| Section 3, the counts `P_i` and their symmetry | proved | `lowZ`, `lowZ_succ`, `lowZ_symm` | the primary counts |
| Section 3, the auxiliary counts `Q_i` and the split bound (2) | replaced | `Feasible`, `feasible_of` | the conditions on the two restriction sizes that follow from the cube estimate for the target and for its dual. No interpolation is used |
| Section 3, uniform deletion | proved | `shadow_lym` | `(N - k) u ≤ (k + 1) shadow N k u` |
| Section 4, the shadow inequality (3) | replaced | `shadow_mul_shadow` | the inequality for the sizes of the shadows of initial and final segments, by the recursion. Families are not mentioned, and pairs are not grouped by union and intersection |
| Section 5, reduction to `min(u, z)` | proved | `hinge_repr` | the representation of a function on the integers `0, ..., T + 1` |
| Section 5, the supporting line (4) | proved | `exists_line_hinge`, `exists_line` | the line at every threshold, for all ordered monotone targets |
| Section 6, the symmetric concave bound `G_n` | replaced | `exists_price_bound`, `price_compare` | a concave bound for the ordered monotone targets, exact at the thresholds of all bits, without symmetry. The comparison of optimal costs uses the target and its dual |
| Section 6, one randomized tree for all coordinates | proved | `exists_dominated`, `exists_transfer` | the separation argument and the transfer |
| Section 7, existence of the optima | proved | `exists_edge`, `optima_attained` | the statement in `Challenge.lean`, without compactness |
| Section 7, the gains `g(v)` | replaced | `Le.loss_le`, `loss_sup` | more nodes never increase the loss, and the loss is additive for unions and intersections |
| Section 7, two nested sets suffice | proved | `exists_nested_opt` | an optimal mixture of two nested shapes, with the optimal price |
| Section 7, cyclic blocks in preorder | replaced | `exists_rounds`, `exists_round_mixture` | a shape between the two with at least the proportional share of the gain and at most `h - 1` further nodes, built from the root |
| Section 7, equality for `H_{d,d}` | proved | `rounding_bound_sharp` | the statement in `Challenge.lean` |
| Section 8, the stopping formula | proved | `exists_shape_len`, `stopPosterior_eq`, `vote_stopping_formula` | stopping rules are shapes, and the conditional probabilities agree |
| Section 8, the table of contributions | proved | `loss_threshold`, `loss_vote_odd`, `loss_vote_even`, `walk_even`, `two_mul_walk` | the loss of every shape in terms of its nodes with margin zero, and the capacities |
| Section 8, successive contributions halve | proved | `splitGain_succ_le` | the statement for the odd votes |
| Section 8, the estimates (7) | replaced | `centralProb_bounds`, `centralProb_sq_bounds` | `u_i² (i + 1/4) ≤ 1/π ≤ u_i² (i + 1/4)(1 + 1/i²)` for `i ≥ 1`, and `1/π ≤ u_i² (i + 1) ≤ 1` |
| Section 8, the recurrence (8) | proved | `arcMass_sub` | the identity |
| Section 8, the estimate (6) | proved | `arcMass_lt`, `lt_arcMass` | both strict inequalities, from the sharper `arcMass_le` |
| Section 8, `n + 1 ≤ p ≤ n + 2` | proved | `arcLevel_bounds` | the statement |
| Section 8, the lower bound | replaced | `adv_le`, `centralBinom_lt_randSize`, `le_randSize_vote` | a linear inequality for each shape of an odd vote. If `C_m(q + 1) < 1 - 2ε`, the odd vote has size more than `c_q`. The even votes follow from (9) |
| Section 9, the best tree of a given depth | proved | `depthErr_eq_loss`, `card_firstRule`, `depth_law` | the statement in `Challenge.lean` |
| Section 9, the induction over two grids | replaced | `loss_full_le_vote`, `loss_full_le_worst` | the maximality of the vote, from the comparison of prices on an odd number of bits |
| Section 9, the formula with `p_j` | proved | `loss_full_threshold`, `worst_depth_error` | the statement in `Challenge.lean` |
| Section 10, the majority after the first bits | proved | `isOrderedMonotone_prefixTarget`, `exists_small_shape` | it is ordered monotone, and has an exact tree with at most `binom(r+1, ⌊(r+1)/2⌋)` leaves |
| Section 10, the upper bound | proved | `loss_full_level`, `treeSize_le_level`, `finite_size_bounds` | `T_ε(f) ≤ c_p` for every target in `R_d` |
| Section 10, the uniform law and the logarithm | proved | `size_chain`, `abs_logb_sub_le`, `uniform_size_law`, `log_size_law`, `uniform_exponent`, `vote_size_fixed_error` | the statements in `Challenge.lean` |
| Section 11, inequality (9) | proved | `loss_vote_node`, `randSize_odd_le` | `R_ε(V_{2m+1}) ≤ 2 R_ε(V_{2m})` |
| Section 11, equality in (9) | proved | `randSize_odd_eq`, `randSize_odd_eq_of_le` | equality for `1 - 2ε ≥ u_m`. The proof uses the optimal price of the even vote and does not move splits to the root |
| Section 11, the comparison for even dimensions | replaced | `odd_price_bound`, `price_bound`, `exists_mixture_of_prices` | the price inequality for the target with one ignored bit. The extra bit is not sampled |
| Section 11, sharpness of the factor two | proved | `even_factor_sharp` | the statement in `Challenge.lean` |
| Section 11, an ignored bit changes no optimum | replaced | `randSize_ext`, `treeSize_ext` | the equality of both sizes for `ε ≥ 0`, if the target is ordered monotone (`IsOrderedMonotone`) and the ignored bit is the last one. The proof uses it for votes only |
| Section 11, the depth cap `2j + 7` | replaced | `exists_pruned_vote`, `adv_truncate`, `exists_capped_mixture` | some optimal mixture has this depth. That every optimal mixture has it is not stated |
| Section 11, the comparison and the additive term | proved | `target_le_budget`, `comparison_to_vote`, `centralIndex_lt`, `additive_term_expansion` | the statements in `Challenge.lean` |
| Section 11, the ratio in odd dimensions | proved | `ratio_bound`, `odd_ratio_limit` | the statement in `Challenge.lean`, with an explicit error |
| Section 11, depth of a deterministic optimum | proved | `Shape.exists_add_prefix`, `Shape.exists_between`, `Shape.nodes_deep`, `odd_vote_depth` | the statement in `Challenge.lean` |
| Section 12, limits of `F_{m,n}` by compactness | replaced | `oddDual_bounds`, `oddDual_window`, `limitDual_bounds`, `randSize_limit` | the limits of the dual values, and from them the limit of the optimal sizes, uniformly for bounded requirements |
| Section 12, the comparisons (10) and (11) | replaced | `best_add_le`, `le_best_add`, `band_le_central`, `tail_le_one` | the same comparisons at a fixed price |
| Section 12, the rate for `Q_K` | proved | `windowCost_eq`, `feasible_of_le`, `windowCost_close` | `Q_K(z)` is finite and within `9 * 2^(-K)` of `F(z)`, for `\|z\| ≤ H` and large `K` |
| Section 12, `F` is convex, continuous and positive, and (12) | proved | `convexOn_leadF`, `continuous_leadF`, `leadF_pos`, `leadF_add_one` | these four properties |
| Section 12, the linear interval | proved | `best_price_two`, `Shape.exists_extend`, `exists_two_optima`, `exists_linear_interval`, `leadF_not_exponential` | the interval of length `1/4`, and that `4^(-z) F(z)` is not constant |
| Section 13, the expansion of `C_m(n)` | replaced | `arcMass_close`, `arcA_sub_bounds` | `\|C_m(n) - A((n - 1/4)/(m + 1/2))\| ≤ 1/n² + 1/(m + 1 - n)²`, and bounds for differences of `A` |
| Section 13, the phase | replaced | `relAdv_bounds`, `tendsto_relAdv_sub_phase` | the difference tends to zero uniformly on compact sets of errors. The rate `O(1/m)` is not stated |
| Section 13, the leading factor | proved | `tendsto_oddVote`, `tendsto_randVote`, `tendsto_dim_div_unit`, `leading_factor` | the statement in `Challenge.lean` |
| Section 13, the two votes | proved | `VoteSizeFacts.ratio`, `VoteSizeFacts.odd_even`, `VoteSizeFacts.liminf`, `VoteSizeFacts.average`, `vote_pair_comparison` | the statement in `Challenge.lean` |
| Section 14, the halfspace with weights 3, 3, 2, 2 | proved | `isHalfspace_fourBits`, `fourBits_dearer` | the least costs are 6 for the halfspace and 5 for both votes |
| Section 14, the finite checks of `verify.py` | not formalized | none | the proof does not use them, and no claim rests on them |
