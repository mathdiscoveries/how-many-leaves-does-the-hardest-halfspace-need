# Formalization status

**Remaining barriers: 0 of 27 compared theorems. External hypotheses: 0.**

`Challenge.lean` states the 27 theorems, with `sorry` in place of each proof. The library `UniformDecisionTreeSizeLawHardest/`,
which `Solution.lean` imports, proves all 27. The table gives the state in the library and the library module with the proof.

| Theorem | State in the library | Library module |
|---|---|---|
| `hardest_halfspace_size_law` | proved, without extra hypotheses | `Ratio` |
| `finite_size_bounds` | proved, without extra hypotheses | `FiniteBounds` |
| `uniform_size_law` | proved, without extra hypotheses | `SizeLaw` |
| `log_size_law` | proved, without extra hypotheses | `SizeLaw` |
| `uniform_exponent` | proved, without extra hypotheses | `SizeLaw` |
| `vote_size_fixed_error` | proved, without extra hypotheses | `SizeLaw` |
| `vote_stopping_formula` | proved, without extra hypotheses | `Stopping` |
| `zero_error_bound` | proved, without extra hypotheses | `ZeroErrorMax` |
| `zero_error_maximum` | proved, without extra hypotheses | `ZeroErrorMax` |
| `profile_criterion` | proved, without extra hypotheses | `Transfer` |
| `odd_vote_transfer` | proved, without extra hypotheses | `Transfer` |
| `exists_ordered_tree` | proved, without extra hypotheses | `Relabel` |
| `comparison_to_vote` | proved, without extra hypotheses | `Comparison` |
| `additive_term_expansion` | proved, without extra hypotheses | `Ratio` |
| `odd_ratio_limit` | proved, without extra hypotheses | `Ratio` |
| `odd_vote_depth` | proved, without extra hypotheses | `OptimalDepth` |
| `rounding_bound` | proved, without extra hypotheses | `Rounding` |
| `rounding_bound_sharp` | proved, without extra hypotheses | `Rounding` |
| `even_factor_sharp` | proved, without extra hypotheses | `OptimalDepth` |
| `leading_factor` | proved, without extra hypotheses | `LeadingFactor` |
| `vote_pair_comparison` | proved, without extra hypotheses | `Pairs` |
| `depth_law` | proved, without extra hypotheses | `DepthLaw` |
| `worst_depth_error` | proved, without extra hypotheses | `DepthLaw` |
| `optima_attained` | proved, without extra hypotheses | `Window` |
| `node_counts` | proved, without extra hypotheses | `Relabel` |
| `treeSize_eq_unrestricted` | proved, without extra hypotheses | `Relabel` |
| `halfspace_admissible` | proved, without extra hypotheses | `Relabel` |

`UniformDecisionTreeSizeLawHardest/Verify.lean` prints the axioms of each declaration explicitly listed in that file: these 27
theorems, other library declarations and the tests in `Sanity.lean`. They use only `propext`, `Classical.choice` and
`Quot.sound`. The library contains no `sorry`, and the package uses no `native_decide`.

## What is not formalized

Section 14 of `sources/proof.md` describes finite checks with the program `sources/verify.py`. The proof does not use them,
and no theorem of this package rests on them. The example at the start of that section, a halfspace that costs more than
both votes at certain prices, is proved in the library as `fourBits_dearer`, for the trees that ask the bits in the given
order. It is not among the 27 theorems.

## What the results leave open

These questions are outside the statements above, and nothing in the package claims an answer.

* Whether M_ε = T_ε(V_d) for every odd d and every error.
* Whether in even dimensions the largest size, for randomized or for deterministic trees, is always attained by the vote of
  all bits or by the vote that ignores one bit.
* The best constants in the size law. The library proves it with the constants 1/128 and 24, which are not optimized.
