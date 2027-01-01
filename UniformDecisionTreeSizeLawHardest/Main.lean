/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import UniformDecisionTreeSizeLawHardest.Defs
public import UniformDecisionTreeSizeLawHardest.Basic
public import UniformDecisionTreeSizeLawHardest.Shapes
public import UniformDecisionTreeSizeLawHardest.Relabel
public import UniformDecisionTreeSizeLawHardest.Edge
public import UniformDecisionTreeSizeLawHardest.ShapeOrder
public import UniformDecisionTreeSizeLawHardest.Thresholds
public import UniformDecisionTreeSizeLawHardest.Rounding
public import UniformDecisionTreeSizeLawHardest.ZeroError
public import UniformDecisionTreeSizeLawHardest.ZeroErrorMax
public import UniformDecisionTreeSizeLawHardest.Isoper
public import UniformDecisionTreeSizeLawHardest.Support
public import UniformDecisionTreeSizeLawHardest.Prices
public import UniformDecisionTreeSizeLawHardest.Transfer
public import UniformDecisionTreeSizeLawHardest.VoteGains
public import UniformDecisionTreeSizeLawHardest.DepthLaw
public import UniformDecisionTreeSizeLawHardest.Stopping
public import UniformDecisionTreeSizeLawHardest.CentralBinomial
public import UniformDecisionTreeSizeLawHardest.Quantile
public import UniformDecisionTreeSizeLawHardest.OddEven
public import UniformDecisionTreeSizeLawHardest.Predictor
public import UniformDecisionTreeSizeLawHardest.FiniteBounds
public import UniformDecisionTreeSizeLawHardest.SizeLaw
public import UniformDecisionTreeSizeLawHardest.DepthCap
public import UniformDecisionTreeSizeLawHardest.Comparison
public import UniformDecisionTreeSizeLawHardest.Ratio
public import UniformDecisionTreeSizeLawHardest.OptimalDepth
public import UniformDecisionTreeSizeLawHardest.Priced
public import UniformDecisionTreeSizeLawHardest.Window
public import UniformDecisionTreeSizeLawHardest.DualWindow
public import UniformDecisionTreeSizeLawHardest.DualLimit
public import UniformDecisionTreeSizeLawHardest.LeadF
public import UniformDecisionTreeSizeLawHardest.Phase
public import UniformDecisionTreeSizeLawHardest.LeadingFactor
public import UniformDecisionTreeSizeLawHardest.Pairs
public import UniformDecisionTreeSizeLawHardest.Scope

/-!
# The library

This module imports all proof modules. They prove the 27 theorems that `Challenge.lean` states with placeholders for the
proofs.

* `Relabel`: `exists_ordered_tree`, `node_counts`, `treeSize_eq_unrestricted`, `halfspace_admissible`.
* `Rounding`: `rounding_bound`, `rounding_bound_sharp`.
* `ZeroErrorMax`: `zero_error_bound`, `zero_error_maximum`.
* `Transfer`: `profile_criterion`, `odd_vote_transfer`.
* `DepthLaw`: `depth_law`, `worst_depth_error`.
* `Stopping`: `vote_stopping_formula`.
* `FiniteBounds`: `finite_size_bounds`.
* `SizeLaw`: `uniform_size_law`, `log_size_law`, `uniform_exponent`, `vote_size_fixed_error`.
* `Comparison`: `comparison_to_vote`.
* `Ratio`: `additive_term_expansion`, `odd_ratio_limit`, `hardest_halfspace_size_law`.
* `OptimalDepth`: `odd_vote_depth`, `even_factor_sharp`.
* `Window`: `optima_attained`.
* `LeadingFactor`: `leading_factor`.
* `Pairs`: `vote_pair_comparison`.
-/
