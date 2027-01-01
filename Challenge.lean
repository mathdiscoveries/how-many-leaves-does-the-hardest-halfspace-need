/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Probability.ProbabilityMassFunction.Basic

/-!
# The uniform decision-tree size law for the hardest halfspaces at every error level

Let `X` be uniform on the inputs of `d ≥ 1` bits. A decision tree asks one bit at each internal node, and its size is its
number of leaves. For `0 ≤ ε < 1/2` let `T_ε(f)` be the least size of a tree that differs from the target `f` with
probability at most `ε`, and `R_ε(f)` the least mean size of a randomized tree with this property. Let `V_d` be the vote
of all `d` bits, and `t = cos²(π ε)`.

* **Size law.** The largest `T_ε(f)` of a halfspace `f` on `d` bits and `T_ε(V_d)` both lie between absolute positive
  multiples of `2^(t d) / √(1 + t d)`, for all `d ≥ 1` and `0 ≤ ε < 1/2`. In odd dimensions their ratio tends to `1`
  whenever `T_ε(V_d)` tends to infinity.
* **Zero error.** The largest `T_0(f)` of a target `f` that is nondecreasing in every bit, and also of a halfspace `f`, is
  `binom(d+1, ⌊(d+1)/2⌋)`, with all maximizers.
* **Profiles.** A criterion for when every randomized tree for a threshold can be matched, in error and in the mean
  number of nodes at each depth, by a randomized tree for `f` that asks the bits in a fixed order.
* **Leading factor.** For errors in a compact subset of `(0, 1/2)`, the vote size divided by `binom(2n, n) / b_d`, with
  `n = ⌊⌊d/2⌋ t⌋` and `b_d` equal to `1` for odd and `2` for even `d`, is a positive convex function of an explicit phase,
  up to `o(1)`.
* **Depth law.** The worst error of the best tree of depth `r`, for every `0 ≤ r ≤ d`.

The results hold for all halfspaces, and also for the class `R_d` of all targets that are nondecreasing and ordered
after a permutation and complementation of the bits. This file only states the results, and its proofs are placeholders.
The library that `Solution.lean` imports proves them.
-/

@[expose] public section

noncomputable section

namespace VoteTrees

open Filter Topology

/-! ## 1. Decision trees

An input is a function `x : Fin d → Bool`, where `true` is the bit `1`. A target is a function from these inputs
to `Bool`. The bits are numbered `0, ..., d - 1`. -/

/-- A finite full binary decision tree on `d` bits. `leaf b` returns the bit `b`. `node i zero one` asks bit `i`
and continues with `zero` if it is `0` and with `one` if it is `1`. A single leaf is allowed. -/
inductive DTree (d : ℕ) where
  /-- Return `b`. -/
  | leaf (b : Bool) : DTree d
  /-- Ask bit `i`, then follow the subtree for its value. -/
  | node (i : Fin d) (zero one : DTree d) : DTree d

namespace DTree

variable {d : ℕ}

/-- The bit that the tree returns on the input `x`. -/
def eval : DTree d → (Fin d → Bool) → Bool
  | leaf b, _ => b
  | node i zero one, x => if x i = true then one.eval x else zero.eval x

/-- The number of leaves of the whole tree. -/
def leaves : DTree d → ℕ
  | leaf _ => 1
  | node _ zero one => zero.leaves + one.leaves

/-- `a_j(g)`, the number of internal nodes at depth `j`. The root has depth `0`. -/
def splitsAt : DTree d → ℕ → ℕ
  | leaf _, _ => 0
  | node _ _ _, 0 => 1
  | node _ zero one, j + 1 => zero.splitsAt j + one.splitsAt j

/-- The largest depth of a leaf. -/
def depth : DTree d → ℕ
  | leaf _ => 0
  | node _ zero one => max zero.depth one.depth + 1

/-- `τ_g(x)`, the number of questions that the tree asks on the input `x`. -/
def asked : DTree d → (Fin d → Bool) → ℕ
  | leaf _, _ => 0
  | node i zero one, x => (if x i = true then one.asked x else zero.asked x) + 1

/-- The set of all bits that the tree asks at some node. -/
def queries : DTree d → Finset (Fin d)
  | leaf _ => ∅
  | node i zero one => insert i (zero.queries ∪ one.queries)

/-- No bit is asked twice on a path: below a node that asks bit `i`, no node asks bit `i`. -/
def ReadOnce : DTree d → Prop
  | leaf _ => True
  | node i zero one => i ∉ zero.queries ∧ i ∉ one.queries ∧ zero.ReadOnce ∧ one.ReadOnce

/-- `g.OrderedFrom σ j` says that every internal node of `g` at depth `k` asks the bit `σ (j + k)`. For `j = 0` this
is an ordered tree for the order `σ 0, σ 1, ...`: it uses the next bit in this order at every internal node. -/
def OrderedFrom (σ : Equiv.Perm (Fin d)) : DTree d → ℕ → Prop
  | leaf _, _ => True
  | node i zero one, j => ((σ.symm i : Fin d) : ℕ) = j ∧ zero.OrderedFrom σ (j + 1) ∧ one.OrderedFrom σ (j + 1)

end DTree

section Errors

variable {d : ℕ}

/-- The probability that the tree `g` and the target `f` differ on a uniformly random input. -/
def err (g : DTree d) (f : (Fin d → Bool) → Bool) : ℝ :=
  ((Finset.univ.filter fun x : Fin d → Bool => g.eval x ≠ f x).card : ℝ) / 2 ^ d

/-- A randomized tree: a probability distribution on the trees that ask no bit twice on a path. It is drawn
independently of the input. Point masses are included. -/
def IsRandomTree (G : PMF (DTree d)) : Prop := ∀ g ∈ G.support, g.ReadOnce

/-- A randomized ordered tree for the order `σ 0, σ 1, ...`. -/
def IsRandomOrderedTree (σ : Equiv.Perm (Fin d)) (G : PMF (DTree d)) : Prop :=
  ∀ g ∈ G.support, g.OrderedFrom σ 0

/-- The mean of `F g` for a tree `g` drawn from `G`. -/
def mean (G : PMF (DTree d)) (F : DTree d → ℝ) : ℝ := ∑' g, (G g).toReal * F g

/-- `P(G(X) ≠ f(X))` for a tree drawn from `G` and an independent uniform input `X`: the mean over `G` of the error of
the drawn tree. -/
def meanErr (G : PMF (DTree d)) (f : (Fin d → Bool) → Bool) : ℝ := mean G fun g => err g f

/-- `E a_j(G)`, the mean number of internal nodes at depth `j`. -/
def meanSplits (G : PMF (DTree d)) (j : ℕ) : ℝ := mean G fun g => (g.splitsAt j : ℝ)

/-- The mean number of leaves. -/
def meanLeaves (G : PMF (DTree d)) : ℝ := mean G fun g => (g.leaves : ℝ)

/-- The profile inequality `P_f(F) ≤ P_h(G)` in every coordinate: the error of `F` against `f` is at most the error of
`G` against `h`, and at each depth `j < d` the mean number of internal nodes of `F` is at most that of `G`. -/
def ProfileLE (F : PMF (DTree d)) (f : (Fin d → Bool) → Bool) (G : PMF (DTree d))
    (h : (Fin d → Bool) → Bool) : Prop :=
  meanErr F f ≤ meanErr G h ∧ ∀ j < d, meanSplits F j ≤ meanSplits G j

/-- `T_ε(f)`, the least number of leaves of a tree with error at most `ε` against `f`. For `ε ≥ 0` it is a minimum,
see `optima_attained`. For `ε < 0` no tree has such an error, and the value is `0`. -/
def treeSize (ε : ℝ) (f : (Fin d → Bool) → Bool) : ℕ :=
  sInf {L | ∃ g : DTree d, g.ReadOnce ∧ err g f ≤ ε ∧ g.leaves = L}

/-- `R_ε(f)`, the least mean number of leaves of a randomized tree with error at most `ε` against `f`. For `ε ≥ 0` it
is a minimum, see `optima_attained`. For `ε < 0` no randomized tree has such an error, and the value is `0`. -/
def randSize (ε : ℝ) (f : (Fin d → Bool) → Bool) : ℝ :=
  sInf {L | ∃ G : PMF (DTree d), IsRandomTree G ∧ meanErr G f ≤ ε ∧ meanLeaves G = L}

/-- `D_r(f)`, the least error of a tree of depth at most `r`. It is a minimum, see `optima_attained`. -/
def depthErr (r : ℕ) (f : (Fin d → Bool) → Bool) : ℝ :=
  sInf {e | ∃ g : DTree d, g.ReadOnce ∧ g.depth ≤ r ∧ err g f = e}

end Errors

/-! ## 2. Targets -/

section Targets

variable {d : ℕ}

/-- `f` is a halfspace: `f(x) = 1` exactly if `∑ i, w i * x i ≥ θ`, for some real weights `w` and a real threshold `θ`.
All weights may vanish. -/
def IsHalfspace (f : (Fin d → Bool) → Bool) : Prop :=
  ∃ (w : Fin d → ℝ) (θ : ℝ), ∀ x, f x = true ↔ θ ≤ ∑ i, if x i = true then w i else 0

/-- The original input with the transformed coordinates `y`: bit `σ k` of the original input is `y k`, complemented
if `c (σ k)` is true. -/
def recode (σ : Equiv.Perm (Fin d)) (c : Fin d → Bool) (y : Fin d → Bool) : Fin d → Bool :=
  fun i => xor (y (σ.symm i)) (c i)

/-- `f` is nondecreasing in every bit, and for `i < j` moving a one from the later bit `j` to the earlier bit `i` never
lowers the value: `f(x_i = 0, x_j = 1) ≤ f(x_i = 1, x_j = 0)`, with the other bits fixed arbitrarily. -/
def IsOrderedMonotone (f : (Fin d → Bool) → Bool) : Prop :=
  Monotone f ∧ ∀ i j : Fin d, i < j → ∀ x : Fin d → Bool,
    f (Function.update (Function.update x i false) j true) ≤
      f (Function.update (Function.update x i true) j false)

/-- The order `σ 0, σ 1, ...` of the bits, with the bits `i` complemented for which `c i` is true, is admissible for
`f`: in these transformed coordinates `f` satisfies `IsOrderedMonotone`. -/
def IsAdmissible (f : (Fin d → Bool) → Bool) (σ : Equiv.Perm (Fin d)) (c : Fin d → Bool) : Prop :=
  IsOrderedMonotone fun y => f (recode σ c y)

/-- `f` belongs to the class `R_d`: some order of the bits, with some of them complemented, is admissible for `f`. The two
constants belong to it. -/
def HasAdmissibleOrder (f : (Fin d → Bool) → Bool) : Prop :=
  ∃ (σ : Equiv.Perm (Fin d)) (c : Fin d → Bool), IsAdmissible f σ c

/-- `C` is one of the two classes `𝒞_d` of the results: all halfspaces `H_d`, or the class `R_d`. -/
def IsTargetClass (C : Set ((Fin d → Bool) → Bool)) : Prop :=
  C = {f | IsHalfspace f} ∨ C = {f | HasAdmissibleOrder f}

/-- The number of ones among the first `m` bits. -/
def ones (x : Fin d → Bool) (m : ℕ) : ℕ :=
  (Finset.univ.filter fun i : Fin d => (i : ℕ) < m ∧ x i = true).card

/-- `M_ε(C)`, the largest `T_ε(f)` for `f` in `C`. For `ε ≥ 0` it is a maximum over each of the two classes, see
`optima_attained`. For `ε < 0` the value is `0`. -/
def worstTreeSize (C : Set ((Fin d → Bool) → Bool)) (ε : ℝ) : ℕ := sSup (treeSize ε '' C)

/-- `W_ε(C)`, the largest `R_ε(f)` for `f` in `C`. For `ε ≥ 0` it is a maximum over each of the two classes, see
`optima_attained`. For `ε < 0` the value is `0`. -/
def worstRandSize (C : Set ((Fin d → Bool) → Bool)) (ε : ℝ) : ℝ := sSup (randSize ε '' C)

/-- The largest `D_r(f)` for `f` in `C`. It is a maximum over each of the two classes, see `optima_attained`. -/
def worstDepthErr (C : Set ((Fin d → Bool) → Bool)) (r : ℕ) : ℝ := sSup (depthErr r '' C)

/-- The fraction of the inputs that `f` labels `1`. -/
def posFrac (f : (Fin d → Bool) → Bool) : ℝ :=
  ((Finset.univ.filter fun x : Fin d → Bool => f x = true).card : ℝ) / 2 ^ d

/-- `μ_j`: for `j ≤ d` the fraction of the inputs with exactly `j` ones that `f` labels `1`, and `1` for `j > d`. -/
def layerMean (f : (Fin d → Bool) → Bool) (j : ℕ) : ℝ :=
  if j ≤ d then
    ((Finset.univ.filter fun x : Fin d → Bool => ones x d = j ∧ f x = true).card : ℝ) / (d.choose j : ℝ)
  else 1

/-- `B(f) = ∑_{j=0}^{d+1} (μ_j - μ_{j-1}) * binom(d+1, j)`, with `μ_{-1} = 0` and `μ_{d+1} = 1`. -/
def sizeBound (f : (Fin d → Bool) → Bool) : ℝ :=
  ∑ j ∈ Finset.range (d + 2),
    (layerMean f j - if j = 0 then 0 else layerMean f (j - 1)) * ((d + 1).choose j : ℝ)

end Targets

/-- `H_{m,k}` on `d` bits: at least `k` ones among the first `m` bits. For `m ≤ d` the values `k = 0` and `k = m + 1`
give the two constants. The bits after the first `m` are ignored. -/
def threshold (d m k : ℕ) (x : Fin d → Bool) : Bool := decide (k ≤ ones x m)

/-- `V_m = H_{m,⌈m/2⌉}` on `d` bits, the vote of the first `m` bits. The vote of all bits is `vote d d`. -/
def vote (d m : ℕ) : (Fin d → Bool) → Bool := threshold d m ((m + 1) / 2)

/-- `f` is a central threshold of all `d` bits: at least `k` ones with `k = ⌈d/2⌉` or `k = ⌊d/2⌋ + 1`. For odd `d` both
numbers are `(d+1)/2`. For even `d` they are `d/2` and `d/2 + 1`. -/
def IsCentral {d : ℕ} (f : (Fin d → Bool) → Bool) : Prop :=
  f = threshold d d ((d + 1) / 2) ∨ f = threshold d d (d / 2 + 1)

/-! ## 3. The numbers in the size law -/

/-- `t = cos²(π ε)`. -/
def cosSq (ε : ℝ) : ℝ := Real.cos (Real.pi * ε) ^ 2

/-- The scale `2^(t d) / √(1 + t d)` with `t = cos²(π ε)`. -/
def sizeScale (d : ℕ) (ε : ℝ) : ℝ := (2 : ℝ) ^ (cosSq ε * d) / √(1 + cosSq ε * d)

/-- `n = ⌊m t⌋` with `m = ⌊d/2⌋` and `t = cos²(π ε)`. -/
def baseLevel (d : ℕ) (ε : ℝ) : ℕ := ⌊((d / 2 : ℕ) : ℝ) * cosSq ε⌋₊

/-- `u_j = binom(2j, j) / 4^j`. -/
def centralProb (j : ℕ) : ℝ := (j.centralBinom : ℝ) / 4 ^ j

/-- `C_m(i) = ∑_{0 ≤ j < i} u_j u_{m-j}`, for `0 ≤ i ≤ m + 1`. -/
def arcMass (m i : ℕ) : ℝ := ∑ j ∈ Finset.range i, centralProb j * centralProb (m - j)

/-- `p`, the least `i` with `C_m(i) ≥ 1 - 2 ε`, where `m = ⌊d/2⌋`. For `0 ≤ ε` it exists and is at most `m + 1`, because
`C_m(m + 1) = 1`, see `finite_size_bounds`. -/
def arcLevel (d : ℕ) (ε : ℝ) : ℕ := sInf {i | 1 - 2 * ε ≤ arcMass (d / 2) i}

/-- `b_d`, which is `1` for odd `d` and `2` for even `d`. -/
def parityFactor (d : ℕ) : ℝ := if Odd d then 1 else 2

/-- `B_* = b_d R_ε(V_d)`. -/
def voteBudget (d : ℕ) (ε : ℝ) : ℝ := parityFactor d * randSize ε (vote d d)

/-- The least `j ≥ 0` with `binom(2j, j) ≥ x`. It exists for every real `x`, because these numbers are unbounded. -/
def centralIndex (x : ℝ) : ℕ := sInf {j | x ≤ (j.centralBinom : ℝ)}

/-! ## 4. Stopping rules and prefixes -/

section Stopping

variable {d : ℕ}

/-- `τ` maps the inputs to `{0, ..., d}`, and `{τ = j}` depends only on the first `j` bits: if `y` agrees with `x` in the
first `τ x` bits, then `τ y = τ x`. -/
def IsStoppingRule (τ : (Fin d → Bool) → ℕ) : Prop :=
  (∀ x, τ x ≤ d) ∧ ∀ x y, (∀ i : Fin d, (i : ℕ) < τ x → y i = x i) → τ y = τ x

/-- `q(x) = P(f(X) = 1 | τ = τ(x), S_τ = S_τ(x))` for a uniform input `X`, where `S_j` is the number of ones among the
first `j` bits. -/
def stopPosterior (f : (Fin d → Bool) → Bool) (τ : (Fin d → Bool) → ℕ) (x : Fin d → Bool) : ℝ :=
  ((Finset.univ.filter fun y : Fin d → Bool =>
      (τ y = τ x ∧ ones y (τ y) = ones x (τ x)) ∧ f y = true).card : ℝ) /
    ((Finset.univ.filter fun y : Fin d → Bool => τ y = τ x ∧ ones y (τ y) = ones x (τ x)).card : ℝ)

/-- `E min(q, 1 - q)` for a uniform input. -/
def stopErr (f : (Fin d → Bool) → Bool) (τ : (Fin d → Bool) → ℕ) : ℝ :=
  (∑ x, min (stopPosterior f τ x) (1 - stopPosterior f τ x)) / 2 ^ d

/-- `E 2^τ` for a uniform input. -/
def stopCost (τ : (Fin d → Bool) → ℕ) : ℝ := (∑ x, (2 : ℝ) ^ τ x) / 2 ^ d

/-- The more likely value of `f` given the bits `σ 0, ..., σ (r - 1)` of `x`, with ties returned as `1`: at least half of
the inputs `y` that agree with `x` in these bits have `f y = 1`. -/
def prefixRule (σ : Equiv.Perm (Fin d)) (r : ℕ) (f : (Fin d → Bool) → Bool) (x : Fin d → Bool) : Bool :=
  decide ((Finset.univ.filter fun y : Fin d → Bool => ∀ k : Fin d, (k : ℕ) < r → y (σ k) = x (σ k)).card ≤
    2 * (Finset.univ.filter fun y : Fin d → Bool =>
      (∀ k : Fin d, (k : ℕ) < r → y (σ k) = x (σ k)) ∧ f y = true).card)

/-- The probability that `prefixRule σ r f` and `f` differ on a uniform input. -/
def prefixErr (σ : Equiv.Perm (Fin d)) (r : ℕ) (f : (Fin d → Bool) → Bool) : ℝ :=
  ((Finset.univ.filter fun x : Fin d → Bool => prefixRule σ r f x ≠ f x).card : ℝ) / 2 ^ d

end Stopping

/-- `p_j = P(Z ≥ ⌈a/2⌉ - j)`, where `Z` is binomial with `s` trials of success probability `1/2`. The condition is
written as `⌈a/2⌉ ≤ Z + j`. -/
def restProb (s a j : ℕ) : ℝ :=
  (∑ i ∈ (Finset.range (s + 1)).filter fun i => (a + 1) / 2 ≤ i + j, (s.choose i : ℝ)) / 2 ^ s

/-! ## 5. The leading factor -/

/-- The total reward of a tree whose root has depth `j` and margin `s`. The margin rises by one after the answer `1` and
falls by one after the answer `0`. An internal node of depth `2 (K + l)` with margin zero has the reward `4^(-l)`, and
all other nodes have the reward `0`. The sum is over all nodes, whatever their probability. In terms of the
depth `j = 2 (K + l)` the exponent `-l` is `K - j/2`. -/
def DTree.zeroReward {d : ℕ} (K : ℕ) : DTree d → ℕ → ℤ → ℝ
  | DTree.leaf _, _, _ => 0
  | DTree.node _ zero one, j, s =>
      (if s = 0 ∧ Even j then (4 : ℝ) ^ ((K : ℤ) - ((j / 2 : ℕ) : ℤ)) else 0) +
        zero.zeroReward K (j + 1) (s - 1) + one.zeroReward K (j + 1) (s + 1)

/-- A choice of one distribution for each initial margin `2i`, `-2K ≤ i ≤ 2K`, on the ordered trees on `4K + 1` bits.
Such trees have depth at most `4K + 1`. The index `k` in `Fin (4K + 1)` stands for `i = k - 2K`. The labels of the
leaves play no role. -/
def IsWindowForest (K : ℕ) (μ : Fin (4 * K + 1) → PMF (DTree (4 * K + 1))) : Prop :=
  ∀ k, IsRandomOrderedTree 1 (μ k)

/-- The sum over the initial margins of the mean number of internal nodes, multiplied by `4^(-K)`. -/
def forestCost (K : ℕ) (μ : Fin (4 * K + 1) → PMF (DTree (4 * K + 1))) : ℝ :=
  (∑ k, mean (μ k) fun g => ∑ j ∈ Finset.range (4 * K + 1), (g.splitsAt j : ℝ)) / 4 ^ K

/-- The sum over the initial margins `2 (k - 2K)` of the mean total reward, multiplied by `4^(-K)`. -/
def forestReward (K : ℕ) (μ : Fin (4 * K + 1) → PMF (DTree (4 * K + 1))) : ℝ :=
  (∑ k, mean (μ k) fun g => g.zeroReward K 0 (2 * (((k : ℕ) : ℤ) - 2 * (K : ℤ)))) / 4 ^ K

/-- `Q_K(z)`, the least cost of such a choice whose reward is at least `K + z`, and `∞` if there is none. If it is
finite, it is a minimum, see `optima_attained`. -/
def windowCost (K : ℕ) (z : ℝ) : ENNReal :=
  ⨅ (μ : Fin (4 * K + 1) → PMF (DTree (4 * K + 1)))
    (_ : IsWindowForest K μ ∧ (K : ℝ) + z ≤ forestReward K μ), ENNReal.ofReal (forestCost K μ)

/-- The argument `{m t} + 1/4 + t/2` of the leading factor, where `m = ⌊d/2⌋`, `t = cos²(π ε)` and `{y} = y - ⌊y⌋`. -/
def phase (d : ℕ) (ε : ℝ) : ℝ := Int.fract (((d / 2 : ℕ) : ℝ) * cosSq ε) + 1 / 4 + cosSq ε / 2

/-- The unit `binom(2n, n) / b_d` of the leading term, with `n = ⌊m t⌋`. -/
def leadUnit (d : ℕ) (ε : ℝ) : ℝ := ((baseLevel d ε).centralBinom : ℝ) / parityFactor d

/-- `S d a` is a size of the vote of the first `a` bits on `d` bits at the error `ε`: either `T_ε(V_a)` for all `d`, `a`,
or `R_ε(V_a)` for all `d`, `a`. -/
def IsVoteSize (ε : ℝ) (S : ℕ → ℕ → ℝ) : Prop :=
  (S = fun d a => (treeSize ε (vote d a) : ℝ)) ∨ S = fun d a => randSize ε (vote d a)

/-! ## 6. The uniform size law -/

/-- **The main result.**
1. There is an absolute constant `K` such that for all `d ≥ 1`, `0 ≤ ε < 1/2` and every halfspace `f` on `d` bits,
   `T_ε(f) ≤ K * T_ε(V_d)`, where `V_d` is the vote of all bits.
2. There are absolute constants `0 < a ≤ A` such that for all `d ≥ 1` and `0 ≤ ε < 1/2`, with `t = cos²(π ε)`, both
   `T_ε(V_d)` and the largest `T_ε(f)` of a halfspace `f` lie between `a * 2^(t d) / √(1 + t d)` and
   `A * 2^(t d) / √(1 + t d)`.
3. Along every sequence of odd dimensions and errors in `[0, 1/2)` for which `T_ε(V_d)` tends to infinity, the ratio of
   the largest `T_ε(f)` of a halfspace to `T_ε(V_d)` tends to `1`. -/
theorem hardest_halfspace_size_law :
    (∃ K : ℝ, ∀ d : ℕ, 1 ≤ d → ∀ ε : ℝ, 0 ≤ ε → ε < 1 / 2 → ∀ f : (Fin d → Bool) → Bool, IsHalfspace f →
      (treeSize ε f : ℝ) ≤ K * (treeSize ε (vote d d) : ℝ)) ∧
    (∃ a A : ℝ, 0 < a ∧ a ≤ A ∧ ∀ d : ℕ, 1 ≤ d → ∀ ε : ℝ, 0 ≤ ε → ε < 1 / 2 →
      a * sizeScale d ε ≤ (treeSize ε (vote d d) : ℝ) ∧
      (treeSize ε (vote d d) : ℝ) ≤ A * sizeScale d ε ∧
      a * sizeScale d ε ≤ (worstTreeSize {f : (Fin d → Bool) → Bool | IsHalfspace f} ε : ℝ) ∧
      (worstTreeSize {f : (Fin d → Bool) → Bool | IsHalfspace f} ε : ℝ) ≤ A * sizeScale d ε) ∧
    ∀ (ds : ℕ → ℕ) (es : ℕ → ℝ), (∀ k, Odd (ds k)) → (∀ k, 0 ≤ es k ∧ es k < 1 / 2) →
      Tendsto (fun k => (treeSize (es k) (vote (ds k) (ds k)) : ℝ)) atTop atTop →
      Tendsto (fun k => (worstTreeSize {f : (Fin (ds k) → Bool) → Bool | IsHalfspace f} (es k) : ℝ) /
        (treeSize (es k) (vote (ds k) (ds k)) : ℝ)) atTop (𝓝 1) := by
  sorry

/-- **Finite bounds.** Let `d ≥ 1`, `0 ≤ ε < 1/2`, and let `C` be the class of all halfspaces or the class `R_d`. Put
`m = ⌊d/2⌋`, `t = cos²(π ε)`, `n = ⌊m t⌋` and `c_j = binom(2j, j)`. Then `C_m(m + 1) = 1`, the least `p` with
`C_m(p) ≥ 1 - 2 ε` exists and satisfies `n + 1 ≤ p ≤ n + 2`, and
`max(1, c_{n-1}/2) ≤ R_ε(V_d) ≤ T_ε(V_d) ≤ M_ε(C) ≤ c_p ≤ c_{n+2}`. For `n = 0` the left end is `1`. There the Lean term
`n - 1` is `0`, and `max(1, c_0/2) = 1`. -/
theorem finite_size_bounds {d : ℕ} (hd : 1 ≤ d) {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε < 1 / 2)
    {C : Set ((Fin d → Bool) → Bool)} (hC : IsTargetClass C) :
    arcMass (d / 2) (d / 2 + 1) = 1 ∧
    IsLeast {i | 1 - 2 * ε ≤ arcMass (d / 2) i} (arcLevel d ε) ∧
    baseLevel d ε + 1 ≤ arcLevel d ε ∧ arcLevel d ε ≤ baseLevel d ε + 2 ∧
    max 1 (((baseLevel d ε - 1).centralBinom : ℝ) / 2) ≤ randSize ε (vote d d) ∧
    randSize ε (vote d d) ≤ (treeSize ε (vote d d) : ℝ) ∧
    treeSize ε (vote d d) ≤ worstTreeSize C ε ∧
    worstTreeSize C ε ≤ (arcLevel d ε).centralBinom ∧
    (arcLevel d ε).centralBinom ≤ (baseLevel d ε + 2).centralBinom := by
  sorry

/-- **The uniform size law for both classes and for randomized trees.** There are absolute constants `0 < a ≤ A` such
that for all `d ≥ 1`, all `0 ≤ ε < 1/2` and both classes `C`, with `t = cos²(π ε)`,
`a * 2^(t d) / √(1 + t d) ≤ R_ε(V_d) ≤ M_ε(C) ≤ A * 2^(t d) / √(1 + t d)`. -/
theorem uniform_size_law :
    ∃ a A : ℝ, 0 < a ∧ a ≤ A ∧ ∀ d : ℕ, 1 ≤ d → ∀ ε : ℝ, 0 ≤ ε → ε < 1 / 2 →
      ∀ C : Set ((Fin d → Bool) → Bool), IsTargetClass C →
        a * sizeScale d ε ≤ randSize ε (vote d d) ∧
        randSize ε (vote d d) ≤ (worstTreeSize C ε : ℝ) ∧
        (worstTreeSize C ε : ℝ) ≤ A * sizeScale d ε := by
  sorry

/-- **The logarithm of the size.** There is an absolute constant `K` such that for all `d ≥ 1`, all `0 ≤ ε < 1/2` and
both classes `C`, with `t = cos²(π ε)`, each of `log₂ M_ε(C)`, `log₂ T_ε(V_d)` and `log₂ R_ε(V_d)` differs from
`t d - (1/2) log₂(1 + t d)` by at most `K`. -/
theorem log_size_law :
    ∃ K : ℝ, ∀ d : ℕ, 1 ≤ d → ∀ ε : ℝ, 0 ≤ ε → ε < 1 / 2 →
      ∀ C : Set ((Fin d → Bool) → Bool), IsTargetClass C →
        |Real.logb 2 (worstTreeSize C ε) - (cosSq ε * d - 1 / 2 * Real.logb 2 (1 + cosSq ε * d))| ≤ K ∧
        |Real.logb 2 (treeSize ε (vote d d)) - (cosSq ε * d - 1 / 2 * Real.logb 2 (1 + cosSq ε * d))| ≤ K ∧
        |Real.logb 2 (randSize ε (vote d d)) - (cosSq ε * d - 1 / 2 * Real.logb 2 (1 + cosSq ε * d))| ≤ K := by
  sorry

/-- **The exponent, uniformly in the error.** For every `δ > 0` there is `D` such that for all `d ≥ D` with `d ≥ 1`, all
`0 ≤ ε < 1/2` and both classes `C`, with `t = cos²(π ε)`: `|log₂ M_ε(C) / d - t| ≤ δ`, and
`log₂ T_ε(f) ≤ t d + δ d` for every `f` in `C`. -/
theorem uniform_exponent (δ : ℝ) (hδ : 0 < δ) :
    ∃ D : ℕ, ∀ d : ℕ, D ≤ d → 1 ≤ d → ∀ ε : ℝ, 0 ≤ ε → ε < 1 / 2 →
      ∀ C : Set ((Fin d → Bool) → Bool), IsTargetClass C →
        |Real.logb 2 (worstTreeSize C ε) / d - cosSq ε| ≤ δ ∧
        ∀ f ∈ C, Real.logb 2 (treeSize ε f) ≤ cosSq ε * d + δ * d := by
  sorry

/-- **The vote at a fixed error.** For every fixed `0 < ε < 1/2` there are constants `0 < a ≤ A`, depending only on `ε`,
such that `a * 2^(t d) / √d ≤ T_ε(V_d) ≤ A * 2^(t d) / √d` for all `d ≥ 1`, with `t = cos²(π ε)`. -/
theorem vote_size_fixed_error (ε : ℝ) (h0 : 0 < ε) (h1 : ε < 1 / 2) :
    ∃ a A : ℝ, 0 < a ∧ a ≤ A ∧ ∀ d : ℕ, 1 ≤ d →
      a * ((2 : ℝ) ^ (cosSq ε * d) / √d) ≤ (treeSize ε (vote d d) : ℝ) ∧
      (treeSize ε (vote d d) : ℝ) ≤ A * ((2 : ℝ) ^ (cosSq ε * d) / √d) := by
  sorry

/-- **The vote as a stopping problem.** For `d ≥ 1` and `0 ≤ ε < 1/2`, the number `T_ε(V_d)` is the minimum of `E 2^τ` over
the stopping rules `τ` with `E min(q, 1 - q) ≤ ε`, where `q = P(V_d(X) = 1 | τ, S_τ)` and `S_j` is the number of ones
among the first `j` bits. -/
theorem vote_stopping_formula {d : ℕ} (hd : 1 ≤ d) {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε < 1 / 2) :
    IsLeast {L : ℝ | ∃ τ : (Fin d → Bool) → ℕ, IsStoppingRule τ ∧ stopErr (vote d d) τ ≤ ε ∧ stopCost τ = L}
      (treeSize ε (vote d d) : ℝ) := by
  sorry

/-! ## 7. Zero error -/

/-- **Zero error, the bound.** Let `d ≥ 1` and let `f` be nondecreasing in every bit. Then `T_0(f) ≤ B(f)`, with equality
exactly if `f` is the threshold `x_1 + ... + x_d ≥ k` for some `0 ≤ k ≤ d + 1`. The two constants are among these. -/
theorem zero_error_bound {d : ℕ} (hd : 1 ≤ d) (f : (Fin d → Bool) → Bool) (hf : Monotone f) :
    (treeSize 0 f : ℝ) ≤ sizeBound f ∧
      ((treeSize 0 f : ℝ) = sizeBound f ↔ ∃ k ≤ d + 1, f = threshold d d k) := by
  sorry

/-- **Zero error, the maximum.** Let `d ≥ 1` and let `C` be one of the two classes. The largest `T_0(f)` over all
functions `f` that are nondecreasing in every bit, and `M_0(C)`, are both `binom(d+1, ⌊(d+1)/2⌋)`. Among the
nondecreasing functions the maximizers are precisely the central thresholds. In `C` the maximizers are exactly the
functions that arise from a central threshold by complementing the input bits in some set, which may be empty. -/
theorem zero_error_maximum {d : ℕ} (hd : 1 ≤ d) {C : Set ((Fin d → Bool) → Bool)} (hC : IsTargetClass C) :
    IsGreatest (treeSize 0 '' {f : (Fin d → Bool) → Bool | Monotone f}) ((d + 1).choose ((d + 1) / 2)) ∧
    worstTreeSize C 0 = (d + 1).choose ((d + 1) / 2) ∧
    (∀ f : (Fin d → Bool) → Bool, Monotone f →
      (treeSize 0 f = (d + 1).choose ((d + 1) / 2) ↔ IsCentral f)) ∧
    ∀ f : (Fin d → Bool) → Bool,
      (f ∈ C ∧ treeSize 0 f = (d + 1).choose ((d + 1) / 2)) ↔
        ∃ (g : (Fin d → Bool) → Bool) (c : Fin d → Bool), IsCentral g ∧ f = fun x => g fun i => xor (x i) (c i) := by
  sorry

/-! ## 8. Profiles -/

/-- **The exact criterion.** Let `d ≥ 1`, let the order `σ` with the complemented bits `c` be admissible for `f`, and let
`h = H_{d,k}` with `0 ≤ k ≤ d + 1`. For every randomized tree `G` there is a randomized ordered tree `F` for the
order `σ` with `P_f(F) ≤ P_h(G)` in every coordinate, if and only if
`|P(h(X) = 1) - 1/2| ≤ |P(f(X) = 1) - 1/2|`. -/
theorem profile_criterion {d : ℕ} (hd : 1 ≤ d) (f : (Fin d → Bool) → Bool) (σ : Equiv.Perm (Fin d))
    (c : Fin d → Bool) (hf : IsAdmissible f σ c) (k : ℕ) (hk : k ≤ d + 1) :
    (∀ G : PMF (DTree d), IsRandomTree G →
      ∃ F : PMF (DTree d), IsRandomOrderedTree σ F ∧ ProfileLE F f G (threshold d d k)) ↔
    |posFrac (threshold d d k) - 1 / 2| ≤ |posFrac f - 1 / 2| := by
  sorry

/-- **Transfer from the vote in odd dimensions.** Let `d` be odd and let the order `σ` with the complemented bits `c` be
admissible for `f`. Then for every randomized tree `G` there is a randomized ordered tree `F` for the order `σ` with
`P_f(F) ≤ P_{V_d}(G)` in every coordinate. -/
theorem odd_vote_transfer {d : ℕ} (hd : Odd d) (f : (Fin d → Bool) → Bool) (σ : Equiv.Perm (Fin d))
    (c : Fin d → Bool) (hf : IsAdmissible f σ c) (G : PMF (DTree d)) (hG : IsRandomTree G) :
    ∃ F : PMF (DTree d), IsRandomOrderedTree σ F ∧ ProfileLE F f G (vote d d) := by
  sorry

/-- **Order within a target.** Let `d ≥ 1` and let the order `σ` with the complemented bits `c` be admissible for `f`.
Every tree that asks no bit twice on a path can be replaced by an ordered tree for the order `σ` with the same number
of internal nodes at every depth and no larger error against `f`. -/
theorem exists_ordered_tree {d : ℕ} (hd : 1 ≤ d) (f : (Fin d → Bool) → Bool) (σ : Equiv.Perm (Fin d))
    (c : Fin d → Bool) (hf : IsAdmissible f σ c) (g : DTree d) (hg : g.ReadOnce) :
    ∃ g' : DTree d, g'.OrderedFrom σ 0 ∧ (∀ j, g'.splitsAt j = g.splitsAt j) ∧ err g' f ≤ err g f := by
  sorry

/-! ## 9. Comparison to the vote at each error -/

/-- **Comparison to the vote.** Let `d ≥ 1`, `0 ≤ ε < 1/2`, let `C` be one of the two classes, and let `j` be the least
integer with `binom(2j, j) ≥ 2 B_*`, where `B_* = b_d R_ε(V_d)`, with `b_d = 1` for odd `d` and `b_d = 2` for even `d`.
Then `R_ε(V_d) ≤ W_ε(C) ≤ B_*` and
`M_ε(C) ≤ ⌈B_*⌉ + min(d - 1, 2j + 6)`. If `d` is odd, then also
`0 ≤ M_ε(C) - T_ε(V_d) ≤ min(d - 1, 2j + 6)`. -/
theorem comparison_to_vote {d : ℕ} (hd : 1 ≤ d) {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε < 1 / 2)
    {C : Set ((Fin d → Bool) → Bool)} (hC : IsTargetClass C) :
    randSize ε (vote d d) ≤ worstRandSize C ε ∧
    worstRandSize C ε ≤ voteBudget d ε ∧
    worstTreeSize C ε ≤ ⌈voteBudget d ε⌉₊ + min (d - 1) (2 * centralIndex (2 * voteBudget d ε) + 6) ∧
    (Odd d → treeSize ε (vote d d) ≤ worstTreeSize C ε ∧
      worstTreeSize C ε ≤
        treeSize ε (vote d d) + min (d - 1) (2 * centralIndex (2 * voteBudget d ε) + 6)) := by
  sorry

/-- **The size of the additive term.** There is an absolute constant `K` such that for all `d ≥ 1` and `0 ≤ ε < 1/2`, with
`B_* = b_d R_ε(V_d)`, where `b_d` is `1` for odd and `2` for even `d`, and the least `j ≥ 0` with
`binom(2j, j) ≥ 2 B_*`, the number `2j` differs from
`log₂ B_* + (1/2) log₂(1 + log₂ B_*)` by at most `K`. -/
theorem additive_term_expansion :
    ∃ K : ℝ, ∀ d : ℕ, 1 ≤ d → ∀ ε : ℝ, 0 ≤ ε → ε < 1 / 2 →
      |2 * (centralIndex (2 * voteBudget d ε) : ℝ) -
        (Real.logb 2 (voteBudget d ε) + 1 / 2 * Real.logb 2 (1 + Real.logb 2 (voteBudget d ε)))| ≤ K := by
  sorry

/-- **The ratio in odd dimensions.**
1. Take a sequence of odd dimensions `d`, errors in `[0, 1/2)` and one of the two classes at each step. Then `T_ε(V_d)`
   tends to infinity if and only if `t d` does, with `t = cos²(π ε)`. In this case `M_ε(C) / T_ε(V_d)` tends to `1`.
2. For every fixed `0 ≤ e < 1/2` the ratio converges to `1` uniformly for `0 ≤ ε ≤ e` as the odd dimension grows. -/
theorem odd_ratio_limit :
    (∀ (ds : ℕ → ℕ) (es : ℕ → ℝ) (Cs : ∀ k, Set ((Fin (ds k) → Bool) → Bool)),
      (∀ k, Odd (ds k)) → (∀ k, 0 ≤ es k ∧ es k < 1 / 2) → (∀ k, IsTargetClass (Cs k)) →
      (Tendsto (fun k => (treeSize (es k) (vote (ds k) (ds k)) : ℝ)) atTop atTop ↔
        Tendsto (fun k => cosSq (es k) * (ds k : ℝ)) atTop atTop) ∧
      (Tendsto (fun k => cosSq (es k) * (ds k : ℝ)) atTop atTop →
        Tendsto (fun k => (worstTreeSize (Cs k) (es k) : ℝ) / (treeSize (es k) (vote (ds k) (ds k)) : ℝ))
          atTop (𝓝 1))) ∧
    ∀ e : ℝ, 0 ≤ e → e < 1 / 2 → ∀ δ : ℝ, 0 < δ → ∃ D : ℕ, ∀ d : ℕ, D ≤ d → Odd d →
      ∀ ε : ℝ, 0 ≤ ε → ε ≤ e → ∀ C : Set ((Fin d → Bool) → Bool), IsTargetClass C →
        |(worstTreeSize C ε : ℝ) / (treeSize ε (vote d d) : ℝ) - 1| ≤ δ := by
  sorry

/-- **The depth of an optimal vote tree.** Let `d` be odd, `0 ≤ ε < 1/2`, and let `i` be the least integer with
`binom(2i, i) ≥ T_ε(V_d)`. Some tree with error at most `ε` against `V_d` and exactly `T_ε(V_d)` leaves has depth at
most `4i + 2 ⌈log₂(2i + 1)⌉ + 2`. -/
theorem odd_vote_depth {d : ℕ} (hd : Odd d) {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε < 1 / 2) :
    ∃ g : DTree d, g.ReadOnce ∧ err g (vote d d) ≤ ε ∧ g.leaves = treeSize ε (vote d d) ∧
      g.depth ≤ 4 * centralIndex (treeSize ε (vote d d)) +
        2 * ⌈Real.logb 2 (2 * (centralIndex (treeSize ε (vote d d)) : ℝ) + 1)⌉₊ + 2 := by
  sorry

/-- **Rounding a randomized leaf budget.** Let `d ≥ 1`, let `f` belong to `R_d` and let `0 ≤ ε < 1/2`. Then
`T_ε(f) ≤ ⌈R_ε(f)⌉ + d - 1`. -/
theorem rounding_bound {d : ℕ} (hd : 1 ≤ d) {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε < 1 / 2)
    (f : (Fin d → Bool) → Bool) (hf : HasAdmissibleOrder f) :
    treeSize ε f ≤ ⌈randSize ε f⌉₊ + (d - 1) := by
  sorry

/-- **The rounding bound is attained.** For every `d ≥ 1` the function `H_{d,d}`, which is `1` only if all bits are `1`,
belongs to `R_d` and satisfies `T_ε(f) = ⌈R_ε(f)⌉ + d - 1` at the error `ε = 2^(-d) (1 - 1/d)`, which lies in
`[0, 1/2)`. -/
theorem rounding_bound_sharp {d : ℕ} (hd : 1 ≤ d) :
    HasAdmissibleOrder (threshold d d d) ∧ 0 ≤ (1 - 1 / (d : ℝ)) / 2 ^ d ∧ (1 - 1 / (d : ℝ)) / 2 ^ d < 1 / 2 ∧
    treeSize ((1 - 1 / (d : ℝ)) / 2 ^ d) (threshold d d d) =
      ⌈randSize ((1 - 1 / (d : ℝ)) / 2 ^ d) (threshold d d d)⌉₊ + (d - 1) := by
  sorry

/-- **The randomized factor `2` for even dimensions is optimal.** Let `d = 2m` with `m ≥ 1`, and `ε = (1 - u_m) / 2` with
`u_m = binom(2m, m) / 4^m`, which lies in `[0, 1/2)`. Then `R_ε(V_d) = 1` and `R_ε(V_{d-1}) = 2 - 1/d`, where `V_{d-1}` is
the vote of the first `d - 1` of the `d` bits. So `W_ε(C) ≥ (2 - 1/d) R_ε(V_d)` for both classes `C`. -/
theorem even_factor_sharp {m : ℕ} (hm : 1 ≤ m) :
    0 ≤ (1 - centralProb m) / 2 ∧ (1 - centralProb m) / 2 < 1 / 2 ∧
    randSize ((1 - centralProb m) / 2) (vote (2 * m) (2 * m)) = 1 ∧
    randSize ((1 - centralProb m) / 2) (vote (2 * m) (2 * m - 1)) = 2 - 1 / ((2 * m : ℕ) : ℝ) ∧
    ∀ C : Set ((Fin (2 * m) → Bool) → Bool), IsTargetClass C →
      (2 - 1 / ((2 * m : ℕ) : ℝ)) * randSize ((1 - centralProb m) / 2) (vote (2 * m) (2 * m)) ≤
        worstRandSize C ((1 - centralProb m) / 2) := by
  sorry

/-! ## 10. The leading factor -/

/-- **The leading factor.** There is a function `F` on the real line with the following properties.
1. `F` is continuous, convex and positive, and `F(z + 1) = 4 F(z)` for all real `z`.
2. On some interval of length `1/4` it is affine with slope `2`.
3. The function `4^(-z) F(z)` is not constant. By 1 it is continuous and has the period `1`.
4. Let `0 < a ≤ b < 1/2`. As `d → ∞`, uniformly for `a ≤ ε ≤ b`, the quotients of `T_ε(V_d)` and of `R_ε(V_d)` by
   `binom(2n, n) / b_d` differ from `F({m t} + 1/4 + t/2)` by `o(1)`, where `m = ⌊d/2⌋`, `t = cos²(π ε)` and
   `n = ⌊m t⌋`, and `b_d` is `1` for odd and `2` for even `d`. For odd `d` the same holds for `M_ε(C)` and `W_ε(C)`,
   for both classes `C`.
5. For every integer `H ≥ 1` there is a constant `A > 0` such that for all sufficiently large `K` and all real `z` with
   `|z| ≤ H`, the finite minimum `Q_K(z)` is not `∞` and `|Q_K(z) - F(z)| ≤ A * 2^(-K)`. -/
theorem leading_factor :
    ∃ F : ℝ → ℝ, Continuous F ∧ ConvexOn ℝ Set.univ F ∧ (∀ z, 0 < F z) ∧ (∀ z, F (z + 1) = 4 * F z) ∧
      (∃ z₀ : ℝ, ∀ z ∈ Set.Icc z₀ (z₀ + 1 / 4), F z = F z₀ + 2 * (z - z₀)) ∧
      (¬ ∃ c : ℝ, ∀ z : ℝ, (4 : ℝ) ^ (-z) * F z = c) ∧
      (∀ a b : ℝ, 0 < a → a ≤ b → b < 1 / 2 → ∀ δ : ℝ, 0 < δ → ∃ D : ℕ, ∀ d : ℕ, D ≤ d →
        ∀ ε ∈ Set.Icc a b,
          |(treeSize ε (vote d d) : ℝ) / leadUnit d ε - F (phase d ε)| ≤ δ ∧
          |randSize ε (vote d d) / leadUnit d ε - F (phase d ε)| ≤ δ ∧
          (Odd d → ∀ C : Set ((Fin d → Bool) → Bool), IsTargetClass C →
            |(worstTreeSize C ε : ℝ) / leadUnit d ε - F (phase d ε)| ≤ δ ∧
            |worstRandSize C ε / leadUnit d ε - F (phase d ε)| ≤ δ)) ∧
      ∀ H : ℕ, 1 ≤ H → ∃ A : ℝ, 0 < A ∧ ∃ K₀ : ℕ, ∀ K : ℕ, K₀ ≤ K → ∀ z : ℝ, |z| ≤ H →
        windowCost K z ≠ ⊤ ∧ |(windowCost K z).toReal - F z| ≤ A * (2 : ℝ) ^ (-(K : ℝ)) := by
  sorry

/-- **The votes on `2m` bits, with and without the last bit.** Let `0 < ε < 1/2` be fixed and `t = cos²(π ε)`. Let `S d a`
be `T_ε(V_a)` for all `d`, `a`, or `R_ε(V_a)` for all `d`, `a`, on `d` bits.
1. The lower limit of `S(V_{2m-1}) / S(V_{2m})` on `2m` bits is at least `2 / (1 + 3t)`: every smaller number `b` is
   exceeded by the ratio for all large `m`.
2. The geometric mean of these ratios over `m = 1, ..., h` tends to `2^(1 - 2t)`.
3. If `t < 1/3`, the vote that ignores one bit is strictly harder for all sufficiently large `m`.
4. If `ε > 1/4`, it is strictly harder for infinitely many `m`. -/
theorem vote_pair_comparison (ε : ℝ) (h0 : 0 < ε) (h1 : ε < 1 / 2) (S : ℕ → ℕ → ℝ) (hS : IsVoteSize ε S) :
    (∀ b : ℝ, b < 2 / (1 + 3 * cosSq ε) → ∀ᶠ m : ℕ in atTop, b < S (2 * m) (2 * m - 1) / S (2 * m) (2 * m)) ∧
    Tendsto (fun h : ℕ => (∏ m ∈ Finset.Icc 1 h, S (2 * m) (2 * m - 1) / S (2 * m) (2 * m)) ^ (1 / (h : ℝ)))
      atTop (𝓝 ((2 : ℝ) ^ (1 - 2 * cosSq ε))) ∧
    (cosSq ε < 1 / 3 → ∀ᶠ m : ℕ in atTop, S (2 * m) (2 * m) < S (2 * m) (2 * m - 1)) ∧
    (1 / 4 < ε → ∃ᶠ m : ℕ in atTop, S (2 * m) (2 * m) < S (2 * m) (2 * m - 1)) := by
  sorry

/-! ## 11. The exact depth law -/

/-- **The best tree of a given depth.** Let `d ≥ 1`, let the order `σ` with the complemented bits `c` be admissible for
`f`, and let `0 ≤ r ≤ d`. The least error of a tree of depth at most `r` is the error of reading the first `r` bits in the
order `σ` and returning the more likely value of `f` given these bits, with ties returned as `1`. -/
theorem depth_law {d : ℕ} (hd : 1 ≤ d) (f : (Fin d → Bool) → Bool) (σ : Equiv.Perm (Fin d))
    (c : Fin d → Bool) (hf : IsAdmissible f σ c) (r : ℕ) (hr : r ≤ d) :
    depthErr r f = prefixErr σ r f := by
  sorry

/-- **The worst error at a given depth.** Let `d ≥ 1` and let `C` be one of the two classes. For the depth `d` the worst
error is zero. For `0 ≤ r < d` let `s` be the largest odd integer at most `d - r`, which means that `s` is odd and
`r + s ≤ d ≤ r + s + 1`, and put `a = r + s`. Then the largest `D_r(f)` for `f` in `C` is `D_r(V_a)`, and it equals
`2^(-r) * ∑_{j=0}^r binom(r, j) * min(p_j, 1 - p_j)` with `p_j = P(Z ≥ ⌈a/2⌉ - j)` for a binomial `Z` with `s` trials of
success probability `1/2`. -/
theorem worst_depth_error {d : ℕ} (hd : 1 ≤ d) {C : Set ((Fin d → Bool) → Bool)} (hC : IsTargetClass C) :
    worstDepthErr C d = 0 ∧
    ∀ r s : ℕ, Odd s → r + s ≤ d → d ≤ r + s + 1 →
      worstDepthErr C r = depthErr r (vote d (r + s)) ∧
      depthErr r (vote d (r + s)) =
        (∑ j ∈ Finset.range (r + 1), (r.choose j : ℝ) *
          min (restProb s (r + s) j) (1 - restProb s (r + s) j)) / 2 ^ r := by
  sorry

/-! ## 12. The definitions mean what they should -/

/-- **The optima are attained.** Let `d ≥ 1`.
1. For `ε ≥ 0` and every target `f` the numbers `T_ε(f)` and `R_ε(f)` are minima, and so is `D_r(f)` for every `r`.
2. For `ε ≥ 0` and both classes `C` the numbers `M_ε(C)` and `W_ε(C)` are maxima, and so is the worst error at each
   depth.
3. If `Q_K(z)` is finite, it is the cost of some choice of distributions with a reward of at least `K + z`. -/
theorem optima_attained {d : ℕ} (hd : 1 ≤ d) :
    (∀ (ε : ℝ) (f : (Fin d → Bool) → Bool), 0 ≤ ε →
      IsLeast {L | ∃ g : DTree d, g.ReadOnce ∧ err g f ≤ ε ∧ g.leaves = L} (treeSize ε f) ∧
      IsLeast {L | ∃ G : PMF (DTree d), IsRandomTree G ∧ meanErr G f ≤ ε ∧ meanLeaves G = L} (randSize ε f)) ∧
    (∀ (r : ℕ) (f : (Fin d → Bool) → Bool),
      IsLeast {e | ∃ g : DTree d, g.ReadOnce ∧ g.depth ≤ r ∧ err g f = e} (depthErr r f)) ∧
    (∀ C : Set ((Fin d → Bool) → Bool), IsTargetClass C →
      (∀ ε : ℝ, 0 ≤ ε → IsGreatest (treeSize ε '' C) (worstTreeSize C ε) ∧
        IsGreatest (randSize ε '' C) (worstRandSize C ε)) ∧
      ∀ r : ℕ, IsGreatest (depthErr r '' C) (worstDepthErr C r)) ∧
    ∀ (K : ℕ) (z : ℝ), windowCost K z ≠ ⊤ →
      ∃ μ : Fin (4 * K + 1) → PMF (DTree (4 * K + 1)), IsWindowForest K μ ∧ (K : ℝ) + z ≤ forestReward K μ ∧
        windowCost K z = ENNReal.ofReal (forestCost K μ) := by
  sorry

/-- **Leaves, node counts and the number of questions.** Let `g` be a tree that asks no bit twice on a path, on `d` bits.
Its number of leaves is `1 + ∑_{j<d} a_j(g)`. For a uniform input `X` and every `j` the probability that `g` asks more
than `j` questions on `X` is `2^(-j) a_j(g)`. For a randomized tree `G` the same two identities hold for the means. -/
theorem node_counts {d : ℕ} :
    (∀ g : DTree d, g.ReadOnce →
      g.leaves = 1 + ∑ j ∈ Finset.range d, g.splitsAt j ∧
      ∀ j : ℕ, ((Finset.univ.filter fun x : Fin d → Bool => j < g.asked x).card : ℝ) / 2 ^ d =
        (g.splitsAt j : ℝ) / 2 ^ j) ∧
    ∀ G : PMF (DTree d), IsRandomTree G →
      meanLeaves G = 1 + ∑ j ∈ Finset.range d, meanSplits G j ∧
      ∀ j : ℕ, (mean G fun g =>
          ((Finset.univ.filter fun x : Fin d → Bool => j < g.asked x).card : ℝ) / 2 ^ d) =
        meanSplits G j / 2 ^ j := by
  sorry

/-- **Repeated questions do not help.** For every `ε ≥ 0` and every target `f`, the least number of leaves `T_ε(f)` does not
change if the trees may ask a bit again on a path. The equality below is stated for every real `ε`. For `ε < 0` no tree has
error at most `ε`, so both sets are empty and both sides are `0`, the value of `sInf` on the empty set. -/
theorem treeSize_eq_unrestricted {d : ℕ} (ε : ℝ) (f : (Fin d → Bool) → Bool) :
    treeSize ε f = sInf {L | ∃ g : DTree d, err g f ≤ ε ∧ g.leaves = L} := by
  sorry

/-- **Halfspaces have admissible orders.** Let `f(x) = 1` exactly if `∑ i, w i * x i ≥ θ`. Complement the bits with negative
weight and take any order `σ` in which the absolute weights do not increase, with ties broken arbitrarily. This order
is admissible for `f`. So every halfspace belongs to `R_d`. -/
theorem halfspace_admissible {d : ℕ} (f : (Fin d → Bool) → Bool) (w : Fin d → ℝ) (θ : ℝ)
    (hf : ∀ x, f x = true ↔ θ ≤ ∑ i, if x i = true then w i else 0) (σ : Equiv.Perm (Fin d))
    (hσ : ∀ i j : Fin d, i ≤ j → |w (σ j)| ≤ |w (σ i)|) :
    IsAdmissible f σ (fun i => decide (w i < 0)) ∧ HasAdmissibleOrder f := by
  sorry

end VoteTrees
