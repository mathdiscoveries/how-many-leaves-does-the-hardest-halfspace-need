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
# Definitions

Decision trees on uniform bits with their errors and node counts, halfspaces and the ordered class `R_d`, votes, the
numbers in the size law, stopping rules, and the finite problems `Q_K` that determine the leading factor.
`Challenge.lean` contains the same definitions with the same text.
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

end VoteTrees
