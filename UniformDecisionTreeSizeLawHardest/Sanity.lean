/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import UniformDecisionTreeSizeLawHardest.Examples
public import UniformDecisionTreeSizeLawHardest.Main
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Tests of the definitions and witnesses for the hypotheses

Part 1 has, for each definition of `Challenge.lean`, a test that holds and a test that fails. Part 2 has, for each
compared theorem with parameters or hypotheses, values that satisfy all its hypotheses together. The trees, targets
and stopping rules are described in `Examples.lean`.
-/

@[expose] public section

noncomputable section

namespace VoteTrees.Sanity

open VoteTrees VoteTrees.Examples Finset Filter Topology

/-! ## 1. Tests of the definitions -/

/-! ### Trees -/

/-- **`DTree`, test that holds.** A tree that asks a bit differs from a leaf, also if all its leaves agree. -/
theorem dtree_example : ∃ g : DTree 1, g = DTree.node 0 (DTree.leaf true) (DTree.leaf true) ∧ g ≠ DTree.leaf true :=
  ⟨_, rfl, by simp⟩

/-- **`DTree`, test that fails.** The two answers are not interchangeable. -/
theorem dtree_example_ne : (DTree.node 0 (DTree.leaf false) (DTree.leaf true) : DTree 1) ≠
    DTree.node 0 (DTree.leaf true) (DTree.leaf false) := by simp

/-- **`DTree.eval`, test that holds.** After the answer `1` the tree `andTree` asks the second bit. -/
theorem eval_example : DTree.eval andTree ![true, true] = true := by decide

/-- **`DTree.eval`, test that fails.** -/
theorem eval_example_ne : DTree.eval andTree ![true, false] ≠ true := by decide

/-- **`DTree.leaves`, test that holds.** -/
theorem leaves_example : DTree.leaves andTree = 3 := rfl

/-- **`DTree.leaves`, test that fails.** Internal nodes do not count. -/
theorem leaves_example_ne : DTree.leaves andTree ≠ 5 := by decide

/-- **`DTree.splitsAt`, test that holds.** Both nodes of depth `1` count. -/
theorem splitsAt_example : DTree.splitsAt (DTree.node 0 askBit askBit) 1 = 2 := rfl

/-- **`DTree.splitsAt`, test that fails.** Leaves do not count. -/
theorem splitsAt_example_ne : DTree.splitsAt andTree 1 ≠ 2 := by decide

/-- **`DTree.depth`, test that holds.** It is the depth of the deepest leaf. -/
theorem depth_example : DTree.depth andTree = 2 := rfl

/-- **`DTree.depth`, test that fails.** -/
theorem depth_example_ne : DTree.depth andTree ≠ 1 := by decide

/-- **`DTree.asked`, test that holds.** -/
theorem asked_example : DTree.asked andTree ![true, false] = 2 := by decide

/-- **`DTree.asked`, test that fails.** After the first answer `0` the tree stops. -/
theorem asked_example_ne : DTree.asked andTree ![false, true] ≠ 2 := by decide

/-- **`DTree.queries`, test that holds.** -/
theorem queries_example : DTree.queries andTree = {0, 1} := by decide

/-- **`DTree.queries`, test that fails.** -/
theorem queries_example_ne : DTree.queries andTree ≠ {0} := by decide

/-- **`DTree.ReadOnce`, test that holds.** The same bit may be asked in both branches below another bit. -/
theorem readOnce_example : DTree.ReadOnce (DTree.node 0 (DTree.node 1 (DTree.leaf false) (DTree.leaf true))
    (DTree.node 1 (DTree.leaf true) (DTree.leaf false)) : DTree 2) := by
  simp [DTree.ReadOnce, DTree.queries]

/-- **`DTree.ReadOnce`, test that fails.** A bit is asked twice on a path. -/
theorem readOnce_example_not : ¬ DTree.ReadOnce askTwice := by
  simp [askTwice, askBit, DTree.ReadOnce, DTree.queries]

/-- **`DTree.OrderedFrom`, test that holds.** `andTree` asks bit `0` and then bit `1`. -/
theorem orderedFrom_example : DTree.OrderedFrom 1 andTree 0 := by
  refine ⟨rfl, trivial, rfl, trivial, trivial⟩

/-- **`DTree.OrderedFrom`, test that fails.** In the order `1, 0` the root must ask bit `1`. -/
theorem orderedFrom_example_not : ¬ DTree.OrderedFrom (Equiv.swap 0 1) andTree 0 := fun h =>
  absurd h.1 (by decide)

/-! ### Errors and randomized trees -/

/-- **`err`, test that holds.** The constant `1` errs on one of the two inputs. -/
theorem err_example : err (DTree.leaf true : DTree 1) (vote 1 1) = 1 / 2 := err_leaf true

/-- **`err`, test that fails.** The tree that asks the bit makes no error. -/
theorem err_example_ne : err askBit (vote 1 1) ≠ 1 / 2 := by rw [err_askBit]; norm_num

/-- **`IsRandomTree`, test that holds.** A mixture of a constant and a tree with one question. -/
theorem isRandomTree_example : IsRandomTree halfAsk := halfAsk_random

/-- **`IsRandomTree`, test that fails.** A tree with a repeated question has positive probability. -/
theorem isRandomTree_example_not : ¬ IsRandomTree (PMF.pure askTwice) := fun h =>
  readOnce_example_not (h askTwice (by simp))

/-- **`IsRandomOrderedTree`, test that holds.** -/
theorem isRandomOrderedTree_example : IsRandomOrderedTree 1 (PMF.pure andTree) :=
  isRandomOrderedTree_pure orderedFrom_example

/-- **`IsRandomOrderedTree`, test that fails.** -/
theorem isRandomOrderedTree_example_not : ¬ IsRandomOrderedTree (Equiv.swap 0 1) (PMF.pure andTree) := fun h =>
  orderedFrom_example_not (h andTree (by simp))

/-- **`mean`, test that holds.** The mean of the depths `0` and `1`. -/
theorem mean_example : mean halfAsk (fun g => (g.depth : ℝ)) = 1 / 2 := by
  rw [halfAsk, mean_fairMix]; norm_num [DTree.depth, askBit]

/-- **`mean`, test that fails.** -/
theorem mean_example_ne : mean halfAsk (fun g => (g.depth : ℝ)) ≠ 1 := by rw [mean_example]; norm_num

/-- **`meanErr`, test that holds.** The constant is drawn with probability `1/2` and then errs with probability
`1/2`. -/
theorem meanErr_example : meanErr halfAsk (vote 1 1) = 1 / 4 := meanErr_halfAsk

/-- **`meanErr`, test that fails.** The draw of the tree counts. -/
theorem meanErr_example_ne : meanErr halfAsk (vote 1 1) ≠ 1 / 2 := by rw [meanErr_halfAsk]; norm_num

/-- **`meanSplits`, test that holds.** The root is an internal node with probability `1/2`. -/
theorem meanSplits_example : meanSplits halfAsk 0 = 1 / 2 := by
  rw [meanSplits, halfAsk, mean_fairMix]; norm_num [DTree.splitsAt, askBit]

/-- **`meanSplits`, test that fails.** -/
theorem meanSplits_example_ne : meanSplits halfAsk 0 ≠ 1 := by rw [meanSplits_example]; norm_num

/-- **`meanLeaves`, test that holds.** The mean of `1` and `2`. -/
theorem meanLeaves_example : meanLeaves halfAsk = 3 / 2 := meanLeaves_halfAsk

/-- **`meanLeaves`, test that fails.** -/
theorem meanLeaves_example_ne : meanLeaves halfAsk ≠ 2 := by rw [meanLeaves_halfAsk]; norm_num

/-- **`ProfileLE`, test that holds.** A constant target is predicted without error and without a question. -/
theorem profileLE_example :
    ProfileLE (PMF.pure (DTree.leaf true)) (fun _ => true) halfAsk (vote 1 1) := by
  refine ⟨?_, fun j hj => ?_⟩
  · rw [meanErr_halfAsk, meanErr, mean_pure]
    norm_num [err, DTree.eval]
  · obtain rfl : j = 0 := by omega
    rw [meanSplits_example, meanSplits, mean_pure]
    norm_num [DTree.splitsAt]

/-- **`ProfileLE`, test that fails.** The tree that always asks makes no error, but has more nodes on average. -/
theorem profileLE_example_not : ¬ ProfileLE (PMF.pure askBit) (vote 1 1) halfAsk (vote 1 1) := by
  rintro ⟨-, h⟩
  have h1 := h 0 (by norm_num)
  rw [meanSplits_example, meanSplits, mean_pure] at h1
  norm_num [DTree.splitsAt, askBit] at h1

/-- **`treeSize`, test that holds.** Without error the bit has to be asked. -/
theorem treeSize_example : treeSize 0 (vote 1 1) = 2 := treeSize_zero

/-- **`treeSize`, test that fails.** At the error `1/2` one leaf suffices. -/
theorem treeSize_example_ne : treeSize (1 / 2) (vote 1 1) ≠ 2 := by rw [treeSize_half]; norm_num

/-- **`randSize`, test that holds.** At the error `1/4` the bit has to be asked with probability `1/2`. -/
theorem randSize_example : randSize (1 / 4) (vote 1 1) = 3 / 2 := randSize_quarter

/-- **`randSize`, test that fails.** A randomized tree does better than the two leaves of a fixed tree. -/
theorem randSize_example_ne : randSize (1 / 4) (vote 1 1) ≠ 2 := by rw [randSize_quarter]; norm_num

/-- **`depthErr`, test that holds.** Without a question the error is `1/2`. -/
theorem depthErr_example : depthErr 0 (vote 1 1) = 1 / 2 := depthErr_zero

/-- **`depthErr`, test that fails.** One question is enough for one bit. -/
theorem depthErr_example_ne : depthErr 1 (vote 1 1) ≠ 1 / 2 := by rw [depthErr_one]; norm_num

/-! ### Targets -/

/-- **`IsHalfspace`, test that holds.** `x_0 + x_1 ≥ 2`. -/
theorem isHalfspace_example : IsHalfspace andBits := andBits_halfspace

/-- **`IsHalfspace`, test that fails.** "The bits differ" is not a halfspace. -/
theorem isHalfspace_example_not : ¬ IsHalfspace xorBits := xorBits_not_halfspace

/-- **`recode`, test that holds.** The first transformed coordinate is the original bit `1`, and the original bit `0`
is complemented. -/
theorem recode_example : recode (Equiv.swap 0 1) ![true, false] ![true, false] = ![true, true] := by decide

/-- **`recode`, test that fails.** Without the complement the original bit `0` would be `0`. -/
theorem recode_example_ne : recode (Equiv.swap 0 1) ![true, false] ![true, false] ≠ ![false, true] := by decide

/-- **`IsOrderedMonotone`, test that holds.** -/
theorem isOrderedMonotone_example : IsOrderedMonotone andBits := andBits_ordered

/-- **`IsOrderedMonotone`, test that fails.** Moving a one from bit `1` to bit `0` lowers the value `x_1`. -/
theorem isOrderedMonotone_example_not : ¬ IsOrderedMonotone secondBit := secondBit_not_ordered

/-- **`IsAdmissible`, test that holds.** For `x_1` the order that begins with bit `1` is admissible. -/
theorem isAdmissible_example : IsAdmissible secondBit (Equiv.swap 0 1) fun _ => false := secondBit_admissible

/-- **`IsAdmissible`, test that fails.** For `x_1` the order `0, 1` is not admissible. -/
theorem isAdmissible_example_not : ¬ IsAdmissible secondBit 1 fun _ => false := secondBit_not_admissible

/-- **`HasAdmissibleOrder`, test that holds.** -/
theorem isRegular_example : HasAdmissibleOrder secondBit := ⟨_, _, secondBit_admissible⟩

/-- **`HasAdmissibleOrder`, test that fails.** "The bits differ" is not monotone after any complementation. -/
theorem isRegular_example_not : ¬ HasAdmissibleOrder xorBits := xorBits_not_regular

/-- **`IsTargetClass`, test that holds.** -/
theorem isTargetClass_example : IsTargetClass {f : (Fin 2 → Bool) → Bool | HasAdmissibleOrder f} := Or.inr rfl

/-- **`IsTargetClass`, test that fails.** The set of all targets on two bits is not one of the two classes. -/
theorem isTargetClass_example_not : ¬ IsTargetClass (Set.univ : Set ((Fin 2 → Bool) → Bool)) := by
  rintro (h | h)
  · exact xorBits_not_halfspace (h ▸ Set.mem_univ xorBits : xorBits ∈ {f | IsHalfspace f})
  · exact xorBits_not_regular (h ▸ Set.mem_univ xorBits : xorBits ∈ {f | HasAdmissibleOrder f})

/-- **`ones`, test that holds.** -/
theorem ones_example : ones ![true, false, true] 3 = 2 := by decide

/-- **`ones`, test that fails.** Only the first two bits count. -/
theorem ones_example_ne : ones ![true, false, true] 2 ≠ 2 := by decide

/-- **`worstTreeSize`, test that holds.** The hardest halfspace on one bit needs two leaves. -/
theorem worstTreeSize_example : worstTreeSize {f : (Fin 1 → Bool) → Bool | IsHalfspace f} 0 = 2 := worstTreeSize_zero

/-- **`worstTreeSize`, test that fails.** The constants, which need one leaf, are not the hardest. -/
theorem worstTreeSize_example_ne : worstTreeSize {f : (Fin 1 → Bool) → Bool | IsHalfspace f} 0 ≠ 1 := by
  rw [worstTreeSize_zero]; norm_num

/-- **`worstRandSize`, test that holds.** At the error `1/2` a leaf suffices for every halfspace on one bit. -/
theorem worstRandSize_example : worstRandSize {f : (Fin 1 → Bool) → Bool | IsHalfspace f} (1 / 2) = 1 :=
  worstRandSize_half

/-- **`worstRandSize`, test that fails.** At the error `1/4` it does not. -/
theorem worstRandSize_example_ne : worstRandSize {f : (Fin 1 → Bool) → Bool | IsHalfspace f} (1 / 4) ≠ 1 := by
  intro h
  have := worstRandSize_quarter_ge
  rw [h] at this
  norm_num at this

/-- **`worstDepthErr`, test that holds.** One question decides every halfspace on one bit. -/
theorem worstDepthErr_example : worstDepthErr {f : (Fin 1 → Bool) → Bool | IsHalfspace f} 1 = 0 := worstDepthErr_one

/-- **`worstDepthErr`, test that fails.** Without a question some halfspace is missed. -/
theorem worstDepthErr_example_ne : worstDepthErr {f : (Fin 1 → Bool) → Bool | IsHalfspace f} 0 ≠ 0 := by
  intro h
  have := worstDepthErr_zero_ge
  rw [h] at this
  norm_num at this

/-- **`posFrac`, test that holds.** Both bits are `1` with probability `1/4`. -/
theorem posFrac_example : posFrac andBits = 1 / 4 := by
  have h : (univ.filter fun x : Fin 2 → Bool => andBits x = true).card = 1 := by decide
  rw [posFrac, h]; norm_num

/-- **`posFrac`, test that fails.** -/
theorem posFrac_example_ne : posFrac andBits ≠ 1 / 2 := by rw [posFrac_example]; norm_num

/-- **`layerMean`, test that holds.** One of the two inputs with exactly one `1` has the first bit `1`. -/
theorem layerMean_example : layerMean firstBit 1 = 1 / 2 := by
  have h : (univ.filter fun x : Fin 2 → Bool => ones x 2 = 1 ∧ firstBit x = true).card = 1 := by decide
  rw [layerMean, ite_eq_left (by norm_num), h]; norm_num

/-- **`layerMean`, test that fails.** The fraction is taken within the layer, not among all four inputs. -/
theorem layerMean_example_ne : layerMean firstBit 1 ≠ 1 / 4 := by rw [layerMean_example]; norm_num

/-- **`sizeBound`, test that holds.** For the first of two bits `μ = (0, 1/2, 1, 1)`, so `B = 3/2 + 3/2`. -/
theorem sizeBound_example : sizeBound firstBit = 3 := by
  have h0 : layerMean firstBit 0 = 0 := by
    have h : (univ.filter fun x : Fin 2 → Bool => ones x 2 = 0 ∧ firstBit x = true).card = 0 := by decide
    rw [layerMean, ite_eq_left (by norm_num), h]; norm_num
  have h2 : layerMean firstBit 2 = 1 := by
    have h : (univ.filter fun x : Fin 2 → Bool => ones x 2 = 2 ∧ firstBit x = true).card = 1 := by decide
    rw [layerMean, ite_eq_left (by norm_num), h]; norm_num
  have h3 : layerMean firstBit 3 = 1 := by rw [layerMean, ite_eq_right (by norm_num)]
  norm_num [sizeBound, sum_range_succ, h0, layerMean_example, h2, h3, Nat.choose]

/-- **`sizeBound`, test that fails.** The bound `3` for the first of two bits is not the exact size `2`. -/
theorem sizeBound_example_ne : sizeBound firstBit ≠ 2 := by rw [sizeBound_example]; norm_num

/-- **`threshold`, test that holds.** -/
theorem threshold_example : threshold 3 2 1 ![false, true, false] = true := by decide

/-- **`threshold`, test that fails.** The third bit is ignored. -/
theorem threshold_example_ne : threshold 3 2 1 ![false, false, true] ≠ true := by decide

/-- **`vote`, test that holds.** A tie of two bits gives `1`. -/
theorem vote_example : vote 2 2 ![true, false] = true := by decide

/-- **`vote`, test that fails.** One of three votes is not enough. -/
theorem vote_example_ne : vote 3 3 ![true, false, false] ≠ true := by decide

/-- **`IsCentral`, test that holds.** For two bits "both are `1`" is the threshold with `k = 2`. -/
theorem isCentral_example : IsCentral andBits := Or.inr (by funext x; revert x; decide)

/-- **`IsCentral`, test that fails.** A single one of two bits is not a threshold of both. -/
theorem isCentral_example_not : ¬ IsCentral firstBit := by
  rintro (h | h)
  · exact absurd (congrFun h ![false, true]) (by decide)
  · exact absurd (congrFun h ![true, false]) (by decide)

/-! ### Numbers -/

/-- **`cosSq`, test that holds.** `cos²(π/4) = 1/2`. -/
theorem cosSq_example : cosSq (1 / 4) = 1 / 2 := cosSq_quarter

/-- **`cosSq`, test that fails.** -/
theorem cosSq_example_ne : cosSq (1 / 4) ≠ cosSq 0 := by rw [cosSq_quarter, cosSq_zero]; norm_num

/-- **`sizeScale`, test that holds.** `2³ / √4` at zero error on three bits. -/
theorem sizeScale_example : sizeScale 3 0 = 4 := by
  have h : √(1 + 1 * ((3 : ℕ) : ℝ)) = 2 := by
    rw [show (1 + 1 * ((3 : ℕ) : ℝ)) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [sizeScale, cosSq_zero, h, one_mul, Real.rpow_natCast]
  norm_num

/-- **`sizeScale`, test that fails.** The square root matters. -/
theorem sizeScale_example_ne : sizeScale 3 0 ≠ 8 := by rw [sizeScale_example]; norm_num

/-- **`baseLevel`, test that holds.** `⌊2 · 1/2⌋`. -/
theorem baseLevel_example : baseLevel 4 (1 / 4) = 1 := by
  rw [baseLevel, cosSq_quarter]; norm_num

/-- **`baseLevel`, test that fails.** At zero error it is `⌊d/2⌋`. -/
theorem baseLevel_example_ne : baseLevel 4 0 ≠ 1 := by
  rw [baseLevel, cosSq_zero]; norm_num

/-- **`centralProb`, test that holds.** `6 / 16`. -/
theorem centralProb_example : centralProb 2 = 3 / 8 := by
  norm_num [centralProb, Nat.centralBinom, Nat.choose]

/-- **`centralProb`, test that fails.** -/
theorem centralProb_example_ne : centralProb 2 ≠ 1 / 2 := by rw [centralProb_example]; norm_num

/-- **`arcMass`, test that holds.** `u_0 u_1`. -/
theorem arcMass_example : arcMass 1 1 = 1 / 2 := arcMass_one_one

/-- **`arcMass`, test that fails.** An empty sum is zero. -/
theorem arcMass_example_ne : arcMass 1 0 ≠ 1 / 2 := by norm_num [arcMass]

/-- **`arcLevel`, test that holds.** `C_1(1) = 1/2` just reaches `1 - 2 · 1/4`. -/
theorem arcLevel_example : arcLevel 2 (1 / 4) = 1 := arcLevel_quarter

/-- **`arcLevel`, test that fails.** Zero error needs the full mass. -/
theorem arcLevel_example_ne : arcLevel 2 0 ≠ 1 := arcLevel_zero_ne

/-- **`parityFactor`, test that holds.** -/
theorem parityFactor_example : parityFactor 3 = 1 := ite_eq_left (by decide)

/-- **`parityFactor`, test that fails.** -/
theorem parityFactor_example_ne : parityFactor 2 ≠ 1 := by
  rw [parityFactor, ite_eq_right (by decide)]; norm_num

/-- **`voteBudget`, test that holds.** -/
theorem voteBudget_example : voteBudget 1 (1 / 4) = 3 / 2 := by
  rw [voteBudget, randSize_quarter, parityFactor, ite_eq_left (by decide)]; norm_num

/-- **`voteBudget`, test that fails.** -/
theorem voteBudget_example_ne : voteBudget 1 (1 / 4) ≠ 3 := by rw [voteBudget_example]; norm_num

/-- **`centralIndex`, test that holds.** `binom(2, 1) = 2 < 3 ≤ 6 = binom(4, 2)`. -/
theorem centralIndex_example : centralIndex 3 = 2 := centralIndex_three

/-- **`centralIndex`, test that fails.** The value `6 = binom(4, 2)` itself is reached at `2`. -/
theorem centralIndex_example_ne : centralIndex 6 ≠ 3 := fun h => by
  have := centralIndex_six_le
  omega

/-! ### Stopping rules and prefixes -/

/-- **`IsStoppingRule`, test that holds.** Whether to stop after the first bit depends on this bit only. -/
theorem isStoppingRule_example : IsStoppingRule stopAtOne := by
  refine ⟨?_, ?_⟩ <;> decide +kernel

/-- **`IsStoppingRule`, test that fails.** `peek` decides to stop after one bit by looking at the second. -/
theorem isStoppingRule_example_not : ¬ IsStoppingRule peek := fun h =>
  absurd (h.2 ![false, true] ![false, false] (by decide)) (by decide)

/-- **`stopPosterior`, test that holds.** Before the first bit the vote of two bits, with ties counted as `1`, is `1` with
probability `3/4`. -/
theorem stopPosterior_example : stopPosterior (vote 2 2) stopNow ![false, false] = 3 / 4 := stopPosterior_now _

/-- **`stopPosterior`, test that fails.** It is not the value at the given input. -/
theorem stopPosterior_example_ne : stopPosterior (vote 2 2) stopNow ![false, false] ≠ 0 := by
  rw [stopPosterior_now]; norm_num

/-- **`stopErr`, test that holds.** -/
theorem stopErr_example : stopErr (vote 2 2) stopNow = 1 / 4 := stopErr_now

/-- **`stopErr`, test that fails.** The smaller of the two probabilities counts. -/
theorem stopErr_example_ne : stopErr (vote 2 2) stopNow ≠ 3 / 4 := by rw [stopErr_now]; norm_num

/-- **`stopCost`, test that holds.** `(2 + 2 + 4 + 4) / 4`, the number of leaves of a tree with three leaves. -/
theorem stopCost_example : stopCost stopAtOne = 3 := stopCost_atOne

/-- **`stopCost`, test that fails.** It is not `2` to the power of the mean `3/2`, whose square is `8`. -/
theorem stopCost_example_ne : stopCost stopAtOne ^ 2 ≠ 8 := by rw [stopCost_atOne]; norm_num

/-- **`prefixRule`, test that holds.** Given that the first bit is `1`, "both bits are `1`" has probability `1/2`, and the
tie is returned as `1`. -/
theorem prefixRule_example : prefixRule 1 1 andBits ![true, false] = true := by decide +kernel

/-- **`prefixRule`, test that fails.** Given that the first bit is `0`, the value `0` is certain. -/
theorem prefixRule_example_ne : prefixRule 1 1 andBits ![false, true] ≠ true := by decide +kernel

/-- **`prefixErr`, test that holds.** After the first bit the rule errs only on the input `(1, 0)`. -/
theorem prefixErr_example : prefixErr 1 1 andBits = 1 / 4 := by
  have h : (univ.filter fun x : Fin 2 → Bool => prefixRule 1 1 andBits x ≠ andBits x).card = 1 := by
    decide +kernel
  rw [prefixErr, h]; norm_num

/-- **`prefixErr`, test that fails.** Both bits together leave no error. -/
theorem prefixErr_example_ne : prefixErr 1 2 andBits ≠ 1 / 4 := by
  have h : (univ.filter fun x : Fin 2 → Bool => prefixRule 1 2 andBits x ≠ andBits x).card = 0 := by
    decide +kernel
  rw [prefixErr, h]; norm_num

/-- **`restProb`, test that holds.** `P(Z ≥ 1) = 1/2` for one fair trial. -/
theorem restProb_example : restProb 1 1 0 = 1 / 2 := by
  norm_num [restProb, sum_filter, sum_range_succ]

/-- **`restProb`, test that fails.** `P(Z ≥ 0) = 1`. -/
theorem restProb_example_ne : restProb 1 1 1 ≠ 1 / 2 := by
  norm_num [restProb, sum_filter, sum_range_succ]

/-! ### The finite problems for the leading factor -/

/-- **`DTree.zeroReward`, test that holds.** For `K = 1` a node of depth `0` with margin zero belongs to `l = -1` and has
the reward `4`. -/
theorem zeroReward_example : DTree.zeroReward 1 askBit 0 0 = 4 := by
  norm_num [DTree.zeroReward, askBit]

/-- **`DTree.zeroReward`, test that fails.** At the margin `2` there is no reward. -/
theorem zeroReward_example_ne : DTree.zeroReward 1 askBit 0 2 ≠ 4 := by
  norm_num [DTree.zeroReward, askBit]

/-- **`IsWindowForest`, test that holds.** -/
theorem isWindowForest_example : IsWindowForest 1 fun _ => PMF.pure oneSplit :=
  fun _ => isRandomOrderedTree_pure ⟨rfl, trivial, trivial⟩

/-- **`IsWindowForest`, test that fails.** The root must ask the first bit. -/
theorem isWindowForest_example_not :
    ¬ IsWindowForest 1 fun _ => PMF.pure (DTree.node 1 (DTree.leaf true) (DTree.leaf true)) := by
  intro h
  have h1 : (DTree.node 1 (DTree.leaf true) (DTree.leaf true) : DTree (4 * 1 + 1)).OrderedFrom 1 0 :=
    h 0 _ (by simp)
  exact absurd h1.1 (by decide)

/-- **`forestCost`, test that holds.** Five trees with one internal node each, multiplied by `1/4`. -/
theorem forestCost_example : forestCost 1 (fun _ => PMF.pure oneSplit) = 5 / 4 := forestCost_oneSplit

/-- **`forestCost`, test that fails.** -/
theorem forestCost_example_ne : forestCost 1 (fun _ => PMF.pure oneSplit) ≠ 5 := by
  rw [forestCost_oneSplit]; norm_num

/-- **`forestReward`, test that holds.** Only the tree with the initial margin zero has a reward, which is `4 · 1/4`. -/
theorem forestReward_example : forestReward 1 (fun _ => PMF.pure oneSplit) = 1 := forestReward_oneSplit

/-- **`forestReward`, test that fails.** Leaves have no reward. -/
theorem forestReward_example_ne : forestReward 1 (fun _ => PMF.pure (DTree.leaf true)) ≠ 1 := by
  rw [forestReward_leaf]; norm_num

/-- **`windowCost`, tests that hold.** The required reward `K + z = 0` costs nothing, and a reward of `201` is out of
reach for `K = 1`. -/
theorem windowCost_example : windowCost 1 (-1) = 0 ∧ windowCost 1 200 = ⊤ := ⟨windowCost_neg_one, windowCost_top⟩

/-- **`windowCost`, test that fails.** The reward `1` has a positive cost. -/
theorem windowCost_example_ne : windowCost 1 0 ≠ 0 := by
  intro h
  have h1 := windowCost_zero_ge
  rw [h, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at h1
  norm_num at h1

/-- **`phase`, test that holds.** At zero error on three bits it is `{1} + 1/4 + 1/2`. -/
theorem phase_example : phase 3 0 = 3 / 4 := by
  rw [phase, cosSq_zero]; norm_num

/-- **`phase`, test that fails.** The whole number `m t = 1` does not count. -/
theorem phase_example_ne : phase 3 0 ≠ 7 / 4 := by rw [phase_example]; norm_num

/-- **`leadUnit`, test that holds.** `binom(2, 1) / 2` on four bits. -/
theorem leadUnit_example : leadUnit 4 (1 / 4) = 1 := by
  rw [leadUnit, baseLevel_example, parityFactor, ite_eq_right (by decide)]
  norm_num [Nat.centralBinom, Nat.choose]

/-- **`leadUnit`, test that fails.** In odd dimensions it is not halved. -/
theorem leadUnit_example_ne : leadUnit 5 (1 / 4) ≠ 1 := by
  have h : baseLevel 5 (1 / 4) = 1 := baseLevel_example
  rw [leadUnit, h, parityFactor, ite_eq_left (by decide)]
  norm_num [Nat.centralBinom, Nat.choose]

/-- **`IsVoteSize`, test that holds.** -/
theorem isVoteSize_example : IsVoteSize (1 / 4) fun d a => randSize (1 / 4) (vote d a) := Or.inr rfl

/-- **`IsVoteSize`, test that fails.** -/
theorem isVoteSize_example_not : ¬ IsVoteSize 0 fun _ _ => 0 := by
  rintro (h | h)
  · have h1 : (0 : ℝ) = (treeSize 0 (vote 1 1) : ℝ) := congrFun (congrFun h 1) 1
    rw [treeSize_zero] at h1; norm_num at h1
  · have h1 : (0 : ℝ) = randSize 0 (vote 1 1) := congrFun (congrFun h 1) 1
    linarith [randSize_zero_ge]

/-! ## 2. Values that satisfy the hypotheses of the compared theorems

`hardest_halfspace_size_law`, `uniform_size_law`, `log_size_law`, `additive_term_expansion`, `odd_ratio_limit` and
`leading_factor` have no parameters. The sequences in the first and in the fifth of them are treated in
`ratio_sequence_example`. -/

/-- The dimensions `2k + 1` at zero error satisfy the hypotheses on the sequences in `hardest_halfspace_size_law` and
`odd_ratio_limit`: they are odd, and both `T_ε(V_d)` and `t d` tend to infinity. -/
theorem ratio_sequence_example : ∃ (ds : ℕ → ℕ) (es : ℕ → ℝ), (∀ k, Odd (ds k)) ∧ (∀ k, 0 ≤ es k ∧ es k < 1 / 2) ∧
    Tendsto (fun k => (treeSize (es k) (vote (ds k) (ds k)) : ℝ)) atTop atTop ∧
    Tendsto (fun k => cosSq (es k) * (ds k : ℝ)) atTop atTop := by
  refine ⟨fun k => 2 * k + 1, fun _ => 0, fun k => ⟨k, rfl⟩, fun _ => by norm_num, ?_, ?_⟩
  · refine tendsto_atTop_mono (fun k => ?_) tendsto_natCast_atTop_atTop
    exact_mod_cast le_treeSize_zero k
  · refine tendsto_atTop_mono (fun k => ?_) tendsto_natCast_atTop_atTop
    rw [cosSq_zero]; push_cast; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]

/-- The error `1/4` for halfspaces on one bit. -/
theorem finite_size_bounds_nonvacuous : ∃ (d : ℕ) (_ : 1 ≤ d) (ε : ℝ) (_ : 0 ≤ ε) (_ : ε < 1 / 2)
    (C : Set ((Fin d → Bool) → Bool)) (_ : IsTargetClass C), True :=
  ⟨1, le_rfl, 1 / 4, by norm_num, by norm_num, _, halfspaces_class 1, trivial⟩

theorem uniform_exponent_nonvacuous : ∃ (δ : ℝ) (_ : 0 < δ), True := ⟨1, one_pos, trivial⟩

theorem vote_size_fixed_error_nonvacuous : ∃ (ε : ℝ) (_ : 0 < ε) (_ : ε < 1 / 2), True :=
  ⟨1 / 4, by norm_num, by norm_num, trivial⟩

theorem vote_stopping_formula_nonvacuous : ∃ (d : ℕ) (_ : 1 ≤ d) (ε : ℝ) (_ : 0 ≤ ε) (_ : ε < 1 / 2), True :=
  ⟨2, by norm_num, 1 / 4, by norm_num, by norm_num, trivial⟩

/-- "Both bits are `1`." -/
theorem zero_error_bound_nonvacuous :
    ∃ (d : ℕ) (_ : 1 ≤ d) (f : (Fin d → Bool) → Bool) (_ : Monotone f), True :=
  ⟨2, by norm_num, andBits, andBits_ordered.1, trivial⟩

theorem zero_error_maximum_nonvacuous :
    ∃ (d : ℕ) (_ : 1 ≤ d) (C : Set ((Fin d → Bool) → Bool)) (_ : IsTargetClass C), True :=
  ⟨2, by norm_num, _, isTargetClass_example, trivial⟩

/-- The second of two bits, with the order that begins with it, and the threshold `x_0 + x_1 ≥ 1`. -/
theorem profile_criterion_nonvacuous : ∃ (d : ℕ) (_ : 1 ≤ d) (f : (Fin d → Bool) → Bool) (σ : Equiv.Perm (Fin d))
    (c : Fin d → Bool) (_ : IsAdmissible f σ c) (k : ℕ) (_ : k ≤ d + 1), True :=
  ⟨2, by norm_num, secondBit, _, _, secondBit_admissible, 1, by norm_num, trivial⟩

/-- The vote on one bit, and the mixture of a constant with the tree that asks this bit. -/
theorem odd_vote_transfer_nonvacuous : ∃ (d : ℕ) (_ : Odd d) (f : (Fin d → Bool) → Bool) (σ : Equiv.Perm (Fin d))
    (c : Fin d → Bool) (_ : IsAdmissible f σ c) (G : PMF (DTree d)) (_ : IsRandomTree G), True :=
  ⟨1, odd_one, vote 1 1, 1, fun _ => false, vote_one_admissible, halfAsk, halfAsk_random, trivial⟩

/-- "Both bits are `1`" with its exact tree. -/
theorem exists_ordered_tree_nonvacuous : ∃ (d : ℕ) (_ : 1 ≤ d) (f : (Fin d → Bool) → Bool) (σ : Equiv.Perm (Fin d))
    (c : Fin d → Bool) (_ : IsAdmissible f σ c) (g : DTree d) (_ : g.ReadOnce), True :=
  ⟨2, by norm_num, andBits, 1, _, andBits_admissible, andTree, orderedFrom_example.readOnce, trivial⟩

theorem comparison_to_vote_nonvacuous : ∃ (d : ℕ) (_ : 1 ≤ d) (ε : ℝ) (_ : 0 ≤ ε) (_ : ε < 1 / 2)
    (C : Set ((Fin d → Bool) → Bool)) (_ : IsTargetClass C), True :=
  ⟨3, by norm_num, 1 / 4, by norm_num, by norm_num, _, halfspaces_class 3, trivial⟩

theorem odd_vote_depth_nonvacuous : ∃ (d : ℕ) (_ : Odd d) (ε : ℝ) (_ : 0 ≤ ε) (_ : ε < 1 / 2), True :=
  ⟨3, by decide, 1 / 4, by norm_num, by norm_num, trivial⟩

theorem rounding_bound_nonvacuous : ∃ (d : ℕ) (_ : 1 ≤ d) (ε : ℝ) (_ : 0 ≤ ε) (_ : ε < 1 / 2)
    (f : (Fin d → Bool) → Bool) (_ : HasAdmissibleOrder f), True :=
  ⟨2, by norm_num, 1 / 4, by norm_num, by norm_num, secondBit, isRegular_example, trivial⟩

theorem rounding_bound_sharp_nonvacuous : ∃ (d : ℕ) (_ : 1 ≤ d), True := ⟨3, by norm_num, trivial⟩

theorem even_factor_sharp_nonvacuous : ∃ (m : ℕ) (_ : 1 ≤ m), True := ⟨2, by norm_num, trivial⟩

theorem vote_pair_comparison_nonvacuous : ∃ (ε : ℝ) (_ : 0 < ε) (_ : ε < 1 / 2) (S : ℕ → ℕ → ℝ)
    (_ : IsVoteSize ε S), True :=
  ⟨1 / 4, by norm_num, by norm_num, _, isVoteSize_example, trivial⟩

theorem depth_law_nonvacuous : ∃ (d : ℕ) (_ : 1 ≤ d) (f : (Fin d → Bool) → Bool) (σ : Equiv.Perm (Fin d))
    (c : Fin d → Bool) (_ : IsAdmissible f σ c) (r : ℕ) (_ : r ≤ d), True :=
  ⟨2, by norm_num, secondBit, _, _, secondBit_admissible, 1, by norm_num, trivial⟩

theorem worst_depth_error_nonvacuous :
    ∃ (d : ℕ) (_ : 1 ≤ d) (C : Set ((Fin d → Bool) → Bool)) (_ : IsTargetClass C), True :=
  ⟨2, by norm_num, _, isTargetClass_example, trivial⟩

theorem optima_attained_nonvacuous : ∃ (d : ℕ) (_ : 1 ≤ d), True := ⟨1, le_rfl, trivial⟩

theorem node_counts_nonvacuous : ∃ (_ : ℕ), True := ⟨2, trivial⟩

theorem treeSize_eq_unrestricted_nonvacuous : ∃ (d : ℕ) (_ : ℝ) (_ : (Fin d → Bool) → Bool), True :=
  ⟨2, 1 / 4, andBits, trivial⟩

/-- `x_0 + x_1 ≥ 2` with the weights `1, 1`. -/
theorem halfspace_admissible_nonvacuous : ∃ (d : ℕ) (f : (Fin d → Bool) → Bool) (w : Fin d → ℝ) (θ : ℝ)
    (_ : ∀ x, f x = true ↔ θ ≤ ∑ i, if x i = true then w i else 0) (σ : Equiv.Perm (Fin d))
    (_ : ∀ i j : Fin d, i ≤ j → |w (σ j)| ≤ |w (σ i)|), True :=
  ⟨2, andBits, fun _ => 1, 2, andBits_weights, 1, fun _ _ _ => le_rfl, trivial⟩

end VoteTrees.Sanity
