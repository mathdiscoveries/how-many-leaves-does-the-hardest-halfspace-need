/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import UniformDecisionTreeSizeLawHardest.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Examples

Small trees, targets, randomized trees and stopping rules, with the values that the tests in `Sanity.lean` need.
-/

@[expose] public section

noncomputable section

namespace VoteTrees.Examples

open VoteTrees Finset

/-! ## Trees and targets -/

/-- The tree on one bit that asks the bit and returns it. -/
def askBit : DTree 1 := DTree.node 0 (DTree.leaf false) (DTree.leaf true)

/-- The tree on one bit that asks the bit a second time after the answer `0`. -/
def askTwice : DTree 1 := DTree.node 0 askBit (DTree.leaf true)

/-- The exact tree on two bits for "both bits are `1`". It stops after a first answer `0`. -/
def andTree : DTree 2 := DTree.node 0 (DTree.leaf false) (DTree.node 1 (DTree.leaf false) (DTree.leaf true))

/-- "Both bits are `1`." -/
def andBits : (Fin 2 → Bool) → Bool := fun x => x 0 && x 1

/-- "The bits differ." -/
def xorBits : (Fin 2 → Bool) → Bool := fun x => xor (x 0) (x 1)

/-- The first of two bits. -/
def firstBit : (Fin 2 → Bool) → Bool := fun x => x 0

/-- The second of two bits. -/
def secondBit : (Fin 2 → Bool) → Bool := fun x => x 1

theorem askBit_readOnce : askBit.ReadOnce := by simp [askBit, DTree.ReadOnce, DTree.queries]

theorem vote_one (x : Fin 1 → Bool) : vote 1 1 x = x 0 := by
  revert x; decide

theorem err_askBit : err askBit (vote 1 1) = 0 := by
  have h : (univ.filter fun x : Fin 1 → Bool => askBit.eval x ≠ vote 1 1 x).card = 0 := by decide
  rw [err, h]; simp

theorem err_leaf (b : Bool) : err (DTree.leaf b : DTree 1) (vote 1 1) = 1 / 2 := by
  have h : (univ.filter fun x : Fin 1 → Bool => (DTree.leaf b : DTree 1).eval x ≠ vote 1 1 x).card = 1 := by
    revert b; decide
  rw [err, h]; norm_num

/-- On one bit a tree without a question errs with probability `1/2`. -/
theorem err_ge (g : DTree 1) : 1 - 1 / 2 * (g.leaves : ℝ) ≤ err g (vote 1 1) := by
  cases g with
  | leaf b => rw [err_leaf]; norm_num [DTree.leaves]
  | node i a b =>
    have h1 : (2 : ℝ) ≤ ((DTree.node i a b).leaves : ℝ) := by
      have h2 := a.one_le_leaves
      have h3 := b.one_le_leaves
      have : 2 ≤ (DTree.node i a b).leaves := by simp only [DTree.leaves]; omega
      exact_mod_cast this
    linarith [err_nonneg (DTree.node i a b) (vote 1 1)]

/-! ## The equal mixture of two trees -/

/-- The randomized tree that is `T` or `U` with probability `1/2` each. -/
def fairMix {d : ℕ} (T U : DTree d) (h : T ≠ U) : PMF (DTree d) :=
  haveI := Classical.decEq (DTree d)
  PMF.ofFinset (fun V => if V = T ∨ V = U then 2⁻¹ else 0) {T, U}
    (by rw [sum_pair h]; simp [ENNReal.inv_two_add_inv_two])
    (by intro V hV; simp at hV; simp [hV])

theorem mean_fairMix {d : ℕ} (T U : DTree d) (h : T ≠ U) (F : DTree d → ℝ) :
    mean (fairMix T U h) F = (F T + F U) / 2 := by
  classical
  rw [mean, tsum_eq_sum (s := {T, U}), sum_pair h]
  · simp [fairMix]
    ring
  · intro V hV
    simp at hV
    simp [fairMix, hV]

theorem isRandomTree_fairMix {d : ℕ} (T U : DTree d) (h : T ≠ U) (hT : T.ReadOnce) (hU : U.ReadOnce) :
    IsRandomTree (fairMix T U h) := by
  classical
  intro V hV
  rw [PMF.mem_support_iff] at hV
  by_cases h1 : V = T ∨ V = U
  · rcases h1 with rfl | rfl
    · exact hT
    · exact hU
  · exact absurd (by simp [fairMix, h1]) hV

theorem leaf_ne_askBit : (DTree.leaf true : DTree 1) ≠ askBit := by simp [askBit]

/-- One bit is asked with probability `1/2`, and otherwise `1` is returned. -/
def halfAsk : PMF (DTree 1) := fairMix (DTree.leaf true) askBit leaf_ne_askBit

theorem halfAsk_random : IsRandomTree halfAsk := isRandomTree_fairMix _ _ _ trivial askBit_readOnce

theorem meanLeaves_halfAsk : meanLeaves halfAsk = 3 / 2 := by
  rw [meanLeaves, halfAsk, mean_fairMix]
  norm_num [DTree.leaves, askBit]

theorem meanErr_halfAsk : meanErr halfAsk (vote 1 1) = 1 / 4 := by
  rw [meanErr, halfAsk, mean_fairMix, err_leaf, err_askBit]
  norm_num

/-! ## Optima on one bit -/

theorem treeSize_zero : treeSize 0 (vote 1 1) = 2 := by
  refine treeSize_eq askBit askBit_readOnce err_askBit.le fun k _ hk => ?_
  have h1 := err_ge k
  have h2 : (2 : ℝ) ≤ k.leaves := by linarith
  exact_mod_cast h2

theorem treeSize_half : treeSize (1 / 2) (vote 1 1) = 1 :=
  treeSize_eq (DTree.leaf true) trivial (err_leaf true).le fun k _ _ => k.one_le_leaves

theorem randSize_quarter : randSize (1 / 4) (vote 1 1) = 3 / 2 := by
  rw [← meanLeaves_halfAsk]
  refine randSize_eq halfAsk halfAsk_random meanErr_halfAsk.le fun G hG h => ?_
  have h1 := mean_mono hG (F := fun g => 1 + -(1 / 2) * (g.leaves : ℝ)) (H := fun g => err g (vote 1 1))
    fun g _ => by linarith [err_ge g]
  rw [mean_add hG, mean_const hG, mean_const_mul] at h1
  rw [meanLeaves_halfAsk]
  rw [meanErr] at h
  rw [meanLeaves]
  linarith

theorem depthErr_zero : depthErr 0 (vote 1 1) = 1 / 2 := by
  rw [← err_leaf true]
  refine depthErr_eq (DTree.leaf true) trivial le_rfl fun k _ hk => ?_
  cases k with
  | leaf b => rw [err_leaf, err_leaf]
  | node i a b => simp [DTree.depth] at hk

/-- The tree that asks the only bit and returns the value of `f`. -/
def tableTree (f : (Fin 1 → Bool) → Bool) : DTree 1 :=
  DTree.node 0 (DTree.leaf (f fun _ => false)) (DTree.leaf (f fun _ => true))

theorem tableTree_readOnce (f : (Fin 1 → Bool) → Bool) : (tableTree f).ReadOnce := by
  simp [tableTree, DTree.ReadOnce, DTree.queries]

theorem err_tableTree (f : (Fin 1 → Bool) → Bool) : err (tableTree f) f = 0 := by
  have h : ∀ x : Fin 1 → Bool, (tableTree f).eval x = f x := by
    intro x
    have h1 : x = fun _ => x 0 := by funext i; rw [Subsingleton.elim i 0]
    rcases hx : x 0 with _ | _
    · rw [hx] at h1; rw [h1]; simp [tableTree, DTree.eval]
    · rw [hx] at h1; rw [h1]; simp [tableTree, DTree.eval]
  simp [err, h]

theorem depthErr_one (f : (Fin 1 → Bool) → Bool) : depthErr 1 f = 0 := by
  rw [← err_tableTree f]
  refine depthErr_eq (tableTree f) (tableTree_readOnce f) (by simp [tableTree, DTree.depth]) fun k _ _ => ?_
  rw [err_tableTree]; exact err_nonneg _ _

theorem treeSize_le_two (f : (Fin 1 → Bool) → Bool) : treeSize 0 f ≤ 2 :=
  (treeSize_le (tableTree f) (tableTree_readOnce f) (err_tableTree f).le).trans
    (by simp [tableTree, DTree.leaves])

/-- One of the two constants errs with probability at most `1/2`. -/
theorem exists_leaf (f : (Fin 1 → Bool) → Bool) : ∃ b, err (DTree.leaf b : DTree 1) f ≤ 1 / 2 := by
  refine ⟨f fun _ => true, ?_⟩
  have h : (univ.filter fun x : Fin 1 → Bool => (DTree.leaf (f fun _ => true) : DTree 1).eval x ≠ f x).card ≤ 1 := by
    refine card_le_one.2 ?_
    have h1 : ∀ x : Fin 1 → Bool, (DTree.leaf (f fun _ => true) : DTree 1).eval x ≠ f x → x = fun _ => false := by
      intro x hx
      have h1 : x = fun _ => x 0 := by funext i; rw [Subsingleton.elim i 0]
      rcases h2 : x 0 with _ | _
      · rw [h2] at h1; exact h1
      · rw [h2] at h1; exact absurd (by rw [h1]; rfl) hx
    intro x hx y hy
    rw [h1 x (mem_filter.1 hx).2, h1 y (mem_filter.1 hy).2]
  have h2 : ((univ.filter fun x : Fin 1 → Bool =>
      (DTree.leaf (f fun _ => true) : DTree 1).eval x ≠ f x).card : ℝ) ≤ 1 := by exact_mod_cast h
  rw [err, pow_one]
  linarith

theorem randSize_half (f : (Fin 1 → Bool) → Bool) : randSize (1 / 2) f = 1 := by
  obtain ⟨b, hb⟩ := exists_leaf f
  have h1 : meanLeaves (PMF.pure (DTree.leaf b : DTree 1)) = 1 := by
    rw [meanLeaves, mean_pure]; simp [DTree.leaves]
  refine (randSize_eq _ (isRandomTree_pure (g := DTree.leaf b) trivial) (by rw [meanErr, mean_pure]; exact hb) fun G hG _ => ?_).trans h1
  rw [h1]; exact one_le_meanLeaves hG

theorem randSize_zero_ge : 1 ≤ randSize 0 (vote 1 1) := by
  refine le_csInf ⟨_, PMF.pure askBit, isRandomTree_pure askBit_readOnce, ?_, rfl⟩ ?_
  · rw [meanErr, mean_pure, err_askBit]
  · rintro L ⟨G, hG, -, rfl⟩
    exact one_le_meanLeaves hG

/-- The vote of `2k + 1` bits needs at least `k` leaves at zero error. -/
theorem le_treeSize_zero (k : ℕ) : k ≤ treeSize 0 (vote (2 * k + 1) (2 * k + 1)) := by
  obtain ⟨g, h1, h2⟩ := exists_exact (vote (2 * k + 1) (2 * k + 1))
  refine le_csInf ⟨_, g, h1, h2, rfl⟩ ?_
  rintro L ⟨g', -, h3, rfl⟩
  have := lt_leaves_of_exact h3
  omega

/-! ## Halfspaces and ordered targets -/

theorem vote_one_halfspace : IsHalfspace (vote 1 1) :=
  ⟨fun _ => 1, 1, fun x => by
    rw [vote_one, Fin.sum_univ_one]
    rcases h : x 0 with _ | _ <;> norm_num⟩

theorem andBits_weights (x : Fin 2 → Bool) :
    andBits x = true ↔ (2 : ℝ) ≤ ∑ i, if x i = true then (fun _ : Fin 2 => (1 : ℝ)) i else 0 := by
  rw [Fin.sum_univ_two, andBits]
  rcases h0 : x 0 with _ | _ <;> rcases h1 : x 1 with _ | _ <;> norm_num

theorem andBits_halfspace : IsHalfspace andBits := ⟨fun _ => 1, 2, andBits_weights⟩

theorem const_halfspace (d : ℕ) : IsHalfspace (fun _ : Fin d → Bool => true) :=
  ⟨fun _ => 0, 0, fun x => by simp⟩

theorem xorBits_not_halfspace : ¬ IsHalfspace xorBits := by
  rintro ⟨w, θ, h⟩
  have h1 := h ![false, false]
  have h2 := h ![true, false]
  have h3 := h ![false, true]
  have h4 := h ![true, true]
  norm_num [xorBits, Fin.sum_univ_two] at h1 h2 h3 h4
  linarith

theorem andBits_ordered : IsOrderedMonotone andBits := by
  refine ⟨fun x y h => ?_, ?_⟩
  · have h0 := h 0
    have h1 := h 1
    revert h0 h1
    simp only [andBits]
    generalize x 0 = a; generalize x 1 = b; generalize y 0 = a'; generalize y 1 = b'
    revert a b a' b'; decide
  · decide

theorem secondBit_not_ordered : ¬ IsOrderedMonotone secondBit := fun h =>
  absurd (h.2 0 1 (by decide) ![false, false]) (by decide)

theorem recode_id {d : ℕ} (y : Fin d → Bool) : recode 1 (fun _ => false) y = y := by
  funext i
  simp only [recode, Bool.xor_false]
  rfl

theorem andBits_admissible : IsAdmissible andBits 1 fun _ => false := by
  simp only [IsAdmissible, recode_id]; exact andBits_ordered

theorem firstBit_ordered : IsOrderedMonotone firstBit :=
  ⟨fun _ _ h => h 0, by decide⟩

theorem secondBit_admissible : IsAdmissible secondBit (Equiv.swap 0 1) fun _ => false := by
  have h : (fun y => secondBit (recode (Equiv.swap 0 1) (fun _ => false) y)) = firstBit := by
    funext y; simp [secondBit, recode, firstBit]
  rw [IsAdmissible, h]; exact firstBit_ordered

theorem secondBit_not_admissible : ¬ IsAdmissible secondBit 1 fun _ => false := by
  simp only [IsAdmissible, recode_id]; exact secondBit_not_ordered

theorem xorBits_not_regular : ¬ HasAdmissibleOrder xorBits := by
  rintro ⟨σ, c, h, -⟩
  have h1 := h (show ![false, false] ≤ ![true, false] by decide)
  have h2 := h (show ![false, false] ≤ ![false, true] by decide)
  have h3 := h (show ![true, false] ≤ ![true, true] by decide)
  have h4 := h (show ![false, true] ≤ ![true, true] by decide)
  clear h
  revert h1 h2 h3 h4
  revert σ c
  decide +kernel

theorem vote_one_admissible : IsAdmissible (vote 1 1) 1 fun _ => false := by
  simp only [IsAdmissible, recode_id]
  exact ⟨fun x y h => by simp only [vote_one]; exact h 0,
    fun i j h => absurd h (by rw [Subsingleton.elim i j]; exact lt_irrefl _)⟩

theorem halfspaces_class (d : ℕ) : IsTargetClass {f : (Fin d → Bool) → Bool | IsHalfspace f} := Or.inl rfl

/-! ## Largest values over a class on one bit -/

theorem worstTreeSize_zero : worstTreeSize {f : (Fin 1 → Bool) → Bool | IsHalfspace f} 0 = 2 := by
  have h : IsGreatest (treeSize 0 '' {f : (Fin 1 → Bool) → Bool | IsHalfspace f}) 2 := by
    refine ⟨⟨vote 1 1, vote_one_halfspace, treeSize_zero⟩, ?_⟩
    rintro L ⟨f, -, rfl⟩
    exact treeSize_le_two f
  exact h.csSup_eq

theorem worstRandSize_half : worstRandSize {f : (Fin 1 → Bool) → Bool | IsHalfspace f} (1 / 2) = 1 := by
  have h : IsGreatest (randSize (1 / 2) '' {f : (Fin 1 → Bool) → Bool | IsHalfspace f}) 1 := by
    refine ⟨⟨vote 1 1, vote_one_halfspace, randSize_half _⟩, ?_⟩
    rintro L ⟨f, -, rfl⟩
    exact (randSize_half f).le
  exact h.csSup_eq

theorem worstRandSize_quarter_ge :
    3 / 2 ≤ worstRandSize {f : (Fin 1 → Bool) → Bool | IsHalfspace f} (1 / 4) := by
  rw [← randSize_quarter]
  exact le_csSup ((Set.toFinite _).image _).bddAbove ⟨_, vote_one_halfspace, rfl⟩

theorem worstDepthErr_one : worstDepthErr {f : (Fin 1 → Bool) → Bool | IsHalfspace f} 1 = 0 := by
  have h : IsGreatest (depthErr 1 '' {f : (Fin 1 → Bool) → Bool | IsHalfspace f}) 0 := by
    refine ⟨⟨vote 1 1, vote_one_halfspace, depthErr_one _⟩, ?_⟩
    rintro L ⟨f, -, rfl⟩
    exact (depthErr_one f).le
  exact h.csSup_eq

theorem worstDepthErr_zero_ge :
    1 / 2 ≤ worstDepthErr {f : (Fin 1 → Bool) → Bool | IsHalfspace f} 0 := by
  rw [← depthErr_zero]
  exact le_csSup ((Set.toFinite _).image _).bddAbove ⟨_, vote_one_halfspace, rfl⟩

/-! ## Numbers -/

theorem cosSq_zero : cosSq 0 = 1 := by simp [cosSq]

theorem cosSq_quarter : cosSq (1 / 4) = 1 / 2 := by
  rw [cosSq, show Real.pi * (1 / 4) = Real.pi / 4 by ring, Real.cos_pi_div_four, div_pow,
    Real.sq_sqrt (by norm_num)]
  norm_num

theorem arcMass_one_one : arcMass 1 1 = 1 / 2 := by
  norm_num [arcMass, centralProb, Nat.centralBinom, Nat.choose]

theorem arcLevel_quarter : arcLevel 2 (1 / 4) = 1 := by
  have h : IsLeast {i | 1 - 2 * (1 / 4 : ℝ) ≤ arcMass (2 / 2) i} 1 := by
    refine ⟨by simp only [Set.mem_ofPred_eq]; rw [show 2 / 2 = 1 from rfl, arcMass_one_one]; norm_num,
      fun i hi => ?_⟩
    rcases Nat.eq_zero_or_pos i with rfl | h
    · norm_num [arcMass] at hi
    · exact h
  exact h.csInf_eq

theorem arcLevel_zero_ne : arcLevel 2 0 ≠ 1 := by
  intro h
  have h1 : arcLevel 2 0 ∈ {i | 1 - 2 * (0 : ℝ) ≤ arcMass (2 / 2) i} :=
    Nat.sInf_mem ⟨2, by norm_num [arcMass, centralProb, sum_range_succ, Nat.centralBinom, Nat.choose]⟩
  rw [h, Set.mem_ofPred_eq, show 2 / 2 = 1 from rfl, arcMass_one_one] at h1
  norm_num at h1

theorem centralIndex_three : centralIndex 3 = 2 := by
  have h : IsLeast {j | (3 : ℝ) ≤ (j.centralBinom : ℝ)} 2 := by
    refine ⟨by norm_num [Nat.centralBinom, Nat.choose], fun j hj => ?_⟩
    by_contra h
    have h1 : j < 2 := not_le.1 h
    interval_cases j <;> norm_num [Nat.centralBinom, Nat.choose] at hj
  exact h.csInf_eq

theorem centralIndex_six_le : centralIndex 6 ≤ 2 :=
  Nat.sInf_le (by norm_num [Nat.centralBinom, Nat.choose])

/-! ## Stopping rules on two bits -/

/-- Stop after the first bit if it is `1`, and read both bits otherwise. -/
def stopAtOne : (Fin 2 → Bool) → ℕ := fun x => if x 0 = true then 1 else 2

/-- This map looks at the second bit before it decides whether to read it. -/
def peek : (Fin 2 → Bool) → ℕ := fun x => if x 1 = true then 1 else 2

/-- Stop before the first bit. -/
def stopNow : (Fin 2 → Bool) → ℕ := fun _ => 0

theorem stopPosterior_now (x : Fin 2 → Bool) : stopPosterior (vote 2 2) stopNow x = 3 / 4 := by
  have h1 : (univ.filter fun y : Fin 2 → Bool =>
      (stopNow y = stopNow x ∧ ones y (stopNow y) = ones x (stopNow x)) ∧ vote 2 2 y = true).card = 3 := by
    revert x; decide +kernel
  have h2 : (univ.filter fun y : Fin 2 → Bool =>
      stopNow y = stopNow x ∧ ones y (stopNow y) = ones x (stopNow x)).card = 4 := by
    revert x; decide +kernel
  rw [stopPosterior, h1, h2]; norm_num

theorem stopErr_now : stopErr (vote 2 2) stopNow = 1 / 4 := by
  simp only [stopErr, stopPosterior_now, sum_const, card_univ]
  norm_num

theorem stopCost_atOne : stopCost stopAtOne = 3 := by
  have h : ∑ x, (2 : ℕ) ^ stopAtOne x = 12 := by decide +kernel
  have h1 : ∑ x, (2 : ℝ) ^ stopAtOne x = 12 := by exact_mod_cast h
  rw [stopCost, h1]; norm_num

/-! ## The finite problems for the leading factor -/

/-- The tree on five bits that asks the first bit and stops. -/
def oneSplit : DTree (4 * 1 + 1) := DTree.node 0 (DTree.leaf true) (DTree.leaf true)

theorem isRandomOrderedTree_pure {d : ℕ} {σ : Equiv.Perm (Fin d)} {g : DTree d} (h : g.OrderedFrom σ 0) :
    IsRandomOrderedTree σ (PMF.pure g) := by
  intro k hk
  rw [PMF.support_pure, Set.mem_singleton_iff] at hk
  exact hk ▸ h

theorem forestCost_oneSplit : forestCost 1 (fun _ => PMF.pure oneSplit) = 5 / 4 := by
  simp only [forestCost, mean_pure]
  norm_num [oneSplit, DTree.splitsAt, sum_range_succ]

theorem forestReward_oneSplit : forestReward 1 (fun _ => PMF.pure oneSplit) = 1 := by
  simp only [forestReward, mean_pure]
  norm_num [oneSplit, DTree.zeroReward, Fin.sum_univ_succ]

theorem forestCost_leaf (K : ℕ) : forestCost K (fun _ => PMF.pure (DTree.leaf true)) = 0 := by
  simp [forestCost, mean_pure, DTree.splitsAt]

theorem forestReward_leaf (K : ℕ) : forestReward K (fun _ => PMF.pure (DTree.leaf true)) = 0 := by
  simp [forestReward, mean_pure, DTree.zeroReward]

theorem leafForest (K : ℕ) : IsWindowForest K fun _ => PMF.pure (DTree.leaf true) :=
  fun _ => isRandomOrderedTree_pure trivial

/-- Each internal node has a reward of at most `4^K`. -/
theorem zeroReward_le {d : ℕ} (K : ℕ) (σ : Equiv.Perm (Fin d)) (g : DTree d) (j : ℕ) (s : ℤ)
    (h : g.OrderedFrom σ j) (N : ℕ) (hN : d ≤ j + N) :
    g.zeroReward K j s ≤ 4 ^ K * ∑ k ∈ range N, (g.splitsAt k : ℝ) := by
  induction g generalizing j s N with
  | leaf b => simp [DTree.zeroReward, DTree.splitsAt]
  | node i a b ha hb =>
    obtain ⟨h0, h1, h2⟩ := h
    have hj : j < d := h0 ▸ (σ.symm i).isLt
    obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
    have h3 := ha (j + 1) (s - 1) h1 M (by omega)
    have h4 := hb (j + 1) (s + 1) h2 M (by omega)
    have h5 : (if s = 0 ∧ Even j then (4 : ℝ) ^ ((K : ℤ) - ((j / 2 : ℕ) : ℤ)) else 0) ≤ 4 ^ K := by
      split_ifs
      · rw [← zpow_natCast]
        exact zpow_le_zpow_right₀ (by norm_num) (by omega)
      · positivity
    rw [sum_range_succ']
    simp only [DTree.zeroReward, DTree.splitsAt, Nat.cast_add, sum_add_distrib, Nat.cast_one]
    linarith

theorem forestReward_le {μ : Fin (4 * 1 + 1) → PMF (DTree (4 * 1 + 1))} (h : IsWindowForest 1 μ) :
    forestReward 1 μ ≤ 4 * forestCost 1 μ := by
  have h1 : ∀ k, mean (μ k) (fun g => g.zeroReward 1 0 (2 * (((k : ℕ) : ℤ) - 2 * ((1 : ℕ) : ℤ)))) ≤
      4 * mean (μ k) fun g => ∑ j ∈ range (4 * 1 + 1), (g.splitsAt j : ℝ) := by
    intro k
    rw [← mean_const_mul]
    -- only trees of positive probability need to be ordered
    rw [mean_eq_sum (h k).isRandomTree, mean_eq_sum (h k).isRandomTree]
    refine sum_le_sum fun g _ => ?_
    by_cases hg : g ∈ (μ k).support
    · refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
      simpa using zeroReward_le 1 1 g 0 _ (h k g hg) (4 * 1 + 1) (by omega)
    · rw [PMF.mem_support_iff, not_not] at hg
      simp [hg]
  have h2 := sum_le_sum fun k (_ : k ∈ univ) => h1 k
  rw [← mul_sum] at h2
  rw [forestReward, forestCost, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right h2 (by positivity)

theorem forestCost_le {μ : Fin (4 * 1 + 1) → PMF (DTree (4 * 1 + 1))} (h : IsWindowForest 1 μ) :
    forestCost 1 μ ≤ 155 / 4 := by
  have h1 : ∀ k, mean (μ k) (fun g => ∑ j ∈ range (4 * 1 + 1), (g.splitsAt j : ℝ)) ≤ 31 := by
    intro k
    rw [← mean_const (h k).isRandomTree 31]
    refine mean_mono (h k).isRandomTree fun g _ => ?_
    have h2 : ∑ j ∈ range (4 * 1 + 1), g.splitsAt j ≤ ∑ j ∈ range (4 * 1 + 1), 2 ^ j :=
      sum_le_sum fun j _ => g.splitsAt_le j
    have h3 : ∑ j ∈ range (4 * 1 + 1), 2 ^ j = 31 := by decide
    rw [h3] at h2
    exact_mod_cast h2
  have h2 := sum_le_sum fun k (_ : k ∈ univ) => h1 k
  rw [sum_const, card_univ, Fintype.card_fin] at h2
  rw [forestCost]
  norm_num at h2 ⊢
  linarith

theorem windowCost_neg_one : windowCost 1 (-1) = 0 := by
  refine le_antisymm ?_ bot_le
  refine (iInf₂_le (fun _ => PMF.pure (DTree.leaf true)) ⟨leafForest 1, ?_⟩).trans ?_
  · rw [forestCost_leaf]; simp
  · rw [forestReward_leaf]; norm_num

theorem windowCost_zero_ge : ENNReal.ofReal (1 / 4) ≤ windowCost 1 0 := by
  refine le_iInf₂ fun μ h => ENNReal.ofReal_le_ofReal ?_
  have h1 := forestReward_le h.1
  have h2 := h.2
  norm_num at h2
  linarith

theorem windowCost_top : windowCost 1 200 = ⊤ := by
  refine iInf₂_eq_top.2 fun μ h => ?_
  have h1 := forestReward_le h.1
  have h2 := forestCost_le h.1
  have h3 := h.2
  norm_num at h3
  linarith

end VoteTrees.Examples
