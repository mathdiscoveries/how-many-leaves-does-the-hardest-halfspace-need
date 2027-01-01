/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import UniformDecisionTreeSizeLawHardest.OptimalDepth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The scope of the comparison

Two remarks of the written proof that no compared theorem states: the equality in (9) whenever `1 - 2ε ≥ u_m`,
from Section 11, and the example at the start of Section 14. There a halfspace on four bits costs more than both votes
at certain prices for the depths, so the comparison of budgets has no analogue for arbitrary prices in even dimensions.
-/

@[expose] public section

noncomputable section

namespace VoteTrees

open Finset

/-- The equality in (9), for all errors with `1 - 2ε ≥ u_m`. -/
theorem randSize_odd_eq_of_le {ε : ℝ} (h0 : 0 ≤ ε) {m : ℕ} (h1 : centralProb m ≤ 1 - 2 * ε) :
    randSize ε (vote (2 * m + 1) (2 * m + 1)) = 2 * randSize ε (vote (2 * m) (2 * m)) := by
  rcases h1.lt_or_eq with h | h
  · refine randSize_odd_eq h0 ?_
    rw [centralBinom_eq]
    exact mul_lt_mul_of_pos_left h (by positivity)
  · refine le_antisymm (randSize_odd_le h0 m) ?_
    have hu := centralProb_pos m
    have hl : (2 * Shape.leaf.loss (vote (2 * m) (2 * m)) : ℝ) + m.centralBinom = 4 ^ m := by
      have := loss_vote_even m Shape.leaf
      simp only [Shape.bal, zero_mul, sum_const_zero, mul_zero, add_zero] at this
      exact_mod_cast this
    have h2 := randSize_vote_le (d := 2 * m) h0 (A := .leaf) (B := .leaf) (Nat.zero_le _) (Nat.zero_le _) (β := 0)
      le_rfl zero_le_one (by
        rw [pow_mul, show (2 : ℝ) ^ 2 = 4 by norm_num]
        rw [centralBinom_eq] at hl
        have : ε = (1 - centralProb m) / 2 := by linarith
        rw [this]; linarith)
    simp only [Shape.nodes, Nat.cast_zero, mul_zero, add_zero] at h2
    obtain ⟨A, B, -, -, β, b0, b1, h3, h4⟩ := exists_randSize_adv h0 m
    have hadv : ∀ S : Shape, adv m S ≤ centralProb m * S.nodes := by
      intro S
      have := adv_le (Nat.zero_le m) S
      simp only [zero_add, arcMass, range_one, sum_singleton, centralProb_zero, one_mul, Nat.sub_zero, splitGain,
        pow_zero, div_one, Nat.centralBinom_zero, Nat.cast_one] at this
      linarith
    have h5 := mul_le_mul_of_nonneg_left (hadv A) (sub_nonneg.2 b1)
    have h6 := mul_le_mul_of_nonneg_left (hadv B) b0
    have h7 : centralProb m * 1 ≤ centralProb m * ((1 - β) * A.nodes + β * B.nodes) := by linarith
    have h8 := le_of_mul_le_mul_left h7 hu
    linarith

/-! ## Prices for the depths -/

/-- The least price plus loss of a shape, by recursion on the number of bits. -/
def leastCost : ∀ {n : ℕ}, (ℕ → ℕ) → ((Fin n → Bool) → Bool) → ℕ
  | 0, _, _ => 0
  | _ + 1, c, f => min (Shape.leaf.loss f)
      (c 0 + leastCost (fun j => c (j + 1)) (sec false f) + leastCost (fun j => c (j + 1)) (sec true f))

theorem leastCost_le {n : ℕ} (c : ℕ → ℕ) (f : (Fin n → Bool) → Bool) (S : Shape) :
    (leastCost c f : ℝ) ≤ S.price (fun j => (c j : ℝ)) + S.loss f := by
  induction n generalizing c S with
  | zero =>
    have := S.price_nonneg (c := fun j => (c j : ℝ)) fun j => Nat.cast_nonneg _
    have h : (0 : ℝ) ≤ S.loss f := Nat.cast_nonneg _
    simp only [leastCost, Nat.cast_zero]; linarith
  | succ n ih =>
    cases S with
    | leaf =>
      simp only [leastCost, Shape.price, zero_add]
      exact_mod_cast min_le_left _ _
    | node a b =>
      have h1 := ih (fun j => c (j + 1)) (sec false f) a
      have h2 := ih (fun j => c (j + 1)) (sec true f) b
      have h3 : (leastCost c f : ℝ) ≤ ((c 0 + leastCost (fun j => c (j + 1)) (sec false f) +
          leastCost (fun j => c (j + 1)) (sec true f) : ℕ) : ℝ) := by exact_mod_cast min_le_right _ _
      refine h3.trans ?_
      simp only [Shape.price, Shape.loss]
      push_cast; linarith

theorem exists_leastCost {n : ℕ} (c : ℕ → ℕ) (f : (Fin n → Bool) → Bool) :
    ∃ S : Shape, S.depth ≤ n ∧ S.price (fun j => (c j : ℝ)) + S.loss f = leastCost c f := by
  induction n generalizing c with
  | zero => exact ⟨.leaf, le_rfl, by simp [Shape.price, Shape.loss_zero_bits, leastCost]⟩
  | succ n ih =>
    rcases le_total (Shape.leaf.loss f)
      (c 0 + leastCost (fun j => c (j + 1)) (sec false f) + leastCost (fun j => c (j + 1)) (sec true f)) with h | h
    · exact ⟨.leaf, Nat.zero_le _, by rw [leastCost, min_eq_left h]; simp [Shape.price]⟩
    · obtain ⟨a, a1, a2⟩ := ih (fun j => c (j + 1)) (sec false f)
      obtain ⟨b, b1, b2⟩ := ih (fun j => c (j + 1)) (sec true f)
      refine ⟨.node a b, by simp only [Shape.depth]; omega, ?_⟩
      rw [leastCost, min_eq_right h]
      simp only [Shape.price, Shape.loss]
      push_cast; linarith

/-- The halfspace with the weights `3, 3, 2, 2` and the threshold `6`. -/
def fourBits (x : Fin 4 → Bool) : Bool :=
  decide (6 ≤ 3 * (x 0).toNat + 3 * (x 1).toNat + 2 * (x 2).toNat + 2 * (x 3).toNat)

theorem isHalfspace_fourBits : IsHalfspace fourBits := by
  refine ⟨![3, 3, 2, 2], 6, fun x => ?_⟩
  rw [fourBits, decide_eq_true_eq, Fin.sum_univ_four]
  have h : ∀ b : Bool, ∀ w : ℕ, (if b = true then (w : ℝ) else 0) = ((w * b.toNat : ℕ) : ℝ) := by
    intro b w; cases b <;> simp
  have h3 := h (x 0) 3
  have h3' := h (x 1) 3
  have h2 := h (x 2) 2
  have h2' := h (x 3) 2
  push_cast at h3 h3' h2 h2'
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [h3, h3', h2, h2']
  exact_mod_cast Iff.rfl

/-- The prices `3, 1, 0, 1` in order of increasing depth. -/
def fourPrices (j : ℕ) : ℕ := if j = 0 then 3 else if j = 2 then 0 else 1

/-- The costs of the ordered trees on four bits: the price of the internal nodes plus the number of mistakes. -/
def fourCosts (f : (Fin 4 → Bool) → Bool) : Set ℝ :=
  {v | ∃ S : Shape, S.depth ≤ 4 ∧ S.price (fun j => (fourPrices j : ℝ)) + S.loss f = v}

theorem isLeast_fourCosts {f : (Fin 4 → Bool) → Bool} {v : ℕ} (h : leastCost fourPrices f = v) :
    IsLeast (fourCosts f) v := by
  obtain ⟨S, s1, s2⟩ := exists_leastCost fourPrices f
  refine ⟨⟨S, s1, by rw [s2, h]⟩, ?_⟩
  rintro _ ⟨U, -, rfl⟩
  have := leastCost_le fourPrices f U
  rwa [h] at this

/-- At these prices the least cost is `6` for the halfspace and `5` for the vote of all four bits and for the vote of the
first three bits. -/
theorem fourBits_dearer : IsLeast (fourCosts fourBits) 6 ∧ IsLeast (fourCosts (vote 4 4)) 5 ∧
    IsLeast (fourCosts (vote 4 3)) 5 := by
  have h1 : leastCost fourPrices fourBits = 6 := by decide +kernel
  have h2 : leastCost fourPrices (vote 4 4) = 5 := by decide +kernel
  have h3 : leastCost fourPrices (vote 4 3) = 5 := by decide +kernel
  exact ⟨by exact_mod_cast isLeast_fourCosts h1, by exact_mod_cast isLeast_fourCosts h2,
    by exact_mod_cast isLeast_fourCosts h3⟩

end VoteTrees
