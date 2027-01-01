/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import UniformDecisionTreeSizeLawHardest.FiniteBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The depth of an optimal mixture for the vote

The depth cap in Section 11 of the written proof. The written proof mixes an enlarged and a truncated tree. Here both
trees are compared with the optimal price: a split below the cap makes the price so high that every tree with the least
price has at least three quarters of the balanced splits at depth `2j`, which are more than the budget allows.
-/

@[expose] public section

noncomputable section

namespace VoteTrees

open Finset

theorem Shape.inf_le_left (S T : Shape) : (S.inf T).Le S := by
  induction S generalizing T with
  | leaf => trivial
  | node a b ha hb =>
    cases T with
    | leaf => trivial
    | node c e => exact ⟨ha c, hb e⟩

theorem Shape.inf_le_right (S T : Shape) : (S.inf T).Le T := by
  induction S generalizing T with
  | leaf => trivial
  | node a b ha hb =>
    cases T with
    | leaf => trivial
    | node c e => exact ⟨ha c, hb e⟩

theorem adv_sup (m : ℕ) (S T : Shape) : adv m (S.sup T) + adv m (S.inf T) = adv m S + adv m T := by
  simp only [adv]
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  have h : ((S.sup T).bal (2 * i) 0 : ℝ) + (S.inf T).bal (2 * i) 0 = S.bal (2 * i) 0 + T.bal (2 * i) 0 := by
    exact_mod_cast S.bal_sup T (2 * i) 0
  rw [← add_mul, h, add_mul]

/-- The tree that computes the vote of the first `2j + 1` bits, with its size and its balanced splits. -/
theorem exists_pruned_vote {m j : ℕ} (hj : j ≤ m) :
    ∃ P : Shape, P.depth ≤ 2 * j + 1 ∧ P.nodes + 1 ≤ (j + 1).centralBinom ∧
      ∀ i ≤ j, P.bal (2 * i) 0 = i.centralBinom := by
  obtain ⟨P, p1, p2, p3⟩ := exists_small_shape (d := 2 * m + 1) (r := 2 * j + 1) (by omega)
    (isOrderedMonotone_threshold (2 * m + 1) (2 * m + 1) ((2 * m + 1 + 1) / 2))
  refine ⟨P, p1, ?_, ?_⟩
  · rw [Nat.centralBinom_eq_two_mul_choose]
    rwa [show (2 * j + 1 + 1) / 2 = j + 1 by omega, show 2 * j + 1 + 1 = 2 * (j + 1) by ring] at p3
  · have h1 : adv m (Shape.full (2 * j + 1)) ≤ adv m P := by
      rw [adv_eq, adv_eq]
      have : ((P.loss (vote (2 * m + 1) (2 * m + 1)) : ℕ) : ℝ) ≤ (Shape.full (2 * j + 1)).loss (vote (2 * m + 1) (2 * m + 1)) := by
        exact_mod_cast p2
      have := div_le_div_of_nonneg_right this (show (0 : ℝ) ≤ 4 ^ m by positivity)
      linarith
    have h2 : ∀ i ∈ range (m + 1), (P.bal (2 * i) 0 : ℝ) * splitGain m i ≤
        ((Shape.full (2 * j + 1)).bal (2 * i) 0 : ℝ) * splitGain m i := by
      intro i _
      refine mul_le_mul_of_nonneg_right ?_ (splitGain_pos _ _).le
      exact_mod_cast (Shape.le_full p1).bal_le _ _
    have h3 := (sum_eq_sum_iff_of_le h2).1 (le_antisymm (sum_le_sum h2) h1)
    intro i hi
    have h4 := mul_right_cancel₀ (splitGain_pos m i).ne' (h3 i (mem_range.2 (by omega)))
    rw [Shape.bal_full (by omega), walk_even] at h4
    exact_mod_cast h4

theorem centralBinom_unbounded (x : ℝ) : ∃ j : ℕ, x ≤ (j.centralBinom : ℝ) := by
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt x (show (1 : ℝ) < 2 by norm_num)
  refine ⟨k, hk.le.trans ?_⟩
  have : ∀ i : ℕ, 2 ^ i ≤ i.centralBinom := by
    intro i
    induction i with
    | zero => simp
    | succ i ih => have := (centralBinom_succ_bounds i).1; rw [pow_succ]; omega
  exact_mod_cast this k

theorem centralIndex_isLeast (x : ℝ) : IsLeast {j | x ≤ (j.centralBinom : ℝ)} (centralIndex x) :=
  ⟨Nat.sInf_mem (centralBinom_unbounded x), fun _ h => Nat.sInf_le h⟩

/-- Cutting a shape off at depth `2l - 1` or `2l` loses at most the gain of a balanced split at depth `2l` for each removed
split. -/
theorem adv_truncate {m l r : ℕ} (hr : 2 * l ≤ r + 1) (hr' : r ≤ 2 * l) (S : Shape) (g : ℝ) (hg : 0 ≤ g)
    (hl : l ≤ m → splitGain m l ≤ g) :
    adv m S - adv m (S.inf (Shape.full r)) ≤ g * ((S.nodes : ℝ) - (S.inf (Shape.full r)).nodes) := by
  set F := Shape.full r with hF
  have h1 := adv_sup m S F
  have h2 : ((S.sup F).nodes : ℝ) + (S.inf F).nodes = S.nodes + F.nodes := by exact_mod_cast S.nodes_sup F
  have h3 : adv m (S.sup F) - adv m F ≤ g * (((S.sup F).nodes : ℝ) - F.nodes) := by
    have hle : F.Le (S.sup F) := Shape.le_sup_right S F
    rw [adv, adv, ← sum_sub_distrib]
    have h4 : ∀ i ∈ range (m + 1), ((S.sup F).bal (2 * i) 0 : ℝ) * splitGain m i - (F.bal (2 * i) 0 : ℝ) * splitGain m i ≤
        g * (((S.sup F).splitsAt (2 * i) : ℝ) - F.splitsAt (2 * i)) := by
      intro i hi
      have hi := mem_range.1 hi
      have h5 : ((F.splitsAt (2 * i) : ℕ) : ℝ) ≤ (S.sup F).splitsAt (2 * i) := by exact_mod_cast hle.splitsAt_le _
      by_cases hil : i < l
      · have h6 : (S.sup F).bal (2 * i) 0 ≤ F.bal (2 * i) 0 := by
          rw [hF, Shape.bal_full (by omega)]; exact Shape.bal_le_walk _ _ _
        have h7 : ((S.sup F).bal (2 * i) 0 : ℝ) ≤ F.bal (2 * i) 0 := by exact_mod_cast h6
        have := mul_le_mul_of_nonneg_right h7 (splitGain_pos m i).le
        have := mul_nonneg hg (sub_nonneg.2 h5)
        linarith
      · have h6 : F.splitsAt (2 * i) = 0 :=
          Shape.splitsAt_of_depth_le (by rw [hF, Shape.depth_full]; omega)
        have h7 : F.bal (2 * i) 0 = 0 := Shape.bal_of_depth_le (by rw [hF, Shape.depth_full]; omega) _
        rw [h6, h7]
        have h8 : ((S.sup F).bal (2 * i) 0 : ℝ) ≤ (S.sup F).splitsAt (2 * i) := by
          exact_mod_cast Shape.bal_le_splitsAt _ _ _
        have h9 : splitGain m i ≤ g := (splitGain_anti (by omega) (by omega)).trans (hl (by omega))
        have := mul_le_mul h8 h9 (splitGain_pos m i).le (Nat.cast_nonneg _)
        simp only [Nat.cast_zero, zero_mul, sub_zero]; linarith
    refine (sum_le_sum h4).trans ?_
    rw [← mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ hg
    set R := (S.sup F).depth + F.depth + (2 * m + 2) with hR
    rw [Shape.nodes_eq_sum (S := S.sup F) (r := R) (by omega), Shape.nodes_eq_sum (S := F) (r := R) (by omega)]
    push_cast
    rw [← sum_sub_distrib]
    have h5 : ∑ i ∈ range (m + 1), (((S.sup F).splitsAt (2 * i) : ℝ) - F.splitsAt (2 * i)) =
        ∑ k ∈ (range (m + 1)).image (2 * ·), (((S.sup F).splitsAt k : ℝ) - F.splitsAt k) := by
      rw [sum_image]; intro a _ b _ h; simpa using h
    rw [h5]
    refine sum_le_sum_of_subset_of_nonneg (fun k hk => ?_) fun k _ _ => ?_
    · obtain ⟨i, hi, rfl⟩ := mem_image.1 hk
      have := mem_range.1 hi
      exact mem_range.2 (by omega)
    · rw [sub_nonneg]; exact_mod_cast hle.splitsAt_le k
  nlinarith

/-- **The depth cap.** If `c_j` is at least twice a budget for the odd vote, then some optimal mixture of two shapes
has depth at most `2j + 7`. -/
theorem exists_capped_mixture {ε : ℝ} (h0 : 0 ≤ ε) (m j : ℕ)
    (hj : 2 * randSize ε (vote (2 * m + 1) (2 * m + 1)) ≤ j.centralBinom) :
    ∃ A B : Shape, A.depth ≤ min (2 * m + 1) (2 * j + 7) ∧ B.depth ≤ min (2 * m + 1) (2 * j + 7) ∧
      ∃ β : ℝ, 0 ≤ β ∧ β ≤ 1 ∧
      (1 - β) * A.loss (vote (2 * m + 1) (2 * m + 1)) + β * B.loss (vote (2 * m + 1) (2 * m + 1)) ≤
        2 ^ (2 * m + 1) * ε ∧
      randSize ε (vote (2 * m + 1) (2 * m + 1)) = 1 + ((1 - β) * A.nodes + β * B.nodes) := by
  obtain ⟨κ, k0, A, B, hAB, hB, hp, hq, β, b0, b1, h1, -, h2⟩ := exists_randSize_vote h0 (2 * m + 1)
  suffices hcap : B.depth ≤ 2 * j + 7 from
    ⟨A, B, hAB.depth_le.trans (le_min hB hcap), le_min hB hcap, β, b0, b1, h1, h2⟩
  by_contra hc
  push Not at hc
  have hjm : j ≤ m := by omega
  set μ := κ * 4 ^ m with hμ
  have hμ0 : 0 ≤ μ := by positivity
  -- the price in terms of the advantage
  have hloss : ∀ U : Shape, κ * U.loss (vote (2 * m + 1) (2 * m + 1)) = μ - μ * adv m U := by
    intro U
    rw [adv_eq, hμ]
    have : (0 : ℝ) < 4 ^ m := by positivity
    field_simp; ring
  have hopt : ∀ U : Shape, U.depth ≤ 2 * m + 1 → (A.nodes : ℝ) - μ * adv m A ≤ U.nodes - μ * adv m U := by
    intro U hU
    have := hp U hU
    rw [hloss, hloss] at this; linarith
  have heq : (B.nodes : ℝ) - μ * adv m B = A.nodes - μ * adv m A := by
    rw [hloss, hloss] at hq; linarith
  have hg0 := splitGain_pos m j
  -- truncation shows that the price is high
  have h3 : 16 ≤ μ * splitGain m j := by
    have hl : j + 4 ≤ m → splitGain m (j + 4) ≤ splitGain m j / 16 := by
      intro h; have := splitGain_le_pow h; norm_num at this; linarith
    have h4 := adv_truncate (m := m) (l := j + 4) (r := 2 * j + 7) (by omega) (by omega) B (splitGain m j / 16) (by positivity) hl
    set B' := B.inf (Shape.full (2 * j + 7)) with hB'
    have hle : B'.Le B := by
      exact Shape.inf_le_left _ _
    have h5 : B'.nodes < B.nodes := by
      by_contra hn
      have h6 := hle.eq_of_nodes_le (by omega)
      have h7 : B'.depth ≤ 2 * j + 7 := (Shape.inf_le_right _ _).depth_le.trans (Shape.depth_full _).le
      rw [h6] at h7; omega
    have h6 := hopt B' (hle.depth_le.trans hB)
    have h7 : (B'.nodes : ℝ) < B.nodes := by exact_mod_cast h5
    have h8 := mul_le_mul_of_nonneg_left h4 hμ0
    have h9 : (B.nodes : ℝ) - B'.nodes ≤ μ * splitGain m j / 16 * (B.nodes - B'.nodes) := by linarith
    have h10 : 1 ≤ μ * splitGain m j / 16 := by
      by_contra hh; push Not at hh
      nlinarith
    linarith
  -- so each optimal shape has most balanced splits at level `j`
  obtain ⟨P, p1, p2, p3⟩ := exists_pruned_vote hjm
  have hc0 : (0 : ℝ) < j.centralBinom := by exact_mod_cast j.centralBinom_pos
  have hP : (P.nodes : ℝ) ≤ 4 * j.centralBinom := by
    have := (centralBinom_succ_bounds j).2
    exact_mod_cast (by omega : P.nodes ≤ 4 * j.centralBinom)
  have key : ∀ U : Shape, U.depth ≤ 2 * m + 1 → (U.nodes : ℝ) - μ * adv m U = A.nodes - μ * adv m A →
      3 / 4 * (j.centralBinom : ℝ) ≤ U.nodes := by
    intro U hU hUe
    have h4 := hopt (U.sup P) (by rw [Shape.depth_sup]; omega)
    have h5 : ((U.sup P).nodes : ℝ) + (U.inf P).nodes = U.nodes + P.nodes := by exact_mod_cast U.nodes_sup P
    have h6 : splitGain m j * (j.centralBinom - U.bal (2 * j) 0) ≤ adv m (U.sup P) - adv m U := by
      have hle := Shape.le_sup_left U P
      have hle' := Shape.le_sup_right U P
      rw [adv, adv, ← sum_sub_distrib]
      have h7 : ∀ i ∈ range (m + 1), 0 ≤ ((U.sup P).bal (2 * i) 0 : ℝ) * splitGain m i -
          (U.bal (2 * i) 0 : ℝ) * splitGain m i := by
        intro i _
        rw [← sub_mul]
        refine mul_nonneg (sub_nonneg.2 ?_) (splitGain_pos _ _).le
        exact_mod_cast hle.bal_le _ _
      refine le_trans ?_ (single_le_sum h7 (mem_range.2 (Nat.lt_succ_of_le hjm)))
      have h8 : (j.centralBinom : ℝ) ≤ (U.sup P).bal (2 * j) 0 := by
        rw [← p3 j le_rfl]; exact_mod_cast hle'.bal_le _ _
      rw [← sub_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (by linarith) hg0.le
    have h9 := mul_le_mul_of_nonneg_left h6 hμ0
    have h10 : (0 : ℝ) ≤ (U.inf P).nodes := Nat.cast_nonneg _
    have h11 : (U.bal (2 * j) 0 : ℝ) ≤ U.nodes := by
      have := sum_bal_le U {j}
      rw [sum_singleton] at this
      exact_mod_cast this
    have h12 : (U.bal (2 * j) 0 : ℝ) ≤ j.centralBinom := by exact_mod_cast bal_le_centralBinom U j
    have h13 := mul_le_mul_of_nonneg_right h3 (sub_nonneg.2 h12)
    linarith
  have h4 := key A (hAB.depth_le.trans hB) rfl
  have h5 := key B hB heq
  have h6 := mul_le_mul_of_nonneg_left h4 (sub_nonneg.2 b1)
  have h7 := mul_le_mul_of_nonneg_left h5 b0
  linarith

end VoteTrees
