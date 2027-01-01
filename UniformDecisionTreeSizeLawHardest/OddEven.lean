/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import UniformDecisionTreeSizeLawHardest.CentralBinomial
public import UniformDecisionTreeSizeLawHardest.DepthLaw
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Votes of consecutive sizes

The inequality (9) of the written proof and its equality case. A question at the root of the vote of `2m + 1` bits leaves
two dual thresholds of `2m` bits, one of which is the vote. The written proof moves splits to the root of an optimal
mixture. Here the equality follows from the optimal price of the even vote.
-/

@[expose] public section

noncomputable section

namespace VoteTrees

open Finset

/-- The loss of a root question in the vote of `2m + 1` bits, in terms of the vote of `2m` bits. -/
theorem loss_vote_node (m : ℕ) (S T : Shape) :
    (Shape.node S T).loss (vote (2 * m + 1) (2 * m + 1)) =
      S.mirror.loss (vote (2 * m) (2 * m)) + T.loss (vote (2 * m) (2 * m)) := by
  have h1 : (2 * m + 1 + 1) / 2 = m + 1 := by omega
  have h2 : (2 * m + 1) / 2 = m := by omega
  have h3 : threshold (2 * m) (2 * m) (m + 1) = dual (threshold (2 * m) (2 * m) m) := by
    rw [dual_threshold le_rfl (by omega)]; congr 1; omega
  have h4 := Shape.loss_mirror S.mirror (threshold (2 * m) (2 * m) m)
  rw [vote, vote, h1, h2]
  simp only [Shape.loss, sec_threshold, Bool.toNat_false, Bool.toNat_true, Nat.sub_zero, Nat.add_sub_cancel]
  rw [h3, ← Shape.loss_mirror S, dual_dual]

theorem Shape.mirror_mirror (S : Shape) : S.mirror.mirror = S := by
  induction S with
  | leaf => rfl
  | node a b iha ihb => simp [Shape.mirror, iha, ihb]

theorem recode_one_fun {d : ℕ} (f : (Fin d → Bool) → Bool) : (fun y => f (recode 1 (fun _ => false) y)) = f := by
  funext y; rw [recode_one]

/-- Shapes in place of trees in the upper bound for a vote. -/
theorem randSize_vote_le {d : ℕ} {ε : ℝ} (h0 : 0 ≤ ε) {A B : Shape} (hA : A.depth ≤ d) (hB : B.depth ≤ d) {β : ℝ}
    (h1 : 0 ≤ β) (h2 : β ≤ 1) (h3 : (1 - β) * A.loss (vote d d) + β * B.loss (vote d d) ≤ 2 ^ d * ε) :
    randSize ε (vote d d) ≤ 1 + ((1 - β) * A.nodes + β * B.nodes) := by
  refine randSize_le_shapes h0 (vote d d) 1 (fun _ => false) hA hB h1 h2 ?_
  rw [recode_one_fun]; exact h3

/-- The optimal mixture and its price for a vote. -/
theorem exists_randSize_vote {ε : ℝ} (h0 : 0 ≤ ε) (d : ℕ) :
    ∃ κ : ℝ, 0 ≤ κ ∧ ∃ A B : Shape, A.Le B ∧ B.depth ≤ d ∧
      (∀ U : Shape, U.depth ≤ d →
        (A.nodes : ℝ) + κ * A.loss (vote d d) ≤ U.nodes + κ * U.loss (vote d d)) ∧
      (B.nodes : ℝ) + κ * B.loss (vote d d) = A.nodes + κ * A.loss (vote d d) ∧
      ∃ β : ℝ, 0 ≤ β ∧ β ≤ 1 ∧ (1 - β) * A.loss (vote d d) + β * B.loss (vote d d) ≤ 2 ^ d * ε ∧
        κ * ((1 - β) * A.loss (vote d d) + β * B.loss (vote d d) - 2 ^ d * ε) = 0 ∧
        randSize ε (vote d d) = 1 + ((1 - β) * A.nodes + β * B.nodes) := by
  have h := exists_randSize_eq h0 (isAdmissible_threshold d d ((d + 1) / 2))
  rw [recode_one_fun] at h
  exact h

/-- The inequality (9). -/
theorem randSize_odd_le {ε : ℝ} (h0 : 0 ≤ ε) (m : ℕ) :
    randSize ε (vote (2 * m + 1) (2 * m + 1)) ≤ 2 * randSize ε (vote (2 * m) (2 * m)) := by
  obtain ⟨κ, -, A, B, hAB, hB, -, -, β, b0, b1, h1, -, h2⟩ := exists_randSize_vote h0 (2 * m)
  have hd : ∀ S : Shape, S.depth ≤ 2 * m → (Shape.node S.mirror S).depth ≤ 2 * m + 1 := by
    intro S hS; simp [Shape.depth, Shape.depth_mirror, hS]
  have h3 := randSize_vote_le (d := 2 * m + 1) h0 (hd A (hAB.depth_le.trans hB)) (hd B hB) b0 b1 (by
    rw [loss_vote_node, loss_vote_node, Shape.mirror_mirror, Shape.mirror_mirror, pow_succ]
    push_cast; linarith)
  refine h3.trans (le_of_eq ?_)
  rw [h2]
  simp only [Shape.nodes, Shape.nodes_mirror]
  push_cast; ring

/-- The arithmetic of two mixtures at one price. -/
theorem mixture_compare {κ β β' a b x y a' b' x' y' E F : ℝ} (k0 : 0 ≤ κ) (b0' : 0 ≤ β') (b1' : β' ≤ 1)
    (hq : b + κ * y = a + κ * x) (h3 : κ * ((1 - β) * x + β * y - E) = 0)
    (h2 : (1 - β') * x' + β' * y' ≤ F) (hF : F = 2 * E)
    (h5 : 2 * (1 + (a + κ * x)) ≤ 1 + a' + κ * x') (h6 : 2 * (1 + (a + κ * x)) ≤ 1 + b' + κ * y') :
    2 * (1 + ((1 - β) * a + β * b)) ≤ 1 + ((1 - β') * a' + β' * b') := by
  have h7 := mul_le_mul_of_nonneg_left h5 (sub_nonneg.2 b1')
  have h8 := mul_le_mul_of_nonneg_left h6 b0'
  have h9 := mul_le_mul_of_nonneg_left h2 k0
  have h12 : β * (b + κ * y) = β * (a + κ * x) := by rw [hq]
  rw [hF] at h9
  linarith

/-- One split lowers twice the loss for the even vote by at most `c_m`. -/
theorem loss_vote_even_ge (m : ℕ) (S : Shape) :
    (4 : ℝ) ^ m ≤ 2 * S.loss (vote (2 * m) (2 * m)) + m.centralBinom + S.nodes * m.centralBinom := by
  have h5 := loss_vote_even m S
  have h6 : ∑ i ∈ range m, S.bal (2 * i + 1) 1 * (m - 1 - i).centralBinom * 2 ≤ S.nodes * m.centralBinom := by
    have h7 : ∀ i ∈ range m, S.bal (2 * i + 1) 1 * (m - 1 - i).centralBinom * 2 ≤
        S.splitsAt (2 * i + 1) * m.centralBinom := by
      intro i hi
      have a1 := S.bal_le_splitsAt (2 * i + 1) 1
      have a2 : 2 * (m - 1 - i).centralBinom ≤ m.centralBinom := by
        have hi := mem_range.1 hi
        have := (centralBinom_succ_bounds (m - 1 - i)).1
        exact this.trans (centralBinom_mono (by omega))
      calc _ = S.bal (2 * i + 1) 1 * (2 * (m - 1 - i).centralBinom) := by ring
        _ ≤ _ := Nat.mul_le_mul a1 a2
    refine (sum_le_sum h7).trans ?_
    rw [← sum_mul]
    refine Nat.mul_le_mul_right _ ?_
    rw [Shape.nodes_eq_sum (r := S.depth + (2 * m)) (S := S) (by omega)]
    have h8 : ∑ i ∈ range m, S.splitsAt (2 * i + 1) = ∑ j ∈ (range m).image (fun i => 2 * i + 1), S.splitsAt j := by
      rw [sum_image]; intro a _ b _ h; simpa using h
    rw [h8]
    refine sum_le_sum_of_subset fun j hj => ?_
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hj
    have := mem_range.1 hi
    exact mem_range.2 (by omega)
  have h9 : ((4 ^ m : ℕ) : ℝ) ≤ 2 * S.loss (vote (2 * m) (2 * m)) + m.centralBinom + S.nodes * m.centralBinom := by
    have : (4 ^ m : ℕ) ≤ 2 * S.loss (vote (2 * m) (2 * m)) + m.centralBinom + S.nodes * m.centralBinom := by
      rw [← h5, mul_sum]
      have : ∑ i ∈ range m, 2 * (S.bal (2 * i + 1) 1 * (m - 1 - i).centralBinom) =
        ∑ i ∈ range m, S.bal (2 * i + 1) 1 * (m - 1 - i).centralBinom * 2 := sum_congr rfl fun _ _ => by ring
      omega
    exact_mod_cast this
  push_cast at h9
  exact h9

/-- Equality in (9), when the error is smaller than the error of one question. -/
theorem randSize_odd_eq {ε : ℝ} (h0 : 0 ≤ ε) {m : ℕ} (h1 : (m.centralBinom : ℝ) < 4 ^ m * (1 - 2 * ε)) :
    randSize ε (vote (2 * m + 1) (2 * m + 1)) = 2 * randSize ε (vote (2 * m) (2 * m)) := by
  refine le_antisymm (randSize_odd_le h0 m) ?_
  obtain ⟨κ, k0, A, B, hAB, hB, hp, hq, β, b0, b1, h2, h3, h4⟩ := exists_randSize_vote h0 (2 * m)
  obtain ⟨κ', k0', A', B', hAB', hB', -, -, β', b0', b1', h2', -, h4'⟩ := exists_randSize_vote h0 (2 * m + 1)
  have e1 : (2 : ℝ) ^ (2 * m) = 4 ^ m := by rw [pow_mul]; norm_num
  have lf : (2 * Shape.leaf.loss (vote (2 * m) (2 * m)) : ℝ) + m.centralBinom = 4 ^ m := by
    have := loss_vote_even m Shape.leaf
    simp only [Shape.bal, zero_mul, sum_const_zero, mul_zero, add_zero] at this
    exact_mod_cast this
  have l0 : ((Shape.leaf.nodes : ℕ) : ℝ) = 0 := by simp [Shape.nodes]
  set v : ℝ := A.nodes + κ * A.loss (vote (2 * m) (2 * m)) with hv
  -- the price is large enough for a question at the root
  have hk : 1 ≤ κ * m.centralBinom := by
    by_contra hc
    push Not at hc
    have key : ∀ S : Shape, (S.nodes : ℝ) + κ * S.loss (vote (2 * m) (2 * m)) = v → S = .leaf := by
      intro S hS
      have h9 := loss_vote_even_ge m S
      have h10 := hp .leaf (Nat.zero_le _)
      rw [l0, zero_add, ← hS] at h10
      have h11 : κ * (Shape.leaf.loss (vote (2 * m) (2 * m)) - S.loss (vote (2 * m) (2 * m))) ≤
          κ * (S.nodes * m.centralBinom / 2) := mul_le_mul_of_nonneg_left (by linarith) k0
      have h12 : (S.nodes : ℝ) ≤ S.nodes * (κ * m.centralBinom) / 2 := by linarith
      have h13 : (S.nodes : ℝ) = 0 := by
        have : (0 : ℝ) ≤ S.nodes := by positivity
        nlinarith
      cases S with
      | leaf => rfl
      | node a b => simp only [Shape.nodes] at h13; push_cast at h13; nlinarith [(Nat.cast_nonneg a.nodes : (0:ℝ) ≤ _), (Nat.cast_nonneg b.nodes : (0:ℝ) ≤ _)]
    rw [key A rfl, key B hq, e1] at h2
    linarith
  -- the price inequality for the larger vote
  have key : ∀ U : Shape, U.depth ≤ 2 * m + 1 →
      2 * (1 + v) ≤ 1 + U.nodes + κ * U.loss (vote (2 * m + 1) (2 * m + 1)) := by
    intro U hU
    cases U with
    | leaf =>
      have h5 := hp .leaf (Nat.zero_le _)
      have h6 : (Shape.leaf.loss (vote (2 * m + 1) (2 * m + 1)) : ℝ) = 4 ^ m := by
        have := loss_vote_odd m Shape.leaf
        simp only [Shape.bal, zero_mul, sum_const_zero, add_zero] at this
        exact_mod_cast this
      rw [l0, zero_add] at h5
      rw [l0, h6, ← lf]; linarith
    | node S T =>
      simp only [Shape.depth] at hU
      have h5 := hp S.mirror (by rw [Shape.depth_mirror]; omega)
      have h6 := hp T (by omega)
      rw [Shape.nodes_mirror] at h5
      rw [loss_vote_node]
      simp only [Shape.nodes]; push_cast; linarith
  have h5 := key A' (hAB'.depth_le.trans hB')
  have h6 := key B' hB'
  rw [h4, h4']
  rw [e1] at h3
  rw [pow_succ, e1] at h2'
  rw [hv] at h5 h6
  exact mixture_compare k0 b0' b1' hq h3 h2' (by ring) h5 h6

end VoteTrees
