/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import UniformDecisionTreeSizeLawHardest.DepthCap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The best value at given rewards

The recursion for the priced problems of Sections 12 and 14 of the written proof. Every internal node costs `1`, and an
internal node at depth `j` with margin zero has the reward `w j`. `best w r q` is the largest value of a shape of depth
at most `r` whose root has margin `q`. The estimates here compare the best value from the root with the best values from the
prefixes of a given length. They replace the averages over prefixes with equal margins and the count of the ancestors
of the free roots in Section 12.
-/

@[expose] public section

noncomputable section

namespace VoteTrees

open Finset

/-- The value of a shape: the rewards of its nodes with margin zero minus the number of its nodes. -/
def Shape.val : Shape → (ℕ → ℝ) → ℤ → ℝ
  | .leaf, _, _ => 0
  | .node a b, w, q =>
      (if q = 0 then w 0 else 0) - 1 + a.val (fun j => w (j + 1)) (q - 1) + b.val (fun j => w (j + 1)) (q + 1)

/-- The largest value of a shape of depth at most `r`. -/
def best : (ℕ → ℝ) → ℕ → ℤ → ℝ
  | _, 0, _ => 0
  | w, r + 1, q => max 0 ((if q = 0 then w 0 else 0) - 1 + best (fun j => w (j + 1)) r (q - 1) +
      best (fun j => w (j + 1)) r (q + 1))

theorem best_nonneg (w : ℕ → ℝ) (r : ℕ) (q : ℤ) : 0 ≤ best w r q := by
  cases r with
  | zero => exact le_rfl
  | succ r => exact le_max_left _ _

/-- The value in terms of the numbers of nodes with margin zero. -/
theorem Shape.val_eq (S : Shape) (w : ℕ → ℝ) (q : ℤ) {r : ℕ} (h : S.depth ≤ r) :
    S.val w q = ∑ j ∈ range r, w j * S.bal j q - S.nodes := by
  induction S generalizing w q r with
  | leaf => simp [val, bal, nodes]
  | node a b ha hb =>
    simp only [depth] at h
    obtain ⟨r, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
    rw [val, ha _ _ (show a.depth ≤ r by omega), hb _ _ (show b.depth ≤ r by omega), sum_range_succ']
    have e : ∑ j ∈ range r, w (j + 1) * ((Shape.node a b).bal (j + 1) q : ℝ) =
        ∑ j ∈ range r, w (j + 1) * (a.bal j (q - 1) : ℝ) + ∑ j ∈ range r, w (j + 1) * (b.bal j (q + 1) : ℝ) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun j _ => ?_
      simp only [bal]; push_cast; ring
    rw [e]
    have e2 : w 0 * ((Shape.node a b).bal 0 q : ℝ) = if q = 0 then w 0 else 0 := by
      simp only [bal]; split_ifs <;> simp
    rw [e2]
    simp only [nodes]; push_cast; ring

theorem Shape.val_le_best (S : Shape) (w : ℕ → ℝ) (q : ℤ) {r : ℕ} (h : S.depth ≤ r) : S.val w q ≤ best w r q := by
  induction S generalizing w q r with
  | leaf => exact best_nonneg w r q
  | node a b ha hb =>
    simp only [depth] at h
    obtain ⟨r, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
    refine le_trans ?_ (le_max_right _ _)
    have h1 := ha (fun j => w (j + 1)) (q - 1) (show a.depth ≤ r by omega)
    have h2 := hb (fun j => w (j + 1)) (q + 1) (show b.depth ≤ r by omega)
    rw [val]; linarith

theorem exists_val_eq_best (w : ℕ → ℝ) (r : ℕ) (q : ℤ) : ∃ S : Shape, S.depth ≤ r ∧ S.val w q = best w r q := by
  induction r generalizing w q with
  | zero => exact ⟨.leaf, le_rfl, rfl⟩
  | succ r ih =>
    obtain ⟨a, a1, a2⟩ := ih (fun j => w (j + 1)) (q - 1)
    obtain ⟨b, b1, b2⟩ := ih (fun j => w (j + 1)) (q + 1)
    rcases le_total ((if q = 0 then w 0 else 0) - 1 + best (fun j => w (j + 1)) r (q - 1) +
      best (fun j => w (j + 1)) r (q + 1)) 0 with h | h
    · exact ⟨.leaf, Nat.zero_le _, by rw [best, max_eq_left h]; rfl⟩
    · refine ⟨.node a b, by simp only [Shape.depth]; omega, ?_⟩
      rw [best, max_eq_right h, Shape.val, a2, b2]

theorem best_mono (w : ℕ → ℝ) (q : ℤ) {r s : ℕ} (h : r ≤ s) : best w r q ≤ best w s q := by
  obtain ⟨S, h1, h2⟩ := exists_val_eq_best w r q
  rw [← h2]; exact S.val_le_best w q (h1.trans h)

/-- Only the rewards at depths below `r` matter. -/
theorem best_congr {w v : ℕ → ℝ} {r : ℕ} (h : ∀ j < r, w j = v j) (q : ℤ) : best w r q = best v r q := by
  induction r generalizing w v q with
  | zero => rfl
  | succ r ih =>
    have h1 : ∀ j < r, (fun j => w (j + 1)) j = (fun j => v (j + 1)) j := fun j hj => h (j + 1) (by omega)
    rw [best, best, h 0 (by omega), ih h1, ih h1]

/-- The best value is a Lipschitz function of the rewards. -/
theorem best_sub_le (w v : ℕ → ℝ) (r : ℕ) (q : ℤ) :
    best w r q ≤ best v r q + ∑ j ∈ range r, 2 ^ j * |w j - v j| := by
  induction r generalizing w v q with
  | zero => simp [best]
  | succ r ih =>
    have h1 := ih (fun j => w (j + 1)) (fun j => v (j + 1)) (q - 1)
    have h2 := ih (fun j => w (j + 1)) (fun j => v (j + 1)) (q + 1)
    have e : ∑ j ∈ range (r + 1), 2 ^ j * |w j - v j| =
        2 * ∑ j ∈ range r, 2 ^ j * |w (j + 1) - v (j + 1)| + |w 0 - v 0| := by
      rw [sum_range_succ', mul_sum]
      simp only [pow_zero, one_mul]
      congr 1
      exact sum_congr rfl fun j _ => by ring
    have h3 : (if q = 0 then w 0 else 0) ≤ (if q = 0 then v 0 else 0) + |w 0 - v 0| := by
      split_ifs
      · linarith [le_abs_self (w 0 - v 0)]
      · linarith [abs_nonneg (w 0 - v 0)]
    have h4 : (0 : ℝ) ≤ ∑ j ∈ range (r + 1), 2 ^ j * |w j - v j| := sum_nonneg fun _ _ => by positivity
    rw [best, best]
    refine max_le ?_ ?_
    · linarith [le_max_left (0 : ℝ) ((if q = 0 then v 0 else 0) - 1 + best (fun j => v (j + 1)) r (q - 1) +
        best (fun j => v (j + 1)) r (q + 1))]
    · rw [e]
      linarith [le_max_right (0 : ℝ) ((if q = 0 then v 0 else 0) - 1 + best (fun j => v (j + 1)) r (q - 1) +
        best (fun j => v (j + 1)) r (q + 1))]

theorem best_const_zero (r : ℕ) (q : ℤ) : best (fun _ => 0) r q = 0 := by
  induction r generalizing q with
  | zero => rfl
  | succ r ih => rw [best, ih, ih]; simp

theorem best_le_sum {w : ℕ → ℝ} (hw : ∀ j, 0 ≤ w j) (r : ℕ) (q : ℤ) : best w r q ≤ ∑ j ∈ range r, 2 ^ j * w j := by
  have := best_sub_le w (fun _ => 0) r q
  rw [best_const_zero, zero_add] at this
  simpa only [sub_zero, abs_of_nonneg (hw _)] using this

/-- Rewards scaled down by a factor give at most the scaled value. -/
theorem best_scale (w : ℕ → ℝ) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (r : ℕ) (q : ℤ) :
    best (fun j => θ * w j) r q ≤ θ * best w r q := by
  obtain ⟨S, s1, s2⟩ := exists_val_eq_best (fun j => θ * w j) r q
  have h2 := S.val_le_best w q s1
  rw [← s2, S.val_eq _ _ s1]
  rw [S.val_eq _ _ s1] at h2
  have h3 := mul_le_mul_of_nonneg_left h2 h0
  have h4 : ∑ j ∈ range r, θ * w j * (S.bal j q : ℝ) = θ * ∑ j ∈ range r, w j * (S.bal j q : ℝ) := by
    rw [mul_sum]; exact sum_congr rfl fun j _ => by ring
  have h5 : θ * (S.nodes : ℝ) ≤ S.nodes := mul_le_of_le_one_left (Nat.cast_nonneg _) h1
  rw [h4]; linarith

/-- No node pays for itself if all rewards are at most one. -/
theorem best_eq_zero {w : ℕ → ℝ} {r : ℕ} (h : ∀ j < r, w j ≤ 1) (q : ℤ) : best w r q = 0 := by
  induction r generalizing w q with
  | zero => rfl
  | succ r ih =>
    have h1 : ∀ j < r, (fun j => w (j + 1)) j ≤ 1 := fun j hj => h (j + 1) (by omega)
    rw [best, ih h1, ih h1, max_eq_left]
    have := h 0 (by omega)
    split_ifs <;> linarith

/-- No node with margin zero is reached from a large margin. -/
theorem best_eq_zero_of_margin (w : ℕ → ℝ) {r : ℕ} {q : ℤ} (h : (r : ℤ) ≤ |q|) : best w r q = 0 := by
  induction r generalizing w q with
  | zero => rfl
  | succ r ih =>
    push_cast at h
    have h0 : q ≠ 0 := by rintro rfl; simp at h; omega
    have h1 : (r : ℤ) ≤ |q - 1| := by have := abs_sub_abs_le_abs_sub q 1; simp at this; omega
    have h2 : (r : ℤ) ≤ |q + 1| := by have := abs_sub_abs_le_abs_sub q (-1); simp at this; omega
    rw [best, ih _ h1, ih _ h2, ite_eq_right h0]; simp

/-! ## Passing to the prefixes of a given length -/

/-- The sum of `h` over the margins after `N` steps from the margin `q`. -/
def spread (h : ℤ → ℝ) : ℕ → ℤ → ℝ
  | 0, q => h q
  | N + 1, q => spread h N (q - 1) + spread h N (q + 1)

theorem spread_eq (h : ℤ → ℝ) (N : ℕ) (q : ℤ) :
    spread h N q = ∑ k ∈ range (N + 1), (N.choose k : ℝ) * h (q + 2 * k - N) := by
  induction N generalizing q with
  | zero => simp [spread]
  | succ N ih =>
    rw [spread, ih, ih, sum_range_succ' _ (N + 1), sum_range_succ' _ N]
    have e1 : ∑ k ∈ range (N + 1), (((N + 1).choose (k + 1) : ℕ) : ℝ) * h (q + 2 * ((k + 1 : ℕ) : ℤ) - (N + 1 : ℕ)) =
        ∑ k ∈ range (N + 1), (N.choose k : ℝ) * h (q + 1 + 2 * k - N) +
          ∑ k ∈ range (N + 1), (N.choose (k + 1) : ℝ) * h (q - 1 + 2 * ((k + 1 : ℕ) : ℤ) - N) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun k _ => ?_
      rw [Nat.choose_succ_succ]
      have a1 : q + 2 * ((k + 1 : ℕ) : ℤ) - (N + 1 : ℕ) = q + 1 + 2 * k - N := by push_cast; ring
      have a2 : q - 1 + 2 * ((k + 1 : ℕ) : ℤ) - N = q + 1 + 2 * k - N := by push_cast; ring
      rw [a1, a2]; push_cast; ring
    rw [e1, sum_range_succ (fun k => (N.choose (k + 1) : ℝ) * h (q - 1 + 2 * ((k + 1 : ℕ) : ℤ) - N)) N]
    have a3 : q + 2 * ((0 : ℕ) : ℤ) - (N + 1 : ℕ) = q - 1 + 2 * ((0 : ℕ) : ℤ) - N := by push_cast; ring
    rw [a3]
    simp only [Nat.choose_succ_self, Nat.choose_zero_right, Nat.cast_zero, Nat.cast_one, zero_mul, add_zero]
    ring

theorem spread_nonneg {h : ℤ → ℝ} (hh : ∀ s, 0 ≤ h s) (N : ℕ) (q : ℤ) : 0 ≤ spread h N q := by
  induction N generalizing q with
  | zero => exact hh q
  | succ N ih => exact add_nonneg (ih _) (ih _)

theorem spread_eq_zero {h : ℤ → ℝ} {A : ℕ} (hh : ∀ s : ℤ, (A : ℤ) < |s| → h s = 0) (N : ℕ) (q : ℤ)
    (hq : ((N + A : ℕ) : ℤ) < |q|) : spread h N q = 0 := by
  induction N generalizing q with
  | zero => exact hh q (by simpa using hq)
  | succ N ih =>
    push_cast at hq
    have h1 : ((N + A : ℕ) : ℤ) < |q - 1| := by
      have := abs_sub_abs_le_abs_sub q 1; simp at this; push_cast; omega
    have h2 : ((N + A : ℕ) : ℤ) < |q + 1| := by
      have := abs_sub_abs_le_abs_sub q (-1); simp at this; push_cast; omega
    rw [spread, ih _ h1, ih _ h2, add_zero]

/-- The rewards of all nodes with margin zero at depths below `N + 1`, split into the root and the parts below its two
answers. -/
theorem sum_walk_succ (w : ℕ → ℝ) (N : ℕ) (q : ℤ) :
    ∑ j ∈ range (N + 1), w j * walk j q = (if q = 0 then w 0 else 0) +
      ∑ j ∈ range N, w (j + 1) * walk j (q - 1) + ∑ j ∈ range N, w (j + 1) * walk j (q + 1) := by
  rw [sum_range_succ', add_assoc, ← sum_add_distrib, add_comm]
  congr 1
  · simp only [walk]; split_ifs <;> simp
  · refine sum_congr rfl fun j _ => ?_
    simp only [walk]; push_cast; ring

/-- The upper bound: all rewards at depths below `N` without any cost, and the best values from depth `N` on. -/
theorem best_add_le {w : ℕ → ℝ} (hw : ∀ j, 0 ≤ w j) (N R : ℕ) (q : ℤ) :
    best w (N + R) q ≤ ∑ j ∈ range N, w j * walk j q + spread (best (fun j => w (j + N)) R) N q := by
  induction N generalizing w q with
  | zero => simp [spread]
  | succ N ih =>
    have h1 := ih (fun j => hw (j + 1)) (q - 1)
    have h2 := ih (fun j => hw (j + 1)) (q + 1)
    have h3 : (0 : ℝ) ≤ ∑ j ∈ range (N + 1), w j * walk j q :=
      sum_nonneg fun j _ => mul_nonneg (hw j) (Nat.cast_nonneg _)
    have h4 := spread_nonneg (best_nonneg (fun j => w (j + (N + 1))) R) (N + 1) q
    rw [show N + 1 + R = N + R + 1 by ring, best]
    refine max_le (add_nonneg h3 h4) ?_
    rw [sum_walk_succ, spread]
    have e : (fun j => (fun j => w (j + 1)) (j + N)) = fun j => w (j + (N + 1)) := by funext j; rfl
    rw [e] at h1 h2
    linarith

/-- If no shape has a positive value from depth `N` on, then depth `N` is enough. -/
theorem best_add_eq {w : ℕ → ℝ} (N R : ℕ) (h : ∀ s, best (fun j => w (j + N)) R s = 0) (q : ℤ) :
    best w (N + R) q = best w N q := by
  induction N generalizing w q with
  | zero => rw [zero_add]; exact h q
  | succ N ih =>
    have h1 := ih (w := fun j => w (j + 1)) h
    rw [show N + 1 + R = N + R + 1 by ring, best, best, h1, h1]

/-- The number of prefixes of length below `N` from which a margin of absolute value at most `A` can be reached after `N`
steps, or zero earlier. -/
def band (A : ℕ) : ℕ → ℤ → ℝ
  | 0, _ => 0
  | N + 1, q => if |q| ≤ ((N + 1 + A : ℕ) : ℤ) then 1 + band A N (q - 1) + band A N (q + 1) else 0

/-- The lower bound: ask at all prefixes in the band, and continue in the best way. -/
theorem le_best_add (w : ℕ → ℝ) (N : ℕ) {A R : ℕ} (hR : R ≤ A + 1) (q : ℤ) :
    ∑ j ∈ range N, w j * walk j q + spread (best (fun j => w (j + N)) R) N q - band A N q ≤ best w (N + R) q := by
  induction N generalizing w q with
  | zero => simp [spread, band]
  | succ N ih =>
    rw [show N + 1 + R = N + R + 1 by ring, best, band]
    by_cases hq : |q| ≤ ((N + 1 + A : ℕ) : ℤ)
    · rw [ite_eq_left hq]
      refine le_trans ?_ (le_max_right _ _)
      have h1 := ih (fun j => w (j + 1)) (q - 1)
      have h2 := ih (fun j => w (j + 1)) (q + 1)
      have e : (fun j => (fun j => w (j + 1)) (j + N)) = fun j => w (j + (N + 1)) := by funext j; rfl
      rw [e] at h1 h2
      rw [sum_walk_succ, spread]
      linarith
    · rw [ite_eq_right hq]
      push Not at hq
      refine le_trans (le_of_eq ?_) (le_max_left _ _)
      have h1 : spread (best (fun j => w (j + (N + 1))) R) (N + 1) q = 0 :=
        spread_eq_zero (A := A) (fun s hs => best_eq_zero_of_margin _ (by omega)) _ _ hq
      have h2 : ∑ j ∈ range (N + 1), w j * (walk j q : ℝ) = 0 := by
        refine sum_eq_zero fun j hj => ?_
        have hj := mem_range.1 hj
        rw [walk_of_lt (by push_cast at hq; omega)]; simp
      rw [h1, h2]; simp

/-- The band counted level by level. -/
theorem band_le (A N : ℕ) (q : ℤ) :
    band A N q ≤ ∑ j ∈ range N, spread (fun s => if |s| ≤ ((N - j + A : ℕ) : ℤ) then 1 else 0) j q := by
  induction N generalizing q with
  | zero => simp [band]
  | succ N ih =>
    have hn : ∀ (j : ℕ) (q : ℤ), 0 ≤ spread (fun s => if |s| ≤ ((N + 1 - j + A : ℕ) : ℤ) then (1 : ℝ) else 0) j q :=
      fun j q => spread_nonneg (fun s => by split_ifs <;> norm_num) j q
    rw [band]
    split_ifs with hq
    · rw [sum_range_succ']
      have e : ∑ j ∈ range N, spread (fun s => if |s| ≤ ((N + 1 - (j + 1) + A : ℕ) : ℤ) then (1 : ℝ) else 0) (j + 1) q =
          ∑ j ∈ range N, spread (fun s => if |s| ≤ ((N - j + A : ℕ) : ℤ) then (1 : ℝ) else 0) j (q - 1) +
          ∑ j ∈ range N, spread (fun s => if |s| ≤ ((N - j + A : ℕ) : ℤ) then (1 : ℝ) else 0) j (q + 1) := by
        rw [← sum_add_distrib]
        refine sum_congr rfl fun j _ => ?_
        rw [Nat.add_sub_add_right]; rfl
      rw [e]
      have h0 : spread (fun s => if |s| ≤ ((N + 1 - 0 + A : ℕ) : ℤ) then (1 : ℝ) else 0) 0 q = 1 := by
        rw [spread, Nat.sub_zero, ite_eq_left hq]
      rw [h0]
      linarith [ih (q - 1), ih (q + 1)]
    · exact sum_nonneg fun j _ => hn j q

/-- The number of prefixes of length `j` with a small margin. -/
theorem spread_small_le (a j : ℕ) :
    spread (fun s => if |s| ≤ (a : ℤ) then (1 : ℝ) else 0) j 0 ≤ (a + 1) * (j.choose (j / 2) : ℝ) := by
  rw [spread_eq]
  have h1 : ∑ k ∈ range (j + 1), (j.choose k : ℝ) * (if |0 + 2 * (k : ℤ) - j| ≤ (a : ℤ) then 1 else 0) ≤
      ∑ k ∈ (range (j + 1)).filter fun k : ℕ => |0 + 2 * (k : ℤ) - j| ≤ (a : ℤ), (j.choose (j / 2) : ℝ) := by
    rw [sum_filter]
    refine sum_le_sum fun k _ => ?_
    split_ifs
    · rw [mul_one]; exact_mod_cast Nat.choose_le_middle k j
    · simp
  refine h1.trans ?_
  rw [sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have h2 : (range (j + 1)).filter (fun k : ℕ => |0 + 2 * (k : ℤ) - j| ≤ (a : ℤ)) ⊆
      Finset.Icc ((j - a + 1) / 2) ((j - a + 1) / 2 + a) := by
    intro k hk
    have h3 := (mem_filter.1 hk).2
    have h4 := mem_range.1 (mem_filter.1 hk).1
    rw [abs_le] at h3
    rw [Finset.mem_Icc]; omega
  have h3 := card_le_card h2
  rw [Nat.card_Icc] at h3
  have h4 := h3.trans (show (j - a + 1) / 2 + a + 1 - (j - a + 1) / 2 ≤ a + 1 by omega)
  exact (Nat.cast_le.2 h4).trans (by push_cast; exact le_rfl)

/-- The central coefficients weighted by the distance to the last level. -/
theorem sum_middle_le (M a : ℕ) :
    ∑ j ∈ range (2 * M), (2 * M - j + a) * j.choose (j / 2) ≤ (2 * a + 7) * M.centralBinom := by
  induction M generalizing a with
  | zero => simp
  | succ M ih =>
    have h1 := ih (a + 2)
    have h2 := (centralBinom_succ_bounds M).1
    rw [show 2 * (M + 1) = 2 * M + 1 + 1 by ring, sum_range_succ, sum_range_succ]
    have e : ∑ j ∈ range (2 * M), (2 * M + 1 + 1 - j + a) * j.choose (j / 2) =
        ∑ j ∈ range (2 * M), (2 * M - j + (a + 2)) * j.choose (j / 2) := by
      refine sum_congr rfl fun j hj => ?_
      have := mem_range.1 hj
      congr 1; omega
    rw [e]
    have e1 : (2 * M).choose (2 * M / 2) = M.centralBinom := by
      rw [Nat.centralBinom_eq_two_mul_choose]; congr 1; omega
    have e2 : 2 * (2 * M + 1).choose ((2 * M + 1) / 2) = (M + 1).centralBinom := by
      rw [← two_mul_walk, show (1 : ℤ) = 2 * ((M + 1 : ℕ) : ℤ) - ((2 * M + 1 : ℕ) : ℤ) by push_cast; ring,
        walk_eq_choose]
      congr 1
      rw [show (2 * M + 1) / 2 = M by omega]
      exact (Nat.choose_symm_half M).symm
    rw [e1, show 2 * M + 1 + 1 - 2 * M + a = a + 2 by omega, show 2 * M + 1 + 1 - (2 * M + 1) + a = a + 1 by omega]
    nlinarith

/-- The cost of the band over `2M` levels. -/
theorem band_le_central (A M : ℕ) : band A (2 * M) 0 ≤ (2 * A + 9) * (M.centralBinom : ℝ) := by
  refine (band_le A (2 * M) 0).trans ?_
  have h1 : ∀ j ∈ range (2 * M), spread (fun s => if |s| ≤ ((2 * M - j + A : ℕ) : ℤ) then (1 : ℝ) else 0) j 0 ≤
      (((2 * M - j + (A + 1)) * j.choose (j / 2) : ℕ) : ℝ) := by
    intro j _
    refine (spread_small_le _ _).trans (le_of_eq ?_)
    push_cast; ring
  refine (sum_le_sum h1).trans ?_
  rw [← Nat.cast_sum]
  have h2 : ((∑ j ∈ range (2 * M), (2 * M - j + (A + 1)) * j.choose (j / 2) : ℕ) : ℝ) ≤
      (((2 * (A + 1) + 7) * M.centralBinom : ℕ) : ℝ) := by exact_mod_cast sum_middle_le M (A + 1)
  refine h2.trans (le_of_eq ?_)
  push_cast; ring

end VoteTrees
