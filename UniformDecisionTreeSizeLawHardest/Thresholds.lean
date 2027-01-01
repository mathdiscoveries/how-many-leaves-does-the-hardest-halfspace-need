/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import UniformDecisionTreeSizeLawHardest.ShapeOrder
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Thresholds of the first bits, votes and duality

The restrictions of a threshold are thresholds, thresholds are halfspaces and ordered monotone, and complementing the
input and the output exchanges the thresholds `k` and `m + 1 - k`.
-/

@[expose] public section

noncomputable section

namespace VoteTrees

open Finset

variable {d n : ℕ}

theorem ones_zero (x : Fin d → Bool) : ones x 0 = 0 := by simp [ones]

theorem ones_eq_sum (x : Fin d → Bool) (m : ℕ) :
    ones x m = ∑ i : Fin d, if (i : ℕ) < m ∧ x i = true then 1 else 0 := by rw [ones, card_filter]

theorem ones_cns (b : Bool) (y : Fin n → Bool) (m : ℕ) : ones (cns b y) (m + 1) = b.toNat + ones y m := by
  rw [ones_eq_sum, ones_eq_sum, Fin.sum_univ_succ]
  simp only [cns_zero, cns_succ, Fin.val_succ, Nat.add_lt_add_iff_right, Fin.val_zero, Nat.succ_pos, true_and]
  cases b <;> rfl

theorem ones_le (x : Fin d → Bool) (m : ℕ) : ones x m ≤ m := by
  have h1 : (univ.filter fun i : Fin d => (i : ℕ) < m ∧ x i = true).image (fun i : Fin d => (i : ℕ)) ⊆ range m := by
    intro j hj
    simp only [mem_image, mem_filter, mem_univ, true_and] at hj
    obtain ⟨i, h, rfl⟩ := hj; exact mem_range.2 h.1
  have h2 := card_le_card h1
  rwa [card_image_of_injective _ Fin.val_injective, card_range] at h2

theorem sec_threshold (b : Bool) (n m k : ℕ) :
    sec b (threshold (n + 1) (m + 1) k) = threshold n m (k - b.toNat) := by
  funext y
  simp only [sec, threshold, ones_cns, decide_eq_decide]; omega

theorem threshold_zero_right (d m : ℕ) : threshold d m 0 = fun _ => true := by
  funext x; simp [threshold]

theorem threshold_of_lt {d m k : ℕ} (h : m < k) : threshold d m k = fun _ => false := by
  funext x; have := ones_le x m; simp only [threshold, decide_eq_false_iff_not]; omega

theorem threshold_iff_sum (d m k : ℕ) (x : Fin d → Bool) : threshold d m k x = true ↔
    (k : ℝ) ≤ ∑ i : Fin d, if x i = true then (if (i : ℕ) < m then 1 else 0 : ℝ) else 0 := by
  have h1 : (∑ i : Fin d, if x i = true then (if (i : ℕ) < m then 1 else 0 : ℝ) else 0) = (ones x m : ℝ) := by
    rw [ones_eq_sum]; push_cast
    refine sum_congr rfl fun i _ => ?_
    by_cases h1 : x i = true <;> by_cases h2 : (i : ℕ) < m <;> simp [h1, h2]
  rw [h1, threshold, decide_eq_true_eq, Nat.cast_le]

theorem isHalfspace_threshold (d m k : ℕ) : IsHalfspace (threshold d m k) :=
  ⟨_, _, threshold_iff_sum d m k⟩

theorem isOrderedMonotone_threshold (d m k : ℕ) : IsOrderedMonotone (threshold d m k) := by
  refine isOrderedMonotone_of_weights _ _ _ (fun i => ?_) (fun i j hij => ?_) (threshold_iff_sum d m k)
  · split_ifs <;> norm_num
  · have : (i : ℕ) ≤ j := hij
    split_ifs <;> first | (exfalso; omega) | norm_num

theorem isAdmissible_threshold (d m k : ℕ) : IsAdmissible (threshold d m k) 1 fun _ => false :=
  (isOrderedMonotone_threshold d m k).isAdmissible

theorem threshold_mem {C : Set ((Fin d → Bool) → Bool)} (hC : IsTargetClass C) (m k : ℕ) : threshold d m k ∈ C := by
  rcases hC with rfl | rfl
  · exact isHalfspace_threshold d m k
  · exact (isHalfspace_threshold d m k).hasAdmissibleOrder

theorem IsTargetClass.admissible {C : Set ((Fin d → Bool) → Bool)} (hC : IsTargetClass C)
    {f : (Fin d → Bool) → Bool} (hf : f ∈ C) : HasAdmissibleOrder f := by
  rcases hC with rfl | rfl
  · exact IsHalfspace.hasAdmissibleOrder hf
  · exact hf

/-! ## Duality -/

/-- The target with all inputs and the output complemented. -/
def dual (f : (Fin n → Bool) → Bool) : (Fin n → Bool) → Bool := fun x => !f fun i => !x i

theorem dual_dual (f : (Fin n → Bool) → Bool) : dual (dual f) = f := by funext x; simp [dual]

/-- All inputs complemented, as a permutation of the inputs. -/
def notEquiv (n : ℕ) : (Fin n → Bool) ≃ (Fin n → Bool) where
  toFun x := fun i => !x i
  invFun x := fun i => !x i
  left_inv x := by simp
  right_inv x := by simp

theorem cnt_dual (f : (Fin n → Bool) → Bool) : cnt (dual f) = 2 ^ n - cnt f := by
  rw [← card_false, cnt, card_filter, card_filter, ← (notEquiv n).sum_comp]
  refine sum_congr rfl fun x _ => ?_
  simp [dual, notEquiv]

theorem cns_not (b : Bool) (y : Fin n → Bool) : (fun i => !cns b y i) = cns (!b) fun i => !y i := by
  funext i; refine Fin.cases rfl (fun i => rfl) i

theorem sec_dual (b : Bool) (f : (Fin (n + 1) → Bool) → Bool) : sec b (dual f) = dual (sec (!b) f) := by
  funext y; simp only [sec, dual, cns_not]

theorem ones_not {x : Fin d → Bool} {m : ℕ} (hm : m ≤ d) : ones (fun i => !x i) m = m - ones x m := by
  induction d generalizing m with
  | zero => obtain rfl : m = 0 := by omega
            simp [ones_zero]
  | succ d ih =>
    cases m with
    | zero => simp [ones_zero]
    | succ m =>
      have h1 := ih (x := fun k => x k.succ) (m := m) (by omega)
      have h2 := ones_le (fun k => x k.succ) m
      rw [← cns_tail x, cns_not, ones_cns, ones_cns, h1]
      cases x 0 <;> simp <;> omega

theorem dual_threshold {m k : ℕ} (hm : m ≤ d) (hk : k ≤ m + 1) :
    dual (threshold d m k) = threshold d m (m + 1 - k) := by
  funext x
  have h1 := ones_le x m
  rw [Bool.eq_iff_iff]
  simp only [dual, threshold, ones_not hm, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
  omega

/-- The mirror image of a shape. -/
def Shape.mirror : Shape → Shape
  | .leaf => .leaf
  | .node a b => .node b.mirror a.mirror

theorem Shape.nodes_mirror (S : Shape) : S.mirror.nodes = S.nodes := by
  induction S with
  | leaf => rfl
  | node a b ha hb => simp only [mirror, nodes, ha, hb]; omega

theorem Shape.depth_mirror (S : Shape) : S.mirror.depth = S.depth := by
  induction S with
  | leaf => rfl
  | node a b ha hb => simp only [mirror, depth, ha, hb]; omega

theorem Shape.splitsAt_mirror (S : Shape) (j : ℕ) : S.mirror.splitsAt j = S.splitsAt j := by
  induction S generalizing j with
  | leaf => rfl
  | node a b ha hb => cases j <;> simp [mirror, splitsAt, ha, hb, add_comm]

theorem Shape.loss_mirror (S : Shape) (f : (Fin n → Bool) → Bool) : S.mirror.loss (dual f) = S.loss f := by
  induction S generalizing n with
  | leaf => have h1 := cnt_le f; simp only [mirror, loss, cnt_dual]; omega
  | node a b ha hb =>
    cases n with
    | zero => rfl
    | succ n => simp [mirror, loss, sec_dual, ha, hb, add_comm]

/-! ## The number of inputs above a threshold -/

/-- `P(m, k)` counts the inputs of `m` bits with at least `k` ones. -/
def upCount : ℕ → ℕ → ℕ
  | 0, k => if k = 0 then 1 else 0
  | m + 1, k => upCount m k + upCount m (k - 1)

theorem cnt_threshold (d k : ℕ) : cnt (threshold d d k) = upCount d k := by
  induction d generalizing k with
  | zero =>
    rcases Nat.eq_zero_or_pos k with rfl | h
    · rw [threshold_zero_right]; simp [cnt, upCount]
    · rw [threshold_of_lt h]; simp [cnt, upCount]; omega
  | succ d ih =>
    rw [cnt_sec, sec_threshold, sec_threshold, ih, ih]; rfl

theorem upCount_zero_right (m : ℕ) : upCount m 0 = 2 ^ m := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [upCount, Nat.zero_sub, ih]; ring

theorem upCount_of_lt {m k : ℕ} (h : m < k) : upCount m k = 0 := by
  induction m generalizing k with
  | zero => simp only [upCount]; split_ifs <;> omega
  | succ m ih => simp only [upCount, ih (by omega : m < k), ih (by omega : m < k - 1)]

theorem upCount_succ_add (m k : ℕ) : upCount m (k + 1) + m.choose k = upCount m k := by
  induction m generalizing k with
  | zero => cases k <;> simp [upCount]
  | succ m ih =>
    cases k with
    | zero => have := ih 0; simp only [upCount, Nat.choose_zero_right] at this ⊢; simp at this ⊢; omega
    | succ k =>
      have h1 := ih (k + 1)
      have h2 := ih k
      simp only [upCount, Nat.choose_succ_succ', Nat.add_sub_cancel] at h1 h2 ⊢; omega

theorem upCount_symm {m k : ℕ} (hk : k ≤ m + 1) : upCount m k + upCount m (m + 1 - k) = 2 ^ m := by
  rw [← cnt_threshold, ← cnt_threshold, ← dual_threshold le_rfl hk, cnt_dual]
  have := cnt_le (threshold m m k); omega

end VoteTrees
