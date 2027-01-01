/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import UniformDecisionTreeSizeLawHardest.Thresholds
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Zero error

The first part of the written proof. Averaging over the bit that is asked first shows that the exact size of a target
`f` that is nondecreasing in every bit is at most `B(f)`. The written proof averages over all orders of the bits. The
recursion over the first question gives the same bound, and equality passes to all restrictions, which
determines the equality cases by induction.
-/

@[expose] public section

noncomputable section

namespace VoteTrees

open Finset

variable {d n : ℕ}

/-! ## The number of ones -/

/-- The number of ones of an input. -/
def wt (x : Fin d → Bool) : ℕ := (univ.filter fun i => x i = true).card

theorem ones_self (x : Fin d → Bool) : ones x d = wt x := by simp [ones, wt]

theorem wt_ins (i : Fin (n + 1)) (b : Bool) (y : Fin n → Bool) : wt (ins i b y) = b.toNat + wt y := by
  simp only [wt, card_filter]
  rw [Fin.sum_univ_succAbove _ i]
  simp only [ins_same, ins_succAbove]
  cases b <;> rfl

theorem wt_le (x : Fin d → Bool) : wt x ≤ d := (card_le_univ _).trans (by simp)

theorem card_zeros (x : Fin d → Bool) : (univ.filter fun i => x i = false).card = d - wt x := by
  have h1 := card_filter_add_card_filter_not (s := (univ : Finset (Fin d))) fun i => x i = true
  simp only [Bool.not_eq_true, card_univ, Fintype.card_fin] at h1
  unfold wt; omega

/-- The number of inputs with `j` ones and value `1`. -/
def layerCard (f : (Fin d → Bool) → Bool) (j : ℕ) : ℕ :=
  (univ.filter fun x : Fin d → Bool => wt x = j ∧ f x = true).card

theorem layerMean_eq (f : (Fin d → Bool) → Bool) {j : ℕ} (hj : j ≤ d) :
    layerMean f j = (layerCard f j : ℝ) / d.choose j := by
  simp only [layerMean, hj, ite_true, ones_self, layerCard]

theorem layerMean_of_lt (f : (Fin d → Bool) → Bool) {j : ℕ} (hj : d < j) : layerMean f j = 1 := by
  simp only [layerMean, not_le.2 hj, ite_false]

theorem card_res (i : Fin (n + 1)) (b : Bool) (P : (Fin (n + 1) → Bool) → Prop) [DecidablePred P] :
    (univ.filter fun y => P (ins i b y)).card = (univ.filter fun x : Fin (n + 1) → Bool => x i = b ∧ P x).card := by
  rw [card_ins i]
  cases b <;> simp [ins_same]

/-- Double counting of a one-point removal, for a bit that is `0`. -/
theorem sum_layerCard_false (f : (Fin (n + 1) → Bool) → Bool) (j : ℕ) :
    ∑ i, layerCard (res i false f) j = (n + 1 - j) * layerCard f j := by
  have h1 : ∀ i, layerCard (res i false f) j =
      (univ.filter fun x : Fin (n + 1) → Bool => x i = false ∧ (wt x = j ∧ f x = true)).card := by
    intro i
    rw [← card_res i false fun x => wt x = j ∧ f x = true]
    simp only [layerCard, wt_ins, res, Bool.toNat_false, zero_add]
    congr!
  simp only [h1, card_filter]
  rw [sum_comm, layerCard, card_filter, mul_sum]
  refine sum_congr rfl fun x _ => ?_
  by_cases h2 : wt x = j ∧ f x = true
  · simp only [h2, and_true, ite_true, mul_one]
    rw [← card_filter, card_zeros, h2.1]
  · simp [h2]

theorem sum_layerCard_true (f : (Fin (n + 1) → Bool) → Bool) (j : ℕ) :
    ∑ i, layerCard (res i true f) j = (j + 1) * layerCard f (j + 1) := by
  have h1 : ∀ i, layerCard (res i true f) j =
      (univ.filter fun x : Fin (n + 1) → Bool => x i = true ∧ (wt x = j + 1 ∧ f x = true)).card := by
    intro i
    rw [← card_res i true fun x => wt x = j + 1 ∧ f x = true]
    simp only [layerCard, wt_ins, res, Bool.toNat_true, add_comm 1, Nat.add_right_cancel_iff]
    congr!
  simp only [h1, card_filter]
  rw [sum_comm, layerCard, card_filter, mul_sum]
  refine sum_congr rfl fun x _ => ?_
  by_cases h2 : wt x = j + 1 ∧ f x = true
  · simp only [h2, and_true, ite_true, mul_one]
    rw [← card_filter]; exact h2.1
  · simp [h2]

theorem sum_layerMean_false (f : (Fin (n + 1) → Bool) → Bool) {j : ℕ} (hj : j ≤ n) :
    ∑ i, layerMean (res i false f) j = (n + 1) * layerMean f j := by
  simp only [layerMean_eq _ hj, layerMean_eq f (hj.trans n.le_succ)]
  rw [← sum_div]
  have h1 : (∑ i, (layerCard (res i false f) j : ℝ)) = (n + 1 - j : ℕ) * layerCard f j := by
    exact_mod_cast sum_layerCard_false f j
  have h2 : ((n.choose j : ℕ) : ℝ) * (n + 1) = (n + 1).choose j * (n + 1 - j : ℕ) := by
    exact_mod_cast Nat.choose_mul_succ_eq n j
  have h3 : (0 : ℝ) < n.choose j := by exact_mod_cast Nat.choose_pos hj
  have h4 : (0 : ℝ) < (n + 1).choose j := by exact_mod_cast Nat.choose_pos (hj.trans n.le_succ)
  rw [h1, ← mul_div_assoc, div_eq_div_iff h3.ne' h4.ne']
  linear_combination -(layerCard f j : ℝ) * h2

theorem sum_layerMean_true (f : (Fin (n + 1) → Bool) → Bool) {j : ℕ} (hj : j ≤ n) :
    ∑ i, layerMean (res i true f) j = (n + 1) * layerMean f (j + 1) := by
  simp only [layerMean_eq _ hj, layerMean_eq f (Nat.succ_le_succ hj)]
  rw [← sum_div]
  have h1 : (∑ i, (layerCard (res i true f) j : ℝ)) = (j + 1) * layerCard f (j + 1) := by
    exact_mod_cast sum_layerCard_true f j
  have h2 : ((n : ℝ) + 1) * (n.choose j : ℕ) = (n + 1).choose (j + 1) * (j + 1) := by
    exact_mod_cast Nat.add_one_mul_choose_eq n j
  have h3 : (0 : ℝ) < n.choose j := by exact_mod_cast Nat.choose_pos hj
  have h4 : (0 : ℝ) < (n + 1).choose (j + 1) := by exact_mod_cast Nat.choose_pos (Nat.succ_le_succ hj)
  rw [h1, ← mul_div_assoc, div_eq_div_iff h3.ne' h4.ne']
  linear_combination -(layerCard f (j + 1) : ℝ) * h2

/-- The positive fractions of the layers increase. -/
theorem layerMean_mono (f : (Fin d → Bool) → Bool) (hf : Monotone f) (j : ℕ) :
    layerMean f j ≤ layerMean f (j + 1) := by
  rcases Nat.lt_or_ge j d with h | h
  · obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
    have hj : j ≤ n := by omega
    have h1 := sum_layerMean_false f hj
    have h2 := sum_layerMean_true f hj
    have h3 : ∑ i, layerMean (res i false f) j ≤ ∑ i, layerMean (res i true f) j := by
      refine sum_le_sum fun i _ => ?_
      rw [layerMean_eq _ hj, layerMean_eq _ hj]
      gcongr
      refine card_le_card fun y hy => ?_
      simp only [mem_filter, mem_univ, true_and] at hy ⊢
      have := res_le hf i y; rw [hy.2] at this
      exact ⟨hy.1, Bool.eq_true_of_true_le this⟩
    rw [h1, h2] at h3
    exact le_of_mul_le_mul_left h3 (by positivity)
  · rw [layerMean_of_lt f (by omega : d < j + 1)]
    unfold layerMean
    split_ifs with h1
    · obtain rfl : j = d := le_antisymm h1 h
      rw [Nat.choose_self, Nat.cast_one, div_one]
      have h2 : (univ.filter fun x : Fin j → Bool => ones x j = j ∧ f x = true) ⊆ {fun _ => true} := by
        intro x hx
        simp only [mem_filter, mem_univ, true_and, ones_self] at hx
        rw [mem_singleton]; funext i
        have h3 : (univ.filter fun i => x i = true) = univ := eq_univ_of_card _ (by rw [Fintype.card_fin]; exact hx.1)
        have := mem_univ i; rw [← h3] at this; exact (mem_filter.1 this).2
      exact_mod_cast card_le_card h2
    · exact le_rfl

theorem layerMean_zero (f : (Fin d → Bool) → Bool) : layerMean f 0 = if f (fun _ => false) = true then 1 else 0 := by
  rw [layerMean_eq f (Nat.zero_le _), Nat.choose_zero_right, Nat.cast_one, div_one, layerCard]
  have h1 : ∀ x : Fin d → Bool, wt x = 0 ↔ x = fun _ => false := by
    intro x
    simp only [wt, card_eq_zero, filter_eq_empty_iff, mem_univ, forall_const, Bool.not_eq_true]
    exact ⟨fun h => funext fun i => @h i, fun h i => congrFun h i⟩
  simp only [h1]
  split_ifs with h
  · have h2 : (univ.filter fun x : Fin d → Bool => (x = fun _ => false) ∧ f x = true) = {fun _ => false} := by
      ext x
      simp only [mem_filter, mem_univ, true_and, mem_singleton]
      exact ⟨fun h => h.1, fun h2 => ⟨h2, h2 ▸ h⟩⟩
    rw [h2]; simp
  · rw [filter_eq_empty_iff.2 (by rintro x - ⟨rfl, hx⟩; exact h hx)]; simp

theorem layerMean_nonneg (f : (Fin d → Bool) → Bool) (j : ℕ) : 0 ≤ layerMean f j := by
  unfold layerMean; split_ifs <;> positivity

/-! ## The bound -/

/-- If `f` is `0` at the lowest and `1` at the highest input, then the sum of `B` over the two answers, averaged over a
uniformly random first question, is `B(f)`. -/
theorem sizeBound_average (f : (Fin (n + 1) → Bool) → Bool) (h0 : layerMean f 0 = 0) (h1 : layerMean f (n + 1) = 1) :
    ∑ i, (sizeBound (res i false f) + sizeBound (res i true f)) = (n + 1) * sizeBound f := by
  have e0 : ∑ i, sizeBound (res i false f) = (n + 1) * ∑ j ∈ range (n + 2),
      (layerMean f j - if j = 0 then 0 else layerMean f (j - 1)) * ((n + 1).choose j : ℝ) := by
    simp only [sizeBound]
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun j hj => ?_
    have hj' := mem_range.1 hj
    rw [← sum_mul, sum_sub_distrib, ← mul_assoc]
    congr 1
    rw [mul_sub]
    congr 1
    · rcases Nat.lt_or_ge n j with h | h
      · obtain rfl : j = n + 1 := by omega
        simp [layerMean_of_lt _ h, h1]
      · exact sum_layerMean_false f h
    · split_ifs with h
      · simp
      · exact sum_layerMean_false f (by omega)
  have e1 : ∑ i, sizeBound (res i true f) = (n + 1) * ∑ j ∈ range (n + 2),
      (layerMean f (j + 1) - layerMean f j) * ((n + 1).choose j : ℝ) := by
    simp only [sizeBound]
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun j hj => ?_
    have hj' := mem_range.1 hj
    rw [← sum_mul, sum_sub_distrib, ← mul_assoc]
    congr 1
    rw [mul_sub]
    congr 1
    · rcases Nat.lt_or_ge n j with h | h
      · obtain rfl : j = n + 1 := by omega
        simp [layerMean_of_lt _ h, layerMean_of_lt f (by omega : n + 1 < n + 1 + 1)]
      · exact sum_layerMean_true f h
    · split_ifs with h
      · subst h; simp [h0]
      · obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
        rw [Nat.add_sub_cancel]
        exact sum_layerMean_true f (by omega)
  rw [sum_add_distrib, e0, e1, ← mul_add, sizeBound]
  congr 1
  rw [sum_range_succ' _ (n + 2), sum_range_succ' _ (n + 1),
    sum_range_succ (fun j => (layerMean f (j + 1) - layerMean f j) * ((n + 1).choose j : ℝ)) (n + 1),
    sum_range_succ (fun j => (layerMean f (j + 1) - if j + 1 = 0 then 0 else layerMean f (j + 1 - 1)) *
      ((n + 1 + 1).choose (j + 1) : ℝ)) (n + 1)]
  simp only [Nat.add_sub_cancel, ite_true, h0, h1, layerMean_of_lt f (by omega : n + 1 < n + 1 + 1),
    Nat.succ_ne_zero, ite_false]
  rw [show ∀ a b c e : ℝ, a + (0 - 0) * b + (c + (1 - 1) * e) = a + c by intros; ring, ← sum_add_distrib]
  simp only [sub_self, zero_mul, add_zero]
  refine sum_congr rfl fun j _ => ?_
  rw [Nat.choose_succ_succ' (n + 1) j]; push_cast; ring

/-- The exact size is at most the sum of the exact sizes of the two restrictions. -/
theorem treeSize_zero_le (f : (Fin (n + 1) → Bool) → Bool) (i : Fin (n + 1)) :
    treeSize 0 f ≤ treeSize 0 (res i false f) + treeSize 0 (res i true f) := by
  obtain ⟨a, a1, a2, a3⟩ := (treeSize_isLeast le_rfl (res i false f)).1
  obtain ⟨b, b1, b2, b3⟩ := (treeSize_isLeast le_rfl (res i true f)).1
  have hi : ∀ g : DTree n, i ∉ (g.relabel i.succAbove fun _ => false).queries := by
    intro g h
    rw [DTree.queries_relabel, mem_image] at h
    obtain ⟨k, -, hk⟩ := h; exact Fin.succAbove_ne i k hk
  have hl : ∀ g : DTree n, (g.relabel i.succAbove fun _ => false).leaves = g.leaves := by
    intro g; induction g with
    | leaf b => rfl
    | node j a b ha hb => simp [DTree.relabel, DTree.leaves, ha, hb]
  have h1 := treeSize_le (ε := 0) (f := f)
    (.node i (a.relabel i.succAbove fun _ => false) (b.relabel i.succAbove fun _ => false))
    ⟨hi a, hi b, a1.relabel (Fin.succAbove_right_injective) _, b1.relabel (Fin.succAbove_right_injective) _⟩ (by
      have e1 : mistakes a (res i false f) = 0 := by
        simp only [mistakes, eval_eq_of_err_le_zero a2, ne_eq, not_true, filter_false, card_empty]
      have e2 : mistakes b (res i true f) = 0 := by
        simp only [mistakes, eval_eq_of_err_le_zero b2, ne_eq, not_true, filter_false, card_empty]
      rw [err_eq, mistakes_node, e1, e2]; simp)
  simpa only [DTree.leaves, hl, a3, b3] using h1

theorem treeSize_const (b : Bool) : treeSize 0 (fun _ : Fin d → Bool => b) = 1 :=
  le_antisymm (treeSize_le (.leaf b) trivial (by simp [err, DTree.eval])) (one_le_treeSize le_rfl _)

theorem two_le_treeSize {f : (Fin d → Bool) → Bool} {x y : Fin d → Bool} (h : f x ≠ f y) : 2 ≤ treeSize 0 f := by
  obtain ⟨g, -, g2, g3⟩ := (treeSize_isLeast le_rfl f).1
  rw [← g3]
  cases g with
  | leaf b => exact absurd ((eval_eq_of_err_le_zero g2 x).symm.trans (eval_eq_of_err_le_zero g2 y)) h
  | node i a b => have := a.one_le_leaves; have := b.one_le_leaves; simp only [DTree.leaves]; omega

/-- A monotone target is constant, or it is `0` at the bottom and `1` at the top. -/
theorem const_or (f : (Fin d → Bool) → Bool) (hf : Monotone f) :
    (∃ b, f = fun _ => b) ∨ (f (fun _ => false) = false ∧ f (fun _ => true) = true) := by
  have h1 : ∀ x, f (fun _ => false) ≤ f x := fun x => hf fun i => Bool.false_le _
  have h2 : ∀ x, f x ≤ f (fun _ => true) := fun x => hf fun i => Bool.le_true _
  cases h3 : f (fun _ => false)
  · cases h4 : f (fun _ => true)
    · exact Or.inl ⟨false, funext fun x => by have := h2 x; rw [h4] at this; exact Bool.eq_false_of_le_false this⟩
    · exact Or.inr ⟨rfl, rfl⟩
  · exact Or.inl ⟨true, funext fun x => by have := h1 x; rw [h3] at this; exact Bool.eq_true_of_true_le this⟩

theorem layerMean_top (f : (Fin d → Bool) → Bool) (h : f (fun _ => true) = true) : layerMean f d = 1 := by
  refine le_antisymm ?_ ?_
  · rw [layerMean_eq f le_rfl, Nat.choose_self, Nat.cast_one, div_one]
    have h2 : (univ.filter fun x : Fin d → Bool => wt x = d ∧ f x = true) ⊆ {fun _ => true} := by
      intro x hx
      simp only [mem_filter, mem_univ, true_and] at hx
      rw [mem_singleton]; funext i
      have h3 : (univ.filter fun i => x i = true) = univ := eq_univ_of_card _ (by rw [Fintype.card_fin]; exact hx.1)
      have := mem_univ i; rw [← h3] at this; exact (mem_filter.1 this).2
    exact_mod_cast card_le_card h2
  · rw [layerMean_eq f le_rfl, Nat.choose_self, Nat.cast_one, div_one]
    have : 0 < layerCard f d := card_pos.2 ⟨fun _ => true, mem_filter.2 ⟨mem_univ _, by simp [wt], h⟩⟩
    exact_mod_cast this

theorem threshold_self_iff (k : ℕ) (x : Fin d → Bool) : threshold d d k x = true ↔ k ≤ wt x := by
  rw [threshold, decide_eq_true_eq, ones_self]

theorem layerMean_threshold {k : ℕ} (j : ℕ) : layerMean (threshold d d k) j = if k ≤ j ∨ d < j then 1 else 0 := by
  rcases Nat.lt_or_ge d j with h | h
  · simp [layerMean_of_lt _ h, h]
  · rw [layerMean_eq _ h, layerCard]
    simp only [threshold_self_iff]
    have hc : (univ.filter fun x : Fin d → Bool => wt x = j).card = d.choose j := by
      have h1 := card_powersetCard j (univ : Finset (Fin d))
      rw [card_univ, Fintype.card_fin] at h1
      rw [← h1]
      refine card_bij (fun x _ => univ.filter fun i => x i = true) (fun x hx => ?_) (fun x _ y _ hxy => ?_) fun s hs => ?_
      · exact mem_powersetCard.2 ⟨subset_univ _, (mem_filter.1 hx).2⟩
      · funext i
        have := congrArg (i ∈ ·) hxy
        simp only [mem_filter, mem_univ, true_and, eq_iff_iff] at this
        exact Bool.eq_iff_iff.2 this
      · refine ⟨fun i => decide (i ∈ s), mem_filter.2 ⟨mem_univ _, ?_⟩, by ext i; simp⟩
        simp [wt, (mem_powersetCard.1 hs).2]
    have hp : (0 : ℝ) < d.choose j := by exact_mod_cast Nat.choose_pos h
    split_ifs with h1
    · have : (univ.filter fun x : Fin d → Bool => wt x = j ∧ k ≤ wt x) = univ.filter fun x => wt x = j :=
        filter_congr fun x _ => ⟨fun h => h.1, fun h2 => ⟨h2, by omega⟩⟩
      rw [this, hc, div_self hp.ne']
    · rw [filter_eq_empty_iff.2 (by rintro x - ⟨h2, h3⟩; omega)]; simp

theorem sizeBound_threshold {k : ℕ} (hk : k ≤ d + 1) : sizeBound (threshold d d k) = (d + 1).choose k := by
  rw [sizeBound, sum_eq_single_of_mem k (mem_range.2 (by omega))]
  · rw [layerMean_threshold]
    simp only [le_refl, true_or, ite_true]
    split_ifs with h
    · simp
    · rw [layerMean_threshold]
      rw [ite_eq_right (by omega)]; simp
  · intro j hj hjk
    have hj' := mem_range.1 hj
    rw [layerMean_threshold]
    by_cases h : j = 0
    · subst h; rw [ite_eq_right (by omega)]; simp
    · simp only [h, ite_false]
      rw [layerMean_threshold]
      rcases Nat.lt_or_ge j k with h1 | h1
      · rw [ite_eq_right (by omega), ite_eq_right (by omega)]; simp
      · rw [ite_eq_left (by omega), ite_eq_left (by omega)]; simp

/-- A shape without mistakes on a threshold of all bits has at least the binomial number of leaves. -/
theorem choose_le_nodes (n k : ℕ) (S : Shape) (h : S.loss (threshold n n k) = 0) : (n + 1).choose k ≤ S.nodes + 1 := by
  induction n generalizing k S with
  | zero => rcases k with _ | _ | k <;> simp [Nat.choose]
  | succ n ih =>
    cases S with
    | leaf =>
      simp only [Shape.loss, cnt_threshold] at h
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp [Shape.nodes]
      rcases Nat.lt_or_ge (n + 1) k with h1 | h1
      · rcases Nat.lt_or_ge (n + 1 + 1) k with h2 | h2
        · rw [Nat.choose_eq_zero_of_lt h2]; simp
        · obtain rfl : k = n + 1 + 1 := by omega
          simp [Shape.nodes]
      · exfalso
        have h2 := upCount_symm (m := n + 1) (k := k) (by omega)
        have h3 : ∀ j ≤ n + 1, 0 < upCount (n + 1) j := by
          intro j hj
          have h4 := upCount_succ_add (n + 1) j
          have h5 := Nat.choose_pos hj; omega
        have h4 := h3 k h1
        have h5 := h3 (n + 1 + 1 - k) (by omega)
        omega
    | node A B =>
      simp only [Shape.loss, sec_threshold, Bool.toNat_false, Bool.toNat_true, Nat.sub_zero, Nat.add_eq_zero_iff] at h
      have h1 := ih k A h.1
      have h2 := ih (k - 1) B h.2
      cases k with
      | zero => simp
      | succ k =>
        rw [Nat.add_sub_cancel] at h2
        rw [Nat.choose_succ_succ']
        simp only [Shape.nodes]; omega

theorem choose_le_treeSize (d k : ℕ) : (d + 1).choose k ≤ treeSize 0 (threshold d d k) := by
  obtain ⟨S, -, h1, h2⟩ := exists_treeSize_shape le_rfl (isAdmissible_threshold d d k)
  simp only [recode_one, mul_zero] at h1
  rw [h2]
  refine choose_le_nodes d k S (Nat.le_zero.1 (by exact_mod_cast h1))

theorem const_eq_threshold (b : Bool) : ∃ k ≤ d + 1, (fun _ : Fin d → Bool => b) = threshold d d k := by
  cases b
  · exact ⟨d + 1, le_rfl, (threshold_of_lt (Nat.lt_succ_self d)).symm⟩
  · exact ⟨0, Nat.zero_le _, (threshold_zero_right d d).symm⟩

theorem treeSize_zero_le_sizeBound (f : (Fin d → Bool) → Bool) (hf : Monotone f) :
    (treeSize 0 f : ℝ) ≤ sizeBound f := by
  induction d with
  | zero =>
    obtain ⟨b, rfl⟩ : ∃ b, f = fun _ => b := ⟨f fun _ => false, funext fun x => congrArg f (Subsingleton.elim _ _)⟩
    obtain ⟨k, hk, h⟩ := const_eq_threshold (d := 0) b
    rw [treeSize_const, h, sizeBound_threshold hk]
    interval_cases k <;> simp
  | succ n ih =>
    rcases const_or f hf with ⟨b, rfl⟩ | ⟨h0, h1⟩
    · obtain ⟨k, hk, h⟩ := const_eq_threshold (d := n + 1) b
      rw [treeSize_const, h, sizeBound_threshold hk]
      exact_mod_cast Nat.choose_pos hk
    · have h2 := sizeBound_average f (by simp [layerMean_zero, h0]) (layerMean_top f h1)
      have h3 : ∑ _i : Fin (n + 1), (treeSize 0 f : ℝ) ≤
          ∑ i, (sizeBound (res i false f) + sizeBound (res i true f)) := by
        refine sum_le_sum fun i _ => ?_
        have h4 : (treeSize 0 f : ℝ) ≤ treeSize 0 (res i false f) + treeSize 0 (res i true f) := by
          exact_mod_cast treeSize_zero_le f i
        have hm : ∀ b, Monotone (res i b f) := fun b x y h => hf (ins_mono i b h)
        linarith [ih _ (hm false), ih _ (hm true)]
      rw [h2, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h3
      push_cast at h3
      exact le_of_mul_le_mul_left h3 (by positivity)

theorem treeSize_threshold {k : ℕ} (hk : k ≤ d + 1) : treeSize 0 (threshold d d k) = (d + 1).choose k := by
  refine le_antisymm ?_ (choose_le_treeSize d k)
  have := treeSize_zero_le_sizeBound (threshold d d k) (isOrderedMonotone_threshold d d k).1
  rw [sizeBound_threshold hk] at this
  exact_mod_cast this

end VoteTrees
