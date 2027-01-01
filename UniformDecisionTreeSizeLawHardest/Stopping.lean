/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import UniformDecisionTreeSizeLawHardest.Thresholds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The vote as a stopping problem

The stopping formula at the start of Section 8 of the written proof. A stopping rule is the same as a shape: the rule
continues after a prefix exactly if the prefix is an internal node. For a vote the conditional probability given the
stopping time and the number of ones is the one given the whole prefix.
-/

@[expose] public section

noncomputable section

namespace VoteTrees

open Finset

variable {n : ℕ}

/-- The number of questions that the ordered tree of shape `S` asks on the input `x`. -/
def Shape.len : Shape → ∀ {n : ℕ}, (Fin n → Bool) → ℕ
  | .leaf, _, _ => 0
  | .node _ _, 0, _ => 0
  | .node a b, _ + 1, x => (if x 0 = true then b.len fun i => x i.succ else a.len fun i => x i.succ) + 1

theorem Shape.len_cns_false (a b : Shape) (y : Fin n → Bool) : (node a b).len (cns false y) = a.len y + 1 := by
  simp only [len, cns_zero, cns_succ, Bool.false_eq_true, ite_false]

theorem Shape.len_cns_true (a b : Shape) (y : Fin n → Bool) : (node a b).len (cns true y) = b.len y + 1 := by
  simp only [len, cns_zero, cns_succ, ite_true]

theorem forall_cns {P : (Fin (n + 1) → Bool) → Prop} : (∀ x, P x) ↔ ∀ b y, P (cns b y) :=
  ⟨fun h b y => h _, fun h x => by rw [← cns_tail x]; exact h _ _⟩

theorem Shape.isStoppingRule_len (S : Shape) : IsStoppingRule (S.len (n := n)) := by
  induction S generalizing n with
  | leaf => exact ⟨fun _ => Nat.zero_le _, fun _ _ _ => rfl⟩
  | node a b ha hb =>
    cases n with
    | zero => exact ⟨fun _ => le_rfl, fun _ _ _ => rfl⟩
    | succ n =>
      refine ⟨forall_cns.2 fun c y => ?_, forall_cns.2 fun c y => forall_cns.2 fun c' z h => ?_⟩
      · have h1 := (ha (n := n)).1 y
        have h2 := (hb (n := n)).1 y
        cases c
        · rw [len_cns_false]; omega
        · rw [len_cns_true]; omega
      · have h0 : c' = c := h 0 (by cases c <;> simp [len_cns_false, len_cns_true])
        subst h0
        cases c'
        · rw [len_cns_false] at h
          rw [len_cns_false, len_cns_false, (ha (n := n)).2 y z fun i hi => ?_]
          have := h i.succ (by rw [Fin.val_succ]; omega)
          simpa using this
        · rw [len_cns_true] at h
          rw [len_cns_true, len_cns_true, (hb (n := n)).2 y z fun i hi => ?_]
          have := h i.succ (by rw [Fin.val_succ]; omega)
          simpa using this

/-- Every stopping rule comes from a shape. -/
theorem exists_shape_len (τ : (Fin n → Bool) → ℕ) (hτ : IsStoppingRule τ) :
    ∃ S : Shape, S.depth ≤ n ∧ ∀ x, S.len x = τ x := by
  induction n with
  | zero => exact ⟨.leaf, le_rfl, fun x => by have := hτ.1 x; simp only [Shape.len]; omega⟩
  | succ n ih =>
    by_cases h : ∃ x, τ x = 0
    · obtain ⟨x, hx⟩ := h
      exact ⟨.leaf, Nat.zero_le _, fun y => by rw [hτ.2 x y fun i hi => by omega, hx]; rfl⟩
    · push Not at h
      have h1 : ∀ b, IsStoppingRule fun y : Fin n → Bool => τ (cns b y) - 1 := by
        intro b
        refine ⟨fun y => by have := hτ.1 (cns b y); beta_reduce; omega, fun y z hyz => ?_⟩
        beta_reduce at hyz ⊢
        rw [hτ.2 (cns b y) (cns b z) fun i hi => ?_]
        refine Fin.cases (fun _ => rfl) (fun i hi => ?_) i hi
        rw [cns_succ, cns_succ]
        exact hyz i (by rw [Fin.val_succ] at hi; omega)
      obtain ⟨A, a1, a2⟩ := ih _ (h1 false)
      obtain ⟨B, b1, b2⟩ := ih _ (h1 true)
      refine ⟨.node A B, by simp only [Shape.depth]; omega, forall_cns.2 fun c y => ?_⟩
      have h2 := h (cns c y)
      cases c
      · rw [Shape.len_cns_false, a2]; omega
      · rw [Shape.len_cns_true, b2]; omega

/-- Each leaf contributes `1` to the mean of `2^τ`. -/
theorem sum_two_pow_len (S : Shape) (h : S.depth ≤ n) :
    ∑ x : Fin n → Bool, (2 : ℝ) ^ S.len x = 2 ^ n * (S.nodes + 1) := by
  induction S generalizing n with
  | leaf => simp [Shape.len, Shape.nodes]
  | node a b ha hb =>
    cases n with
    | zero => simp [Shape.depth] at h
    | succ n =>
      simp only [Shape.depth, Nat.succ_le_succ_iff, max_le_iff] at h
      rw [sum_cns]
      simp only [Shape.len_cns_false, Shape.len_cns_true, pow_succ, ← sum_mul, ha h.1, hb h.2, Shape.nodes]
      push_cast; ring

theorem card_stop_base (T : Shape) (hT : ∀ y : Fin n → Bool, T.len y = 0) (k j s : ℕ) :
    (univ.filter fun y : Fin n → Bool => (T.len y = j ∧ ones y j = s) ∧ threshold n n k y = true).card * 2 ^ (n - j) =
      (univ.filter fun y : Fin n → Bool => T.len y = j ∧ ones y j = s).card * upCount (n - j) (k - s) := by
  simp only [hT]
  by_cases h : 0 = j ∧ 0 = s
  · obtain ⟨rfl, rfl⟩ := h
    simp only [ones_zero, true_and, Nat.sub_zero, filter_true, card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin]
    have := cnt_threshold n k
    rw [cnt] at this
    rw [this, mul_comm]
  · have h1 : ∀ y : Fin n → Bool, ¬ (0 = j ∧ ones y j = s) := by
      rintro y ⟨rfl, h2⟩; rw [ones_zero] at h2; exact h ⟨rfl, h2⟩
    simp [h1]

/-- Given the stopping time and the number of ones, the unread bits are free. -/
theorem card_stop (S : Shape) (k j s : ℕ) :
    (univ.filter fun y : Fin n → Bool => (S.len y = j ∧ ones y j = s) ∧ threshold n n k y = true).card * 2 ^ (n - j) =
      (univ.filter fun y : Fin n → Bool => S.len y = j ∧ ones y j = s).card * upCount (n - j) (k - s) := by
  induction S generalizing n k j s with
  | leaf => exact card_stop_base _ (fun _ => rfl) k j s
  | node a b ha hb =>
    cases n with
    | zero => exact card_stop_base _ (fun _ => rfl) k j s
    | succ n =>
      have hsec : ∀ (c : Bool) (y : Fin n → Bool), threshold (n + 1) (n + 1) k (cns c y) =
          threshold n n (k - c.toNat) y := fun c y => congrFun (sec_threshold c n n k) y
      rw [card_ins 0, card_ins 0]
      simp only [ins_zero, Shape.len_cns_false, Shape.len_cns_true, hsec]
      cases j with
      | zero => simp
      | succ j =>
        have h1 := ha (n := n) k j s
        simp only [Nat.add_right_cancel_iff, ones_cns, Bool.toNat_false, Bool.toNat_true, Nat.sub_zero, zero_add,
          Nat.add_sub_add_right, add_mul]
        rw [h1]
        cases s with
        | zero => simp
        | succ s =>
          have h2 := hb (n := n) (k - 1) j s
          simp only [add_comm 1, Nat.add_right_cancel_iff]
          rw [h2, Nat.sub_sub, add_comm 1 s]

/-- The conditional probability of a positive vote after stopping. -/
def Shape.after (S : Shape) (k : ℕ) (x : Fin n → Bool) : ℝ :=
  (upCount (n - S.len x) (k - ones x (S.len x)) : ℝ) / 2 ^ (n - S.len x)

theorem stopPosterior_eq (S : Shape) (k : ℕ) (x : Fin n → Bool) :
    stopPosterior (threshold n n k) S.len x = S.after k x := by
  have h1 := card_stop (n := n) S k (S.len x) (ones x (S.len x))
  have h2 : ∀ y : Fin n → Bool, (S.len y = S.len x ∧ ones y (S.len y) = ones x (S.len x)) ↔
      (S.len y = S.len x ∧ ones y (S.len x) = ones x (S.len x)) := fun y =>
    ⟨fun h => ⟨h.1, h.1 ▸ h.2⟩, fun h => ⟨h.1, by rw [h.1]; exact h.2⟩⟩
  simp only [stopPosterior, h2, Shape.after]
  have h3 : 0 < (univ.filter fun y : Fin n → Bool => S.len y = S.len x ∧
      ones y (S.len x) = ones x (S.len x)).card := card_pos.2 ⟨x, by simp⟩
  rw [div_eq_div_iff (by exact_mod_cast h3.ne') (by positivity)]
  have h4 : (((univ.filter fun y : Fin n → Bool => (S.len y = S.len x ∧ ones y (S.len x) = ones x (S.len x)) ∧
      threshold n n k y = true).card * 2 ^ (n - S.len x) : ℕ) : ℝ) =
      (((univ.filter fun y : Fin n → Bool => S.len y = S.len x ∧ ones y (S.len x) = ones x (S.len x)).card *
        upCount (n - S.len x) (k - ones x (S.len x)) : ℕ) : ℝ) := by exact_mod_cast h1
  push_cast at h4
  linear_combination h4

theorem sum_after (S : Shape) (k : ℕ) :
    ∑ x : Fin n → Bool, min (S.after k x) (1 - S.after k x) = S.loss (threshold n n k) := by
  have base : ∀ (n k : ℕ) (T : Shape), (∀ y : Fin n → Bool, T.len y = 0) →
      ∑ x : Fin n → Bool, min (T.after k x) (1 - T.after k x) = Shape.leaf.loss (threshold n n k) := by
    intro n k T hT
    simp only [Shape.after, hT, ones_zero, Nat.sub_zero, sum_const, card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, nsmul_eq_mul, Shape.loss]
    rw [cnt_threshold, Nat.cast_min, Nat.cast_sub (by rw [← cnt_threshold]; exact cnt_le _),
      mul_min_of_nonneg _ _ (by positivity)]
    push_cast
    congr 1 <;> field_simp
  induction S generalizing n k with
  | leaf => exact base n k _ fun _ => rfl
  | node a b ha hb =>
    cases n with
    | zero => rw [base 0 k _ fun _ => rfl, Shape.loss_zero_bits, Shape.loss_zero_bits]
    | succ n =>
      rw [sum_cns]
      have h1 : ∀ y : Fin n → Bool, (Shape.node a b).after k (cns false y) = a.after k y := by
        intro y
        simp only [Shape.after, Shape.len_cns_false, ones_cns, Bool.toNat_false, zero_add, Nat.add_sub_add_right]
      have h2 : ∀ y : Fin n → Bool, (Shape.node a b).after k (cns true y) = b.after (k - 1) y := by
        intro y
        simp only [Shape.after, Shape.len_cns_true, ones_cns, Bool.toNat_true, Nat.add_sub_add_right, Nat.sub_sub]
      simp only [h1, h2, ha, hb, Shape.loss, sec_threshold, Bool.toNat_false, Bool.toNat_true, Nat.sub_zero]
      push_cast; rfl

/-- **The vote as a stopping problem.** For `d ≥ 1` and `0 ≤ ε < 1/2`, the number `T_ε(V_d)` is the minimum of `E 2^τ` over
the stopping rules `τ` with `E min(q, 1 - q) ≤ ε`, where `q = P(V_d(X) = 1 | τ, S_τ)` and `S_j` is the number of ones
among the first `j` bits. -/
theorem vote_stopping_formula {d : ℕ} (hd : 1 ≤ d) {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε < 1 / 2) :
    IsLeast {L : ℝ | ∃ τ : (Fin d → Bool) → ℕ, IsStoppingRule τ ∧ stopErr (vote d d) τ ≤ ε ∧ stopCost τ = L}
      (treeSize ε (vote d d) : ℝ) := by
  have p2 : (0 : ℝ) < 2 ^ d := by positivity
  have he : ∀ S : Shape, stopErr (vote d d) S.len = (S.loss (vote d d) : ℝ) / 2 ^ d := by
    intro S
    simp only [stopErr, vote, stopPosterior_eq, sum_after]
  have hc : ∀ S : Shape, S.depth ≤ d → stopCost (S.len (n := d)) = S.nodes + 1 := by
    intro S hS
    rw [stopCost, sum_two_pow_len S hS, mul_div_cancel_left₀ _ p2.ne']
  have hf := isAdmissible_threshold d d ((d + 1) / 2)
  constructor
  · obtain ⟨S, s1, s2, s3⟩ := exists_treeSize_shape h0 hf
    simp only [recode_one] at s2
    refine ⟨S.len, S.isStoppingRule_len, ?_, ?_⟩
    · rw [he, div_le_iff₀ p2, mul_comm]; exact s2
    · rw [hc S s1, vote, s3]; push_cast; rfl
  · rintro L ⟨τ, t1, t2, rfl⟩
    obtain ⟨S, s1, s2⟩ := exists_shape_len τ t1
    obtain rfl : S.len = τ := funext s2
    rw [hc S s1]
    rw [he, div_le_iff₀ p2, mul_comm] at t2
    have := treeSize_le_shape (ε := ε) (vote d d) 1 (fun _ => false) s1 (by simpa only [recode_one] using t2)
    exact_mod_cast this

end VoteTrees
