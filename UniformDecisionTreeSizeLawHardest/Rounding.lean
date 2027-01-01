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
# Rounding a randomized leaf budget

Section 7 of the written proof. Between two nested shapes there is a shape with a prescribed number of additional nodes,
up to at most `h - 1` more, that has at least the proportional share of the gain. The written proof averages over cyclic
blocks of a preorder list. Here the shape is built from the root: the child with the greater gain per node is filled first.
-/

@[expose] public section

noncomputable section

namespace VoteTrees

open Finset

variable {d n : ℕ}

/-- `S` lies between `A` and `B`, has at most `k + h - 1` nodes more than `A`, and gains at least the share `k / l` of
what `B` gains, where `l` is the number of nodes that `B` has more than `A`. -/
def Rounds (A B : Shape) (h : ℕ) (f : (Fin n → Bool) → Bool) (k : ℕ) (S : Shape) : Prop :=
  A.Le S ∧ S.Le B ∧ S.nodes + 1 ≤ A.nodes + k + h ∧
    (k : ℝ) * ((A.loss f : ℝ) - B.loss f) ≤ ((A.loss f : ℝ) - S.loss f) * ((B.nodes : ℝ) - A.nodes)

/-- The step when the first child has at least the gain per node of the second: it is filled first. Here `o` is the number
of new nodes at the root, `0` or `1`, and `r` is the gain of the root. -/
theorem round_step {A₀ A₁ B₀ B₁ : Shape} (h₀ : A₀.Le B₀) (h₁ : A₁.Le B₁) {h : ℕ} {f₀ f₁ : (Fin n → Bool) → Bool}
    (i₀ : ∀ k, 1 ≤ k → k + A₀.nodes ≤ B₀.nodes → ∃ S, Rounds A₀ B₀ h f₀ k S)
    (i₁ : ∀ k, 1 ≤ k → k + A₁.nodes ≤ B₁.nodes → ∃ S, Rounds A₁ B₁ h f₁ k S)
    {r : ℝ} (hr : 0 ≤ r) {o k : ℕ} (ho : o ≤ 1) (hk : 1 ≤ k)
    (hk' : k + A₀.nodes + A₁.nodes ≤ B₀.nodes + B₁.nodes + o)
    (hd : ((A₁.loss f₁ : ℝ) - B₁.loss f₁) * ((B₀.nodes : ℝ) - A₀.nodes) ≤
      ((A₀.loss f₀ : ℝ) - B₀.loss f₀) * ((B₁.nodes : ℝ) - A₁.nodes)) :
    ∃ S₀ S₁, A₀.Le S₀ ∧ S₀.Le B₀ ∧ A₁.Le S₁ ∧ S₁.Le B₁ ∧ S₀.nodes + S₁.nodes + 1 ≤ A₀.nodes + A₁.nodes + k + h ∧
      (k : ℝ) * (r + ((A₀.loss f₀ : ℝ) - B₀.loss f₀) + ((A₁.loss f₁ : ℝ) - B₁.loss f₁)) ≤
        (r + ((A₀.loss f₀ : ℝ) - S₀.loss f₀) + ((A₁.loss f₁ : ℝ) - S₁.loss f₁)) *
          (((B₀.nodes : ℝ) - A₀.nodes) + ((B₁.nodes : ℝ) - A₁.nodes) + o) := by
  have n0 := h₀.nodes_le
  have n1 := h₁.nodes_le
  have e0 := h₀.loss_le f₀
  have e1 := h₁.loss_le f₁
  have p0 : (0 : ℝ) ≤ (A₀.loss f₀ : ℝ) - B₀.loss f₀ := by rw [sub_nonneg]; exact_mod_cast e0
  have q0 : (0 : ℝ) ≤ (A₁.loss f₁ : ℝ) - B₁.loss f₁ := by rw [sub_nonneg]; exact_mod_cast e1
  have l0 : (0 : ℝ) ≤ (B₀.nodes : ℝ) - A₀.nodes := by rw [sub_nonneg]; exact_mod_cast n0
  have m0 : (0 : ℝ) ≤ (B₁.nodes : ℝ) - A₁.nodes := by rw [sub_nonneg]; exact_mod_cast n1
  have o0 : (0 : ℝ) ≤ o := by positivity
  have k0 : (0 : ℝ) ≤ k := by positivity
  have kr : (k : ℝ) + A₀.nodes + A₁.nodes ≤ B₀.nodes + B₁.nodes + o := by exact_mod_cast hk'
  by_cases c1 : k + A₀.nodes ≤ B₀.nodes
  · obtain ⟨S₀, s1, s2, s3, s4⟩ := i₀ k hk c1
    refine ⟨S₀, A₁, s1, s2, A₁.le_refl, h₁, by omega, ?_⟩
    have s0 : (0 : ℝ) ≤ (A₀.loss f₀ : ℝ) - S₀.loss f₀ := by rw [sub_nonneg]; exact_mod_cast s1.loss_le f₀
    have l1 : (0 : ℝ) < (B₀.nodes : ℝ) - A₀.nodes := by rw [sub_pos]; exact_mod_cast (by omega)
    generalize (A₀.loss f₀ : ℝ) - B₀.loss f₀ = p at *
    generalize (A₁.loss f₁ : ℝ) - B₁.loss f₁ = q at *
    generalize (A₀.loss f₀ : ℝ) - S₀.loss f₀ = x at *
    have kr' : (k : ℝ) ≤ ((B₀.nodes : ℝ) - A₀.nodes) + ((B₁.nodes : ℝ) - A₁.nodes) + o := by linarith
    generalize (B₀.nodes : ℝ) - A₀.nodes = l at *
    generalize (B₁.nodes : ℝ) - A₁.nodes = m at *
    have h2 : (k : ℝ) * q ≤ x * m := by
      have h3 : (k : ℝ) * (q * l) ≤ k * (p * m) := mul_le_mul_of_nonneg_left hd k0
      have h4 : (k : ℝ) * p * m ≤ x * l * m := mul_le_mul_of_nonneg_right s4 m0
      exact le_of_mul_le_mul_right (by linarith) l1
    have h5 := mul_le_mul_of_nonneg_left kr' hr
    have h6 := mul_nonneg s0 o0
    simp only [sub_self, add_zero]
    linarith
  by_cases c2 : k + A₀.nodes + A₁.nodes ≤ B₀.nodes + B₁.nodes
  · obtain ⟨K, hK⟩ : ∃ K, k + A₀.nodes = B₀.nodes + K := ⟨k + A₀.nodes - B₀.nodes, by omega⟩
    obtain ⟨S₁, s1, s2, s3, s4⟩ := i₁ K (by omega) (by omega)
    refine ⟨B₀, S₁, h₀, B₀.le_refl, s1, s2, by omega, ?_⟩
    have s0 : (0 : ℝ) ≤ (A₁.loss f₁ : ℝ) - S₁.loss f₁ := by rw [sub_nonneg]; exact_mod_cast s1.loss_le f₁
    have m1 : (0 : ℝ) < (B₁.nodes : ℝ) - A₁.nodes := by rw [sub_pos]; exact_mod_cast (by omega)
    have K1 : (K : ℝ) ≤ (B₁.nodes : ℝ) - A₁.nodes := by
      rw [le_sub_iff_add_le]; exact_mod_cast (by omega : K + A₁.nodes ≤ B₁.nodes)
    have k1 : (k : ℝ) = ((B₀.nodes : ℝ) - A₀.nodes) + K := by
      have : (k : ℝ) + A₀.nodes = B₀.nodes + K := by exact_mod_cast hK
      linarith
    generalize (A₀.loss f₀ : ℝ) - B₀.loss f₀ = p at *
    generalize (A₁.loss f₁ : ℝ) - B₁.loss f₁ = q at *
    generalize (A₁.loss f₁ : ℝ) - S₁.loss f₁ = y at *
    generalize (B₀.nodes : ℝ) - A₀.nodes = l at *
    generalize (B₁.nodes : ℝ) - A₁.nodes = m at *
    have h2 : (l + K) * (p + q) ≤ (p + y) * (l + m) := by
      have h3 : 0 ≤ (l + m) * (y * m - K * q) + (m - K) * (p * m - q * l) :=
        add_nonneg (mul_nonneg (by linarith) (by linarith)) (mul_nonneg (by linarith) (by linarith))
      refine le_of_mul_le_mul_right ?_ m1
      linear_combination h3
    have h5 : (l + K) * r ≤ (l + m + o) * r := mul_le_mul_of_nonneg_right (by linarith) hr
    have h6 := mul_nonneg (add_nonneg p0 s0) o0
    rw [k1]; linear_combination h2 + h5 + h6
  · refine ⟨B₀, B₁, h₀, B₀.le_refl, h₁, B₁.le_refl, by omega, ?_⟩
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)

/-- The step without the assumption on the two densities. -/
theorem round_step' {A₀ A₁ B₀ B₁ : Shape} (h₀ : A₀.Le B₀) (h₁ : A₁.Le B₁) {h : ℕ} {f₀ f₁ : (Fin n → Bool) → Bool}
    (i₀ : ∀ k, 1 ≤ k → k + A₀.nodes ≤ B₀.nodes → ∃ S, Rounds A₀ B₀ h f₀ k S)
    (i₁ : ∀ k, 1 ≤ k → k + A₁.nodes ≤ B₁.nodes → ∃ S, Rounds A₁ B₁ h f₁ k S)
    {r : ℝ} (hr : 0 ≤ r) {o k : ℕ} (ho : o ≤ 1) (hk : 1 ≤ k)
    (hk' : k + A₀.nodes + A₁.nodes ≤ B₀.nodes + B₁.nodes + o) :
    ∃ S₀ S₁, A₀.Le S₀ ∧ S₀.Le B₀ ∧ A₁.Le S₁ ∧ S₁.Le B₁ ∧ S₀.nodes + S₁.nodes + 1 ≤ A₀.nodes + A₁.nodes + k + h ∧
      (k : ℝ) * (r + ((A₀.loss f₀ : ℝ) - B₀.loss f₀) + ((A₁.loss f₁ : ℝ) - B₁.loss f₁)) ≤
        (r + ((A₀.loss f₀ : ℝ) - S₀.loss f₀) + ((A₁.loss f₁ : ℝ) - S₁.loss f₁)) *
          (((B₀.nodes : ℝ) - A₀.nodes) + ((B₁.nodes : ℝ) - A₁.nodes) + o) := by
  rcases le_total (((A₁.loss f₁ : ℝ) - B₁.loss f₁) * ((B₀.nodes : ℝ) - A₀.nodes))
    (((A₀.loss f₀ : ℝ) - B₀.loss f₀) * ((B₁.nodes : ℝ) - A₁.nodes)) with hd | hd
  · exact round_step h₀ h₁ i₀ i₁ hr ho hk hk' hd
  · obtain ⟨S₁, S₀, s1, s2, s3, s4, s5, s6⟩ := round_step h₁ h₀ i₁ i₀ hr ho hk (by omega) hd
    exact ⟨S₀, S₁, s3, s4, s1, s2, by omega, by linear_combination s6⟩

/-- Rounding between two nested shapes of depth at most `h`. -/
theorem exists_rounds {A B : Shape} (hAB : A.Le B) {h : ℕ} (hB : B.depth ≤ h) (f : (Fin n → Bool) → Bool) {k : ℕ}
    (hk : 1 ≤ k) (hk' : k + A.nodes ≤ B.nodes) : ∃ S, Rounds A B h f k S := by
  induction B generalizing A h n k with
  | leaf => simp [Shape.nodes] at hk'; omega
  | node B₀ B₁ b₀ b₁ =>
    cases h with
    | zero => simp [Shape.depth] at hB
    | succ h =>
      simp only [Shape.depth, Nat.succ_le_succ_iff, max_le_iff] at hB
      cases n with
      | zero =>
        refine ⟨A, A.le_refl, hAB, by omega, ?_⟩
        simp [Shape.loss_zero_bits]
      | succ n =>
        simp only [Shape.nodes] at hk'
        cases A with
        | leaf =>
          have hr : (0 : ℝ) ≤ (Shape.leaf.loss f : ℝ) - (Shape.leaf.loss (sec false f) + Shape.leaf.loss (sec true f)) := by
            have := (Shape.node .leaf .leaf).loss_le_leaf f
            simp only [Shape.loss] at this
            rw [sub_nonneg]; exact_mod_cast this
          obtain ⟨S₀, S₁, s1, s2, s3, s4, s5, s6⟩ := round_step' (A₀ := .leaf) (A₁ := .leaf) (B₀ := B₀) (B₁ := B₁)
            trivial trivial (fun k => b₀ (A := .leaf) trivial hB.1 (sec false f))
            (fun k => b₁ (A := .leaf) trivial hB.2 (sec true f)) hr
            le_rfl hk (by simp only [Shape.nodes] at hk' ⊢; omega)
          refine ⟨.node S₀ S₁, trivial, ⟨s2, s4⟩, by simp only [Shape.nodes] at s5 ⊢; omega, ?_⟩
          have e1 : ((Shape.node B₀ B₁).loss f : ℝ) = B₀.loss (sec false f) + B₁.loss (sec true f) := by
            simp only [Shape.loss]; push_cast; rfl
          have e2 : ((Shape.node S₀ S₁).loss f : ℝ) = S₀.loss (sec false f) + S₁.loss (sec true f) := by
            simp only [Shape.loss]; push_cast; rfl
          rw [e1, e2]
          simp only [Shape.nodes] at s6 ⊢
          push_cast at s6 ⊢
          linear_combination s6
        | node A₀ A₁ =>
          obtain ⟨S₀, S₁, s1, s2, s3, s4, s5, s6⟩ := round_step' (h := h) hAB.1 hAB.2
            (fun k => b₀ hAB.1 hB.1 (sec false f)) (fun k => b₁ hAB.2 hB.2 (sec true f)) le_rfl
            zero_le_one hk (by simp only [Shape.nodes] at hk' ⊢; omega)
          refine ⟨.node S₀ S₁, ⟨s1, s3⟩, ⟨s2, s4⟩, by simp only [Shape.nodes] at s5 ⊢; omega, ?_⟩
          have e : ∀ X Y : Shape, ((Shape.node X Y).loss f : ℝ) = X.loss (sec false f) + Y.loss (sec true f) := by
            intro X Y; simp only [Shape.loss]; push_cast; rfl
          rw [e, e, e]
          simp only [Shape.nodes]
          push_cast at s6 ⊢
          linear_combination s6

/-- The rounding bound for a nested pair with any depth cap `h ≥ 1`. -/
theorem exists_round_mixture {A B : Shape} (hAB : A.Le B) {h : ℕ} (hB : B.depth ≤ h) (f : (Fin n → Bool) → Bool)
    {β : ℝ} (h0 : 0 ≤ β) (h1 : β ≤ 1) : ∃ S : Shape, S.depth ≤ h ∧
      (S.loss f : ℝ) ≤ (1 - β) * A.loss f + β * B.loss f ∧
      S.nodes + 1 ≤ ⌈1 + ((1 - β) * A.nodes + β * B.nodes)⌉₊ + (h - 1) := by
  have n0 := hAB.nodes_le
  have n0' : (A.nodes : ℝ) ≤ B.nodes := by exact_mod_cast n0
  set k := ⌈β * ((B.nodes : ℝ) - A.nodes)⌉₊ with hk
  have k1 : β * ((B.nodes : ℝ) - A.nodes) ≤ k := Nat.le_ceil _
  have k2 : k + A.nodes ≤ B.nodes := by
    have : k ≤ B.nodes - A.nodes := by
      rw [hk]; refine Nat.ceil_le.2 ?_
      rw [Nat.cast_sub n0]; nlinarith
    omega
  have k3 : ⌈1 + ((1 - β) * A.nodes + β * B.nodes)⌉₊ = k + A.nodes + 1 := by
    have e : 1 + ((1 - β) * A.nodes + β * B.nodes) =
        β * ((B.nodes : ℝ) - A.nodes) + ((A.nodes + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [e, Nat.ceil_add_natCast (mul_nonneg h0 (by linarith)), add_assoc]
  rcases Nat.eq_zero_or_pos k with h2 | h2
  · refine ⟨A, hAB.depth_le.trans hB, ?_, by omega⟩
    rw [h2, Nat.cast_zero] at k1
    have h3 : β * ((B.nodes : ℝ) - A.nodes) = 0 := le_antisymm k1 (mul_nonneg h0 (by linarith))
    rcases mul_eq_zero.1 h3 with h3 | h3
    · rw [h3]; simp
    · have : A = B := hAB.eq_of_nodes_le (by exact_mod_cast (by linarith : (B.nodes : ℝ) ≤ A.nodes))
      rw [← this]; exact le_of_eq (by ring)
  · obtain ⟨S, s1, s2, s3, s4⟩ := exists_rounds hAB hB f h2 k2
    have hh : 1 ≤ h := by
      by_contra hh
      have h5 : B.depth ≤ 0 := by omega
      have h6 := Shape.nodes_eq_sum h5
      simp at h6; omega
    refine ⟨S, s2.depth_le.trans hB, ?_, by omega⟩
    have h3 : (0 : ℝ) < (B.nodes : ℝ) - A.nodes := by
      rw [sub_pos]; exact_mod_cast (by omega)
    have h4 : (0 : ℝ) ≤ (A.loss f : ℝ) - B.loss f := by rw [sub_nonneg]; exact_mod_cast hAB.loss_le f
    have h5 := (mul_le_mul_of_nonneg_right k1 h4).trans s4
    have h6 : β * ((A.loss f : ℝ) - B.loss f) ≤ (A.loss f : ℝ) - S.loss f := by
      refine le_of_mul_le_mul_right ?_ h3
      linear_combination h5
    linarith

/-- **Rounding a randomized leaf budget.** Let `d ≥ 1`, let `f` belong to `R_d` and let `0 ≤ ε < 1/2`. Then
`T_ε(f) ≤ ⌈R_ε(f)⌉ + d - 1`. -/
theorem rounding_bound {d : ℕ} (hd : 1 ≤ d) {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε < 1 / 2)
    (f : (Fin d → Bool) → Bool) (hf : HasAdmissibleOrder f) :
    treeSize ε f ≤ ⌈randSize ε f⌉₊ + (d - 1) := by
  obtain ⟨σ, c, hf⟩ := hf
  obtain ⟨κ, -, A, B, h2, h3, -, -, β, h4, h5, h6, -, h7⟩ := exists_randSize_eq h0 hf
  obtain ⟨S, s1, s2, s3⟩ := exists_round_mixture h2 h3 (fun y => f (recode σ c y)) h4 h5
  rw [h7]
  exact (treeSize_le_shape f σ c s1 (s2.trans h6)).trans s3

/-! ## Equality -/

/-- The path that stops at the first `0`. -/
def Shape.chain : ℕ → Shape
  | 0 => .leaf
  | r + 1 => .node .leaf (chain r)

theorem Shape.nodes_chain (r : ℕ) : (chain r).nodes = r := by
  induction r with
  | zero => rfl
  | succ r ih => simp [chain, nodes, ih]

theorem Shape.depth_chain (r : ℕ) : (chain r).depth = r := by
  induction r with
  | zero => rfl
  | succ r ih => simp [chain, depth, ih]

theorem Shape.loss_chain (r : ℕ) : (chain r).loss (threshold r r r) = 0 := by
  induction r with
  | zero => exact Shape.loss_zero_bits _ _
  | succ r ih =>
    have h1 : cnt (threshold r r (r + 1)) = 0 := by rw [cnt_threshold, upCount_of_lt (Nat.lt_succ_self r)]
    simp only [chain, loss, sec_threshold, Bool.toNat_false, Bool.toNat_true, Nat.add_sub_cancel, Nat.sub_zero, ih, h1]
    simp

theorem cnt_and (d : ℕ) : cnt (threshold d d d) = 1 := by
  have h1 := upCount_succ_add d d
  rw [upCount_of_lt (Nat.lt_succ_self d), Nat.choose_self] at h1
  rw [cnt_threshold]; omega

/-- **The rounding bound is attained.** For every `d ≥ 1` the function `H_{d,d}`, which is `1` only if all bits are `1`,
belongs to `R_d` and satisfies `T_ε(f) = ⌈R_ε(f)⌉ + d - 1` at the error `ε = 2^(-d) (1 - 1/d)`, which lies in
`[0, 1/2)`. -/
theorem rounding_bound_sharp {d : ℕ} (hd : 1 ≤ d) :
    HasAdmissibleOrder (threshold d d d) ∧ 0 ≤ (1 - 1 / (d : ℝ)) / 2 ^ d ∧ (1 - 1 / (d : ℝ)) / 2 ^ d < 1 / 2 ∧
    treeSize ((1 - 1 / (d : ℝ)) / 2 ^ d) (threshold d d d) =
      ⌈randSize ((1 - 1 / (d : ℝ)) / 2 ^ d) (threshold d d d)⌉₊ + (d - 1) := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have p1 : (2 : ℝ) ≤ 2 ^ d := by
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ d := pow_le_pow_right₀ (by norm_num) hd
  have h1 : 0 < 1 / (d : ℝ) := by positivity
  have h2 : 1 / (d : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; exact hd'
  have h0 : 0 ≤ (1 - 1 / (d : ℝ)) / 2 ^ d := div_nonneg (by linarith) (by positivity)
  have h3 : (1 - 1 / (d : ℝ)) / 2 ^ d < 1 / 2 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
  have h4 : (2 : ℝ) ^ d * ((1 - 1 / (d : ℝ)) / 2 ^ d) = 1 - 1 / d := by field_simp
  have hf := isAdmissible_threshold d d d
  have n2 : 2 ≤ 2 ^ d := by exact_mod_cast p1
  have l0 : Shape.leaf.loss (threshold d d d) = 1 := by simp only [Shape.loss, cnt_and]; omega
  refine ⟨⟨_, _, hf⟩, h0, h3, ?_⟩
  -- the randomized optimum lies in `(1, 2]`
  have r1 : randSize ((1 - 1 / (d : ℝ)) / 2 ^ d) (threshold d d d) ≤ 2 := by
    have := randSize_le_shapes h0 (threshold d d d) 1 (fun _ => false) (A := .leaf) (B := .chain d) (by simp [Shape.depth])
      (Shape.depth_chain d).le h1.le h2 (by simp only [recode_one, l0, Shape.loss_chain]; rw [h4]; simp)
    rw [Shape.nodes_chain] at this
    have e : 1 / (d : ℝ) * d = 1 := by field_simp
    simp only [Shape.nodes, e] at this; linarith [this]
  have r2 : 1 < randSize ((1 - 1 / (d : ℝ)) / 2 ^ d) (threshold d d d) := by
    obtain ⟨G, g1, g2, g3⟩ := (randSize_isLeast h0 (threshold d d d)).1
    have := price_le_mean hf (r := d) zero_le_one (v := 1) (fun U _ => by
      simp only [recode_one]
      cases U with
      | leaf => rw [l0]; simp [Shape.nodes]
      | node a b =>
        have : (1 : ℝ) ≤ ((Shape.node a b).nodes : ℝ) := by exact_mod_cast (by simp [Shape.nodes])
        have h5 : (0 : ℝ) ≤ ((Shape.node a b).loss (threshold d d d) : ℝ) := by positivity
        linarith) g1 fun g hg => (g1 g hg).depth_le
    have h5 := mul_le_mul_of_nonneg_left g2 (show (0 : ℝ) ≤ 2 ^ d by positivity)
    rw [h4] at h5
    linarith
  have r3 : ⌈randSize ((1 - 1 / (d : ℝ)) / 2 ^ d) (threshold d d d)⌉₊ = 2 :=
    le_antisymm (Nat.ceil_le.2 (by exact_mod_cast r1)) (Nat.lt_ceil.2 (by exact_mod_cast r2))
  rw [r3]
  refine le_antisymm ?_ ?_
  · have := treeSize_le_shape (ε := (1 - 1 / (d : ℝ)) / 2 ^ d) (threshold d d d) 1 (fun _ => false)
      (Shape.depth_chain d).le (by
        simp only [recode_one, Shape.loss_chain]; rw [h4]; simpa using h2)
    rw [Shape.nodes_chain] at this; omega
  · obtain ⟨g, g1, g2, g3⟩ := (treeSize_isLeast h0 (threshold d d d)).1
    have g4 : err g (threshold d d d) ≤ 0 := by
      rw [err_eq, div_le_div_iff_of_pos_right (by positivity)] at g2
      have : mistakes g (threshold d d d) < 1 := by
        have : (mistakes g (threshold d d d) : ℝ) < 1 := by linarith
        exact_mod_cast this
      rw [err_eq, Nat.lt_one_iff.1 this]; simp
    obtain ⟨W, w1, w2⟩ := g.exists_support fun _ => true
    have w3 := w2 (fun i => decide (i ∈ W)) fun i hi => by simp [hi]
    rw [eval_eq_of_err_le_zero g4, eval_eq_of_err_le_zero g4] at w3
    have w4 : threshold d d d (fun _ => true) = true := by simp [threshold, ones]
    rw [w4] at w3
    simp only [threshold, ones, decide_eq_true_eq] at w3
    have w5 : (univ.filter fun i : Fin d => (i : ℕ) < d ∧ i ∈ W) = W := by ext i; simp
    rw [w5] at w3
    have := g.depth_lt_leaves
    omega

end VoteTrees
