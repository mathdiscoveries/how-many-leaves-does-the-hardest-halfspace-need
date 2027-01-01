/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import UniformDecisionTreeSizeLawHardest.Comparison
public import UniformDecisionTreeSizeLawHardest.SizeLaw
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The additive term and the ratio in odd dimensions

The expansion of the additive term of the comparison and the limit of the ratio, at the end of the first part of
Section 11 of the written proof, and the main result.
-/

@[expose] public section

noncomputable section

namespace VoteTrees

open Finset Filter Topology

theorem one_le_voteBudget {ε : ℝ} (h0 : 0 ≤ ε) (d : ℕ) : 1 ≤ voteBudget d ε := by
  have h1 := one_le_randSize h0 (vote d d)
  rw [voteBudget, parityFactor]
  split_ifs <;> linarith

/-- For `B ≥ 1` the least `j` with `c_j ≥ 2 B` is at least `1` and satisfies `c_j < 8 B`. -/
theorem centralIndex_lt {B : ℝ} (hB : 1 ≤ B) :
    1 ≤ centralIndex (2 * B) ∧ 2 * B ≤ (centralIndex (2 * B)).centralBinom ∧
      ((centralIndex (2 * B)).centralBinom : ℝ) < 8 * B := by
  obtain ⟨h1, h2⟩ := centralIndex_isLeast (2 * B)
  simp only [Set.mem_ofPred_eq] at h1
  set j := centralIndex (2 * B)
  have hj : 1 ≤ j := by
    by_contra h
    rw [show j = 0 by omega] at h1
    simp at h1; linarith
  refine ⟨hj, h1, ?_⟩
  have h3 : ((j - 1).centralBinom : ℝ) < 2 * B := by
    by_contra h
    push Not at h
    have := h2 h
    omega
  have h4 := (centralBinom_succ_bounds (j - 1)).2
  rw [Nat.sub_add_cancel hj] at h4
  have : (j.centralBinom : ℝ) ≤ 4 * (j - 1).centralBinom := by exact_mod_cast h4
  linarith

theorem logb_centralBinom (j : ℕ) :
    2 * (j : ℝ) - 1 / 2 * Real.logb 2 (1 + j) - 1 ≤ Real.logb 2 j.centralBinom ∧
      Real.logb 2 j.centralBinom ≤ 2 * (j : ℝ) - 1 / 2 * Real.logb 2 (1 + j) := by
  have h1 := centralProb_sq_bounds j
  have hu := centralProb_pos j
  have e1 : Real.logb 2 j.centralBinom = 2 * j + Real.logb 2 (centralProb j) := by
    rw [centralBinom_eq, Real.logb_mul (by positivity) hu.ne', four_pow_eq, Real.logb_rpow (by norm_num) (by norm_num)]
  have h2 : (0 : ℝ) < 1 + j := by positivity
  have e2 : Real.logb 2 (centralProb j ^ 2 * (j + 1)) = 2 * Real.logb 2 (centralProb j) + Real.logb 2 (1 + j) := by
    rw [Real.logb_mul (by positivity) (by positivity), Real.logb_pow, add_comm (j : ℝ) 1]; norm_num
  have h3 : -2 ≤ Real.logb 2 (centralProb j ^ 2 * (j + 1)) := by
    refine (Real.le_logb_iff_rpow_le (by norm_num) (by positivity)).2 (le_trans ?_ h1.1)
    rw [Real.rpow_neg (by norm_num)]
    have : (1 : ℝ) / 4 ≤ 1 / Real.pi := one_div_le_one_div_of_le Real.pi_pos Real.pi_le_four
    norm_num at this ⊢; linarith
  have h4 : Real.logb 2 (centralProb j ^ 2 * (j + 1)) ≤ 0 :=
    Real.logb_nonpos (by norm_num) (by positivity) h1.2
  rw [e1]; rw [e2] at h3 h4
  constructor <;> linarith

/-- **The size of the additive term.** There is an absolute constant `K` such that for all `d ≥ 1` and `0 ≤ ε < 1/2`, with
`B_* = b_d R_ε(V_d)`, where `b_d` is `1` for odd and `2` for even `d`, and the least `j ≥ 0` with
`binom(2j, j) ≥ 2 B_*`, the number `2j` differs from
`log₂ B_* + (1/2) log₂(1 + log₂ B_*)` by at most `K`. -/
theorem additive_term_expansion :
    ∃ K : ℝ, ∀ d : ℕ, 1 ≤ d → ∀ ε : ℝ, 0 ≤ ε → ε < 1 / 2 →
      |2 * (centralIndex (2 * voteBudget d ε) : ℝ) -
        (Real.logb 2 (voteBudget d ε) + 1 / 2 * Real.logb 2 (1 + Real.logb 2 (voteBudget d ε)))| ≤ K := by
  refine ⟨5, fun d _ ε h0 _ => ?_⟩
  have hB := one_le_voteBudget h0 d
  set B := voteBudget d ε
  obtain ⟨hj1, h1, h2⟩ := centralIndex_lt hB
  set j := centralIndex (2 * B)
  obtain ⟨h3, h4⟩ := logb_centralBinom j
  set L := Real.logb 2 B with hL
  have hL0 : 0 ≤ L := Real.logb_nonneg (by norm_num) hB
  have h5 : 1 + L ≤ Real.logb 2 j.centralBinom := by
    have := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) h1
    rwa [Real.logb_mul (by norm_num) (by positivity), Real.logb_self_eq_one (by norm_num)] at this
  have h6 : Real.logb 2 j.centralBinom ≤ 3 + L := by
    have := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by linarith) h2.le
    rwa [Real.logb_mul (by norm_num) (by positivity), show (8 : ℝ) = 2 ^ (3 : ℝ) by norm_num,
      Real.logb_rpow (by norm_num) (by norm_num)] at this
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
  set l := Real.logb 2 (1 + (j : ℝ)) with hl
  have hl0 : 0 ≤ l := Real.logb_nonneg (by norm_num) (by linarith)
  have h7 : l ≤ j := by
    rw [hl, Real.logb_le_iff_le_rpow (by norm_num) (by positivity), Real.rpow_natCast]
    have : j + 1 ≤ 2 ^ j := Nat.succ_le_of_lt j.lt_two_pow_self
    have : ((j + 1 : ℕ) : ℝ) ≤ ((2 ^ j : ℕ) : ℝ) := by exact_mod_cast this
    push_cast at this; linarith
  set y := Real.logb 2 (1 + L) with hy
  have h8 : l ≤ 2 + y := by
    have : Real.logb 2 (1 + (j : ℝ)) ≤ Real.logb 2 (4 * (1 + L)) :=
      Real.logb_le_logb_of_le (by norm_num) (by positivity) (by linarith)
    rwa [Real.logb_mul (by norm_num) (by positivity), show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num,
      Real.logb_rpow (by norm_num) (by norm_num)] at this
  have h9 : y - 1 ≤ l := by
    have : Real.logb 2 ((1 + L) / 2) ≤ Real.logb 2 (1 + (j : ℝ)) :=
      Real.logb_le_logb_of_le (by norm_num) (by positivity) (by linarith)
    rwa [Real.logb_div (by positivity) (by norm_num), Real.logb_self_eq_one (by norm_num)] at this
  rw [abs_le]
  constructor <;> linarith

theorem sq_index_le (j : ℕ) : (j + 3) ^ 2 ≤ 9 * 2 ^ j := by
  induction j with
  | zero => norm_num
  | succ j ih => 
    have h : (j + 1 + 3) ^ 2 ≤ 2 * (j + 3) ^ 2 := by
      have : (j + 1 + 3) ^ 2 + (j ^ 2 + 4 * j + 2) = 2 * (j + 3) ^ 2 := by ring
      omega
    rw [pow_succ 2 j]; omega

/-- The ratio of the worst size to the vote size in odd dimensions, with an explicit error. -/
theorem ratio_bound {d : ℕ} (ho : Odd d) {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε < 1 / 2)
    {C : Set ((Fin d → Bool) → Bool)} (hC : IsTargetClass C) :
    |(worstTreeSize C ε : ℝ) / (treeSize ε (vote d d) : ℝ) - 1| ≤ 17 / √(treeSize ε (vote d d) : ℝ) := by
  have hd : 1 ≤ d := ho.pos
  obtain ⟨-, -, -, h2⟩ := comparison_to_vote hd h0 h1 hC
  obtain ⟨h3, h4⟩ := h2 ho
  have hT := one_le_treeSize h0 (vote d d)
  have hR := randSize_le_treeSize h0 (vote d d)
  have hb : voteBudget d ε ≤ treeSize ε (vote d d) := by
    rw [voteBudget, parityFactor, ite_eq_left ho, one_mul]; exact hR
  obtain ⟨-, -, h5⟩ := centralIndex_lt (one_le_voteBudget h0 d)
  set j := centralIndex (2 * voteBudget d ε)
  set T := treeSize ε (vote d d)
  set M := worstTreeSize C ε
  have hTr : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have h6 : (M : ℝ) ≤ T + 2 * (j + 3) := by
    have : M ≤ T + (2 * j + 6) := h4.trans (Nat.add_le_add_left (min_le_right _ _) _)
    have : (M : ℝ) ≤ ((T + (2 * j + 6) : ℕ) : ℝ) := by exact_mod_cast this
    push_cast at this; linarith
  have h7 : (T : ℝ) ≤ M := by exact_mod_cast h3
  have h8 : ((j : ℝ) + 3) ^ 2 ≤ 72 * T := by
    have a1 : (((j + 3) ^ 2 : ℕ) : ℝ) ≤ ((9 * 2 ^ j : ℕ) : ℝ) := by exact_mod_cast sq_index_le j
    have a2 : 2 ^ j ≤ j.centralBinom := by
      clear * -
      induction j with
      | zero => simp
      | succ i ih => have := (centralBinom_succ_bounds i).1; rw [pow_succ]; omega
    have a3 : ((2 ^ j : ℕ) : ℝ) ≤ j.centralBinom := by exact_mod_cast a2
    push_cast at a1 a3
    linarith
  have hs : 0 < √(T : ℝ) := Real.sqrt_pos.2 (by linarith)
  have hs2 : √(T : ℝ) ^ 2 = T := Real.sq_sqrt (by linarith)
  have h9 : (j : ℝ) + 3 ≤ 17 / 2 * √(T : ℝ) := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, hs2]; linarith
  have e : (M : ℝ) / T - 1 = (M - T) / T := by field_simp
  rw [e, abs_of_nonneg (div_nonneg (by linarith) (by linarith)), div_le_div_iff₀ (by linarith) hs]
  nlinarith

/-- The scale grows at least linearly and at most like a power of two. -/
theorem scale_bounds {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε < 1 / 2) (d : ℕ) :
    cosSq ε * d / 6 ≤ sizeScale d ε ∧ sizeScale d ε ≤ 2 ^ (cosSq ε * d) := by
  have ht0 := cosSq_pos h0 h1
  rw [sizeScale]
  set x := cosSq ε * d with hx
  have hx0 : 0 ≤ x := by positivity
  have hs : 1 ≤ √(1 + x) := Real.one_le_sqrt.2 (by linarith)
  have hl := Real.log_two_gt_d9
  have hexp : ∀ y : ℝ, 0 ≤ y → 1 + y / 2 ≤ (2 : ℝ) ^ y := by
    intro y hy
    rw [Real.rpow_def_of_pos (by norm_num)]
    have := Real.add_one_le_exp (Real.log 2 * y)
    nlinarith
  constructor
  · have a1 := hexp (x / 2) (by positivity)
    have a2 : (2 : ℝ) ^ x = 2 ^ (x / 2) * 2 ^ (x / 2) := by rw [← Real.rpow_add (by norm_num)]; congr 1; ring
    set w := (2 : ℝ) ^ (x / 2)
    have a3 : √(1 + x) ≤ 3 / 2 * w := by
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      nlinarith
    rw [le_div_iff₀ (by linarith), a2]
    have a4 : x / 6 * √(1 + x) ≤ x / 6 * (3 / 2 * w) := mul_le_mul_of_nonneg_left a3 (by positivity)
    have a5 : x / 4 ≤ w := by linarith
    nlinarith
  · exact div_le_self (by positivity) hs

theorem treeSize_vote_bounds {d : ℕ} (hd : 1 ≤ d) {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε < 1 / 2) :
    cosSq ε * d / 768 ≤ (treeSize ε (vote d d) : ℝ) ∧ (treeSize ε (vote d d) : ℝ) ≤ 24 * 2 ^ (cosSq ε * d) := by
  obtain ⟨-, h2, h3, -⟩ := halfspace_size_bounds hd h0 h1
  obtain ⟨h4, h5⟩ := scale_bounds h0 h1 d
  constructor <;> linarith

/-- **The ratio in odd dimensions.**
1. Take a sequence of odd dimensions `d`, errors in `[0, 1/2)` and one of the two classes at each step. Then `T_ε(V_d)`
   tends to infinity if and only if `t d` does, with `t = cos²(π ε)`. In this case `M_ε(C) / T_ε(V_d)` tends to `1`.
2. For every fixed `0 ≤ e < 1/2` the ratio converges to `1` uniformly for `0 ≤ ε ≤ e` as the odd dimension grows. -/
theorem odd_ratio_limit :
    (∀ (ds : ℕ → ℕ) (es : ℕ → ℝ) (Cs : ∀ k, Set ((Fin (ds k) → Bool) → Bool)),
      (∀ k, Odd (ds k)) → (∀ k, 0 ≤ es k ∧ es k < 1 / 2) → (∀ k, IsTargetClass (Cs k)) →
      (Tendsto (fun k => (treeSize (es k) (vote (ds k) (ds k)) : ℝ)) atTop atTop ↔
        Tendsto (fun k => cosSq (es k) * (ds k : ℝ)) atTop atTop) ∧
      (Tendsto (fun k => cosSq (es k) * (ds k : ℝ)) atTop atTop →
        Tendsto (fun k => (worstTreeSize (Cs k) (es k) : ℝ) / (treeSize (es k) (vote (ds k) (ds k)) : ℝ))
          atTop (𝓝 1))) ∧
    ∀ e : ℝ, 0 ≤ e → e < 1 / 2 → ∀ δ : ℝ, 0 < δ → ∃ D : ℕ, ∀ d : ℕ, D ≤ d → Odd d →
      ∀ ε : ℝ, 0 ≤ ε → ε ≤ e → ∀ C : Set ((Fin d → Bool) → Bool), IsTargetClass C →
        |(worstTreeSize C ε : ℝ) / (treeSize ε (vote d d) : ℝ) - 1| ≤ δ := by
  constructor
  · intro ds es Cs ho he hC
    have hd : ∀ k, 1 ≤ ds k := fun k => (ho k).pos
    have h1 := fun k => treeSize_vote_bounds (hd k) (he k).1 (he k).2
    have back : Tendsto (fun k => cosSq (es k) * (ds k : ℝ)) atTop atTop →
        Tendsto (fun k => (treeSize (es k) (vote (ds k) (ds k)) : ℝ)) atTop atTop := fun h =>
      tendsto_atTop_mono (fun k => (h1 k).1) (h.atTop_div_const (by norm_num))
    refine ⟨⟨fun h => ?_, back⟩, fun h => ?_⟩
    · have h2 : Tendsto (fun k => Real.logb 2 ((treeSize (es k) (vote (ds k) (ds k)) : ℝ) / 24)) atTop atTop :=
        (Real.tendsto_logb_atTop (by norm_num)).comp (h.atTop_div_const (by norm_num))
      refine tendsto_atTop_mono (fun k => ?_) h2
      have h3 : (1 : ℝ) ≤ treeSize (es k) (vote (ds k) (ds k)) := by exact_mod_cast one_le_treeSize (he k).1 _
      rw [Real.logb_le_iff_le_rpow (by norm_num) (by positivity), div_le_iff₀ (by norm_num)]
      linarith [(h1 k).2]
    · have h2 : Tendsto (fun k => 17 / √(treeSize (es k) (vote (ds k) (ds k)) : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp (back h))
      rw [tendsto_iff_norm_sub_tendsto_zero]
      exact squeeze_zero (fun _ => norm_nonneg _) (fun k => ratio_bound (ho k) (he k).1 (he k).2 (hC k)) h2
  · intro e he0 he1 δ hδ
    have ht := cosSq_pos he0 he1
    obtain ⟨D, hD⟩ := exists_nat_gt ((17 / δ) ^ 2 * 768 / cosSq e)
    refine ⟨D, fun d hd ho ε h0 h1 C hC => (ratio_bound ho h0 (h1.trans_lt he1) hC).trans ?_⟩
    have h2 := (treeSize_vote_bounds ho.pos h0 (h1.trans_lt he1)).1
    have h3 : cosSq e ≤ cosSq ε := by
      have hp := Real.pi_pos
      have a1 : Real.cos (Real.pi * e) ≤ Real.cos (Real.pi * ε) :=
        Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by nlinarith) (by nlinarith)
      have a2 : 0 ≤ Real.cos (Real.pi * e) := Real.cos_nonneg_of_mem_Icc ⟨by nlinarith, by nlinarith⟩
      exact pow_le_pow_left₀ a2 a1 2
    have h4 : (17 / δ) ^ 2 ≤ treeSize ε (vote d d) := by
      refine le_trans ?_ h2
      rw [div_lt_iff₀ ht] at hD
      have h5 : (D : ℝ) ≤ d := by exact_mod_cast hd
      rw [le_div_iff₀ (by norm_num)]
      have h6 := mul_le_mul h3 h5 (Nat.cast_nonneg D) (cosSq_pos h0 (h1.trans_lt he1)).le
      linarith
    have h5 : 17 / δ ≤ √(treeSize ε (vote d d) : ℝ) := Real.le_sqrt_of_sq_le h4
    have h6 : 0 < √(treeSize ε (vote d d) : ℝ) := lt_of_lt_of_le (by positivity) h5
    rw [div_le_iff₀ h6]
    rw [div_le_iff₀ hδ] at h5; linarith

/-- **The main result.**
1. There is an absolute constant `K` such that for all `d ≥ 1`, `0 ≤ ε < 1/2` and every halfspace `f` on `d` bits,
   `T_ε(f) ≤ K * T_ε(V_d)`, where `V_d` is the vote of all bits.
2. There are absolute constants `0 < a ≤ A` such that for all `d ≥ 1` and `0 ≤ ε < 1/2`, with `t = cos²(π ε)`, both
   `T_ε(V_d)` and the largest `T_ε(f)` of a halfspace `f` lie between `a * 2^(t d) / √(1 + t d)` and
   `A * 2^(t d) / √(1 + t d)`.
3. Along every sequence of odd dimensions and errors in `[0, 1/2)` for which `T_ε(V_d)` tends to infinity, the ratio of
   the largest `T_ε(f)` of a halfspace to `T_ε(V_d)` tends to `1`. -/
theorem hardest_halfspace_size_law :
    (∃ K : ℝ, ∀ d : ℕ, 1 ≤ d → ∀ ε : ℝ, 0 ≤ ε → ε < 1 / 2 → ∀ f : (Fin d → Bool) → Bool, IsHalfspace f →
      (treeSize ε f : ℝ) ≤ K * (treeSize ε (vote d d) : ℝ)) ∧
    (∃ a A : ℝ, 0 < a ∧ a ≤ A ∧ ∀ d : ℕ, 1 ≤ d → ∀ ε : ℝ, 0 ≤ ε → ε < 1 / 2 →
      a * sizeScale d ε ≤ (treeSize ε (vote d d) : ℝ) ∧
      (treeSize ε (vote d d) : ℝ) ≤ A * sizeScale d ε ∧
      a * sizeScale d ε ≤ (worstTreeSize {f : (Fin d → Bool) → Bool | IsHalfspace f} ε : ℝ) ∧
      (worstTreeSize {f : (Fin d → Bool) → Bool | IsHalfspace f} ε : ℝ) ≤ A * sizeScale d ε) ∧
    ∀ (ds : ℕ → ℕ) (es : ℕ → ℝ), (∀ k, Odd (ds k)) → (∀ k, 0 ≤ es k ∧ es k < 1 / 2) →
      Tendsto (fun k => (treeSize (es k) (vote (ds k) (ds k)) : ℝ)) atTop atTop →
      Tendsto (fun k => (worstTreeSize {f : (Fin (ds k) → Bool) → Bool | IsHalfspace f} (es k) : ℝ) /
        (treeSize (es k) (vote (ds k) (ds k)) : ℝ)) atTop (𝓝 1) := by
  refine ⟨⟨3072, fun d hd ε h0 h1 => (halfspace_size_bounds hd h0 h1).1⟩, ⟨1 / 128, 24, by norm_num, by norm_num,
    fun d hd ε h0 h1 => (halfspace_size_bounds hd h0 h1).2⟩, fun ds es ho he h => ?_⟩
  obtain ⟨h1, h2⟩ := odd_ratio_limit.1 ds es (fun k => {f | IsHalfspace f}) ho he fun k => Or.inl rfl
  exact h2 (h1.1 h)

end VoteTrees
