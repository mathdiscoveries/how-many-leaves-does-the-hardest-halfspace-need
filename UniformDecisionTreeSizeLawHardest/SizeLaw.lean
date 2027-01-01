/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import UniformDecisionTreeSizeLawHardest.FiniteBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The uniform size law

The end of Section 10 of the written proof: the finite bounds give the uniform size law, its logarithm, the exponent and
the law for the vote at a fixed error. `size_chain` and `halfspace_size_bounds` state the size law with explicit constants.
-/

@[expose] public section

noncomputable section

namespace VoteTrees

open Finset Filter Topology

/-- The scale `t d` is between `2 n` and `2 n + 3`. -/
theorem baseLevel_bounds {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε < 1 / 2) (d : ℕ) :
    2 * (baseLevel d ε : ℝ) ≤ cosSq ε * d ∧ cosSq ε * d < 2 * baseLevel d ε + 3 := by
  have ht0 := cosSq_pos h0 h1
  have ht1 := cosSq_le_one ε
  have h2 : (baseLevel d ε : ℝ) ≤ ((d / 2 : ℕ) : ℝ) * cosSq ε := Nat.floor_le (by positivity)
  have h3 : ((d / 2 : ℕ) : ℝ) * cosSq ε < baseLevel d ε + 1 := Nat.lt_floor_add_one _
  have h4 : 2 * ((d / 2 : ℕ) : ℝ) ≤ d := by exact_mod_cast (by omega : 2 * (d / 2) ≤ d)
  have h5 : (d : ℝ) ≤ 2 * ((d / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast (by omega : d ≤ 2 * (d / 2) + 1)
  constructor <;> nlinarith

theorem sizeScale_pos {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε < 1 / 2) (d : ℕ) : 0 < sizeScale d ε := by
  have ht0 := cosSq_pos h0 h1
  unfold sizeScale; positivity

theorem four_pow_eq (n : ℕ) : (4 : ℝ) ^ n = (2 : ℝ) ^ (2 * (n : ℝ)) := by
  rw [Real.rpow_mul (by norm_num), Real.rpow_natCast]; norm_num

/-- The upper bound in terms of the scale. -/
theorem level_le_scale {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε < 1 / 2) (d : ℕ) :
    ((arcLevel d ε).centralBinom : ℝ) ≤ 24 * sizeScale d ε := by
  have ht0 := cosSq_pos h0 h1
  obtain ⟨h2, h3⟩ := baseLevel_bounds h0 h1 d
  have h4 : ((arcLevel d ε).centralBinom : ℝ) ≤ (baseLevel d ε + 2).centralBinom := by
    exact_mod_cast centralBinom_mono (arcLevel_bounds h0 h1 d).2
  refine h4.trans ?_
  set n := baseLevel d ε with hn
  set x := cosSq ε * d with hx
  have hx0 : 0 ≤ x := by positivity
  have h5 := (centralProb_sq_bounds (n + 2)).2
  have h6 : centralProb (n + 2) * √(1 + x) ≤ 3 / 2 := by
    refine le_of_sq_le_sq ?_ (by norm_num)
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    push_cast at h5
    have := sq_nonneg (centralProb (n + 2))
    nlinarith
  have h7 : (4 : ℝ) ^ n ≤ 2 ^ x := by
    rw [four_pow_eq]; exact Real.rpow_le_rpow_of_exponent_le (by norm_num) h2
  have h8 : 0 < √(1 + x) := Real.sqrt_pos.2 (by positivity)
  rw [centralBinom_eq, sizeScale, ← hx, ← mul_div_assoc, le_div_iff₀ h8, pow_add]
  have h9 : (0 : ℝ) < 4 ^ n := by positivity
  calc (4 : ℝ) ^ n * 4 ^ 2 * centralProb (n + 2) * √(1 + x) = 16 * 4 ^ n * (centralProb (n + 2) * √(1 + x)) := by ring
    _ ≤ 16 * 4 ^ n * (3 / 2) := mul_le_mul_of_nonneg_left h6 (by positivity)
    _ ≤ 24 * 2 ^ x := by linarith

/-- The lower bound in terms of the scale. -/
theorem scale_le_randSize {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε < 1 / 2) (d : ℕ) :
    1 / 128 * sizeScale d ε ≤ randSize ε (vote d d) := by
  have ht0 := cosSq_pos h0 h1
  obtain ⟨h2, h3⟩ := baseLevel_bounds h0 h1 d
  refine le_trans ?_ (le_randSize_vote d h0 h1)
  set n := baseLevel d ε with hn
  rw [sizeScale]
  set x := cosSq ε * d with hx
  have hx0 : 0 ≤ x := by positivity
  have h8 : 1 ≤ √(1 + x) := Real.one_le_sqrt.2 (by linarith)
  have h7 : (2 : ℝ) ^ x ≤ 8 * 4 ^ n := by
    have : (8 : ℝ) = 2 ^ (3 : ℝ) := by norm_num
    rw [four_pow_eq, this, ← Real.rpow_add (by norm_num)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  rcases Nat.eq_zero_or_pos n with h | h
  · refine le_trans ?_ (le_max_left _ _)
    rw [h, pow_zero] at h7
    have : (2 : ℝ) ^ x / √(1 + x) ≤ 8 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    linarith
  · refine le_trans ?_ (le_max_right _ _)
    obtain ⟨k, hk⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    rw [hk] at h7 h2 ⊢
    rw [Nat.add_sub_cancel, centralBinom_eq]
    have h5 := (centralProb_sq_bounds k).1
    have h6 : 1 / 2 ≤ centralProb k * √(1 + x) := by
      refine le_of_sq_le_sq ?_ (mul_nonneg (centralProb_pos k).le (by linarith))
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      push_cast at h2
      have p1 : (1 : ℝ) / 4 ≤ 1 / Real.pi := one_div_le_one_div_of_le Real.pi_pos Real.pi_le_four
      have p2 := sq_nonneg (centralProb k)
      have p3 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      nlinarith
    rw [← mul_div_assoc, div_le_iff₀ (by linarith)]
    rw [pow_succ] at h7
    have h9 : (0 : ℝ) < 4 ^ k := by positivity
    calc 1 / 128 * (2 : ℝ) ^ x ≤ 4 ^ k / 2 * (1 / 2) := by linarith
      _ ≤ 4 ^ k / 2 * (centralProb k * √(1 + x)) := mul_le_mul_of_nonneg_left h6 (by positivity)
      _ = _ := by ring

/-- All bounds together, for one dimension and one error. -/
theorem size_chain {d : ℕ} (hd : 1 ≤ d) {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε < 1 / 2)
    {C : Set ((Fin d → Bool) → Bool)} (hC : IsTargetClass C) :
    1 / 128 * sizeScale d ε ≤ randSize ε (vote d d) ∧ randSize ε (vote d d) ≤ (treeSize ε (vote d d) : ℝ) ∧
      (treeSize ε (vote d d) : ℝ) ≤ worstTreeSize C ε ∧ (worstTreeSize C ε : ℝ) ≤ 24 * sizeScale d ε := by
  obtain ⟨-, -, -, -, -, h2, h3, h4, -⟩ := finite_size_bounds hd h0 h1 hC
  exact ⟨scale_le_randSize h0 h1 d, h2, by exact_mod_cast h3, le_trans (by exact_mod_cast h4) (level_le_scale h0 h1 d)⟩

/-- **The uniform size law for both classes and for randomized trees.** There are absolute constants `0 < a ≤ A` such
that for all `d ≥ 1`, all `0 ≤ ε < 1/2` and both classes `C`, with `t = cos²(π ε)`,
`a * 2^(t d) / √(1 + t d) ≤ R_ε(V_d) ≤ M_ε(C) ≤ A * 2^(t d) / √(1 + t d)`. -/
theorem uniform_size_law :
    ∃ a A : ℝ, 0 < a ∧ a ≤ A ∧ ∀ d : ℕ, 1 ≤ d → ∀ ε : ℝ, 0 ≤ ε → ε < 1 / 2 →
      ∀ C : Set ((Fin d → Bool) → Bool), IsTargetClass C →
        a * sizeScale d ε ≤ randSize ε (vote d d) ∧
        randSize ε (vote d d) ≤ (worstTreeSize C ε : ℝ) ∧
        (worstTreeSize C ε : ℝ) ≤ A * sizeScale d ε := by
  refine ⟨1 / 128, 24, by norm_num, by norm_num, fun d hd ε h0 h1 C hC => ?_⟩
  obtain ⟨h2, h3, h4, h5⟩ := size_chain hd h0 h1 hC
  exact ⟨h2, h3.trans h4, h5⟩

theorem logb_scale {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε < 1 / 2) (d : ℕ) :
    Real.logb 2 (sizeScale d ε) = cosSq ε * d - 1 / 2 * Real.logb 2 (1 + cosSq ε * d) := by
  have ht0 := cosSq_pos h0 h1
  have h2 : (0 : ℝ) < 1 + cosSq ε * d := by positivity
  rw [sizeScale, Real.logb_div (by positivity) (Real.sqrt_pos.2 h2).ne', Real.logb_rpow (by norm_num) (by norm_num),
    Real.sqrt_eq_rpow, Real.logb_rpow_eq_mul_logb_of_pos h2]

theorem abs_logb_sub_le {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε < 1 / 2) (d : ℕ) {L : ℝ} (h2 : 1 / 128 * sizeScale d ε ≤ L)
    (h3 : L ≤ 24 * sizeScale d ε) :
    |Real.logb 2 L - (cosSq ε * d - 1 / 2 * Real.logb 2 (1 + cosSq ε * d))| ≤ 7 := by
  have hs := sizeScale_pos h0 h1 d
  have hL : 0 < L := lt_of_lt_of_le (by positivity) h2
  rw [← logb_scale h0 h1, ← Real.logb_div hL.ne' hs.ne', abs_le]
  have h4 : (2 : ℝ) ^ (-7 : ℝ) ≤ L / sizeScale d ε := by
    rw [le_div_iff₀ hs, Real.rpow_neg (by norm_num)]; norm_num; linarith
  have h5 : L / sizeScale d ε ≤ (2 : ℝ) ^ (7 : ℝ) := by
    rw [div_le_iff₀ hs]; norm_num; linarith
  exact ⟨(Real.le_logb_iff_rpow_le (by norm_num) (by positivity)).2 h4,
    (Real.logb_le_iff_le_rpow (by norm_num) (by positivity)).2 h5⟩

/-- **The logarithm of the size.** There is an absolute constant `K` such that for all `d ≥ 1`, all `0 ≤ ε < 1/2` and
both classes `C`, with `t = cos²(π ε)`, each of `log₂ M_ε(C)`, `log₂ T_ε(V_d)` and `log₂ R_ε(V_d)` differs from
`t d - (1/2) log₂(1 + t d)` by at most `K`. -/
theorem log_size_law :
    ∃ K : ℝ, ∀ d : ℕ, 1 ≤ d → ∀ ε : ℝ, 0 ≤ ε → ε < 1 / 2 →
      ∀ C : Set ((Fin d → Bool) → Bool), IsTargetClass C →
        |Real.logb 2 (worstTreeSize C ε) - (cosSq ε * d - 1 / 2 * Real.logb 2 (1 + cosSq ε * d))| ≤ K ∧
        |Real.logb 2 (treeSize ε (vote d d)) - (cosSq ε * d - 1 / 2 * Real.logb 2 (1 + cosSq ε * d))| ≤ K ∧
        |Real.logb 2 (randSize ε (vote d d)) - (cosSq ε * d - 1 / 2 * Real.logb 2 (1 + cosSq ε * d))| ≤ K := by
  refine ⟨7, fun d hd ε h0 h1 C hC => ?_⟩
  obtain ⟨h2, h3, h4, h5⟩ := size_chain hd h0 h1 hC
  exact ⟨abs_logb_sub_le h0 h1 d (h2.trans (h3.trans h4)) h5, abs_logb_sub_le h0 h1 d (h2.trans h3) (h4.trans h5),
    abs_logb_sub_le h0 h1 d h2 (h3.trans (h4.trans h5))⟩

/-- The error of the logarithm of the size is of smaller order than the dimension. -/
theorem tendsto_log_error :
    Tendsto (fun d : ℕ => (7 + 1 / 2 * Real.logb 2 (1 + (d : ℝ))) / (1 + (d : ℝ))) atTop (𝓝 0) := by
  have h2 : Tendsto (fun x : ℝ => (7 + 1 / 2 * Real.logb 2 x) / x) atTop (𝓝 0) := by
    have h3 : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
      have := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
      simpa using this
    have h4 := (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul 7
    have h5 := (h3.const_mul (1 / 2 / Real.log 2))
    have h6 := h4.add h5
    simp only [mul_zero, add_zero] at h6
    refine h6.congr fun x => ?_
    rw [Real.logb]; ring
  exact h2.comp (tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop)

/-- **The exponent, uniformly in the error.** For every `δ > 0` there is `D` such that for all `d ≥ D` with `d ≥ 1`, all
`0 ≤ ε < 1/2` and both classes `C`, with `t = cos²(π ε)`: `|log₂ M_ε(C) / d - t| ≤ δ`, and
`log₂ T_ε(f) ≤ t d + δ d` for every `f` in `C`. -/
theorem uniform_exponent (δ : ℝ) (hδ : 0 < δ) :
    ∃ D : ℕ, ∀ d : ℕ, D ≤ d → 1 ≤ d → ∀ ε : ℝ, 0 ≤ ε → ε < 1 / 2 →
      ∀ C : Set ((Fin d → Bool) → Bool), IsTargetClass C →
        |Real.logb 2 (worstTreeSize C ε) / d - cosSq ε| ≤ δ ∧
        ∀ f ∈ C, Real.logb 2 (treeSize ε f) ≤ cosSq ε * d + δ * d := by
  have h1 := tendsto_log_error
  obtain ⟨D, hD⟩ := eventually_atTop.1 (h1.eventually (gt_mem_nhds (show (0 : ℝ) < δ / 2 by positivity)))
  refine ⟨D, fun d hd hd1 ε h0 h2 C hC => ?_⟩
  obtain ⟨a1, a2, a3, a4⟩ := size_chain hd1 h0 h2 hC
  have h3 := abs_logb_sub_le h0 h2 d (a1.trans (a2.trans a3)) a4
  have ht0 := cosSq_pos h0 h2
  have ht1 := cosSq_le_one ε
  have hdr : (1 : ℝ) ≤ d := by exact_mod_cast hd1
  have h4 : 0 ≤ Real.logb 2 (1 + cosSq ε * d) := Real.logb_nonneg (by norm_num) (by nlinarith)
  have h5 : Real.logb 2 (1 + cosSq ε * d) ≤ Real.logb 2 (1 + d) :=
    Real.logb_le_logb_of_le (by norm_num) (by positivity) (by nlinarith)
  have h6 : 7 + 1 / 2 * Real.logb 2 (1 + (d : ℝ)) ≤ δ * d := by
    have h7 := (hD d hd).le
    rw [div_le_iff₀ (by positivity)] at h7
    nlinarith
  have h7 : |Real.logb 2 (worstTreeSize C ε) / d - cosSq ε| ≤ δ := by
    have e : Real.logb 2 (worstTreeSize C ε) / d - cosSq ε = (Real.logb 2 (worstTreeSize C ε) - cosSq ε * d) / d := by
      field_simp
    rw [e, abs_div, abs_of_pos (show (0 : ℝ) < d by linarith), div_le_iff₀ (by linarith)]
    rw [abs_le] at h3 ⊢
    constructor <;> linarith [h3.1, h3.2]
  refine ⟨h7, fun f hf => ?_⟩
  have h8 : Real.logb 2 (treeSize ε f) ≤ Real.logb 2 (worstTreeSize C ε) := by
    refine Real.logb_le_logb_of_le (by norm_num) ?_ (by exact_mod_cast le_worstTreeSize ε hf)
    exact_mod_cast one_le_treeSize h0 f
  linarith [(abs_le.1 h3).2]

/-- **The vote at a fixed error.** For every fixed `0 < ε < 1/2` there are constants `0 < a ≤ A`, depending only on `ε`,
such that `a * 2^(t d) / √d ≤ T_ε(V_d) ≤ A * 2^(t d) / √d` for all `d ≥ 1`, with `t = cos²(π ε)`. -/
theorem vote_size_fixed_error (ε : ℝ) (h0 : 0 < ε) (h1 : ε < 1 / 2) :
    ∃ a A : ℝ, 0 < a ∧ a ≤ A ∧ ∀ d : ℕ, 1 ≤ d →
      a * ((2 : ℝ) ^ (cosSq ε * d) / √d) ≤ (treeSize ε (vote d d) : ℝ) ∧
      (treeSize ε (vote d d) : ℝ) ≤ A * ((2 : ℝ) ^ (cosSq ε * d) / √d) := by
  have ht0 := cosSq_pos h0.le h1
  have ht1 := cosSq_le_one ε
  have hs0 : 0 < √(cosSq ε) := Real.sqrt_pos.2 ht0
  have hs1 : √(cosSq ε) ≤ 1 := Real.sqrt_le_one.2 ht1
  refine ⟨1 / 256, 24 / √(cosSq ε), by norm_num, ?_, fun d hd => ?_⟩
  · rw [le_div_iff₀ hs0]; linarith
  obtain ⟨h2, h3, h4, h5⟩ := size_chain hd h0.le h1 (C := {f | IsHalfspace f}) (Or.inl rfl)
  have hdr : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : 0 < √(d : ℝ) := Real.sqrt_pos.2 (by linarith)
  have hp : (0 : ℝ) < 2 ^ (cosSq ε * d) := by positivity
  have ha : 0 < √(1 + cosSq ε * d) := Real.sqrt_pos.2 (by positivity)
  constructor
  · refine le_trans ?_ (h2.trans h3)
    have h6 : √(1 + cosSq ε * d) ≤ 2 * √(d : ℝ) := by
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      rw [mul_pow, Real.sq_sqrt (by linarith)]; nlinarith
    rw [sizeScale]
    have h7 : (2 : ℝ) ^ (cosSq ε * d) / (2 * √(d : ℝ)) ≤ 2 ^ (cosSq ε * d) / √(1 + cosSq ε * d) :=
      div_le_div_of_nonneg_left hp.le ha h6
    have h8 : (2 : ℝ) ^ (cosSq ε * d) / (2 * √(d : ℝ)) = 1 / 2 * (2 ^ (cosSq ε * d) / √(d : ℝ)) := by
      field_simp
    linarith
  · refine (h4.trans h5).trans ?_
    have h6 : √(cosSq ε) * √(d : ℝ) ≤ √(1 + cosSq ε * d) := by
      rw [← Real.sqrt_mul ht0.le]; exact Real.sqrt_le_sqrt (by linarith)
    rw [sizeScale, div_mul_div_comm, ← mul_div_assoc]
    exact div_le_div_of_nonneg_left (by positivity) (mul_pos hs0 hd0) h6

/-- The bounded ratio and the two-sided bounds of the main result. -/
theorem halfspace_size_bounds {d : ℕ} (hd : 1 ≤ d) {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε < 1 / 2) :
    (∀ f : (Fin d → Bool) → Bool, IsHalfspace f → (treeSize ε f : ℝ) ≤ 3072 * (treeSize ε (vote d d) : ℝ)) ∧
      1 / 128 * sizeScale d ε ≤ (treeSize ε (vote d d) : ℝ) ∧ (treeSize ε (vote d d) : ℝ) ≤ 24 * sizeScale d ε ∧
      1 / 128 * sizeScale d ε ≤ (worstTreeSize {f : (Fin d → Bool) → Bool | IsHalfspace f} ε : ℝ) ∧
      (worstTreeSize {f : (Fin d → Bool) → Bool | IsHalfspace f} ε : ℝ) ≤ 24 * sizeScale d ε := by
  obtain ⟨h2, h3, h4, h5⟩ := size_chain hd h0 h1 (C := {f | IsHalfspace f}) (Or.inl rfl)
  refine ⟨fun f hf => ?_, h2.trans h3, h4.trans h5, h2.trans (h3.trans h4), h5⟩
  have h6 : (treeSize ε f : ℝ) ≤ worstTreeSize {f : (Fin d → Bool) → Bool | IsHalfspace f} ε := by
    exact_mod_cast le_worstTreeSize ε (show f ∈ {f : (Fin d → Bool) → Bool | IsHalfspace f} from hf)
  linarith

end VoteTrees
