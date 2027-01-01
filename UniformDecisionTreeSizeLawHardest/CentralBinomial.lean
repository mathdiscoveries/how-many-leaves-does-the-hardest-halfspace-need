/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import UniformDecisionTreeSizeLawHardest.DepthLaw
public import Mathlib.Analysis.Real.Pi.Wallis
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Central binomial estimates

Bounds that replace the estimates (7) of the written proof, and its recurrence (8). The bounds for
`u_i = binom(2i, i) / 4^i` come from Wallis' product and from the monotone sequences
`u_i^2 (i + 1/4)`, `u_i^2 (i + 1/4) (1 + 1/i^2)` and `u_i^2 (i + 1)`. The theorems
`centralProb_succ` to `centralProb_bounds` were first written for the author's formalization
`PureNoiseDecidesMonotoneRegressionTreeBeats`.
-/

@[expose] public section

noncomputable section

namespace VoteTrees

open Finset Filter Topology

theorem centralProb_pos (i : ℕ) : 0 < centralProb i :=
  div_pos (by exact_mod_cast i.centralBinom_pos) (by positivity)

theorem centralProb_zero : centralProb 0 = 1 := by simp [centralProb]

theorem centralBinom_eq (i : ℕ) : (i.centralBinom : ℝ) = 4 ^ i * centralProb i := by
  unfold centralProb; field_simp

theorem centralProb_succ (i : ℕ) : centralProb (i + 1) = centralProb i * ((2 * i + 1) / (2 * i + 2)) := by
  have h : ((i : ℝ) + 1) * (i + 1).centralBinom = 2 * (2 * i + 1) * i.centralBinom := by
    exact_mod_cast i.succ_mul_centralBinom_succ
  have h1 : (0 : ℝ) < (i : ℝ) + 1 := by positivity
  have h2 : ((i + 1).centralBinom : ℝ) = 2 * (2 * i + 1) * i.centralBinom / (i + 1) := by
    rw [eq_div_iff h1.ne']; linarith
  unfold centralProb
  rw [h2, pow_succ]
  field_simp
  ring

theorem centralProb_sq_mul (i : ℕ) : centralProb i ^ 2 * (2 * i + 1) * Real.Wallis.W i = 1 := by
  induction i with
  | zero => simp [centralProb, Real.Wallis.W]
  | succ i ih =>
    refine Eq.trans ?_ ih
    rw [centralProb_succ, Real.Wallis.W_succ]
    push_cast
    field_simp
    ring

theorem tendsto_centralProb_sq :
    Tendsto (fun i : ℕ => centralProb i ^ 2 * (i + 1 / 4)) atTop (𝓝 (1 / Real.pi)) := by
  have h1 := Real.Wallis.tendsto_W_nhds_pi_div_two.inv₀ (by positivity)
  have h2 : Tendsto (fun i : ℕ => ((i : ℝ) + 1 / 4) / (2 * i + 1)) atTop (𝓝 (1 / 2)) := by
    have h3 : Tendsto (fun i : ℕ => 1 / 2 - 1 / 8 / ((i : ℝ) + 1 / 2)) atTop (𝓝 (1 / 2 - 0)) :=
      (Tendsto.div_atTop tendsto_const_nhds
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).const_sub _
    rw [sub_zero] at h3
    refine h3.congr fun i => ?_
    have : (0 : ℝ) < (i : ℝ) + 1 / 2 := by positivity
    have h4 : (0 : ℝ) < 2 * i + 1 := by positivity
    field_simp
    ring
  have h3 := h1.mul h2
  have h4 : (Real.pi / 2)⁻¹ * (1 / 2) = 1 / Real.pi := by
    have := Real.pi_ne_zero
    field_simp
  rw [h4] at h3
  refine h3.congr fun i => ?_
  have h5 := centralProb_sq_mul i
  have h6 := Real.Wallis.W_pos i
  have h7 : (Real.Wallis.W i)⁻¹ = centralProb i ^ 2 * (2 * i + 1) := by
    rw [inv_eq_iff_eq_inv, eq_comm, inv_eq_of_mul_eq_one_right h5]
  rw [h7]
  have h4 : (0 : ℝ) < 2 * i + 1 := by positivity
  field_simp

/-- The two monotone sequences. -/
theorem centralProb_steps {i : ℕ} (hi : 1 ≤ i) :
    centralProb i ^ 2 * (i + 1 / 4) ≤ centralProb (i + 1) ^ 2 * ((i + 1 : ℕ) + 1 / 4) ∧
      centralProb (i + 1) ^ 2 * ((i + 1 : ℕ) + 1 / 4) * (1 + 1 / ((i + 1 : ℕ) : ℝ) ^ 2) ≤
        centralProb i ^ 2 * (i + 1 / 4) * (1 + 1 / (i : ℝ) ^ 2) := by
  have hi1 : (1 : ℝ) ≤ i := by exact_mod_cast hi
  have hi0 : (0 : ℝ) < i := by linarith
  have hw : 0 < centralProb i ^ 2 := pow_pos (centralProb_pos i) 2
  rw [centralProb_succ, mul_pow]
  push_cast
  constructor
  · rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hw.le
    rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    nlinarith
  · rw [mul_assoc, mul_assoc, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hw.le
    have e1 : ((2 * (i : ℝ) + 1) / (2 * i + 2)) ^ 2 * ((i + 1 + 1 / 4) * (1 + 1 / (i + 1) ^ 2)) =
        (2 * i + 1) ^ 2 * (i + 5 / 4) * ((i + 1) ^ 2 + 1) / (4 * (i + 1) ^ 4) := by
      field_simp; ring
    have e2 : ((i : ℝ) + 1 / 4) * (1 + 1 / (i : ℝ) ^ 2) = (i + 1 / 4) * (i ^ 2 + 1) / i ^ 2 := by
      field_simp
    rw [e1, e2, div_le_div_iff₀ (by positivity) (by positivity)]
    obtain ⟨u, hu⟩ : ∃ u : ℝ, (i : ℝ) = u + 1 := ⟨i - 1, by ring⟩
    have hu0 : 0 ≤ u := by linarith
    rw [hu]
    have : 0 ≤ (u + 1 + 1 / 4) * ((u + 1) ^ 2 + 1) * (4 * (u + 1 + 1) ^ 4) -
      (2 * (u + 1) + 1) ^ 2 * (u + 1 + 5 / 4) * ((u + 1 + 1) ^ 2 + 1) * (u + 1) ^ 2 := by
      ring_nf
      positivity
    linarith

theorem centralProb_bounds {i : ℕ} (hi : 1 ≤ i) :
    centralProb i ^ 2 * (i + 1 / 4) ≤ 1 / Real.pi ∧
      1 / Real.pi ≤ centralProb i ^ 2 * (i + 1 / 4) * (1 + 1 / (i : ℝ) ^ 2) := by
  constructor
  · refine ge_of_tendsto tendsto_centralProb_sq ?_
    filter_upwards [eventually_ge_atTop i] with j hj
    induction j, hj using Nat.le_induction with
    | base => exact le_rfl
    | succ j hj ih => exact ih.trans (centralProb_steps (hi.trans hj)).1
  · have h1 : Tendsto (fun j : ℕ => centralProb j ^ 2 * (j + 1 / 4) * (1 + 1 / (j : ℝ) ^ 2)) atTop
        (𝓝 (1 / Real.pi * (1 + 0))) := by
      refine tendsto_centralProb_sq.mul (tendsto_const_nhds.add ?_)
      exact Tendsto.div_atTop tendsto_const_nhds
        ((tendsto_pow_atTop two_ne_zero).comp tendsto_natCast_atTop_atTop)
    rw [add_zero, mul_one] at h1
    refine le_of_tendsto h1 ?_
    filter_upwards [eventually_ge_atTop i] with j hj
    induction j, hj using Nat.le_induction with
    | base => exact le_rfl
    | succ j hj ih => exact (centralProb_steps (hi.trans hj)).2.trans ih

/-- `u_i` is between absolute multiples of `1 / √(1 + i)`, in squares. -/
theorem centralProb_sq_bounds (i : ℕ) :
    1 / Real.pi ≤ centralProb i ^ 2 * (i + 1) ∧ centralProb i ^ 2 * (i + 1) ≤ 1 := by
  constructor
  · have h1 := centralProb_sq_mul i
    have h2 := Real.Wallis.W_le i
    have h3 : 0 < centralProb i ^ 2 := pow_pos (centralProb_pos i) 2
    rw [div_le_iff₀ Real.pi_pos]
    have h4 : centralProb i ^ 2 * (2 * i + 1) * Real.Wallis.W i ≤ centralProb i ^ 2 * (2 * i + 1) * (Real.pi / 2) :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    have h5 := mul_pos h3 Real.pi_pos
    linarith
  · induction i with
    | zero => simp [centralProb]
    | succ i ih =>
      refine le_trans ?_ ih
      rw [centralProb_succ, mul_pow, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      push_cast
      have : (0 : ℝ) ≤ i := by positivity
      nlinarith [mul_nonneg this this]

theorem centralProb_le_one (i : ℕ) : centralProb i ≤ 1 := by
  have h1 := (centralProb_sq_bounds i).2
  have h2 : centralProb i ^ 2 ≤ centralProb i ^ 2 * (i + 1) :=
    le_mul_of_one_le_right (by positivity) (by have : (0 : ℝ) ≤ i := by positivity
                                               linarith)
  exact (sq_le_one_iff₀ (centralProb_pos i).le).1 (h2.trans h1)

theorem centralProb_anti : Antitone centralProb := by
  refine antitone_nat_of_succ_le fun i => ?_
  rw [centralProb_succ]
  refine mul_le_of_le_one_right (centralProb_pos i).le ?_
  rw [div_le_one (by positivity)]; linarith

theorem tendsto_centralProb : Tendsto centralProb atTop (𝓝 0) := by
  have h1 : Tendsto (fun i : ℕ => centralProb i ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero (fun i => by positivity) (fun i => ?_) (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    rw [le_div_iff₀ (by positivity)]; exact (centralProb_sq_bounds i).2
  have h2 := h1.sqrt
  rw [Real.sqrt_zero] at h2
  exact h2.congr fun i => Real.sqrt_sq (centralProb_pos i).le

theorem centralBinom_mono : Monotone Nat.centralBinom := by
  refine monotone_nat_of_le_succ fun i => ?_
  have h := i.succ_mul_centralBinom_succ
  have h1 := i.centralBinom_pos
  by_contra h2
  rw [not_le] at h2
  have h3 : (i + 1) * (i + 1).centralBinom < (i + 1) * i.centralBinom := Nat.mul_lt_mul_of_pos_left h2 (by omega)
  nlinarith

/-- Consecutive central binomial coefficients have a ratio between `2` and `4`. -/
theorem centralBinom_succ_bounds (i : ℕ) :
    2 * i.centralBinom ≤ (i + 1).centralBinom ∧ (i + 1).centralBinom ≤ 4 * i.centralBinom := by
  have h := i.succ_mul_centralBinom_succ
  constructor
  · by_contra h2
    rw [not_le] at h2
    have h3 : (i + 1) * (i + 1).centralBinom < (i + 1) * (2 * i.centralBinom) :=
      Nat.mul_lt_mul_of_pos_left h2 (by omega)
    nlinarith [i.centralBinom_pos]
  · by_contra h2
    rw [not_le] at h2
    have h3 : (i + 1) * (4 * i.centralBinom) < (i + 1) * (i + 1).centralBinom :=
      Nat.mul_lt_mul_of_pos_left h2 (by omega)
    nlinarith [i.centralBinom_pos]

/-! ## The recurrence of the sums `C_m(i)` -/

theorem arcMass_succ (m i : ℕ) : arcMass m (i + 1) = arcMass m i + centralProb i * centralProb (m - i) := by
  rw [arcMass, sum_range_succ]; rfl

theorem arcMass_zero (m : ℕ) : arcMass m 0 = 0 := by simp [arcMass]

theorem arcMass_mono (m : ℕ) : Monotone (arcMass m) :=
  monotone_nat_of_le_succ fun i => by
    rw [arcMass_succ]; exact le_add_of_nonneg_right (mul_pos (centralProb_pos _) (centralProb_pos _)).le

theorem arcMass_eq (m p : ℕ) (hp : p ≤ m + 1) :
    arcMass m p = (∑ i ∈ range p, i.centralBinom * (m - i).centralBinom : ℕ) / 4 ^ m := by
  rw [arcMass]; push_cast; rw [sum_div]
  refine sum_congr rfl fun i hi => ?_
  have := mem_range.1 hi
  rw [centralProb, centralProb, div_mul_div_comm, ← pow_add]
  congr 2; omega

/-- All levels together: the full tree is exact. -/
theorem arcMass_top (m : ℕ) : arcMass m (m + 1) = 1 := by
  have h1 := loss_full_vote_odd (m := m) (p := m + 1) (r := 2 * m + 1) le_rfl (by omega) (by omega)
  rw [Shape.loss_full, zero_add] at h1
  rw [arcMass_eq m _ le_rfl, h1]; push_cast; exact div_self (by positivity)

theorem arcMass_symm {m i : ℕ} (hi : i ≤ m + 1) : arcMass m (m + 1 - i) = 1 - arcMass m i := by
  induction i with
  | zero => rw [Nat.sub_zero, arcMass_top, arcMass_zero, sub_zero]
  | succ i ih =>
    have h1 := ih (by omega)
    rw [show m + 1 - i = m + 1 - (i + 1) + 1 by omega, arcMass_succ] at h1
    rw [arcMass_succ, show m - i = m + 1 - (i + 1) by omega]
    rw [show m - (m + 1 - (i + 1)) = i by omega] at h1
    linarith

/-- The recurrence (8) of the written proof. -/
theorem arcMass_sub {r i : ℕ} (hi : i ≤ r + 1) :
    arcMass r i - arcMass (r + 1) i = i * centralProb i * centralProb (r + 1 - i) / (r + 1) := by
  induction i with
  | zero => simp [arcMass_zero]
  | succ i ih =>
    have h1 := ih (by omega)
    obtain ⟨k, rfl⟩ : ∃ k, r = i + k := ⟨r - i, by omega⟩
    rw [arcMass_succ, arcMass_succ, show i + k - i = k by omega, show i + k + 1 - i = k + 1 by omega,
      show i + k + 1 - (i + 1) = k by omega]
    rw [show i + k + 1 - i = k + 1 by omega] at h1
    rw [centralProb_succ k] at h1 ⊢
    rw [centralProb_succ i]
    have h2 : arcMass (i + k) i = arcMass (i + k + 1) i +
        i * centralProb i * (centralProb k * ((2 * k + 1) / (2 * k + 2))) / ((i + k : ℕ) + 1) := by linarith
    rw [h2]
    push_cast
    field_simp
    ring

theorem tendsto_arcMass (i : ℕ) : Tendsto (fun r => arcMass r i) atTop (𝓝 0) := by
  have h1 : Tendsto (fun r => ∑ j ∈ range i, centralProb j * centralProb (r - j)) atTop
      (𝓝 (∑ j ∈ range i, centralProb j * 0)) :=
    tendsto_finset_sum _ fun j _ => (tendsto_centralProb.comp (tendsto_sub_atTop_nat j)).const_mul _
  simpa [arcMass] using h1

end VoteTrees
