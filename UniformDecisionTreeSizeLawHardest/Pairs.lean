/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import UniformDecisionTreeSizeLawHardest.LeadingFactor
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The votes with and without the last bit

The second part of Section 13 of the written proof. For `ε ≥ 0` an ignored last bit does not change the sizes of an ordered
monotone target. At a fixed error `ε` with `0 < ε < 1/2` the size of the vote of `d` bits divided by its leading term tends to
one as `d` grows, and the functional equation turns the leading terms of consecutive odd dimensions into values of `F` at
arguments that differ by `t`.
-/

@[expose] public section

noncomputable section

namespace VoteTrees

open Finset Filter Topology

variable {n : ℕ}

theorem Shape.depth_inf_full (S : Shape) (n : ℕ) : (S.inf (full n)).depth ≤ n :=
  (inf_le_right _ _).depth_le.trans (depth_full n).le

/-- An ignored last bit does not change the randomized size. -/
theorem randSize_ext {ε : ℝ} (h0 : 0 ≤ ε) {f : (Fin n → Bool) → Bool} (hf : IsOrderedMonotone f) :
    randSize ε (ext f) = randSize ε f := by
  refine le_antisymm ?_ ?_
  · obtain ⟨κ, -, A, B, hAB, hB, -, -, β, b0, b1, h1, -, h2⟩ := exists_randSize_eq h0 hf.isAdmissible
    simp only [recode_one] at h1
    rw [h2]
    refine randSize_le_shapes h0 (ext f) 1 (fun _ => false) (hAB.depth_le.trans (hB.trans n.le_succ)) (hB.trans n.le_succ)
      b0 b1 ?_
    simp only [recode_one, Shape.loss_ext]
    rw [pow_succ]; push_cast; linarith
  · obtain ⟨κ, -, A, B, hAB, hB, -, -, β, b0, b1, h1, -, h2⟩ := exists_randSize_eq h0 hf.ext.isAdmissible
    simp only [recode_one, Shape.loss_ext] at h1
    rw [h2]
    refine (randSize_le_shapes h0 f 1 (fun _ => false) (A := A.inf (Shape.full n)) (B := B.inf (Shape.full n))
      (A.depth_inf_full n) (B.depth_inf_full n) b0 b1 ?_).trans ?_
    · simp only [recode_one, Shape.loss_inf_full]
      rw [pow_succ] at h1; push_cast at h1; linarith
    · have h3 : ((A.inf (Shape.full n)).nodes : ℝ) ≤ A.nodes := by exact_mod_cast (Shape.inf_le_left A _).nodes_le
      have h4 : ((B.inf (Shape.full n)).nodes : ℝ) ≤ B.nodes := by exact_mod_cast (Shape.inf_le_left B _).nodes_le
      have h5 := mul_le_mul_of_nonneg_left h3 (sub_nonneg.2 b1)
      have h6 := mul_le_mul_of_nonneg_left h4 b0
      linarith

/-- An ignored last bit does not change the deterministic size. -/
theorem treeSize_ext {ε : ℝ} (h0 : 0 ≤ ε) {f : (Fin n → Bool) → Bool} (hf : IsOrderedMonotone f) :
    treeSize ε (ext f) = treeSize ε f := by
  refine le_antisymm ?_ ?_
  · obtain ⟨S, s1, s2, s3⟩ := exists_treeSize_shape h0 hf.isAdmissible
    simp only [recode_one] at s2
    rw [s3]
    refine treeSize_le_shape (ext f) 1 (fun _ => false) (s1.trans n.le_succ) ?_
    simp only [recode_one, Shape.loss_ext]
    rw [pow_succ]; push_cast; linarith
  · obtain ⟨S, s1, s2, s3⟩ := exists_treeSize_shape h0 hf.ext.isAdmissible
    simp only [recode_one, Shape.loss_ext] at s2
    rw [s3]
    refine (treeSize_le_shape f 1 (fun _ => false) (S.depth_inf_full n) ?_).trans
      (Nat.succ_le_succ (Shape.inf_le_left S (Shape.full n)).nodes_le)
    simp only [recode_one, Shape.loss_inf_full]
    rw [pow_succ] at s2; push_cast at s2; linarith

/-- What the two sizes have in common. -/
structure VoteSizeFacts (ε : ℝ) (s : ℕ → ℝ) : Prop where
  /-- Every size is at least one. -/
  one_le : ∀ d, 1 ≤ s d
  /-- The leading term. -/
  lead : Tendsto (fun d => s d / leadUnit d ε - leadF (phase d ε)) atTop (𝓝 0)
  /-- The logarithm. -/
  log : ∀ d, 1 ≤ d → |Real.logb 2 (s d) - cosSq ε * d| ≤ 7 + 1 / 2 * Real.logb 2 (1 + (d : ℝ))

theorem abs_logb_le {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε < 1 / 2) {d : ℕ} {L : ℝ} (h2 : 1 / 128 * sizeScale d ε ≤ L)
    (h3 : L ≤ 24 * sizeScale d ε) : |Real.logb 2 L - cosSq ε * d| ≤ 7 + 1 / 2 * Real.logb 2 (1 + (d : ℝ)) := by
  have h4 := abs_logb_sub_le h0 h1 d h2 h3
  have ht0 := cosSq_pos h0 h1
  have ht1 := cosSq_le_one ε
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have h5 : 0 ≤ Real.logb 2 (1 + cosSq ε * d) := Real.logb_nonneg (by norm_num) (by nlinarith)
  have h6 : Real.logb 2 (1 + cosSq ε * d) ≤ Real.logb 2 (1 + d) :=
    Real.logb_le_logb_of_le (by norm_num) (by positivity) (by nlinarith)
  rw [abs_le] at h4 ⊢
  constructor <;> linarith [h4.1, h4.2]

/-- Both sizes in the statement have these properties, and the ignored bit can be dropped. -/
theorem IsVoteSize.facts {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1 / 2) {S : ℕ → ℕ → ℝ} (hS : IsVoteSize ε S) :
    VoteSizeFacts ε (fun d => S d d) ∧ ∀ d, S (d + 1) d = S d d := by
  have hv : ∀ d, IsOrderedMonotone (vote d d) := fun d => isOrderedMonotone_threshold _ _ _
  have hR := fun {δ : ℝ} => tendsto_of_near h0 le_rfl h1 (X := fun p => randSize p.2 (vote p.1 p.1)) (P := fun _ => True)
    (Eventually.of_forall fun p _ => ⟨le_rfl, by linarith [Nat.cast_nonneg (α := ℝ) p.1]⟩) (δ := δ)
  have hT := fun {δ : ℝ} => tendsto_of_near h0 le_rfl h1 (X := fun p => (treeSize p.2 (vote p.1 p.1) : ℝ))
    (P := fun _ => True) (by
      filter_upwards [eventually_range ε ε, tendsto_fst.eventually (eventually_ge_atTop 1)] with p hp hd _
      have h0 := h0.le.trans hp.1
      refine ⟨randSize_le_treeSize h0 _, ceil_bound (by linarith [one_le_randSize h0 (vote p.1 p.1)]) hd ?_⟩
      exact rounding_bound hd h0 (hp.2.trans_lt h1) _ ⟨1, _, isAdmissible_threshold _ _ _⟩) (δ := δ)
  have conv : ∀ X : ℕ × ℝ → ℝ, (∀ {δ : ℝ}, 0 < δ → ∀ᶠ p in unifErr ε ε, True →
      |X p / leadUnit p.1 p.2 - leadF (phase p.1 p.2)| ≤ δ) →
      Tendsto (fun d => X (d, ε) / leadUnit d ε - leadF (phase d ε)) atTop (𝓝 0) := by
    intro X hX
    rw [Metric.tendsto_atTop]
    intro δ hδ
    obtain ⟨D, hD⟩ := unifErr_iff.1 (hX (half_pos hδ))
    exact ⟨D, fun d hd => by
      rw [Real.dist_eq, sub_zero]; exact (hD d hd ε ⟨le_rfl, le_rfl⟩ trivial).trans_lt (half_lt_self hδ)⟩
  rcases hS with rfl | rfl
  · refine ⟨⟨fun d => Nat.one_le_cast.2 (one_le_treeSize h0.le (vote d d)), conv _ hT, fun d hd => ?_⟩, fun d => ?_⟩
    · obtain ⟨a1, a2, a3, a4⟩ := size_chain hd h0.le h1 (C := {f | IsHalfspace f}) (Or.inl rfl)
      exact abs_logb_le h0.le h1 (a1.trans a2) (a3.trans a4)
    · simp only
      rw [vote_ext le_rfl, treeSize_ext h0.le (hv d)]
  · refine ⟨⟨fun d => one_le_randSize h0.le _, conv _ hR, fun d hd => ?_⟩, fun d => ?_⟩
    · obtain ⟨a1, a2, a3, a4⟩ := size_chain hd h0.le h1 (C := {f | IsHalfspace f}) (Or.inl rfl)
      exact abs_logb_le h0.le h1 a1 (a2.trans (a3.trans a4))
    · simp only
      rw [vote_ext le_rfl, randSize_ext h0.le (hv d)]

section Fixed

variable {ε : ℝ} {s : ℕ → ℝ}

/-- The argument `m t + 1/4 + t/2` of `F` in the leading term. -/
def shiftArg (ε : ℝ) (m : ℕ) : ℝ := m * cosSq ε + 1 / 4 + cosSq ε / 2

/-- The leading term without the fractional part. -/
theorem lead_term (h0 : 0 ≤ ε) (h1 : ε < 1 / 2) (d : ℕ) :
    leadUnit d ε * leadF (phase d ε) =
      centralProb (baseLevel d ε) * leadF (shiftArg ε (d / 2)) / parityFactor d := by
  rw [leadUnit, div_mul_eq_mul_div, centralBinom_mul_leadF, phase_eq h0 h1, shiftArg]
  congr 3; ring

theorem exists_leadF_ge : ∃ c : ℝ, 0 < c ∧ ∀ z ∈ Set.Icc (1 / 4 : ℝ) (7 / 4), c ≤ leadF z := by
  obtain ⟨x, -, hx⟩ := isCompact_Icc.exists_isMinOn (s := Set.Icc (1 / 4 : ℝ) (7 / 4)) ⟨1, by norm_num, by norm_num⟩
    continuous_leadF.continuousOn
  exact ⟨leadF x, leadF_pos x, fun z hz => hx hz⟩

/-- The size divided by its leading term tends to one. -/
theorem VoteSizeFacts.ratio (hs : VoteSizeFacts ε s) (h0 : 0 ≤ ε) (h1 : ε < 1 / 2) :
    Tendsto (fun d => s d / (leadUnit d ε * leadF (phase d ε))) atTop (𝓝 1) := by
  obtain ⟨c, c0, hc⟩ := exists_leadF_ge
  have h2 : Tendsto (fun d => (s d / leadUnit d ε - leadF (phase d ε)) / leadF (phase d ε)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun d => |s d / leadUnit d ε - leadF (phase d ε)| / c) (fun d => ?_)
      (by simpa using hs.lead.abs.div_const c)
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (leadF_pos _)]
    exact div_le_div_of_nonneg_left (abs_nonneg _) c0 (hc _ (phase_bounds h0 h1 d))
  have h3 := h2.add_const 1
  rw [zero_add] at h3
  refine h3.congr fun d => ?_
  have a1 := (leadF_pos (phase d ε)).ne'
  have a2 := (leadUnit_pos d ε).ne'
  field_simp; ring

/-- The size for `2m + 1` bits divided by the size for `2m` bits tends to two. -/
theorem VoteSizeFacts.odd_even (hs : VoteSizeFacts ε s) (h0 : 0 ≤ ε) (h1 : ε < 1 / 2) :
    Tendsto (fun m : ℕ => s (2 * m + 1) / s (2 * m)) atTop (𝓝 2) := by
  have hr := hs.ratio h0 h1
  have t1 : Tendsto (fun m : ℕ => 2 * m) atTop atTop := tendsto_id.const_mul_atTop' (by norm_num)
  have t2 : Tendsto (fun m : ℕ => 2 * m + 1) atTop atTop := (tendsto_add_atTop_nat 1).comp t1
  have h2 := ((hr.comp t2).div (hr.comp t1) one_ne_zero).const_mul 2
  rw [div_one, mul_one] at h2
  refine h2.congr fun m => ?_
  simp only [Function.comp, Pi.div_apply]
  have e1 : (2 * m + 1) / 2 = 2 * m / 2 := by omega
  have e2 : baseLevel (2 * m + 1) ε = baseLevel (2 * m) ε := by rw [baseLevel, baseLevel, e1]
  have e3 : phase (2 * m + 1) ε = phase (2 * m) ε := by rw [phase, phase, e1]
  have e4 : leadUnit (2 * m + 1) ε = 2 * leadUnit (2 * m) ε := by
    rw [leadUnit, leadUnit, e2, parityFactor, parityFactor, ite_eq_left ⟨m, rfl⟩, ite_eq_right (by simp)]; ring
  rw [e3, e4]
  have a1 := (leadF_pos (phase (2 * m) ε)).ne'
  have a2 := (leadUnit_pos (2 * m) ε).ne'
  have a3 : s (2 * m) ≠ 0 := by linarith [hs.one_le (2 * m)]
  field_simp

/-- The growth of the size. -/
theorem VoteSizeFacts.log_limit (hs : VoteSizeFacts ε s) :
    Tendsto (fun h : ℕ => Real.log (s (2 * h + 1)) / h) atTop (𝓝 (2 * cosSq ε * Real.log 2)) := by
  have t2 : Tendsto (fun m : ℕ => 2 * m + 1) atTop atTop :=
    (tendsto_add_atTop_nat 1).comp (tendsto_id.const_mul_atTop' (by norm_num))
  have hinv : Tendsto (fun h : ℕ => 1 / (h : ℝ)) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  -- the error term relative to the number of factors
  have h1 : Tendsto (fun h : ℕ => (7 + 1 / 2 * Real.logb 2 (1 + ((2 * h + 1 : ℕ) : ℝ))) / h) atTop (𝓝 0) := by
    have h2 := (tendsto_log_error.comp t2).mul ((hinv.const_mul 2).const_add 2)
    rw [mul_zero, add_zero, zero_mul] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with h hh
    have : (0 : ℝ) < h := by exact_mod_cast hh
    simp only [Function.comp]; push_cast; field_simp; ring
  have h3 : Tendsto (fun h : ℕ => Real.logb 2 (s (2 * h + 1)) / h) atTop (𝓝 (2 * cosSq ε)) := by
    have h4 : Tendsto (fun h : ℕ => (Real.logb 2 (s (2 * h + 1)) - cosSq ε * ((2 * h + 1 : ℕ) : ℝ)) / h) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun h => ?_) h1
      rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) h)]
      exact div_le_div_of_nonneg_right (hs.log _ (by omega)) (Nat.cast_nonneg _)
    have h5 := h4.add ((hinv.const_mul (cosSq ε)).const_add (2 * cosSq ε))
    rw [mul_zero, add_zero, zero_add] at h5
    refine h5.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with h hh
    have : (0 : ℝ) < h := by exact_mod_cast hh
    push_cast; field_simp; ring
  refine (h3.mul_const (Real.log 2)).congr fun h => ?_
  have : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  rw [Real.logb]; field_simp

/-- The averages of the logarithms of the ratios. -/
theorem VoteSizeFacts.average (hs : VoteSizeFacts ε s) (h0 : 0 ≤ ε) (h1 : ε < 1 / 2) :
    Tendsto (fun h : ℕ => (∑ m ∈ Finset.Icc 1 h, Real.log (s (2 * m - 1) / s (2 * m))) / h) atTop
      (𝓝 ((1 - 2 * cosSq ε) * Real.log 2)) := by
  have hpos : ∀ d, 0 < s d := fun d => by linarith [hs.one_le d]
  have h2 : Tendsto (fun m : ℕ => Real.log (s (2 * (m + 1) + 1) / s (2 * (m + 1)))) atTop (𝓝 (Real.log 2)) :=
    ((Real.continuousAt_log (by norm_num)).tendsto.comp (hs.odd_even h0 h1)).comp (tendsto_add_atTop_nat 1)
  have h3 := (h2.cesaro.sub hs.log_limit).add
    ((tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (Real.log (s 1)))
  rw [mul_zero, add_zero, show Real.log 2 - 2 * cosSq ε * Real.log 2 = (1 - 2 * cosSq ε) * Real.log 2 by ring] at h3
  refine h3.congr fun h => ?_
  have key : ∀ h : ℕ, ∑ m ∈ Finset.Icc 1 h, Real.log (s (2 * m - 1) / s (2 * m)) =
      ∑ m ∈ range h, Real.log (s (2 * (m + 1) + 1) / s (2 * (m + 1))) - Real.log (s (2 * h + 1)) + Real.log (s 1) := by
    intro h
    induction h with
    | zero => simp
    | succ h ih =>
      rw [Finset.sum_Icc_succ_top (by omega), ih, sum_range_succ, Real.log_div (hpos _).ne' (hpos _).ne',
        Real.log_div (hpos _).ne' (hpos _).ne', show 2 * (h + 1) - 1 = 2 * h + 1 by omega]
      ring
  rw [key]; ring

/-- The ratio is at least `2 / (1 + 3t)` up to a factor that tends to one. -/
theorem VoteSizeFacts.liminf (hs : VoteSizeFacts ε s) (h0 : 0 ≤ ε) (h1 : ε < 1 / 2) {b : ℝ}
    (hb : b < 2 / (1 + 3 * cosSq ε)) : ∀ᶠ m : ℕ in atTop, b < s (2 * m - 1) / s (2 * m) := by
  have ht0 := cosSq_pos h0 h1
  have ht1 := cosSq_le_one ε
  have hr := hs.ratio h0 h1
  have t1 : Tendsto (fun m : ℕ => 2 * m) atTop atTop := tendsto_id.const_mul_atTop' (by norm_num)
  have t2 : Tendsto (fun m : ℕ => 2 * m - 1) atTop atTop := (tendsto_sub_atTop_nat 1).comp t1
  have h2 := ((hr.comp t2).div (hr.comp t1) one_ne_zero).mul_const (2 / (1 + 3 * cosSq ε))
  rw [div_one, one_mul] at h2
  filter_upwards [h2.eventually (lt_mem_nhds hb), eventually_ge_atTop 1] with m hm hm1
  refine hm.trans_le ?_
  simp only [Function.comp, Pi.div_apply]
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have e1 : (2 * (k + 1) - 1) / 2 = k := by omega
  have e2 : 2 * (k + 1) / 2 = k + 1 := by omega
  have p1 : parityFactor (2 * (k + 1) - 1) = 1 := by rw [parityFactor, ite_eq_left ⟨k, by omega⟩]
  have p2 : parityFactor (2 * (k + 1)) = 2 := by rw [parityFactor, ite_eq_right (by simp)]
  rw [lead_term h0 h1, lead_term h0 h1, p1, p2, e1, e2, div_one]
  -- the two central coefficients
  have hu : centralProb (baseLevel (2 * (k + 1)) ε) ≤ centralProb (baseLevel (2 * (k + 1) - 1) ε) := by
    refine centralProb_anti ?_
    rw [baseLevel, baseLevel, e1, e2]
    exact Nat.floor_le_floor (mul_le_mul_of_nonneg_right (by push_cast; linarith) ht0.le)
  -- convexity
  have hF : leadF (shiftArg ε (k + 1)) ≤ (1 + 3 * cosSq ε) * leadF (shiftArg ε k) := by
    have h3 := convexOn_leadF.2 (Set.mem_univ (shiftArg ε k)) (Set.mem_univ (shiftArg ε k + 1))
      (sub_nonneg.2 ht1) ht0.le (by ring)
    rw [leadF_add_one] at h3
    simp only [smul_eq_mul] at h3
    have e : (1 - cosSq ε) * shiftArg ε k + cosSq ε * (shiftArg ε k + 1) = shiftArg ε (k + 1) := by
      rw [shiftArg, shiftArg]; push_cast; ring
    rw [e] at h3; linarith
  set u := centralProb (baseLevel (2 * (k + 1) - 1) ε)
  set u' := centralProb (baseLevel (2 * (k + 1)) ε)
  have hu0 : 0 < u := centralProb_pos _
  have hu0' : 0 < u' := centralProb_pos _
  have hF0 := leadF_pos (shiftArg ε k)
  have hF0' := leadF_pos (shiftArg ε (k + 1))
  have hs1 : 0 < s (2 * (k + 1) - 1) := by linarith [hs.one_le (2 * (k + 1) - 1)]
  have hs2 : 0 < s (2 * (k + 1)) := by linarith [hs.one_le (2 * (k + 1))]
  set f := leadF (shiftArg ε k)
  set f' := leadF (shiftArg ε (k + 1))
  have e : s (2 * (k + 1) - 1) / (u * f) / (s (2 * (k + 1)) / (u' * f' / 2)) * (2 / (1 + 3 * cosSq ε)) =
      s (2 * (k + 1) - 1) / s (2 * (k + 1)) * (u' * f' / (u * ((1 + 3 * cosSq ε) * f))) := by field_simp
  rw [e]
  refine mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).2 ?_)
  exact mul_le_mul hu hF hF0'.le hu0.le

end Fixed

/-- **The votes on `2m` bits, with and without the last bit.** Let `0 < ε < 1/2` be fixed and `t = cos²(π ε)`. Let `S d a`
be `T_ε(V_a)` for all `d`, `a`, or `R_ε(V_a)` for all `d`, `a`, on `d` bits.
1. The lower limit of `S(V_{2m-1}) / S(V_{2m})` on `2m` bits is at least `2 / (1 + 3t)`: every smaller number `b` is
   exceeded by the ratio for all large `m`.
2. The geometric mean of these ratios over `m = 1, ..., h` tends to `2^(1 - 2t)`.
3. If `t < 1/3`, the vote that ignores one bit is strictly harder for all sufficiently large `m`.
4. If `ε > 1/4`, it is strictly harder for infinitely many `m`. -/
theorem vote_pair_comparison (ε : ℝ) (h0 : 0 < ε) (h1 : ε < 1 / 2) (S : ℕ → ℕ → ℝ) (hS : IsVoteSize ε S) :
    (∀ b : ℝ, b < 2 / (1 + 3 * cosSq ε) → ∀ᶠ m : ℕ in atTop, b < S (2 * m) (2 * m - 1) / S (2 * m) (2 * m)) ∧
    Tendsto (fun h : ℕ => (∏ m ∈ Finset.Icc 1 h, S (2 * m) (2 * m - 1) / S (2 * m) (2 * m)) ^ (1 / (h : ℝ)))
      atTop (𝓝 ((2 : ℝ) ^ (1 - 2 * cosSq ε))) ∧
    (cosSq ε < 1 / 3 → ∀ᶠ m : ℕ in atTop, S (2 * m) (2 * m) < S (2 * m) (2 * m - 1)) ∧
    (1 / 4 < ε → ∃ᶠ m : ℕ in atTop, S (2 * m) (2 * m) < S (2 * m) (2 * m - 1)) := by
  obtain ⟨hs, hig⟩ := hS.facts h0 h1
  set s : ℕ → ℝ := fun d => S d d with hsdef
  have ht0 := cosSq_pos h0.le h1
  have hpos : ∀ d, 0 < s d := fun d => by linarith [hs.one_le d]
  have hrat : ∀ m : ℕ, 1 ≤ m → S (2 * m) (2 * m - 1) = s (2 * m - 1) := by
    intro m hm
    have := hig (2 * m - 1)
    rwa [show 2 * m - 1 + 1 = 2 * m by omega] at this
  have h2 : ∀ b : ℝ, b < 2 / (1 + 3 * cosSq ε) → ∀ᶠ m : ℕ in atTop, b < S (2 * m) (2 * m - 1) / S (2 * m) (2 * m) := by
    intro b hb
    filter_upwards [hs.liminf h0.le h1 hb, eventually_ge_atTop 1] with m hm hm1
    rw [hrat m hm1]; exact hm
  have havg := hs.average h0.le h1
  refine ⟨h2, ?_, fun ht => ?_, fun he => ?_⟩
  · have h3 := (Real.continuous_exp.tendsto _).comp havg
    rw [show Real.exp ((1 - 2 * cosSq ε) * Real.log 2) = 2 ^ (1 - 2 * cosSq ε) by
      rw [Real.rpow_def_of_pos (by norm_num), mul_comm]] at h3
    refine h3.congr fun h => ?_
    have e : ∏ m ∈ Finset.Icc 1 h, S (2 * m) (2 * m - 1) / S (2 * m) (2 * m) =
        ∏ m ∈ Finset.Icc 1 h, s (2 * m - 1) / s (2 * m) :=
      prod_congr rfl fun m hm => by rw [hrat m (Finset.mem_Icc.1 hm).1]
    have hp : ∀ m ∈ Finset.Icc 1 h, s (2 * m - 1) / s (2 * m) ≠ 0 := fun m _ => (div_pos (hpos _) (hpos _)).ne'
    rw [e, Real.rpow_def_of_pos (prod_pos fun m _ => div_pos (hpos _) (hpos _)), Real.log_prod hp]
    simp only [Function.comp]
    rw [mul_one_div]
  · filter_upwards [h2 1 (by rw [lt_div_iff₀ (by positivity)]; linarith)] with m hm
    rwa [lt_div_iff₀ (hpos (2 * m)), one_mul] at hm
  · by_contra hc
    rw [not_frequently] at hc
    obtain ⟨N, hN⟩ := eventually_atTop.1 hc
    have ht : cosSq ε < 1 / 2 := by
      have h3 := Real.cos_sq (Real.pi * ε)
      have h4 : Real.cos (2 * (Real.pi * ε)) < 0 :=
        Real.cos_neg_of_pi_div_two_lt_of_lt (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
      rw [cosSq, h3]; linarith
    set B := ∑ m ∈ Finset.Icc 1 N, |Real.log (s (2 * m - 1) / s (2 * m))| with hB
    have h5 : ∀ h, ∑ m ∈ Finset.Icc 1 h, Real.log (s (2 * m - 1) / s (2 * m)) ≤ B := by
      intro h
      have h6 : ∑ m ∈ Finset.Icc 1 h, Real.log (s (2 * m - 1) / s (2 * m)) ≤
          ∑ m ∈ Finset.Icc 1 h, if m ≤ N then |Real.log (s (2 * m - 1) / s (2 * m))| else 0 := by
        refine sum_le_sum fun m hm => ?_
        split_ifs with hmN
        · exact le_abs_self _
        · have h7 := hN m (by omega)
          rw [hrat m (Finset.mem_Icc.1 hm).1, not_lt] at h7
          exact Real.log_nonpos (div_pos (hpos _) (hpos _)).le ((div_le_one (hpos _)).2 h7)
      refine h6.trans ?_
      rw [← sum_filter]
      refine sum_le_sum_of_subset_of_nonneg (fun m hm => ?_) fun _ _ _ => abs_nonneg _
      rw [mem_filter, Finset.mem_Icc] at hm
      exact Finset.mem_Icc.2 ⟨hm.1.1, hm.2⟩
    have h6 : (1 - 2 * cosSq ε) * Real.log 2 ≤ 0 := by
      refine le_of_tendsto_of_tendsto' havg (g := fun h : ℕ => B * (1 / (h : ℝ))) ?_ fun h => ?_
      · simpa using (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul B
      · rw [mul_one_div]; exact div_le_div_of_nonneg_right (h5 h) (Nat.cast_nonneg _)
    have h7 : 0 < (1 - 2 * cosSq ε) * Real.log 2 := mul_pos (by linarith) (Real.log_pos (by norm_num))
    linarith

end VoteTrees
