/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import UniformDecisionTreeSizeLawHardest.LeadF
public import UniformDecisionTreeSizeLawHardest.SizeLaw
public import UniformDecisionTreeSizeLawHardest.Comparison
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The phase of the leading factor

The first part of Section 13 of the written proof. The sharp quantile estimate gives
`C_m(n) = A((n - 1/4)/(m + 1/2)) + O(m^(-2))`, and the distance from `t` to `(n - 1/4)/(m + 1/2)` is
exactly the phase divided by `m + 1/2`. This replaces the summation of the recurrence with the trapezoidal rule. All
limits are uniform for the errors in a compact interval inside `(0, 1/2)`.
-/

@[expose] public section

noncomputable section

namespace VoteTrees

open Finset Filter Topology

theorem hasDerivAt_arcA {v : ℝ} (h0 : 0 < v) (h1 : v < 1) :
    HasDerivAt arcA (1 / (Real.pi * √(v * (1 - v)))) v := by
  have hs : 0 < √v := Real.sqrt_pos.2 h0
  have hs1 : √v < 1 := by rw [Real.sqrt_lt' one_pos]; simpa using h1
  have hs2 : 0 < √(1 - v) := Real.sqrt_pos.2 (by linarith)
  have h2 := ((Real.hasDerivAt_arcsin (by linarith) hs1.ne).comp v (Real.hasDerivAt_sqrt h0.ne')).const_mul (2 / Real.pi)
  refine h2.congr_deriv ?_
  have := Real.pi_pos
  rw [Real.sq_sqrt h0.le, Real.sqrt_mul h0.le]
  field_simp

/-- The increase of `A`, bounded by its derivative. -/
theorem arcA_sub_bounds {v t : ℝ} (h0 : 0 < v) (hvt : v < t) (h1 : t < 1) :
    (t - v) / (Real.pi * √(t * (1 - v))) ≤ arcA t - arcA v ∧
      arcA t - arcA v ≤ (t - v) / (Real.pi * √(v * (1 - t))) := by
  obtain ⟨x, hx, h2⟩ := exists_hasDerivAt_eq_slope arcA (fun v => 1 / (Real.pi * √(v * (1 - v)))) hvt
    continuous_arcA.continuousOn fun x hx => hasDerivAt_arcA (h0.trans hx.1) (hx.2.trans h1)
  have h3 : arcA t - arcA v = (t - v) / (Real.pi * √(x * (1 - x))) := by
    have : t - v ≠ 0 := by linarith
    rw [eq_div_iff this] at h2
    rw [← h2]; ring
  have hp := Real.pi_pos
  have hx0 : 0 < x := h0.trans hx.1
  have hx1 : x < 1 := hx.2.trans h1
  have a1 : v * (1 - t) ≤ x * (1 - x) := by nlinarith [hx.1, hx.2]
  have a2 : x * (1 - x) ≤ t * (1 - v) := by nlinarith [hx.1, hx.2]
  have a3 : 0 < √(v * (1 - t)) := Real.sqrt_pos.2 (mul_pos h0 (by linarith))
  have a4 : 0 < √(x * (1 - x)) := Real.sqrt_pos.2 (mul_pos hx0 (by linarith))
  rw [h3]
  constructor
  · exact div_le_div_of_nonneg_left (by linarith) (by positivity)
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt a2) hp.le)
  · exact div_le_div_of_nonneg_left (by linarith) (by positivity)
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt a1) hp.le)

theorem quantFactor_le {i : ℕ} (hi : 1 ≤ i) : quantFactor i ≤ 1 + 1 / (i : ℝ) ^ 2 := by
  have h1 : (1 : ℝ) ≤ i := by exact_mod_cast hi
  have h2 : (0 : ℝ) < (i + 1 / 4) * (i - 1 / 4) := mul_pos (by linarith) (by linarith)
  rw [quantFactor, div_le_iff₀ (Real.sqrt_pos.2 h2)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le (x := (i : ℝ) - 1 / (16 * i)) ?_) (by positivity))
  · have h3 : (0 : ℝ) < i := by linarith
    have e : (1 + 1 / (i : ℝ) ^ 2) * (i - 1 / (16 * i)) = i + (15 / 16 * i ^ 2 - 1 / 16) / i ^ 3 := by field_simp; ring
    rw [e]
    have : 0 ≤ (15 / 16 * (i : ℝ) ^ 2 - 1 / 16) / i ^ 3 := div_nonneg (by nlinarith) (by positivity)
    linarith
  · have h3 : (0 : ℝ) < i := by linarith
    have e : ((i : ℝ) - 1 / (16 * i)) ^ 2 = (i + 1 / 4) * (i - 1 / 4) - (1 / 16 - 1 / (16 * i) ^ 2) := by field_simp; ring
    rw [e]
    have : (1 : ℝ) / (16 * i) ^ 2 ≤ 1 / 16 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    linarith

/-- The quantile estimate to one more order. -/
theorem arcMass_close {m n : ℕ} (hn : 1 ≤ n) (hm : n ≤ m) :
    |arcMass m n - arcA (((n : ℝ) - 1 / 4) / (m + 1 / 2))| ≤ 1 / (n : ℝ) ^ 2 + 1 / ((m + 1 - n : ℕ) : ℝ) ^ 2 := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hm1 : (n : ℝ) ≤ m := by exact_mod_cast hm
  have hv0 : 0 ≤ ((n : ℝ) - 1 / 4) / (m + 1 / 2) := div_nonneg (by linarith) (by linarith)
  have hv1 : ((n : ℝ) - 1 / 4) / (m + 1 / 2) ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
  have h1 := arcMass_le hn hm
  have h2 := arcMass_le (m := m) (i := m + 1 - n) (by omega) (by omega)
  rw [arcMass_symm (by omega)] at h2
  have e : (((m + 1 - n : ℕ) : ℝ) - 1 / 4) / (m + 1 / 2) = 1 - ((n : ℝ) - 1 / 4) / (m + 1 / 2) := by
    rw [Nat.cast_sub (by omega)]; push_cast; field_simp; ring
  rw [e, arcA_symm hv0 hv1] at h2
  set v := ((n : ℝ) - 1 / 4) / (m + 1 / 2)
  have h3 := arcA_nonneg v
  have h4 : arcA v ≤ 1 := arcA_one ▸ arcA_mono hv1
  have h5 := mul_le_mul_of_nonneg_right (quantFactor_le hn) h3
  have h6 := mul_le_mul_of_nonneg_right (quantFactor_le (i := m + 1 - n) (by omega)) (sub_nonneg.2 h4)
  have h7 : (0 : ℝ) ≤ 1 / (n : ℝ) ^ 2 := by positivity
  have h8 : (0 : ℝ) ≤ 1 / ((m + 1 - n : ℕ) : ℝ) ^ 2 := by positivity
  rw [abs_le]
  constructor <;> nlinarith

/-! ## Uniform limits -/

/-- The filter of large dimensions with errors in `[a, b]`. -/
def unifErr (a b : ℝ) : Filter (ℕ × ℝ) := atTop ×ˢ 𝓟 (Set.Icc a b)

theorem unifErr_iff {a b : ℝ} {P : ℕ × ℝ → Prop} :
    (∀ᶠ p in unifErr a b, P p) ↔ ∃ D : ℕ, ∀ d, D ≤ d → ∀ ε ∈ Set.Icc a b, P (d, ε) := by
  rw [unifErr, eventually_prod_principal_iff, eventually_atTop]

variable {a b : ℝ}

theorem eventually_range (a b : ℝ) : ∀ᶠ p : ℕ × ℝ in unifErr a b, a ≤ p.2 ∧ p.2 ≤ b :=
  unifErr_iff.2 ⟨0, fun _ _ _ h => h⟩

theorem cosSq_anti {x y : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ y) (h2 : y < 1 / 2) : cosSq y ≤ cosSq x := by
  have hp := Real.pi_pos
  have a1 : Real.cos (Real.pi * y) ≤ Real.cos (Real.pi * x) :=
    Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by nlinarith) (by nlinarith)
  have a2 : 0 ≤ Real.cos (Real.pi * y) := Real.cos_nonneg_of_mem_Icc ⟨by nlinarith, by nlinarith⟩
  exact pow_le_pow_left₀ a2 a1 2

theorem cosSq_lt_one {x : ℝ} (h0 : 0 < x) (h1 : x < 1 / 2) : cosSq x < 1 := by
  have hp := Real.pi_pos
  have a1 : Real.cos (Real.pi * x) < Real.cos 0 :=
    Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by nlinarith) (by positivity)
  have a2 : 0 ≤ Real.cos (Real.pi * x) := Real.cos_nonneg_of_mem_Icc ⟨by nlinarith, by nlinarith⟩
  rw [Real.cos_zero] at a1
  rw [cosSq]; nlinarith

/-- The phase with `m t - n` in place of the fractional part. -/
theorem phase_eq {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε < 1 / 2) (d : ℕ) :
    phase d ε = ((d / 2 : ℕ) : ℝ) * cosSq ε - baseLevel d ε + 1 / 4 + cosSq ε / 2 := by
  have h2 : 0 ≤ ((d / 2 : ℕ) : ℝ) * cosSq ε := mul_nonneg (Nat.cast_nonneg _) (cosSq_pos h0 h1).le
  have h3 : (baseLevel d ε : ℝ) = (⌊((d / 2 : ℕ) : ℝ) * cosSq ε⌋ : ℝ) := natCast_floor_eq_intCast_floor h2
  rw [phase, Int.fract, h3]

theorem phase_bounds {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε < 1 / 2) (d : ℕ) : 1 / 4 ≤ phase d ε ∧ phase d ε ≤ 7 / 4 := by
  have h2 := Int.fract_nonneg (((d / 2 : ℕ) : ℝ) * cosSq ε)
  have h3 := Int.fract_lt_one (((d / 2 : ℕ) : ℝ) * cosSq ε)
  have h4 := cosSq_pos h0 h1
  have h5 := cosSq_le_one ε
  rw [phase]; constructor <;> linarith

theorem baseLevel_le {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε < 1 / 2) (d : ℕ) : baseLevel d ε ≤ d / 2 := by
  have h2 : (baseLevel d ε : ℝ) ≤ ((d / 2 : ℕ) : ℝ) * cosSq ε :=
    Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) (cosSq_pos h0 h1).le)
  have h3 : ((d / 2 : ℕ) : ℝ) * cosSq ε ≤ (d / 2 : ℕ) := mul_le_of_le_one_right (Nat.cast_nonneg _) (cosSq_le_one ε)
  exact_mod_cast h2.trans h3

theorem tendsto_half : Tendsto (fun d : ℕ => ((d / 2 : ℕ) : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp (Nat.tendsto_div_const_atTop (by norm_num))

theorem tendsto_baseLevel (ha : 0 < a) (hb : b < 1 / 2) :
    Tendsto (fun p : ℕ × ℝ => baseLevel p.1 p.2) (unifErr a b) atTop := by
  refine (tendsto_natCast_atTop_iff (R := ℝ)).1 ?_
  by_cases hab : a ≤ b
  · have ht := cosSq_pos (ha.le.trans hab) hb
    have h1 : Tendsto (fun p : ℕ × ℝ => ((p.1 / 2 : ℕ) : ℝ) * cosSq b + -1) (unifErr a b) atTop :=
      tendsto_atTop_add_const_right _ _ ((tendsto_half.comp tendsto_fst).atTop_mul_const ht)
    refine tendsto_atTop_mono' _ ?_ h1
    filter_upwards [eventually_range a b] with p hp
    have h2 := Nat.lt_floor_add_one (((p.1 / 2 : ℕ) : ℝ) * cosSq p.2)
    have h3 := mul_le_mul_of_nonneg_left (cosSq_anti (ha.le.trans hp.1) hp.2 hb) (Nat.cast_nonneg (α := ℝ) (p.1 / 2))
    have h4 : (⌊((p.1 / 2 : ℕ) : ℝ) * cosSq p.2⌋₊ : ℝ) = baseLevel p.1 p.2 := rfl
    linarith
  · rw [unifErr, Set.Icc_eq_empty hab]; simp

theorem tendsto_coLevel (ha : 0 < a) (hb : b < 1 / 2) :
    Tendsto (fun p : ℕ × ℝ => p.1 / 2 - baseLevel p.1 p.2) (unifErr a b) atTop := by
  refine (tendsto_natCast_atTop_iff (R := ℝ)).1 ?_
  by_cases hab : a ≤ b
  · have ht := cosSq_lt_one ha (hab.trans_lt hb)
    have h1 : Tendsto (fun p : ℕ × ℝ => ((p.1 / 2 : ℕ) : ℝ) * (1 - cosSq a)) (unifErr a b) atTop :=
      (tendsto_half.comp tendsto_fst).atTop_mul_const (by linarith)
    refine tendsto_atTop_mono' _ ?_ h1
    filter_upwards [eventually_range a b] with p hp
    have h0 := ha.le.trans hp.1
    have h1 := hp.2.trans_lt hb
    rw [Nat.cast_sub (baseLevel_le h0 h1 p.1)]
    have h2 : (baseLevel p.1 p.2 : ℝ) ≤ ((p.1 / 2 : ℕ) : ℝ) * cosSq p.2 :=
      Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) (cosSq_pos h0 h1).le)
    have h3 := mul_le_mul_of_nonneg_left (cosSq_anti ha.le hp.1 h1) (Nat.cast_nonneg (α := ℝ) (p.1 / 2))
    linarith
  · rw [unifErr, Set.Icc_eq_empty hab]; simp

/-- Both `n` and `m - n` grow in proportion to the dimension. -/
theorem half_le_levels (ha : 0 < a) (hab : a ≤ b) (hb : b < 1 / 2) : ∃ c : ℝ, 0 < c ∧ ∀ d : ℕ, ∀ ε ∈ Set.Icc a b,
    c * ((d / 2 : ℕ) : ℝ) ≤ baseLevel d ε + 1 ∧ c * ((d / 2 : ℕ) : ℝ) ≤ ((d / 2 - baseLevel d ε : ℕ) : ℝ) + 1 := by
  have ht0 := cosSq_pos (ha.le.trans hab) hb
  have ht1 := cosSq_lt_one ha (hab.trans_lt hb)
  refine ⟨min (cosSq b) (1 - cosSq a), lt_min ht0 (by linarith), fun d ε hε => ?_⟩
  have h0 := ha.le.trans hε.1
  have h1 := hε.2.trans_lt hb
  have hm : (0 : ℝ) ≤ ((d / 2 : ℕ) : ℝ) := Nat.cast_nonneg _
  constructor
  · have h2 : ((d / 2 : ℕ) : ℝ) * cosSq ε < baseLevel d ε + 1 := Nat.lt_floor_add_one _
    have h3 := mul_le_mul_of_nonneg_left (cosSq_anti h0 hε.2 hb) hm
    have h4 := mul_le_mul_of_nonneg_right (min_le_left (cosSq b) (1 - cosSq a)) hm
    linarith
  · rw [Nat.cast_sub (baseLevel_le h0 h1 d)]
    have h2 : (baseLevel d ε : ℝ) ≤ ((d / 2 : ℕ) : ℝ) * cosSq ε :=
      Nat.floor_le (mul_nonneg hm (cosSq_pos h0 h1).le)
    have h3 := mul_le_mul_of_nonneg_left (cosSq_anti ha.le hε.1 h1) hm
    have h4 := mul_le_mul_of_nonneg_right (min_le_right (cosSq b) (1 - cosSq a)) hm
    linarith

/-- A bounded multiple of a quantity that tends to zero. -/
theorem tendsto_bounded_mul {l : Filter (ℕ × ℝ)} {f g : ℕ × ℝ → ℝ} {B : ℝ} (hf : ∀ᶠ p in l, |f p| ≤ B)
    (hg : Tendsto g l (𝓝 0)) : Tendsto (fun p => f p * g p) l (𝓝 0) := by
  refine squeeze_zero_norm' (a := fun p => B * |g p|) ?_ (by simpa using hg.abs.const_mul B)
  filter_upwards [hf] with p hp
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_right hp (abs_nonneg _)

/-- The factors that tend to one. -/
theorem tendsto_level_factor {l : Filter (ℕ × ℝ)} {k : ℕ × ℝ → ℕ} (hk : Tendsto k l atTop) {f : ℕ × ℝ → ℝ} {B : ℝ}
    (hf : ∀ᶠ p in l, |f p| ≤ B) :
    Tendsto (fun p => ((k p : ℝ) + f p) * (Real.pi * centralProb (k p) ^ 2)) l (𝓝 1) := by
  have h1 := (tendsto_centralProb_sq.comp hk).const_mul Real.pi
  rw [mul_one_div_cancel Real.pi_ne_zero] at h1
  have h2 : Tendsto (fun p => 1 / ((k p : ℝ) + 1 / 4)) l (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.comp hk))
  have h3 : ∀ᶠ p in l, |f p - 1 / 4| ≤ B + 1 := by
    filter_upwards [hf] with p hp
    rw [abs_le] at hp ⊢; constructor <;> linarith [hp.1, hp.2]
  have h4 := ((tendsto_bounded_mul h3 h2).const_add 1).mul h1
  rw [add_zero, one_mul] at h4
  refine h4.congr fun p => ?_
  have : (0 : ℝ) < (k p : ℝ) + 1 / 4 := by positivity
  simp only [Function.comp]
  field_simp; ring

/-- The error of the quantile estimate is of smaller order than the unit. -/
theorem tendsto_quantile_error (ha : 0 < a) (hab : a ≤ b) (hb : b < 1 / 2) :
    Tendsto (fun p : ℕ × ℝ => (1 / ((baseLevel p.1 p.2 : ℕ) : ℝ) ^ 2 +
      1 / (((p.1 / 2 - baseLevel p.1 p.2 : ℕ) : ℝ) + 1) ^ 2) /
      (centralProb (baseLevel p.1 p.2) * centralProb (p.1 / 2 - baseLevel p.1 p.2))) (unifErr a b) (𝓝 0) := by
  have hn := tendsto_baseLevel (a := a) (b := b) ha hb
  have hn' := tendsto_coLevel (a := a) (b := b) ha hb
  obtain ⟨c, c0, hcc⟩ := half_le_levels ha hab hb
  have h1 : ∀ {k : ℕ × ℝ → ℕ}, Tendsto k (unifErr a b) atTop →
      Tendsto (fun p => 1 / ((k p : ℕ) : ℝ)) (unifErr a b) (𝓝 0) := fun hk =>
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hk)
  have h2 : Tendsto (fun p : ℕ × ℝ => 24 / c * (1 / ((baseLevel p.1 p.2 : ℕ) : ℝ) +
      1 / ((p.1 / 2 - baseLevel p.1 p.2 : ℕ) : ℝ))) (unifErr a b) (𝓝 0) := by
    simpa using ((h1 hn).add (h1 hn')).const_mul (24 / c)
  refine squeeze_zero' ?_ ?_ h2
  · filter_upwards with p
    have := mul_pos (centralProb_pos (baseLevel p.1 p.2)) (centralProb_pos (p.1 / 2 - baseLevel p.1 p.2))
    positivity
  · filter_upwards [eventually_range a b, hn.eventually (eventually_ge_atTop 1), hn'.eventually (eventually_ge_atTop 1)]
      with p hp p1 p2
    obtain ⟨g1, g2⟩ := hcc p.1 p.2 hp
    have hle := baseLevel_le (ha.le.trans hp.1) (hp.2.trans_lt hb) p.1
    set n := baseLevel p.1 p.2
    set n' := p.1 / 2 - n with hn'
    have hm : ((p.1 / 2 : ℕ) : ℝ) = n + n' := by rw [hn', Nat.cast_sub hle]; ring
    rw [hm] at g1 g2
    have r1 : (1 : ℝ) ≤ n := by exact_mod_cast p1
    have r2 : (1 : ℝ) ≤ n' := by exact_mod_cast p2
    have b1 := (centralProb_sq_bounds n).1
    have b2 := (centralProb_sq_bounds n').1
    have hw := mul_pos (centralProb_pos n) (centralProb_pos n')
    have p4 : (1 : ℝ) / 4 ≤ 1 / Real.pi := one_div_le_one_div_of_le Real.pi_pos Real.pi_le_four
    -- a lower bound for the unit
    have h3 : 1 / (4 * ((n : ℝ) + n' + 1)) ≤ centralProb n * centralProb n' := by
      refine le_of_sq_le_sq ?_ hw.le
      rw [div_pow, one_pow, div_le_iff₀ (by positivity), mul_pow]
      have q1 : 1 / 4 ≤ centralProb n ^ 2 * (n + 1) := p4.trans b1
      have q2 : 1 / 4 ≤ centralProb n' ^ 2 * (n' + 1) := p4.trans b2
      have q3 := mul_le_mul q1 q2 (by norm_num) (by positivity)
      have q4 : ((n : ℝ) + 1) * (n' + 1) ≤ ((n : ℝ) + n' + 1) ^ 2 := by nlinarith
      have q5 := mul_le_mul_of_nonneg_left q4 (show 0 ≤ centralProb n ^ 2 * centralProb n' ^ 2 by positivity)
      nlinarith
    have h4 : (n : ℝ) + n' + 1 ≤ 3 / c * n := by
      rw [div_mul_eq_mul_div, le_div_iff₀ c0]
      have c1 : c ≤ 1 := by
        by_contra hh; push Not at hh
        have := mul_lt_mul_of_pos_right hh (show (0 : ℝ) < n + n' by linarith)
        have := (cosSq_pos (ha.le.trans hp.1) (hp.2.trans_lt hb))
        by_cases hh2 : (n' : ℝ) ≤ n
        · nlinarith
        · nlinarith
      nlinarith
    have h5 : (n : ℝ) + n' + 1 ≤ 3 / c * n' := by
      rw [div_mul_eq_mul_div, le_div_iff₀ c0]
      have c1 : c ≤ 1 := by
        by_contra hh; push Not at hh
        have := mul_lt_mul_of_pos_right hh (show (0 : ℝ) < n + n' by linarith)
        by_cases hh2 : (n' : ℝ) ≤ n
        · nlinarith
        · nlinarith
      nlinarith
    have h6 : (0 : ℝ) < n := by linarith
    have h7 : (0 : ℝ) < n' := by linarith
    rw [div_le_iff₀ hw]
    have h8 : 1 / (n : ℝ) ^ 2 + 1 / ((n' : ℝ) + 1) ^ 2 ≤ 1 / (n : ℝ) ^ 2 + 1 / (n' : ℝ) ^ 2 := by
      gcongr; linarith
    refine h8.trans ?_
    have h9 : ∀ x : ℝ, 0 < x → (n : ℝ) + n' + 1 ≤ 3 / c * x →
        1 / x ^ 2 ≤ 24 / c * (1 / x) * (centralProb n * centralProb n') := by
      intro x hx hx'
      have : 24 / c * (1 / x) * (1 / (4 * ((n : ℝ) + n' + 1))) ≤ 24 / c * (1 / x) * (centralProb n * centralProb n') :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
      refine le_trans ?_ this
      have h10 : 1 / (4 * (3 / c * x)) ≤ 1 / (4 * ((n : ℝ) + n' + 1)) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
      have h11 := mul_le_mul_of_nonneg_left h10 (show 0 ≤ 24 / c * (1 / x) by positivity)
      refine le_trans ?_ h11
      have e : 24 / c * (1 / x) * (1 / (4 * (3 / c * x))) = 2 * (1 / x ^ 2) := by field_simp; norm_num
      rw [e]
      have : (0 : ℝ) ≤ 1 / x ^ 2 := by positivity
      linarith
    have a1 := h9 n h6 h4
    have a2 := h9 n' h7 h5
    linarith

/-- The relative advantage between two multiples of the phase. -/
theorem relAdv_bounds {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1 / 2) {d : ℕ} (p1 : 1 ≤ baseLevel d ε)
    (p2 : 2 ≤ d / 2 - baseLevel d ε) :
    phase d ε * (1 / √((((baseLevel d ε : ℕ) : ℝ) + (-(1 / 4) + phase d ε)) *
        (Real.pi * centralProb (baseLevel d ε) ^ 2) * ((((d / 2 - baseLevel d ε : ℕ) : ℝ) + 3 / 4) *
        (Real.pi * centralProb (d / 2 - baseLevel d ε) ^ 2))) - 1) -
      (1 / ((baseLevel d ε : ℕ) : ℝ) ^ 2 + 1 / (((d / 2 - baseLevel d ε : ℕ) : ℝ) + 1) ^ 2) /
        (centralProb (baseLevel d ε) * centralProb (d / 2 - baseLevel d ε)) ≤
      relAdv (baseLevel d ε) (d / 2 - baseLevel d ε) ε - phase d ε ∧
    relAdv (baseLevel d ε) (d / 2 - baseLevel d ε) ε - phase d ε ≤
      phase d ε * (1 / √((((baseLevel d ε : ℕ) : ℝ) + -(1 / 4)) *
        (Real.pi * centralProb (baseLevel d ε) ^ 2) * ((((d / 2 - baseLevel d ε : ℕ) : ℝ) + (3 / 4 - phase d ε)) *
        (Real.pi * centralProb (d / 2 - baseLevel d ε) ^ 2))) - 1) +
      (1 / ((baseLevel d ε : ℕ) : ℝ) ^ 2 + 1 / (((d / 2 - baseLevel d ε : ℕ) : ℝ) + 1) ^ 2) /
        (centralProb (baseLevel d ε) * centralProb (d / 2 - baseLevel d ε)) := by
  have he0 := h0.le
  have he1 := h1
  have hle := baseLevel_le he0 he1 d
  have hph0 := phase_bounds he0 he1 d
  have hphe := phase_eq he0 he1 d
  have ht0 := cosSq_pos he0 he1
  have ht1 := cosSq_lt_one (h0) he1
  have hA := arcA_cosSq he0 he1
  set n := baseLevel d ε
  set n' := d / 2 - n with hn'
  set t := cosSq ε
  set ph := phase d ε
  have hm : ((d / 2 : ℕ) : ℝ) = n + n' := by rw [hn', Nat.cast_sub hle]; ring
  have hmn : d / 2 = n + n' := by omega
  rw [hm] at hphe
  have r1 : (1 : ℝ) ≤ n := by exact_mod_cast p1
  have r2 : (2 : ℝ) ≤ n' := by exact_mod_cast p2
  have hM : (0 : ℝ) < n + n' + 1 / 2 := by linarith
  have hw := mul_pos (centralProb_pos n) (centralProb_pos n')
  have hq := arcMass_close (m := n + n') (n := n) p1 (by omega)
  rw [show n + n' + 1 - n = n' + 1 by omega] at hq
  push_cast at hq
  set v := ((n : ℝ) - 1 / 4) / (n + n' + 1 / 2) with hv
  have hv0 : 0 < v := div_pos (by linarith) hM
  have e1 : t - v = ph / (n + n' + 1 / 2) := by rw [hv, hphe]; field_simp; ring
  have hvt : v < t := by
    have : 0 < t - v := by rw [e1]; exact div_pos (by linarith) hM
    linarith
  obtain ⟨k1, k2⟩ := arcA_sub_bounds hv0 hvt ht1
  have e2 : t = (n + (-(1 / 4) + ph)) / (n + n' + 1 / 2) := by rw [hphe]; field_simp; ring
  have e3 : 1 - v = (n' + 3 / 4) / (n + n' + 1 / 2) := by rw [hv]; field_simp; ring
  have e4 : 1 - t = (n' + (3 / 4 - ph)) / (n + n' + 1 / 2) := by rw [hphe]; field_simp; ring
  have e5 : v = (n + -(1 / 4)) / (n + n' + 1 / 2) := by rw [hv]; ring
  have hfac : ∀ x y : ℝ, 0 < x → 0 < y → (t - v) / (Real.pi * √(x / (n + n' + 1 / 2) * (y / (n + n' + 1 / 2)))) /
      (centralProb n * centralProb n') =
      ph * (1 / √(x * (Real.pi * centralProb n ^ 2) * (y * (Real.pi * centralProb n' ^ 2)))) := by
    intro x y hx hy
    have hp := Real.pi_pos
    have s1 : √(x / (n + n' + 1 / 2) * (y / (n + n' + 1 / 2))) = √(x * y) / (n + n' + 1 / 2) := by
      rw [div_mul_div_comm, Real.sqrt_div (by positivity), Real.sqrt_mul_self hM.le]
    have s2 : √(x * (Real.pi * centralProb n ^ 2) * (y * (Real.pi * centralProb n' ^ 2))) =
        √(x * y) * (Real.pi * (centralProb n * centralProb n')) := by
      rw [show x * (Real.pi * centralProb n ^ 2) * (y * (Real.pi * centralProb n' ^ 2)) =
        (x * y) * (Real.pi * (centralProb n * centralProb n')) ^ 2 by ring, Real.sqrt_mul (by positivity),
        Real.sqrt_sq (by positivity)]
    have s3 : 0 < √(x * y) := Real.sqrt_pos.2 (by positivity)
    have s4 := centralProb_pos n
    have s5 := centralProb_pos n'
    rw [s1, s2, e1]; field_simp
  have hrel : relAdv n n' ε = (arcA t - arcA v) / (centralProb n * centralProb n') +
      (arcA v - arcMass (n + n') n) / (centralProb n * centralProb n') := by
    rw [relAdv, ← hA]; ring
  have hq' := div_le_div_of_nonneg_right hq hw.le
  rw [← abs_of_pos hw, ← abs_div, abs_of_pos hw, abs_le, sub_div] at hq'
  constructor
  · have k3 := div_le_div_of_nonneg_right k1 hw.le
    rw [e3] at k3
    nth_rewrite 2 [e2] at k3
    rw [hfac _ _ (by linarith) (by linarith)] at k3
    rw [hrel, sub_div (arcA v)]
    linarith [hq'.2]
  · have k3 := div_le_div_of_nonneg_right k2 hw.le
    rw [e4] at k3
    nth_rewrite 3 [e5] at k3
    rw [hfac _ _ (by linarith) (by linarith)] at k3
    rw [hrel, sub_div (arcA v)]
    linarith [hq'.1]

/-- The relative advantage tends to the phase. -/
theorem tendsto_relAdv_sub_phase (ha : 0 < a) (hab : a ≤ b) (hb : b < 1 / 2) :
    Tendsto (fun p : ℕ × ℝ => relAdv (baseLevel p.1 p.2) (p.1 / 2 - baseLevel p.1 p.2) p.2 - phase p.1 p.2)
      (unifErr a b) (𝓝 0) := by
  have hn := tendsto_baseLevel (a := a) (b := b) ha hb
  have hn' := tendsto_coLevel (a := a) (b := b) ha hb
  have hph : ∀ᶠ p in unifErr a b, |phase p.1 p.2| ≤ 7 / 4 := by
    filter_upwards [eventually_range a b] with p hp
    obtain ⟨h1, h2⟩ := phase_bounds (ha.le.trans hp.1) (hp.2.trans_lt hb) p.1
    rw [abs_le]; constructor <;> linarith
  have hbd : ∀ c : ℝ, ∀ᶠ p in unifErr a b, |c + phase p.1 p.2| ≤ |c| + 7 / 4 := fun c =>
    hph.mono fun p hp => (abs_add_le _ _).trans (by linarith)
  have hbd' : ∀ c : ℝ, ∀ᶠ p in unifErr a b, |c - phase p.1 p.2| ≤ |c| + 7 / 4 := fun c =>
    hph.mono fun p hp => (abs_sub _ _).trans (by linarith)
  have hc : ∀ c : ℝ, ∀ᶠ _p in unifErr a b, |c| ≤ |c| := fun _ => Eventually.of_forall fun _ => le_rfl
  -- the two factors from the derivative of `A`
  have hQ : ∀ {f g : ℕ × ℝ → ℝ} {B B' : ℝ}, (∀ᶠ p in unifErr a b, |f p| ≤ B) → (∀ᶠ p in unifErr a b, |g p| ≤ B') →
      Tendsto (fun p : ℕ × ℝ => phase p.1 p.2 * (1 / √((((baseLevel p.1 p.2 : ℕ) : ℝ) + f p) *
        (Real.pi * centralProb (baseLevel p.1 p.2) ^ 2) * ((((p.1 / 2 - baseLevel p.1 p.2 : ℕ) : ℝ) + g p) *
        (Real.pi * centralProb (p.1 / 2 - baseLevel p.1 p.2) ^ 2))) - 1)) (unifErr a b) (𝓝 0) := by
    intro f g B B' hf hg
    refine tendsto_bounded_mul hph ?_
    have h1 := (tendsto_level_factor hn hf).mul (tendsto_level_factor hn' hg)
    have h2 := (((Real.continuous_sqrt.tendsto _).comp h1).inv₀ (by simp)).sub_const 1
    simp only [mul_one, Real.sqrt_one, inv_one, sub_self] at h2
    refine h2.congr fun p => ?_
    simp only [Function.comp, one_div]
  have hL := hQ (hbd (-(1 / 4))) (hc (3 / 4))
  have hU := hQ (hc (-(1 / 4))) (hbd' (3 / 4))
  have hE := tendsto_quantile_error ha hab hb
  have hL' := hL.sub hE
  have hU' := hU.add hE
  rw [sub_zero] at hL'
  rw [add_zero] at hU'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hL' hU' ?_ ?_ <;>
  filter_upwards [eventually_range a b, hn.eventually (eventually_ge_atTop 1), hn'.eventually (eventually_ge_atTop 2)]
    with p hp p1 p2
  · exact (relAdv_bounds (ha.trans_le hp.1) (hp.2.trans_lt hb) p1 p2).1
  · exact (relAdv_bounds (ha.trans_le hp.1) (hp.2.trans_lt hb) p1 p2).2

end VoteTrees
