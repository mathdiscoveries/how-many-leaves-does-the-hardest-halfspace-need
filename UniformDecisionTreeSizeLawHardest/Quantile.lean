/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import UniformDecisionTreeSizeLawHardest.CentralBinomial
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The discrete quantile estimate

The estimate (6) of the written proof with a sharper form that also gives the expansion at the start of Section 13. With
`A(v) = (2/π) arcsin √v`, the sum `C_m(i)` is at most `(1 - 1/(16 i^2))^(-1/2) A((i - 1/4)/(m + 1/2))`
(`arcMass_le`), and the symmetry of the sums gives the lower bound. The written proof compares with an integral and with the
trapezoidal rule. Here each step of the recurrence (8) is compared with a central difference of `A`.
-/

@[expose] public section

noncomputable section

namespace VoteTrees

open Finset Filter Topology

/-- `A(v) = (2/π) arcsin √v`. -/
def arcA (v : ℝ) : ℝ := 2 / Real.pi * Real.arcsin (√v)

theorem arcA_mono : Monotone arcA := fun a b h =>
  mul_le_mul_of_nonneg_left (Real.monotone_arcsin (Real.sqrt_le_sqrt h)) (by positivity)

theorem arcA_zero : arcA 0 = 0 := by simp [arcA]

theorem arcA_nonneg (v : ℝ) : 0 ≤ arcA v := by
  unfold arcA
  have := Real.arcsin_nonneg.2 (Real.sqrt_nonneg v)
  positivity

theorem continuous_arcA : Continuous arcA := by unfold arcA; fun_prop

theorem arcA_pos {v : ℝ} (h : 0 < v) : 0 < arcA v := by
  unfold arcA
  have := Real.arcsin_pos.2 (Real.sqrt_pos.2 h)
  positivity

/-- `A(cos²(π ε)) = 1 - 2 ε`. -/
theorem arcA_cosSq {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε < 1 / 2) : arcA (cosSq ε) = 1 - 2 * ε := by
  have hp := Real.pi_pos
  have h2 : 0 ≤ Real.cos (Real.pi * ε) := Real.cos_nonneg_of_mem_Icc ⟨by nlinarith, by nlinarith⟩
  rw [arcA, cosSq, Real.sqrt_sq h2, ← Real.sin_pi_div_two_sub, Real.arcsin_sin (by nlinarith) (by nlinarith)]
  field_simp

theorem cosSq_pos {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε < 1 / 2) : 0 < cosSq ε := by
  have hp := Real.pi_pos
  exact pow_pos (Real.cos_pos_of_mem_Ioo ⟨by nlinarith, by nlinarith⟩) 2

theorem cosSq_le_one (ε : ℝ) : cosSq ε ≤ 1 := by
  rw [cosSq, sq_le_one_iff_abs_le_one]; exact Real.abs_cos_le_one _

theorem arcA_one : arcA 1 = 1 := by
  have := arcA_cosSq (ε := 0) le_rfl (by norm_num)
  simpa [cosSq] using this

/-- `A(1 - v) = 1 - A(v)`. -/
theorem arcA_symm {v : ℝ} (h0 : 0 ≤ v) (h1 : v ≤ 1) : arcA (1 - v) = 1 - arcA v := by
  have h2 : Real.arcsin √(1 - v) = Real.pi / 2 - Real.arcsin √v := by
    rw [← Real.arccos_eq_pi_div_two_sub_arcsin, Real.arccos_eq_arcsin (Real.sqrt_nonneg _), Real.sq_sqrt h0]
  rw [arcA, arcA, h2]
  field_simp

/-- In the variable `√v` the function `A` lies below its secants from zero. -/
theorem arcA_mul_le {c v : ℝ} (hc : 0 ≤ c) (hc' : c ≤ 1) (h0 : 0 ≤ v) (h1 : v ≤ 1) :
    arcA (c * v) ≤ √c * arcA v := by
  have h2 : ∀ x ∈ Set.Icc (0 : ℝ) (Real.pi / 2), ∀ l ∈ Set.Icc (0 : ℝ) 1, l * Real.sin x ≤ Real.sin (l * x) := by
    intro x hx l hl
    have h3 := strictConcaveOn_sin_Icc.concaveOn.2 (x := x) (y := 0) ⟨hx.1, by linarith [hx.2, Real.pi_pos]⟩
      ⟨le_rfl, Real.pi_pos.le⟩ hl.1 (sub_nonneg.2 hl.2) (by ring)
    simpa using h3
  have hs : √c ∈ Set.Icc (0 : ℝ) 1 := ⟨Real.sqrt_nonneg _, Real.sqrt_le_one.2 hc'⟩
  have hv : √v ∈ Set.Icc (0 : ℝ) 1 := ⟨Real.sqrt_nonneg _, Real.sqrt_le_one.2 h1⟩
  have ha : Real.arcsin √v ∈ Set.Icc (0 : ℝ) (Real.pi / 2) :=
    ⟨Real.arcsin_nonneg.2 hv.1, Real.arcsin_le_pi_div_two _⟩
  have h3 := h2 _ ha _ hs
  rw [Real.sin_arcsin (by linarith [hv.1]) hv.2] at h3
  have h4 : Real.arcsin (√c * √v) ≤ √c * Real.arcsin √v := by
    have h5 := Real.monotone_arcsin h3
    have := mul_le_mul_of_nonneg_right hs.2 ha.1
    rwa [Real.arcsin_sin (by linarith [mul_nonneg hs.1 ha.1, Real.pi_pos]) (by linarith [ha.2])] at h5
  rw [arcA, arcA, Real.sqrt_mul hc]
  have := mul_le_mul_of_nonneg_left h4 (show (0 : ℝ) ≤ 2 / Real.pi by positivity)
  linarith

/-! ## One step -/

/-- The angle `arcsin √(x/y)` in the variable `y`. -/
theorem arcA_eq_arctan {x y : ℝ} (hx : 0 < x) (hy : x < y) :
    arcA (x / y) = 2 / Real.pi * Real.arctan (√x / √(y - x)) := by
  have hy0 : 0 < y := hx.trans hy
  have h1 : x / y < 1 := (div_lt_one hy0).2 hy
  have h2 : √(x / y) < 1 := by rw [Real.sqrt_lt' one_pos]; simpa using h1
  rw [arcA, Real.arcsin_eq_arctan ⟨by linarith [Real.sqrt_nonneg (x / y)], h2⟩, Real.sq_sqrt (by positivity)]
  congr 2
  rw [show 1 - x / y = (y - x) / y by field_simp, Real.sqrt_div hx.le, Real.sqrt_div (by linarith)]
  have : 0 < √y := Real.sqrt_pos.2 hy0
  have : 0 < √(y - x) := Real.sqrt_pos.2 (by linarith)
  field_simp

theorem hasDerivAt_angle {x y : ℝ} (hx : 0 < x) (hy : x < y) :
    HasDerivAt (fun y => Real.arctan (√x / √(y - x))) (-(√x / (2 * y * √(y - x)))) y := by
  have h0 : 0 < y - x := by linarith
  have hs : 0 < √(y - x) := Real.sqrt_pos.2 h0
  have h1 : HasDerivAt (fun y => √(y - x)) (1 / (2 * √(y - x))) y := ((hasDerivAt_id y).sub_const x).sqrt h0.ne'
  have h2 := ((hasDerivAt_const y (√x)).div h1 hs.ne').arctan
  refine h2.congr_deriv ?_
  simp only [Pi.div_apply]
  have e1 : √(y - x) ^ 2 = y - x := Real.sq_sqrt h0.le
  have e2 : √x ^ 2 = x := Real.sq_sqrt hx.le
  have hy0 : 0 < y := hx.trans hy
  rw [div_pow, e1, e2]
  have e3 : 1 + x / (y - x) = y / (y - x) := by field_simp; ring
  rw [e3]
  field_simp
  rw [e1]; ring

/-- The central difference of the angle is at least the derivative at the midpoint. -/
theorem central_difference {x y s : ℝ} (hx : 0 < x) (hs : 0 ≤ s) (hy : x + s < y) :
    2 * s * (√x / (2 * y * √(y - x))) ≤
      Real.arctan (√x / √(y - s - x)) - Real.arctan (√x / √(y + s - x)) := by
  let h : ℝ → ℝ := fun y => √x / (2 * y * √(y - x))
  let g : ℝ → ℝ := fun r => Real.arctan (√x / √(y - r - x)) - Real.arctan (√x / √(y + r - x)) - 2 * r * h y
  have hy0 : 0 < y := by linarith
  have hd : ∀ r ∈ Set.Icc 0 s, HasDerivAt g (h (y - r) + h (y + r) - 2 * h y) r := by
    intro r hr
    have h1 := (hasDerivAt_angle hx (show x < y - r by linarith [hr.2])).comp r ((hasDerivAt_id r).const_sub y)
    have h2 := (hasDerivAt_angle hx (show x < y + r by linarith [hr.1])).comp r ((hasDerivAt_id r).const_add y)
    have h3 := (h1.sub h2).sub (((hasDerivAt_id r).const_mul 2).mul_const (h y))
    refine (h3.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)
    · simp only [h]; ring
    · simp [g]
  have hpos : ∀ r ∈ Set.Icc 0 s, 0 ≤ h (y - r) + h (y + r) - 2 * h y := by
    intro r hr
    have a1 : 0 < y - r := by linarith [hr.2]
    have a2 : 0 < y + r := by linarith [hr.1]
    have b1 : 0 < y - r - x := by linarith [hr.2]
    have b2 : 0 < y + r - x := by linarith [hr.1]
    have b3 : 0 < y - x := by linarith [hr.1, hr.2]
    have p1 : 0 < h (y - r) := by simp only [h]; have := Real.sqrt_pos.2 b1; have := Real.sqrt_pos.2 hx; positivity
    have p2 : 0 < h (y + r) := by simp only [h]; have := Real.sqrt_pos.2 b2; have := Real.sqrt_pos.2 hx; positivity
    have p3 : 0 < h y := by simp only [h]; have := Real.sqrt_pos.2 b3; have := Real.sqrt_pos.2 hx; positivity
    have key : h y ^ 2 ≤ h (y - r) * h (y + r) := by
      have e1 : h y ^ 2 = x / (4 * (y ^ 2 * (y - x))) := by
        simp only [h]; rw [div_pow, mul_pow, Real.sq_sqrt hx.le, Real.sq_sqrt b3.le]; ring_nf
      have e2 : h (y - r) * h (y + r) = x / (4 * ((y - r) * (y + r) * (√(y - r - x) * √(y + r - x)))) := by
        simp only [h]
        rw [div_mul_div_comm, Real.mul_self_sqrt hx.le]
        congr 1; ring
      rw [e1, e2]
      have e3 : √(y - r - x) * √(y + r - x) ≤ y - x := by
        rw [← Real.sqrt_mul b1.le]
        refine Real.sqrt_le_iff.2 ⟨b3.le, ?_⟩
        nlinarith [sq_nonneg r]
      have e4 : 0 < √(y - r - x) * √(y + r - x) := mul_pos (Real.sqrt_pos.2 b1) (Real.sqrt_pos.2 b2)
      have e5 : (y - r) * (y + r) ≤ y ^ 2 := by nlinarith [sq_nonneg r]
      refine div_le_div_of_nonneg_left hx.le (by positivity) ?_
      have := mul_le_mul e5 e3 e4.le (by positivity)
      linarith
    nlinarith [sq_nonneg (h (y - r) - h (y + r)), p1, p2, p3]
  have hm : MonotoneOn g (Set.Icc 0 s) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 s)
      (fun r hr => (hd r hr).continuousAt.continuousWithinAt)
      (fun r hr => (hd r (interior_subset hr)).differentiableAt.differentiableWithinAt) fun r hr => ?_
    rw [(hd r (interior_subset hr)).deriv]
    exact hpos r (interior_subset hr)
  have h1 := hm ⟨le_rfl, hs⟩ ⟨hs, le_rfl⟩ hs
  simp only [g, h, sub_zero, add_zero, sub_self, mul_zero, zero_mul] at h1
  linarith

/-- The factor `(1 - 1/(16 i^2))^(-1/2)`. -/
def quantFactor (i : ℕ) : ℝ := i / √((i + 1 / 4) * (i - 1 / 4))

theorem quantFactor_pos {i : ℕ} (hi : 1 ≤ i) : 0 < quantFactor i := by
  have : (1 : ℝ) ≤ i := by exact_mod_cast hi
  unfold quantFactor
  have : 0 < √(((i : ℝ) + 1 / 4) * (i - 1 / 4)) := Real.sqrt_pos.2 (mul_pos (by linarith) (by linarith))
  positivity

theorem centralProb_le_inv_sqrt {i : ℕ} (hi : 1 ≤ i) : centralProb i ≤ 1 / √(Real.pi * (i + 1 / 4)) := by
  have h1 := (centralProb_bounds hi).1
  have h2 : (0 : ℝ) < Real.pi * (i + 1 / 4) := by positivity
  rw [le_div_iff₀ (Real.sqrt_pos.2 h2), ← abs_of_pos (mul_pos (centralProb_pos i) (Real.sqrt_pos.2 h2))]
  rw [← sq_le_one_iff_abs_le_one, mul_pow, Real.sq_sqrt h2.le]
  rw [le_div_iff₀ Real.pi_pos] at h1; linarith

/-- One step of the recurrence compared with one step of `A`. -/
theorem arcMass_step {r i : ℕ} (hi : 1 ≤ i) (hr : i ≤ r) :
    arcMass r i - arcMass (r + 1) i ≤ quantFactor i *
      (arcA (((i : ℝ) - 1 / 4) / (r + 1 / 2)) - arcA (((i : ℝ) - 1 / 4) / ((r + 1 : ℕ) + 1 / 2))) := by
  have hi1 : (1 : ℝ) ≤ i := by exact_mod_cast hi
  have hr1 : (i : ℝ) ≤ r := by exact_mod_cast hr
  have hx : (0 : ℝ) < i - 1 / 4 := by linarith
  have hp := Real.pi_pos
  rw [arcMass_sub (by omega), arcA_eq_arctan hx (by linarith), arcA_eq_arctan hx (by push_cast; linarith)]
  have h1 := central_difference (x := (i : ℝ) - 1 / 4) (y := r + 1) (s := 1 / 2) hx (by norm_num) (by linarith)
  rw [show (r : ℝ) + 1 - 1 / 2 = r + 1 / 2 by ring, show (r : ℝ) + 1 + 1 / 2 = ((r + 1 : ℕ) : ℝ) + 1 / 2 by push_cast; ring]
    at h1
  have hq := quantFactor_pos hi
  have h2 := centralProb_le_inv_sqrt hi
  have h3 := centralProb_le_inv_sqrt (i := r + 1 - i) (by omega)
  have h4 : ((r + 1 - i : ℕ) : ℝ) = r + 1 - i := by rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [h4] at h3
  have hz : (0 : ℝ) < r + 1 - (i - 1 / 4) := by linarith
  have e1 : (i : ℝ) * centralProb i * centralProb (r + 1 - i) / (r + 1) ≤
      i * (1 / √(Real.pi * (i + 1 / 4))) * (1 / √(Real.pi * (r + 1 - i + 1 / 4))) / (r + 1) := by
    have p1 := (centralProb_pos i).le
    have p2 := (centralProb_pos (r + 1 - i)).le
    gcongr
  refine e1.trans ?_
  have e2 : (i : ℝ) * (1 / √(Real.pi * (i + 1 / 4))) * (1 / √(Real.pi * (r + 1 - i + 1 / 4))) / (r + 1) =
      quantFactor i * (2 / Real.pi * (2 * (1 / 2) * (√((i : ℝ) - 1 / 4) / (2 * (r + 1) * √(r + 1 - (i - 1 / 4)))))) := by
    rw [quantFactor, Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity : (0 : ℝ) ≤ i + 1 / 4),
      Real.sqrt_mul hp.le, show (r : ℝ) + 1 - i + 1 / 4 = r + 1 - (i - 1 / 4) by ring]
    have s1 : 0 < √((i : ℝ) - 1 / 4) := Real.sqrt_pos.2 hx
    have s2 : 0 < √((i : ℝ) + 1 / 4) := Real.sqrt_pos.2 (by positivity)
    have s3 : 0 < √((r : ℝ) + 1 - (i - 1 / 4)) := Real.sqrt_pos.2 hz
    have s4 : 0 < √Real.pi := Real.sqrt_pos.2 hp
    have s5 : √Real.pi ^ 2 = Real.pi := Real.sq_sqrt hp.le
    generalize √((r : ℝ) + 1 - (i - 1 / 4)) = a at *
    generalize √((i : ℝ) - 1 / 4) = b at *
    generalize √((i : ℝ) + 1 / 4) = c at *
    field_simp
    rw [s5]
  rw [e2, ← mul_sub]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (by positivity)) hq.le

/-- The sharp upper bound for `C_m(i)`. -/
theorem arcMass_le {m i : ℕ} (hi : 1 ≤ i) (hm : i ≤ m) :
    arcMass m i ≤ quantFactor i * arcA (((i : ℝ) - 1 / 4) / (m + 1 / 2)) := by
  let D : ℕ → ℝ := fun r => quantFactor i * arcA (((i : ℝ) - 1 / 4) / (r + 1 / 2)) - arcMass r i
  have h1 : Tendsto D atTop (𝓝 0) := by
    have h2 : Tendsto (fun r : ℕ => ((i : ℝ) - 1 / 4) / (r + 1 / 2)) atTop (𝓝 0) :=
      Tendsto.div_atTop tendsto_const_nhds (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have h3 := ((continuous_arcA.tendsto 0).comp h2).const_mul (quantFactor i)
    rw [arcA_zero, mul_zero] at h3
    have h4 := h3.sub (tendsto_arcMass i)
    rw [sub_zero] at h4; exact h4
  have h2 : ∀ r, m ≤ r → D r ≤ D m := by
    intro r hr
    induction r, hr using Nat.le_induction with
    | base => exact le_rfl
    | succ r hr ih =>
      refine le_trans ?_ ih
      have := arcMass_step hi (hm.trans hr)
      simp only [D]; linarith
  have h3 : 0 ≤ D m := le_of_tendsto h1 (eventually_atTop.2 ⟨m, h2⟩)
  simp only [D] at h3; linarith

/-- The upper bound in (6) of the written proof. -/
theorem arcMass_lt {m i : ℕ} (hi : 1 ≤ i) (hm : i ≤ m) : arcMass m i < arcA ((i : ℝ) / m) := by
  have hi1 : (1 : ℝ) ≤ i := by exact_mod_cast hi
  have hm1 : (i : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  set c : ℝ := ((i : ℝ) - 1 / 4) / i with hc
  have c0 : 0 < c := div_pos (by linarith) (by linarith)
  have c1 : c ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
  have h1 : ((i : ℝ) - 1 / 4) / (m + 1 / 2) ≤ c * (i / m) := by
    rw [hc, div_mul_div_comm, mul_comm (i : ℝ) m, mul_div_mul_right _ _ (by positivity)]
    exact div_le_div_of_nonneg_left (by linarith) hm0 (by linarith)
  have h2 := (arcA_mono h1).trans (arcA_mul_le c0.le c1 (by positivity) ((div_le_one hm0).2 hm1))
  have h3 : quantFactor i * √c < 1 := by
    have e1 : (0 : ℝ) < (i + 1 / 4) * (i - 1 / 4) := mul_pos (by linarith) (by linarith)
    rw [quantFactor, div_mul_eq_mul_div, div_lt_one (Real.sqrt_pos.2 e1)]
    refine Real.lt_sqrt_of_sq_lt ?_
    rw [mul_pow, Real.sq_sqrt c0.le, hc]
    have e2 : (i : ℝ) ^ 2 * (((i : ℝ) - 1 / 4) / i) = i * (i - 1 / 4) := by field_simp
    rw [e2]; exact mul_lt_mul_of_pos_right (by linarith) (by linarith)
  have h4 : 0 < arcA ((i : ℝ) / m) := arcA_pos (by positivity)
  calc arcMass m i ≤ _ := arcMass_le hi hm
    _ ≤ quantFactor i * (√c * arcA (i / m)) := mul_le_mul_of_nonneg_left h2 (quantFactor_pos hi).le
    _ = (quantFactor i * √c) * arcA (i / m) := by ring
    _ < 1 * arcA (i / m) := mul_lt_mul_of_pos_right h3 h4
    _ = _ := one_mul _

/-- The lower bound in (6) of the written proof. -/
theorem lt_arcMass {m i : ℕ} (hi : 1 ≤ i) (hm : i ≤ m) : arcA (((i : ℝ) - 1) / m) < arcMass m i := by
  have hi1 : (1 : ℝ) ≤ i := by exact_mod_cast hi
  have hm1 : (i : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  have h1 := arcMass_lt (m := m) (i := m + 1 - i) (by omega) (by omega)
  rw [arcMass_symm (by omega), Nat.cast_sub (by omega)] at h1
  have e : (((m + 1 : ℕ) : ℝ) - i) / m = 1 - ((i : ℝ) - 1) / m := by push_cast; field_simp; ring
  rw [e, arcA_symm (div_nonneg (by linarith) hm0.le) ((div_le_one hm0).2 (by linarith))] at h1
  linarith

/-! ## The position of the required level -/

theorem arcLevel_isLeast {ε : ℝ} (h0 : 0 ≤ ε) (d : ℕ) :
    IsLeast {i | 1 - 2 * ε ≤ arcMass (d / 2) i} (arcLevel d ε) := by
  have h : (d / 2 + 1) ∈ {i | 1 - 2 * ε ≤ arcMass (d / 2) i} := by
    simp only [Set.mem_ofPred_eq, arcMass_top]; linarith
  exact ⟨Nat.sInf_mem ⟨_, h⟩, fun i hi => Nat.sInf_le hi⟩

theorem arcLevel_le {ε : ℝ} (h0 : 0 ≤ ε) (d : ℕ) : arcLevel d ε ≤ d / 2 + 1 :=
  (arcLevel_isLeast h0 d).2 (by simp only [Set.mem_ofPred_eq, arcMass_top]; linarith)

/-- The required level is `n + 1` or `n + 2` with `n = ⌊m t⌋`. -/
theorem arcLevel_bounds {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε < 1 / 2) (d : ℕ) :
    baseLevel d ε + 1 ≤ arcLevel d ε ∧ arcLevel d ε ≤ baseLevel d ε + 2 := by
  obtain ⟨h2, h3⟩ := arcLevel_isLeast h0 d
  have h4 := arcLevel_le h0 d
  set p := arcLevel d ε with hp
  set m := d / 2 with hm
  simp only [Set.mem_ofPred_eq] at h2
  have ht0 := cosSq_pos h0 h1
  have ht1 := cosSq_le_one ε
  have hA := arcA_cosSq h0 h1
  have hp1 : 1 ≤ p := by
    by_contra h
    rw [show p = 0 by omega, arcMass_zero] at h2; linarith
  have hn : (baseLevel d ε : ℝ) ≤ m * cosSq ε := Nat.floor_le (by positivity)
  constructor
  · by_contra h
    have h5 : p ≤ baseLevel d ε := by omega
    have h6 : (p : ℝ) ≤ m * cosSq ε := (Nat.cast_le.2 h5).trans hn
    have h7 : p ≤ m := by
      have : (p : ℝ) ≤ m := h6.trans (mul_le_of_le_one_right (by positivity) ht1)
      exact_mod_cast this
    have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
    have h8 := arcMass_lt hp1 h7
    have h9 : (p : ℝ) / m ≤ cosSq ε := by rw [div_le_iff₀ hm0]; linarith
    linarith [arcA_mono h9]
  · by_contra h
    have h5 : baseLevel d ε + 1 ≤ p - 2 := by omega
    have h6 : (m : ℝ) * cosSq ε < ((p - 1 : ℕ) : ℝ) - 1 := by
      have h7 := Nat.lt_floor_add_one ((m : ℝ) * cosSq ε)
      have h8 : ((baseLevel d ε + 1 : ℕ) : ℝ) ≤ ((p - 2 : ℕ) : ℝ) := by exact_mod_cast h5
      rw [Nat.cast_sub (by omega)] at h8 ⊢
      push_cast at h8 ⊢
      have h9 : (⌊(m : ℝ) * cosSq ε⌋₊ : ℝ) = baseLevel d ε := rfl
      rw [h9] at h7; linarith
    have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
    have h8 := lt_arcMass (m := m) (i := p - 1) (by omega) (by omega)
    have h9 : cosSq ε ≤ (((p - 1 : ℕ) : ℝ) - 1) / m := by rw [le_div_iff₀ hm0]; linarith
    have h10 : p ≤ p - 1 := h3 (by simp only [Set.mem_ofPred_eq]; linarith [arcA_mono h9])
    omega

end VoteTrees
