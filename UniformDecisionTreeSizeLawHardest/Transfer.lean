/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import UniformDecisionTreeSizeLawHardest.Prices
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# From prices to one mixture for all coordinates

The second part of Section 6 of the written proof: separation of a point from a polytope turns the comparison for all
vectors of prices into one randomized tree. The result is the exact criterion for the comparison of profiles and the
transfer from the vote in odd dimensions.
-/

@[expose] public section

noncomputable section

namespace VoteTrees

open Finset

/-- If for every nonnegative vector of prices some alternative costs at most as much as `p`, then a mixture of the
alternatives is at most `p` in every coordinate. -/
theorem exists_dominated {ι κ : Type*} [Fintype ι] [Fintype κ] (P : κ → ι → ℝ) (p : ι → ℝ)
    (h : ∀ w : ι → ℝ, (∀ i, 0 ≤ w i) → ∃ k, ∑ i, w i * P k i ≤ ∑ i, w i * p i) :
    ∃ w : κ → ℝ, (∀ k, 0 ≤ w k) ∧ ∑ k, w k = 1 ∧ ∀ i, ∑ k, w k * P k i ≤ p i := by
  classical
  by_contra hc
  let A : (κ → ℝ) →ₗ[ℝ] (ι → ℝ) := ∑ k, (LinearMap.proj k : (κ → ℝ) →ₗ[ℝ] ℝ).smulRight (P k)
  have hA : ∀ w i, A w i = ∑ k, w k * P k i := by
    intro w i; simp [A, LinearMap.sum_apply, Finset.sum_apply]
  have h1 : Disjoint (A '' stdSimplex ℝ κ) (Set.Iic p) := by
    rw [Set.disjoint_left]
    rintro _ ⟨w, hw, rfl⟩ h2
    exact hc ⟨w, hw.1, hw.2, fun i => by rw [← hA]; exact h2 i⟩
  obtain ⟨φ, u, v, h2, h3, h4⟩ := geometric_hahn_banach_compact_closed
    ((convex_stdSimplex ℝ κ).linear_image A)
    ((isCompact_stdSimplex ℝ κ).image A.continuous_of_finiteDimensional) (convex_Iic p) isClosed_Iic h1
  have h5 : ∀ x : ι → ℝ, φ x = ∑ i, x i * φ (Pi.single i 1) := by
    intro x
    conv_lhs => rw [show x = ∑ i, x i • (Pi.single i 1 : ι → ℝ) from by
      funext j; simp [Finset.sum_apply, Pi.single_apply]]
    rw [map_sum]; simp
  have h6 : ∀ i, φ (Pi.single i 1) ≤ 0 := by
    intro i
    by_contra h7
    rw [not_le] at h7
    set t : ℝ := max 0 ((φ p - v) / φ (Pi.single i 1)) with ht
    have t0 : 0 ≤ t := le_max_left _ _
    have t1 : φ p - v ≤ t * φ (Pi.single i 1) := (div_le_iff₀ h7).1 (le_max_right _ _)
    have h8 := h4 (p - t • (Pi.single i 1 : ι → ℝ)) (by
      intro j
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
      split_ifs <;> simp [t0])
    rw [map_sub, map_smul, smul_eq_mul] at h8
    linarith
  obtain ⟨k, hk⟩ := h (fun i => -φ (Pi.single i 1)) fun i => by linarith [h6 i]
  have h7 := h2 (P k) ⟨Pi.single k 1, ⟨fun j => by by_cases hj : j = k <;> simp [hj], by simp⟩, by
    funext i; rw [hA]; simp [Pi.single_apply]⟩
  have h8 := h4 p (Set.mem_Iic.2 le_rfl)
  rw [h5] at h7 h8
  simp only [neg_mul, sum_neg_distrib, neg_le_neg_iff] at hk
  simp only [mul_comm (φ _)] at hk
  linarith

variable {d : ℕ}

theorem threshold_eq_lowT {k : ℕ} (hk : k ≤ d + 1) : threshold d d k = lowT d (d + 1 - k) := by
  unfold lowT; congr 1; omega

theorem posFrac_eq (f : (Fin d → Bool) → Bool) : posFrac f = (cnt f : ℝ) / 2 ^ d := rfl

theorem cnt_recode (f : (Fin d → Bool) → Bool) (σ : Equiv.Perm (Fin d)) (c : Fin d → Bool) :
    cnt (fun y => f (recode σ c y)) = cnt f := by
  simp only [cnt, card_filter]
  exact (recodeEquiv σ c).sum_comp fun x => if f x = true then 1 else 0

/-- The sum over the depths of priced mean node counts. -/
theorem mean_price {G : PMF (DTree d)} (hG : IsRandomTree G) (c : ℕ → ℝ) (f : (Fin d → Bool) → Bool) :
    mean G (fun g => ∑ j ∈ range d, c j * g.splitsAt j + 2 ^ d * err g f) =
      ∑ j ∈ range d, c j * meanSplits G j + 2 ^ d * meanErr G f := by
  rw [mean_add hG, mean_const_mul]
  congr 1
  rw [mean_eq_sum hG]
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [meanSplits, mean_eq_sum hG, mul_sum]
  exact sum_congr rfl fun g _ => by ring

/-- Transfer of a randomized tree from a threshold to a target that is at least as unbalanced. -/
theorem exists_transfer (f : (Fin d → Bool) → Bool) (σ : Equiv.Perm (Fin d)) (c : Fin d → Bool)
    (hf : IsAdmissible f σ c) (k : ℕ) (hk : k ≤ d + 1)
    (h : |posFrac (threshold d d k) - 1 / 2| ≤ |posFrac f - 1 / 2|) (G : PMF (DTree d)) (hG : IsRandomTree G) :
    ∃ F : PMF (DTree d), IsRandomOrderedTree σ F ∧ ProfileLE F f G (threshold d d k) := by
  classical
  let κ := {S : Shape // S ∈ (Shape.finite_depth_le d).toFinset}
  have hκ : ∀ S : κ, S.1.depth ≤ d := fun S => (Shape.finite_depth_le d).mem_toFinset.1 S.2
  have p2 : (0 : ℝ) < 2 ^ d := by positivity
  have hbal : |(cnt (lowT d (d + 1 - k)) : ℝ) - 2 ^ d / 2| ≤ |(cnt fun y => f (recode σ c y) : ℝ) - 2 ^ d / 2| := by
    rw [cnt_recode, ← threshold_eq_lowT hk]
    have e : ∀ x : ℝ, |x - 2 ^ d / 2| = 2 ^ d * |x / 2 ^ d - 1 / 2| := by
      intro x
      rw [← abs_of_pos p2, ← abs_mul, abs_of_pos p2]; congr 1; field_simp
    rw [e, e]
    exact mul_le_mul_of_nonneg_left h p2.le
  -- the comparison for one vector of prices with the price `1` for a mistake
  have key : ∀ q : ℕ → ℝ, (∀ j, 0 ≤ q j) → ∃ S : κ, ∑ j ∈ range d, q j * S.1.splitsAt j +
      S.1.loss (fun y => f (recode σ c y)) ≤
        ∑ j ∈ range d, q j * meanSplits G j + 2 ^ d * meanErr G (threshold d d k) := by
    intro q hq
    have hne : (Finset.univ : Finset κ).Nonempty :=
      ⟨⟨.leaf, (Shape.finite_depth_le d).mem_toFinset.2 (Nat.zero_le _)⟩, mem_univ _⟩
    obtain ⟨S, -, hS⟩ := exists_min_image univ (fun S : κ => ∑ j ∈ range d, q j * (S.1.splitsAt j : ℝ) +
      S.1.loss fun y => f (recode σ c y)) hne
    refine ⟨S, ?_⟩
    rw [← mean_price hG, ← mean_const hG (∑ j ∈ range d, q j * (S.1.splitsAt j : ℝ) + _)]
    refine mean_mono hG fun g hg => ?_
    obtain ⟨A, a1, a2⟩ := exists_shape (isAdmissible_threshold d d k) g hg
    simp only [recode_one] at a2
    obtain ⟨B, b1, b2⟩ := price_compare hq hf (d + 1 - k) hbal A
    refine (hS ⟨B, (Shape.finite_depth_le d).mem_toFinset.2 b1⟩ (mem_univ _)).trans ?_
    rw [← threshold_eq_lowT hk, Shape.price_eq_sum B q b1,
      Shape.price_eq_sum A q (depth_eq_depth a1 ▸ hg.depth_le)] at b2
    have e : (2 : ℝ) ^ d * err g (threshold d d k) = mistakes g (threshold d d k) := by
      rw [err_eq]; field_simp
    have a2' : (A.loss (threshold d d k) : ℝ) ≤ mistakes g (threshold d d k) := by exact_mod_cast a2
    rw [e]
    simp only [a1] at b2
    linarith
  -- one mixture for all coordinates
  obtain ⟨w, w0, w1, w2⟩ := exists_dominated (ι := Option (Fin d)) (κ := κ)
    (fun S i => i.elim (S.1.loss fun y => f (recode σ c y) : ℝ) fun j => S.1.splitsAt j)
    (fun i => i.elim (2 ^ d * meanErr G (threshold d d k)) fun j => meanSplits G j) (by
      intro w hw
      simp only [Fintype.sum_option, Option.elim_none, Option.elim_some]
      have hs : ∀ F : ℕ → ℝ, ∑ j : Fin d, w (some j) * F j =
          ∑ j ∈ range d, (if h : j < d then w (some ⟨j, h⟩) else 0) * F j := by
        intro F
        rw [← Fin.sum_univ_eq_sum_range fun j => (if h : j < d then w (some ⟨j, h⟩) else 0) * F j]
        exact sum_congr rfl fun j _ => by simp
      rcases (hw none).eq_or_lt with h0 | h0
      · refine ⟨⟨.leaf, (Shape.finite_depth_le d).mem_toFinset.2 (Nat.zero_le _)⟩, ?_⟩
        rw [← h0]
        simp only [zero_mul, zero_add, Shape.splitsAt, Nat.cast_zero, mul_zero, sum_const_zero]
        refine sum_nonneg fun j _ => mul_nonneg (hw _) ?_
        have := mean_mono hG (F := fun _ => 0) (H := fun g => (g.splitsAt j : ℝ)) fun g _ => by positivity
        rwa [mean_const hG] at this
      · obtain ⟨S, hS⟩ := key (fun j => (if h : j < d then w (some ⟨j, h⟩) else 0) / w none) fun j => by
          split_ifs
          · exact div_nonneg (hw _) h0.le
          · simp
        refine ⟨S, ?_⟩
        rw [hs fun j => (S.1.splitsAt j : ℝ), hs fun j => meanSplits G j]
        have h3 := mul_le_mul_of_nonneg_left hS h0.le
        rw [mul_add, mul_add, mul_sum, mul_sum] at h3
        have e : ∀ F : ℕ → ℝ, ∑ j ∈ range d, w none * ((if h : j < d then w (some ⟨j, h⟩) else 0) / w none * F j) =
            ∑ j ∈ range d, (if h : j < d then w (some ⟨j, h⟩) else 0) * F j := fun F =>
          sum_congr rfl fun j _ => by field_simp
        rw [e fun j => (S.1.splitsAt j : ℝ), e fun j => meanSplits G j] at h3
        linarith)
  obtain ⟨F, f1, -, -, f3, f4⟩ := exists_mixture_shapes w w0 w1 (fun S => S.1) hκ f σ c
  refine ⟨F, f1, ?_, fun j hj => ?_⟩
  · rw [f3, div_le_iff₀ p2]
    have := w2 none
    simp only [Option.elim_none] at this
    linarith
  · rw [f4]
    have := w2 (some ⟨j, hj⟩)
    simpa only [Option.elim_some] using this

theorem loss_leaf_eq (f : (Fin d → Bool) → Bool) :
    (Shape.leaf.loss f : ℝ) = 2 ^ d * (1 / 2 - |posFrac f - 1 / 2|) := by
  have p2 : (0 : ℝ) < 2 ^ d := by positivity
  simp only [Shape.loss]
  rw [Nat.cast_min, Nat.cast_sub (cnt_le f), posFrac_eq]
  push_cast
  have e : (cnt f : ℝ) = 2 ^ d * ((cnt f : ℝ) / 2 ^ d) := by field_simp
  generalize (cnt f : ℝ) / 2 ^ d = x at e
  rw [e]
  rcases le_total x (1 / 2) with h | h
  · rw [abs_of_nonpos (by linarith), min_eq_left (by nlinarith)]; ring
  · rw [abs_of_nonneg (by linarith), min_eq_right (by nlinarith)]; ring

/-- **The exact criterion.** Let `d ≥ 1`, let the order `σ` with the complemented bits `c` be admissible for `f`, and let
`h = H_{d,k}` with `0 ≤ k ≤ d + 1`. For every randomized tree `G` there is a randomized ordered tree `F` for the
order `σ` with `P_f(F) ≤ P_h(G)` in every coordinate, if and only if
`|P(h(X) = 1) - 1/2| ≤ |P(f(X) = 1) - 1/2|`. -/
theorem profile_criterion {d : ℕ} (hd : 1 ≤ d) (f : (Fin d → Bool) → Bool) (σ : Equiv.Perm (Fin d))
    (c : Fin d → Bool) (hf : IsAdmissible f σ c) (k : ℕ) (hk : k ≤ d + 1) :
    (∀ G : PMF (DTree d), IsRandomTree G →
      ∃ F : PMF (DTree d), IsRandomOrderedTree σ F ∧ ProfileLE F f G (threshold d d k)) ↔
    |posFrac (threshold d d k) - 1 / 2| ≤ |posFrac f - 1 / 2| := by
  refine ⟨fun h => ?_, fun h G hG => exists_transfer f σ c hf k hk h G hG⟩
  have p2 : (0 : ℝ) < 2 ^ d := by positivity
  obtain ⟨b, hb⟩ := exists_leaf (threshold d d k)
  obtain ⟨F, f1, f2, f3⟩ := h (PMF.pure (.leaf b)) (isRandomTree_pure trivial)
  have h1 := f3 0 hd
  rw [meanSplits, meanSplits, mean_pure] at h1
  rw [meanErr, meanErr, mean_pure, err_eq, hb] at f2
  have h2 := mean_mono f1.isRandomTree (F := fun _ => (Shape.leaf.loss f : ℝ) / 2 ^ d)
    (H := fun g => err g f + 1 * (g.splitsAt 0 : ℝ)) fun g _ => by
      cases g with
      | leaf b' =>
        simp only [DTree.splitsAt, Nat.cast_zero, mul_zero, add_zero, err_eq]
        gcongr; exact_mod_cast loss_leaf_le b' f
      | node i a b' =>
        have h3 := err_nonneg (.node i a b') f
        have h4 : (Shape.leaf.loss f : ℝ) / 2 ^ d ≤ 1 := by
          rw [div_le_one p2]
          have := cnt_le f
          have h5 : Shape.leaf.loss f ≤ 2 ^ d := by simp only [Shape.loss]; omega
          exact_mod_cast h5
        simp only [DTree.splitsAt, Nat.cast_one, mul_one]; linarith
  rw [mean_const f1.isRandomTree, mean_add f1.isRandomTree, mean_const_mul] at h2
  simp only [DTree.splitsAt, Nat.cast_zero] at h1
  have h3 : (Shape.leaf.loss f : ℝ) / 2 ^ d ≤ (Shape.leaf.loss (threshold d d k) : ℝ) / 2 ^ d := by linarith
  rw [loss_leaf_eq, loss_leaf_eq, mul_div_cancel_left₀ _ p2.ne', mul_div_cancel_left₀ _ p2.ne'] at h3
  linarith

/-- The vote on an odd number of bits is balanced. -/
theorem cnt_vote_odd {d : ℕ} (hd : Odd d) : 2 * cnt (vote d d) = 2 ^ d := by
  obtain ⟨m, rfl⟩ := hd
  have h1 := cnt_dual (vote (2 * m + 1) (2 * m + 1))
  have h2 := cnt_le (vote (2 * m + 1) (2 * m + 1))
  have h3 : dual (vote (2 * m + 1) (2 * m + 1)) = vote (2 * m + 1) (2 * m + 1) := by
    rw [vote, dual_threshold le_rfl (by omega)]; congr 1; omega
  rw [h3] at h1
  generalize 2 ^ (2 * m + 1) = T at *
  omega

/-- **Transfer from the vote in odd dimensions.** Let `d` be odd and let the order `σ` with the complemented bits `c` be
admissible for `f`. Then for every randomized tree `G` there is a randomized ordered tree `F` for the order `σ` with
`P_f(F) ≤ P_{V_d}(G)` in every coordinate. -/
theorem odd_vote_transfer {d : ℕ} (hd : Odd d) (f : (Fin d → Bool) → Bool) (σ : Equiv.Perm (Fin d))
    (c : Fin d → Bool) (hf : IsAdmissible f σ c) (G : PMF (DTree d)) (hG : IsRandomTree G) :
    ∃ F : PMF (DTree d), IsRandomOrderedTree σ F ∧ ProfileLE F f G (vote d d) := by
  refine exists_transfer f σ c hf ((d + 1) / 2) (by omega) ?_ G hG
  have h1 : (2 : ℝ) * cnt (vote d d) = 2 ^ d := by exact_mod_cast cnt_vote_odd hd
  have h2 : posFrac (threshold d d ((d + 1) / 2)) = 1 / 2 := by
    rw [posFrac_eq, div_eq_iff (by positivity)]; unfold vote at h1; linarith
  rw [h2, sub_self, abs_zero]; exact abs_nonneg _

end VoteTrees
