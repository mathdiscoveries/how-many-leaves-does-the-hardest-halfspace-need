/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import UniformDecisionTreeSizeLawHardest.DepthCap
public import UniformDecisionTreeSizeLawHardest.Rounding
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Comparison to the vote at each error

Section 11 of the written proof: the transfer from the odd vote with a depth cap, the reduction of even dimensions to odd
dimensions by one ignored bit, and the rounding inside the capped depth. The ignored bit is not drawn in
advance. Instead the price inequality for the given target is applied to the target with the ignored bit.
-/

@[expose] public section

noncomputable section

namespace VoteTrees

open Finset

variable {d n : ℕ}

/-- Cutting a shape off at the number of bits does not change its loss. -/
theorem Shape.loss_inf_full (S : Shape) (f : (Fin n → Bool) → Bool) : (S.inf (full n)).loss f = S.loss f := by
  have h1 := S.loss_sup (full n) f
  have h2 := (Shape.le_sup_right S (full n)).loss_le f
  rw [loss_full] at h1 h2
  omega

/-- A bound for every price gives a mixture of two nested shapes within the budget. -/
theorem exists_mixture_of_prices (f : (Fin n → Bool) → Bool) (h : ℕ) (e V : ℝ)
    (hV : ∀ κ v : ℝ, 0 ≤ κ → (∀ U : Shape, U.depth ≤ h → v ≤ U.nodes + κ * U.loss f) → v + 1 ≤ V + κ * e) :
    ∃ A B : Shape, A.Le B ∧ B.depth ≤ h ∧ ∃ β : ℝ, 0 ≤ β ∧ β ≤ 1 ∧
      (1 - β) * A.loss f + β * B.loss f ≤ e ∧ 1 + ((1 - β) * A.nodes + β * B.nodes) ≤ V := by
  have hU : ∃ U : Shape, U.depth ≤ h ∧ (U.loss f : ℝ) ≤ e := by
    have h1 := Shape.finite_depth_le h
    obtain ⟨U, hU, hmin⟩ := Set.exists_min_image _ (fun U : Shape => (U.loss f : ℝ)) h1 ⟨.leaf, Nat.zero_le _⟩
    refine ⟨U, hU, ?_⟩
    by_contra hc
    push Not at hc
    set δ := (U.loss f : ℝ) - e with hδ
    have hδ0 : 0 < δ := by linarith
    have h2 := hV ((|V| + 1) / δ) ((|V| + 1) / δ * U.loss f) (by positivity) fun W hW => by
      have := mul_le_mul_of_nonneg_left (hmin W hW) (show 0 ≤ (|V| + 1) / δ by positivity)
      have h3 : (0 : ℝ) ≤ W.nodes := Nat.cast_nonneg _
      linarith
    have h3 : (|V| + 1) / δ * U.loss f - (|V| + 1) / δ * e = |V| + 1 := by
      rw [← mul_sub, ← hδ]; field_simp
    linarith [le_abs_self V]
  obtain ⟨κ, k0, A, B, hAB, hB, hp, hq, β, b0, b1, h1, h2⟩ := Shape.exists_nested_opt h f e hU
  refine ⟨A, B, hAB, hB, β, b0, b1, h1, ?_⟩
  have h3 := hV κ (A.nodes + κ * A.loss f) k0 hp
  have h4 : β * ((B.nodes : ℝ) + κ * B.loss f) = β * (A.nodes + κ * A.loss f) := by rw [hq]
  linarith

/-- The transfer from the odd vote under the depth cap, as a bound for every price. -/
theorem odd_price_bound {ε : ℝ} (h0 : 0 ≤ ε) (m j : ℕ)
    (hj : 2 * randSize ε (vote (2 * m + 1) (2 * m + 1)) ≤ j.centralBinom)
    {f : (Fin (2 * m + 1) → Bool) → Bool} (hf : IsOrderedMonotone f) (κ v : ℝ) (k0 : 0 ≤ κ)
    (h : ∀ U : Shape, U.depth ≤ min (2 * m + 1) (2 * j + 7) → v ≤ U.nodes + κ * U.loss f) :
    v + 1 ≤ randSize ε (vote (2 * m + 1) (2 * m + 1)) + κ * (2 ^ (2 * m + 1) * ε) := by
  obtain ⟨A, B, hA, hB, β, b0, b1, h1, h2⟩ := exists_capped_mixture h0 m j hj
  have hF : (fun y => vote (2 * m + 1) (2 * m + 1) (recode 1 (fun _ => false) y)) = vote (2 * m + 1) (2 * m + 1) :=
    recode_one_fun _
  obtain ⟨G, g1, g2, g3, g4, g5⟩ := exists_mixture_shapes (d := 2 * m + 1) ![1 - β, β]
    (fun i => by fin_cases i <;> simp <;> linarith) (by simp [Fin.sum_univ_two]) ![A, B]
    (fun i => by fin_cases i <;> simp <;> omega) (vote (2 * m + 1) (2 * m + 1)) 1 (fun _ => false)
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, hF] at g3 g4 g5
  obtain ⟨F, f1, f2, f3⟩ := odd_vote_transfer ⟨m, rfl⟩ f 1 (fun _ => false) hf.isAdmissible G g1.isRandomTree
  have hdep : ∀ g ∈ F.support, g.depth ≤ min (2 * m + 1) (2 * j + 7) := by
    intro g hg
    have hr := (f1 g hg).readOnce.depth_le
    refine le_min hr ?_
    by_contra hc
    push Not at hc
    have h3 := f3 (2 * j + 7) (by omega)
    rw [g5, Shape.splitsAt_of_depth_le (hA.trans (min_le_right _ _)),
      Shape.splitsAt_of_depth_le (hB.trans (min_le_right _ _))] at h3
    simp only [Nat.cast_zero, mul_zero, add_zero] at h3
    have h4 : 1 ≤ g.splitsAt (2 * j + 7) := by
      by_contra hh
      have := (g.depth_le_iff (2 * j + 7)).2 (by omega)
      omega
    have h5 : (F g).toReal * (g.splitsAt (2 * j + 7) : ℝ) ≤ meanSplits F (2 * j + 7) := by
      rw [meanSplits, mean_eq_sum f1.isRandomTree]
      exact single_le_sum (f := fun g => (F g).toReal * (g.splitsAt (2 * j + 7) : ℝ))
        (fun k _ => mul_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg _))
        (finite_readOnce.mem_toFinset.2 (f1 g hg).readOnce)
    have h6 : 0 < (F g).toReal := ENNReal.toReal_pos ((F.mem_support_iff g).1 hg) (F.apply_ne_top g)
    have h7 : (1 : ℝ) ≤ g.splitsAt (2 * j + 7) := by exact_mod_cast h4
    nlinarith
  have h3 := price_le_mean hf.isAdmissible k0 (by simpa only [recode_one] using h) f1.isRandomTree hdep
  have h4 : meanLeaves F ≤ meanLeaves G := by
    rw [(node_counts.2 F f1.isRandomTree).1, (node_counts.2 G g1.isRandomTree).1]
    have := sum_le_sum fun j hj => f3 j (mem_range.1 hj)
    linarith
  have h5 : meanErr G (vote (2 * m + 1) (2 * m + 1)) ≤ ε := by
    rw [g4, div_le_iff₀ (by positivity)]; linarith
  have h6 := mul_le_mul_of_nonneg_left (f2.trans h5) (show 0 ≤ κ * 2 ^ (2 * m + 1) by positivity)
  have h7 : meanLeaves G = randSize ε (vote (2 * m + 1) (2 * m + 1)) := by rw [g3, h2]
  linarith

/-- The bound for every price, for a target in any dimension and the budget `B_*`. -/
theorem price_bound (hd : 1 ≤ d) {ε : ℝ} (h0 : 0 ≤ ε) (j : ℕ) (hj : 2 * voteBudget d ε ≤ j.centralBinom)
    {f : (Fin d → Bool) → Bool} (hf : IsOrderedMonotone f) (κ v : ℝ) (k0 : 0 ≤ κ)
    (h : ∀ U : Shape, U.depth ≤ min d (2 * j + 7) → v ≤ U.nodes + κ * U.loss f) :
    v + 1 ≤ voteBudget d ε + κ * (2 ^ d * ε) := by
  rcases Nat.even_or_odd d with he | ho
  · obtain ⟨m, rfl⟩ : ∃ m, d = 2 * m := ⟨d / 2, (Nat.two_mul_div_two_of_even he).symm⟩
    have e1 : voteBudget (2 * m) ε = 2 * randSize ε (vote (2 * m) (2 * m)) := by
      rw [voteBudget, parityFactor, ite_eq_right (Nat.not_odd_iff_even.2 he)]
    have h1 := randSize_odd_le h0 m
    rw [e1] at hj ⊢
    have h2 := odd_price_bound h0 m j (by linarith) hf.ext (κ / 2) v (by positivity) fun U hU => by
      rw [Shape.loss_ext]
      have h3 := h (U.inf (Shape.full (2 * m))) (le_min ((Shape.inf_le_right _ _).depth_le.trans (Shape.depth_full _).le)
        ((Shape.inf_le_left _ _).depth_le.trans (hU.trans (min_le_right _ _))))
      rw [Shape.loss_inf_full] at h3
      have h4 : ((U.inf (Shape.full (2 * m))).nodes : ℝ) ≤ U.nodes := by
        exact_mod_cast (Shape.inf_le_left U (Shape.full (2 * m))).nodes_le
      push_cast; linarith
    rw [pow_succ] at h2
    linarith
  · obtain ⟨m, rfl⟩ := ho
    have e1 : voteBudget (2 * m + 1) ε = randSize ε (vote (2 * m + 1) (2 * m + 1)) := by
      rw [voteBudget, parityFactor, ite_eq_left ⟨m, rfl⟩, one_mul]
    rw [e1] at hj ⊢
    exact odd_price_bound h0 m j hj hf κ v k0 h

/-- The comparison for one target. -/
theorem target_le_budget (hd : 1 ≤ d) {ε : ℝ} (h0 : 0 ≤ ε) {f : (Fin d → Bool) → Bool} (hf : HasAdmissibleOrder f) :
    randSize ε f ≤ voteBudget d ε ∧
      treeSize ε f ≤ ⌈voteBudget d ε⌉₊ + min (d - 1) (2 * centralIndex (2 * voteBudget d ε) + 6) := by
  obtain ⟨σ, c, hσ⟩ := hf
  set j := centralIndex (2 * voteBudget d ε) with hj
  have hj' : 2 * voteBudget d ε ≤ j.centralBinom := (centralIndex_isLeast _).1
  obtain ⟨A, B, hAB, hB, β, b0, b1, h1, h2⟩ := exists_mixture_of_prices (fun y => f (recode σ c y))
    (min d (2 * j + 7)) (2 ^ d * ε) (voteBudget d ε) fun κ v k0 h => price_bound hd h0 j hj' hσ κ v k0 h
  have hBd : B.depth ≤ d := hB.trans (min_le_left _ _)
  refine ⟨(randSize_le_shapes h0 f σ c (hAB.depth_le.trans hBd) hBd b0 b1 h1).trans h2, ?_⟩
  obtain ⟨S, s1, s2, s3⟩ := exists_round_mixture hAB hB (fun y => f (recode σ c y)) b0 b1
  have h3 := treeSize_le_shape (ε := ε) f σ c (s1.trans (min_le_left _ _)) (s2.trans h1)
  have h4 := Nat.ceil_le_ceil h2
  omega

/-- **Comparison to the vote.** Let `d ≥ 1`, `0 ≤ ε < 1/2`, let `C` be one of the two classes, and let `j` be the least
integer with `binom(2j, j) ≥ 2 B_*`, where `B_* = b_d R_ε(V_d)`, with `b_d = 1` for odd `d` and `b_d = 2` for even `d`.
Then `R_ε(V_d) ≤ W_ε(C) ≤ B_*` and
`M_ε(C) ≤ ⌈B_*⌉ + min(d - 1, 2j + 6)`. If `d` is odd, then also
`0 ≤ M_ε(C) - T_ε(V_d) ≤ min(d - 1, 2j + 6)`. -/
theorem comparison_to_vote {d : ℕ} (hd : 1 ≤ d) {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε < 1 / 2)
    {C : Set ((Fin d → Bool) → Bool)} (hC : IsTargetClass C) :
    randSize ε (vote d d) ≤ worstRandSize C ε ∧
    worstRandSize C ε ≤ voteBudget d ε ∧
    worstTreeSize C ε ≤ ⌈voteBudget d ε⌉₊ + min (d - 1) (2 * centralIndex (2 * voteBudget d ε) + 6) ∧
    (Odd d → treeSize ε (vote d d) ≤ worstTreeSize C ε ∧
      worstTreeSize C ε ≤
        treeSize ε (vote d d) + min (d - 1) (2 * centralIndex (2 * voteBudget d ε) + 6)) := by
  have hV := threshold_mem hC d ((d + 1) / 2)
  have h2 : worstTreeSize C ε ≤
      ⌈voteBudget d ε⌉₊ + min (d - 1) (2 * centralIndex (2 * voteBudget d ε) + 6) := by
    obtain ⟨f, hf, hf'⟩ := (worstTreeSize_isGreatest hC.nonempty ε).1
    rw [← hf']; exact (target_le_budget hd h0 (hC.admissible hf)).2
  refine ⟨le_worstRandSize ε hV, ?_, h2, fun ho => ⟨le_worstTreeSize ε hV, h2.trans ?_⟩⟩
  · obtain ⟨f, hf, hf'⟩ := (worstRandSize_isGreatest hC.nonempty ε).1
    rw [← hf']; exact (target_le_budget hd h0 (hC.admissible hf)).1
  · refine Nat.add_le_add_right (Nat.ceil_le.2 ?_) _
    rw [voteBudget, parityFactor, ite_eq_left ho, one_mul]
    exact randSize_le_treeSize h0 _

end VoteTrees
