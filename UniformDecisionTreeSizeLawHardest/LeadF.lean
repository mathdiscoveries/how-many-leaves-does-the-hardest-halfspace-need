/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import UniformDecisionTreeSizeLawHardest.DualLimit
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The properties of the leading factor

The functional equation (12), the positivity, the interval of slope `2` and the rate of convergence of the finite
problems, from Section 12 of the written proof.
-/

@[expose] public section

noncomputable section

namespace VoteTrees

open Finset Filter Topology

theorem convexOn_leadF : ConvexOn ℝ Set.univ leadF := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => leadF_le fun l hl => ?_⟩
  have h1 := mul_le_mul_of_nonneg_left (le_leadF x hl) ha
  have h2 := mul_le_mul_of_nonneg_left (le_leadF y hl) hb
  simp only [smul_eq_mul]
  have h3 : limitDual l = a * limitDual l + b * limitDual l := by rw [← add_mul, hab, one_mul]
  linarith

theorem continuous_leadF : Continuous leadF :=
  continuousOn_univ.1 (convexOn_leadF.continuousOn isOpen_univ)

/-- The normalized optimal size along a sequence. -/
theorem randSize_seq {a b : ℕ → ℕ} (ha : Tendsto a atTop atTop) (hb : Tendsto b atTop atTop) {ε : ℕ → ℝ}
    (hε : ∀ᶠ k in atTop, 0 ≤ ε k) {z : ℝ} (hz : Tendsto (fun k => relAdv (a k) (b k) (ε k)) atTop (𝓝 z)) :
    Tendsto (fun k => (randSize (ε k) (vote (2 * (a k + b k) + 1) (2 * (a k + b k) + 1)) - 1) / (a k).centralBinom)
      atTop (𝓝 (leadF z)) := by
  have h1 : Tendsto (fun k => leadF (relAdv (a k) (b k) (ε k))) atTop (𝓝 (leadF z)) := (continuous_leadF.tendsto z).comp hz
  have h2 : Tendsto (fun k => (randSize (ε k) (vote (2 * (a k + b k) + 1) (2 * (a k + b k) + 1)) - 1) /
      (a k).centralBinom - leadF (relAdv (a k) (b k) (ε k))) atTop (𝓝 0) := by
    obtain ⟨H, hH⟩ := exists_nat_gt |z|
    rw [Metric.tendsto_atTop']
    intro δ hδ
    have h3 := (ha.prodMk hb).eventually (randSize_limit H (half_pos hδ))
    have h4 := hz.abs.eventually (gt_mem_nhds hH)
    obtain ⟨N, hN⟩ := eventually_atTop.1 (h3.and (h4.and hε))
    refine ⟨N, fun k hk => ?_⟩
    obtain ⟨c1, c2, c3⟩ := hN k hk.le
    rw [Real.dist_eq, sub_zero]
    exact (c1 (ε k) c3 c2.le).trans_lt (half_lt_self hδ)
  simpa using h2.add h1

theorem arcMass_half (N : ℕ) : arcMass (N + N) N = (1 - centralProb N ^ 2) / 2 := by
  have h1 := arcMass_symm (m := N + N) (i := N) (by omega)
  rw [show N + N + 1 - N = N + 1 by omega, arcMass_succ, Nat.add_sub_cancel] at h1
  linarith

/-- The functional equation (12). -/
theorem leadF_add_one (z : ℝ) : leadF (z + 1) = 4 * leadF z := by
  have hp := centralProb_pos
  -- the ratio of the two units
  have hr : Tendsto (fun N : ℕ => centralProb (N + 1 + 1) * centralProb N / (centralProb (N + 1) * centralProb (N + 1)))
      atTop (𝓝 1) := by
    have h1 := (tendsto_centralProb_add 1).comp (tendsto_add_atTop_nat 1)
    have h2 := (tendsto_centralProb_add 1).inv₀ one_ne_zero
    have h3 := h1.mul h2
    rw [inv_one, one_mul] at h3
    refine h3.congr fun N => ?_
    simp only [Function.comp]
    rw [inv_div, div_mul_div_comm]
  set ε : ℕ → ℝ := fun N => (1 - (arcMass (N + 1 + (N + 1)) (N + 1 + 1) + z * (centralProb (N + 1 + 1) * centralProb N))) / 2
    with hε
  have hε0 : ∀ᶠ N in atTop, 0 ≤ ε N := by
    have h1 : Tendsto (fun N : ℕ => (1 - centralProb (N + 1) ^ 2) / 2 - z * (centralProb (N + 1 + 1) * centralProb N))
        atTop (𝓝 ((1 - 0 ^ 2) / 2 - z * (0 * 0))) := by
      have a1 := tendsto_centralProb.comp (tendsto_add_atTop_nat 1)
      have a2 := tendsto_centralProb.comp (tendsto_add_atTop_nat 2)
      exact (((a1.pow 2).const_sub 1).div_const 2).sub ((a2.mul tendsto_centralProb).const_mul z)
    filter_upwards [h1.eventually (lt_mem_nhds (show (0 : ℝ) < (1 - 0 ^ 2) / 2 - z * (0 * 0) by norm_num))] with N hN
    have h2 := arcMass_symm (m := N + 1 + (N + 1)) (i := N + 1) (by omega)
    rw [show N + 1 + (N + 1) + 1 - (N + 1) = N + 1 + 1 by omega] at h2
    rw [hε]; simp only
    rw [h2, arcMass_half]; linarith
  have e1 : ∀ N, relAdv (N + 1) (N + 1) (ε N) =
      1 + z * (centralProb (N + 1 + 1) * centralProb N / (centralProb (N + 1) * centralProb (N + 1))) := by
    intro N
    have := (hp (N + 1)).ne'
    rw [relAdv, hε]; simp only
    rw [arcMass_succ, Nat.add_sub_cancel]
    field_simp; ring
  have e2 : ∀ N, relAdv (N + 1 + 1) N (ε N) = z := by
    intro N
    have a1 := (hp (N + 1 + 1)).ne'
    have a2 := (hp N).ne'
    rw [relAdv, hε]; simp only
    rw [show N + 1 + 1 + N = N + 1 + (N + 1) by ring]
    field_simp; ring
  have h1 := randSize_seq (tendsto_add_atTop_nat 1) (tendsto_add_atTop_nat 1) hε0 (z := z + 1) (by
    simp only [e1]
    have := (hr.const_mul z).const_add 1
    rwa [mul_one, add_comm] at this)
  have h2 := randSize_seq (tendsto_add_atTop_nat 2) tendsto_id hε0 (z := z) (by
    refine tendsto_const_nhds.congr fun N => ?_
    exact (e2 N).symm)
  have h3 : Tendsto (fun N : ℕ => ((N + 1 + 1).centralBinom : ℝ) / (N + 1).centralBinom) atTop (𝓝 4) := by
    have h4 := ((tendsto_centralProb_add 1).comp (tendsto_add_atTop_nat 1)).const_mul 4
    rw [mul_one] at h4
    refine h4.congr fun N => ?_
    simp only [Function.comp]
    have := (hp (N + 1)).ne'
    rw [centralBinom_eq, centralBinom_eq, pow_succ 4 (N + 1)]; field_simp
  refine tendsto_nhds_unique h1 ((h3.mul h2).congr fun N => ?_)
  have a1 := (centralBinom_pos' (N + 1)).ne'
  have a2 := (centralBinom_pos' (N + 1 + 1)).ne'
  simp only [id]
  rw [show N + 2 + N = N + 1 + (N + 1) by ring, show N + 2 = N + 1 + 1 by ring]
  field_simp

theorem leadF_add_nat (z : ℝ) (h : ℕ) : leadF (z + h) = 4 ^ h * leadF z := by
  induction h with
  | zero => simp
  | succ h ih => push_cast; rw [← add_assoc, leadF_add_one, ih]; ring

theorem leadF_pos (z : ℝ) : 0 < leadF z := by
  obtain ⟨h, hh⟩ := exists_nat_gt (limitDual 1 - z)
  have h1 := le_leadF (z + h) zero_le_one
  rw [leadF_add_nat] at h1
  have h2 : 0 < 4 ^ h * leadF z := by linarith
  exact (mul_pos_iff_of_pos_left (by positivity)).1 h2

/-- The functional equation applied `n` times, with `c_n = 4^n u_n`. It removes the fractional part from the leading term. -/
theorem centralBinom_mul_leadF (n : ℕ) (z : ℝ) : (n.centralBinom : ℝ) * leadF z = centralProb n * leadF (z + n) := by
  rw [leadF_add_nat, centralBinom_eq]; ring

/-! ## The interval of slope two -/

/-- Below every node of margin zero at depth `j` two further nodes of margin zero can be added at depth `j + 2`, with four
nodes. -/
theorem Shape.exists_extend (S : Shape) (j : ℕ) (q : ℤ) (h : S.depth ≤ j + 1) :
    ∃ S' : Shape, S'.depth ≤ j + 3 ∧ S'.nodes = S.nodes + 4 * S.bal j q ∧ (∀ i ≤ j, S'.bal i q = S.bal i q) ∧
      S'.bal (j + 2) q = 2 * S.bal j q := by
  induction j generalizing S q with
  | zero =>
    cases S with
    | leaf => exact ⟨.leaf, by simp [depth], by simp [bal], fun _ _ => rfl, by simp [bal]⟩
    | node a b =>
      have ha : a = .leaf := by cases a <;> simp [depth] at h ⊢
      have hb : b = .leaf := by cases b <;> simp [depth] at h ⊢
      subst ha hb
      by_cases hq : q = 0
      · subst hq
        refine ⟨.node (.node .leaf (.node .leaf .leaf)) (.node (.node .leaf .leaf) .leaf), by simp [depth],
          by simp [nodes, bal], fun i hi => ?_, by simp [bal]⟩
        obtain rfl : i = 0 := by omega
        simp [bal]
      · exact ⟨.node .leaf .leaf, by simp [depth], by simp [bal, hq], fun _ _ => rfl, by simp [bal, hq]⟩
  | succ j ih =>
    cases S with
    | leaf => exact ⟨.leaf, by simp [depth], by simp [bal], fun _ _ => rfl, by simp [bal]⟩
    | node a b =>
      simp only [depth] at h
      obtain ⟨a', a1, a2, a3, a4⟩ := ih a (q - 1) (by omega)
      obtain ⟨b', b1, b2, b3, b4⟩ := ih b (q + 1) (by omega)
      refine ⟨.node a' b', by simp only [depth]; omega, by simp only [nodes, bal]; omega, fun i hi => ?_, ?_⟩
      · cases i with
        | zero => simp [bal]
        | succ i => simp only [bal, a3 i (by omega), b3 i (by omega)]
      · simp only [bal, a4, b4]; omega

/-- At the price `2` depth `2n - 1` is enough. -/
theorem best_price_two {n n' : ℕ} (hn : 1 ≤ n) (hn' : 1 ≤ n') :
    best (fun j => 2 * unitPrice n n' * gainAt (n + n') j) (2 * (n + n') + 1) 0 =
      best (fun j => 2 * unitPrice n n' * gainAt (n + n') j) (2 * n - 1) 0 := by
  set W : ℕ → ℝ := fun j => 2 * unitPrice n n' * gainAt (n + n') j with hW
  have hu := unitPrice_mul_splitGain n n'
  have hup := unitPrice_pos n n'
  have h0 : W (0 + (2 * n - 1)) = 0 := by
    rw [hW]; simp only
    rw [show 0 + (2 * n - 1) = 2 * (n - 1) + 1 by omega, gainAt_odd, mul_zero]
  have h1 : W (0 + 1 + (2 * n - 1)) = 2 := by
    rw [hW]; simp only
    rw [show 0 + 1 + (2 * n - 1) = 2 * n by omega, gainAt_even, mul_assoc, hu, mul_one]
  have h2 : ∀ j < 2 * n', W (j + 1 + 1 + (2 * n - 1)) ≤ 1 := by
    intro j hj
    rw [hW]; simp only
    rcases Nat.even_or_odd' (j + 1 + 1 + (2 * n - 1)) with ⟨i, hi | hi⟩
    · rw [hi, gainAt_even]
      have a1 := splitGain_anti (m := n + n') (i := n + 1) (j := i) (by omega) (by omega)
      have a2 := splitGain_succ_le (m := n + n') (i := n) (by omega)
      have a3 := mul_le_mul_of_nonneg_left (show 2 * splitGain (n + n') i ≤ splitGain (n + n') n by linarith) hup.le
      rw [hu] at a3; linarith
    · rw [hi, gainAt_odd, mul_zero]; norm_num
  have h3 : ∀ s, best (fun j => W (j + (2 * n - 1))) (2 * n' + 2) s = 0 := by
    intro s
    have h4 : ∀ t : ℤ, best (fun j => W (j + 1 + (2 * n - 1))) (2 * n' + 1) t = if t = 0 then 1 else 0 := by
      intro t
      rw [best, best_eq_zero h2, best_eq_zero h2, h1]
      split_ifs <;> norm_num
    rw [best, h4, h4, h0]
    refine max_eq_left ?_
    by_cases a : s - 1 = 0
    · rw [ite_eq_left a, ite_eq_right (show ¬ s + 1 = 0 by omega)]; simp
    · rw [ite_eq_right a]; split_ifs <;> norm_num
  rw [show 2 * (n + n') + 1 = 2 * n - 1 + (2 * n' + 2) by omega]
  exact best_add_eq _ _ h3 0

/-- Two optimal shapes at the price `2` whose normalized advantages differ by at least a number that tends to `1/4`. -/
theorem exists_two_optima {n n' : ℕ} (hn : 1 ≤ n) (hn' : 1 ≤ n') :
    ∃ x y : ℝ, -(1 / 2) ≤ x ∧ x ≤ 0 ∧ y ≤ 1 ∧
      x + (1 / 2 - 1 / (4 * (centralProb (n' + 1) / centralProb n'))) ≤ y ∧
      ∀ l : ℝ, 0 ≤ l → oddDual n n' 2 + (l - 2) * x ≤ oddDual n n' l ∧
        oddDual n n' 2 + (l - 2) * y ≤ oddDual n n' l := by
  have hw := mul_pos (centralProb_pos n) (centralProb_pos n')
  have hc := centralBinom_pos' n
  have hgw : splitGain (n + n') n / (centralProb n * centralProb n') = 1 / n.centralBinom := by
    have := unitPrice_mul_splitGain n n'
    rw [unitPrice] at this
    field_simp at this ⊢; linarith
  obtain ⟨S, s1, s2⟩ := exists_val_eq_best (fun j => 2 * unitPrice n n' * gainAt (n + n') j) (2 * n - 1) 0
  rw [← best_price_two hn hn'] at s2
  have hSd : S.depth ≤ 2 * (n + n') + 1 := by omega
  set R : Shape → ℝ := fun U => (adv (n + n') U - arcMass (n + n') n) / (centralProb n * centralProb n') with hR
  have hS : 2 * R S - S.nodes / n.centralBinom = oddDual n n' 2 := by
    rw [oddDual, ← s2, val_gainAt _ _ hSd, hR, unitPrice]; field_simp; ring
  -- the levels of the first optimum
  have hbal : ∀ i, n ≤ i → S.bal (2 * i) 0 = 0 := fun i hi => Shape.bal_of_depth_le (by omega) _
  have hSadv : adv (n + n') S = ∑ i ∈ range n, (S.bal (2 * i) 0 : ℝ) * splitGain (n + n') i := by
    rw [adv]
    symm
    refine sum_subset (range_subset_range.2 (by omega)) fun i _ hi => ?_
    rw [hbal i (by simpa using hi)]; simp
  have hx0 : R S ≤ 0 := by
    refine div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 ?_) hw.le
    rw [hSadv, arcMass]
    refine sum_le_sum fun i _ => ?_
    rw [← centralBinom_mul_splitGain]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast bal_le_centralBinom S i) (splitGain_pos _ _).le
  -- the pruned tree
  obtain ⟨P, p1, p2, p3⟩ := exists_pruned_vote (m := n + n') (j := n - 1) (by omega)
  rw [Nat.sub_add_cancel hn] at p2
  have hPn : (P.nodes : ℝ) / n.centralBinom ≤ 1 := by
    rw [div_le_one hc]; exact_mod_cast (by omega : P.nodes ≤ n.centralBinom)
  have hPadv : arcMass (n + n') n ≤ adv (n + n') P := by
    rw [arcMass, adv]
    have e : ∑ j ∈ range n, centralProb j * centralProb (n + n' - j) =
        ∑ j ∈ range n, (P.bal (2 * j) 0 : ℝ) * splitGain (n + n') j := by
      refine sum_congr rfl fun j hj => ?_
      rw [p3 j (by have := mem_range.1 hj; omega), centralBinom_mul_splitGain]
    rw [e]
    exact sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (by omega)) fun j _ _ =>
      mul_nonneg (Nat.cast_nonneg _) (splitGain_pos _ _).le
  have hx1 : -(1 / 2) ≤ R S := by
    have h1 := le_oddDual n n' 2 (S := P) (by omega)
    have h2 : 0 ≤ (adv (n + n') P - arcMass (n + n') n) / (centralProb n * centralProb n') :=
      div_nonneg (by linarith) hw.le
    have h3 : (0 : ℝ) ≤ S.nodes / n.centralBinom := by positivity
    linarith
  -- the second optimum
  obtain ⟨S', t1, t2, t3, t4⟩ := S.exists_extend (2 * (n - 1)) 0 (by omega)
  rw [show 2 * (n - 1) + 2 = 2 * n by omega] at t4
  set N := S.bal (2 * (n - 1)) 0 with hN
  have hS'adv : adv (n + n') S' = adv (n + n') S + 2 * N * splitGain (n + n') n := by
    rw [hSadv, adv]
    have e : ∑ i ∈ range (n + 1), (S'.bal (2 * i) 0 : ℝ) * splitGain (n + n') i =
        ∑ i ∈ range (n + n' + 1), (S'.bal (2 * i) 0 : ℝ) * splitGain (n + n') i := by
      refine sum_subset (range_subset_range.2 (by omega)) fun i _ hi => ?_
      have hi : n + 1 ≤ i := by simpa using hi
      rw [Shape.bal_of_depth_le (show S'.depth ≤ 2 * i by omega)]; simp
    rw [← e, sum_range_succ, t4]
    congr 1
    · refine sum_congr rfl fun i hi => ?_
      rw [t3 _ (by have := mem_range.1 hi; omega)]
    · push_cast; ring
  have hRS' : R S' = R S + 2 * N / n.centralBinom := by
    rw [hR]; simp only
    rw [hS'adv, add_sub_right_comm, add_div, mul_div_assoc, hgw]; ring
  have hS' : 2 * R S' - S'.nodes / n.centralBinom = oddDual n n' 2 := by
    rw [hRS', t2, ← hS]; push_cast; ring
  -- the number of balanced nodes at the last level
  have hNbound : 1 / 2 - 1 / (4 * (centralProb (n' + 1) / centralProb n')) ≤ 2 * N / (n.centralBinom : ℝ) := by
    have h1 := le_oddDual n n' 2 (S := S.sup P) (by rw [Shape.depth_sup]; omega)
    have h2 : splitGain (n + n') (n - 1) * ((n - 1).centralBinom - N) ≤ adv (n + n') (S.sup P) - adv (n + n') S := by
      rw [adv, adv, ← sum_sub_distrib]
      have h7 : ∀ i ∈ range (n + n' + 1), 0 ≤ ((S.sup P).bal (2 * i) 0 : ℝ) * splitGain (n + n') i -
          (S.bal (2 * i) 0 : ℝ) * splitGain (n + n') i := by
        intro i _
        rw [← sub_mul]
        refine mul_nonneg (sub_nonneg.2 ?_) (splitGain_pos _ _).le
        exact_mod_cast (Shape.le_sup_left S P).bal_le _ _
      refine le_trans ?_ (single_le_sum h7 (mem_range.2 (show n - 1 < n + n' + 1 by omega)))
      have h8 : ((n - 1).centralBinom : ℝ) ≤ (S.sup P).bal (2 * (n - 1)) 0 := by
        rw [← p3 (n - 1) le_rfl]; exact_mod_cast (Shape.le_sup_right S P).bal_le _ _
      rw [← sub_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (by linarith) (splitGain_pos _ _).le
    have h3 : ((S.sup P).nodes : ℝ) ≤ S.nodes + P.nodes := by
      have := S.nodes_sup P
      exact_mod_cast (by omega : (S.sup P).nodes ≤ S.nodes + P.nodes)
    have h4 : ((S.sup P).nodes : ℝ) / n.centralBinom ≤ S.nodes / n.centralBinom + 1 := by
      have := div_le_div_of_nonneg_right h3 hc.le
      rw [add_div] at this; linarith
    have h5 : splitGain (n + n') (n - 1) / (centralProb n * centralProb n') =
        4 * (centralProb (n' + 1) / centralProb n') / n.centralBinom := by
      have a1 := (centralProb_pos n).ne'
      have a2 := (centralProb_pos n').ne'
      have a3 : (4 : ℝ) ^ n = 4 ^ (n - 1) * 4 := by rw [← pow_succ]; congr 1; omega
      rw [splitGain, centralBinom_eq, show n + n' - (n - 1) = n' + 1 by omega, a3]; field_simp
    set r := centralProb (n' + 1) / centralProb n' with hr
    have hr0 : 0 < r := div_pos (centralProb_pos _) (centralProb_pos _)
    have h6 := div_le_div_of_nonneg_right h2 hw.le
    rw [mul_div_right_comm, h5] at h6
    have h7 : R (S.sup P) - R S = (adv (n + n') (S.sup P) - adv (n + n') S) / (centralProb n * centralProb n') := by
      rw [hR]; ring
    have h8 : 2 * (4 * r / n.centralBinom * ((n - 1).centralBinom - N)) ≤ 1 := by
      have : 2 * R (S.sup P) - (S.sup P).nodes / n.centralBinom ≤ oddDual n n' 2 := h1
      linarith
    have h9 : (n.centralBinom : ℝ) ≤ 4 * (n - 1).centralBinom := by
      have := (centralBinom_succ_bounds (n - 1)).2
      rw [Nat.sub_add_cancel hn] at this
      exact_mod_cast this
    rw [div_sub_div _ _ (by norm_num) (by positivity), div_le_div_iff₀ (by positivity) hc]
    have h10 : 8 * r * ((n - 1).centralBinom - N) ≤ n.centralBinom := by
      have e : 2 * (4 * r / n.centralBinom * ((n - 1).centralBinom - N)) =
          8 * r * ((n - 1).centralBinom - N) / n.centralBinom := by ring
      rw [e, div_le_one hc] at h8; exact h8
    have h11 := mul_le_mul_of_nonneg_left h9 hr0.le
    linarith
  have hN1 : 2 * N / (n.centralBinom : ℝ) ≤ 1 := by
    rw [div_le_one hc]
    have h1 := bal_le_centralBinom S (n - 1)
    have h2 := (centralBinom_succ_bounds (n - 1)).1
    rw [Nat.sub_add_cancel hn] at h2
    exact_mod_cast (by omega : 2 * N ≤ n.centralBinom)
  refine ⟨R S, R S', hx1, hx0, by rw [hRS']; linarith, by rw [hRS']; linarith, fun l _ => ⟨?_, ?_⟩⟩
  · have := le_oddDual n n' l hSd
    rw [← hS]; linarith
  · have := le_oddDual n n' l (S := S') (by omega)
    rw [← hS']; linarith

theorem tendsto_oddDual {l : ℝ} (hl : 0 ≤ l) : Tendsto (fun N : ℕ => oddDual N N l) atTop (𝓝 (limitDual l)) := by
  rw [Metric.tendsto_atTop']
  intro δ hδ
  have h := (tendsto_id.prodMk tendsto_id : Tendsto (fun N : ℕ => (N, N)) atTop (atTop ×ˢ atTop)).eventually
    (oddDual_close l (half_pos hδ))
  obtain ⟨N, hN⟩ := eventually_atTop.1 h
  exact ⟨N, fun k hk => by
    rw [Real.dist_eq]; exact (hN k hk.le l hl le_rfl).trans_lt (half_lt_self hδ)⟩

/-- The interval on which `F` has the slope `2`. -/
theorem exists_linear_interval : ∃ z₀ : ℝ, ∀ z ∈ Set.Icc z₀ (z₀ + 1 / 4), leadF z = leadF z₀ + 2 * (z - z₀) := by
  choose x y h1 h2 h3 h4 h5 using fun N : ℕ => exists_two_optima (Nat.succ_pos N) (Nat.succ_pos N)
  have hr : Tendsto (fun N : ℕ => 1 / 2 - 1 / (4 * (centralProb (N + 1 + 1) / centralProb (N + 1)))) atTop
      (𝓝 (1 / 2 - 1 / (4 * 1))) := by
    have h6 := (tendsto_centralProb_add 1).comp (tendsto_add_atTop_nat 1)
    exact tendsto_const_nhds.sub (tendsto_const_nhds.div (h6.const_mul 4) (by norm_num))
  have hy : ∀ᶠ N in atTop, y N ∈ Set.Icc (-1 : ℝ) 1 := by
    filter_upwards [hr.eventually (lt_mem_nhds (show (0 : ℝ) < 1 / 2 - 1 / (4 * 1) by norm_num))] with N hN
    exact ⟨by linarith [h1 N, h4 N], h3 N⟩
  have hxy : ∃ᶠ N in atTop, (x N, y N) ∈ Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1 :=
    (hy.mono fun N hN => ⟨⟨by linarith [h1 N], by linarith [h2 N]⟩, hN⟩).frequently
  obtain ⟨⟨a, b⟩, -, φ, hφ, hlim⟩ := (isCompact_Icc.prod isCompact_Icc).tendsto_subseq' hxy
  have ha : Tendsto (fun N => x (φ N)) atTop (𝓝 a) := (continuous_fst.tendsto (a, b)).comp hlim
  have hb : Tendsto (fun N => y (φ N)) atTop (𝓝 b) := (continuous_snd.tendsto (a, b)).comp hlim
  have hab : a + 1 / 4 ≤ b := by
    have h6 := ha.add (hr.comp hφ.tendsto_atTop)
    have h7 := le_of_tendsto_of_tendsto' h6 hb fun N => h4 (φ N)
    norm_num at h7 ⊢; linarith
  have hsub : ∀ {l : ℝ}, 0 ≤ l → Tendsto (fun N => oddDual (φ N + 1) (φ N + 1) l) atTop (𝓝 (limitDual l)) :=
    fun hl => ((tendsto_oddDual hl).comp (tendsto_add_atTop_nat 1)).comp hφ.tendsto_atTop
  have hA : ∀ l : ℝ, 0 ≤ l → limitDual 2 + (l - 2) * a ≤ limitDual l := fun l hl =>
    le_of_tendsto_of_tendsto' ((hsub (by norm_num)).add (ha.const_mul (l - 2))) (hsub hl) fun N => (h5 (φ N) l hl).1
  have hB : ∀ l : ℝ, 0 ≤ l → limitDual 2 + (l - 2) * b ≤ limitDual l := fun l hl =>
    le_of_tendsto_of_tendsto' ((hsub (by norm_num)).add (hb.const_mul (l - 2))) (hsub hl) fun N => (h5 (φ N) l hl).2
  have key : ∀ z ∈ Set.Icc a (a + 1 / 4), leadF z = 2 * z - limitDual 2 := by
    intro z hz
    refine le_antisymm (leadF_le fun l hl => ?_) (le_leadF z (by norm_num))
    rcases le_total l 2 with h | h
    · have := mul_le_mul_of_nonneg_left hz.1 (sub_nonneg.2 h)
      linarith [hA l hl]
    · have := mul_le_mul_of_nonneg_left (hz.2.trans hab) (sub_nonneg.2 h)
      linarith [hB l hl]
  refine ⟨a, fun z hz => ?_⟩
  rw [key z hz, key a ⟨le_rfl, by linarith⟩]; ring

theorem leadF_not_exponential : ¬ ∃ c : ℝ, ∀ z : ℝ, (4 : ℝ) ^ (-z) * leadF z = c := by
  rintro ⟨c, hc⟩
  obtain ⟨a, ha⟩ := exists_linear_interval
  have h1 : ∀ s : ℝ, leadF (a + s) = (4 : ℝ) ^ s * leadF a := by
    intro s
    have h2 := (hc (a + s)).trans (hc a).symm
    rw [show -(a + s) = -a + -s by ring, Real.rpow_add (by norm_num), Real.rpow_neg (by norm_num) s] at h2
    have h3 : (0 : ℝ) < 4 ^ (-a) := by positivity
    have h4 : (0 : ℝ) < 4 ^ s := by positivity
    field_simp at h2; linarith
  have h2 := h1 (1 / 8)
  have h3 := h1 (1 / 4)
  rw [ha _ ⟨by linarith, by linarith⟩] at h2 h3
  rw [show (1 / 4 : ℝ) = 1 / 8 + 1 / 8 by norm_num, Real.rpow_add (by norm_num)] at h3
  set x := (4 : ℝ) ^ (1 / 8 : ℝ)
  have h5 : x * (x * leadF a) = x * leadF a + 2 * (1 / 8) := by
    have : x * leadF a = leadF a + 2 * (1 / 8) := by linarith
    linarith
  have h6 : x = 1 := by
    have h7 : x * leadF a = leadF a + 1 / 4 := by linarith
    rw [h7] at h5
    linarith
  rw [h6] at h2; linarith

/-! ## The rate of convergence -/

theorem windowDual_scale (K : ℕ) (l : ℝ) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    windowDual K (θ * l) ≤ θ * windowDual K l := by
  have h2 : ∑ k : Fin (4 * K + 1), best (fun j => θ * l * winRew K j) (4 * K + 1) (rootMargin K k) ≤
      θ * ∑ k : Fin (4 * K + 1), best (fun j => l * winRew K j) (4 * K + 1) (rootMargin K k) := by
    rw [mul_sum]
    refine sum_le_sum fun k _ => ?_
    simp only [mul_assoc θ l]
    exact best_scale (fun j => l * winRew K j) h0 h1 _ _
  have h3 := div_le_div_of_nonneg_right h2 (show (0 : ℝ) ≤ 4 ^ K by positivity)
  rw [mul_div_assoc] at h3
  rw [windowDual, windowDual]; linarith

/-- The finite minima converge to `F` at the rate `2^(-K)`. -/
theorem windowCost_close (H : ℕ) : ∃ K₀ : ℕ, ∀ K : ℕ, K₀ ≤ K → ∀ z : ℝ, |z| ≤ H →
    windowCost K z ≠ ⊤ ∧ |(windowCost K z).toReal - leadF z| ≤ 9 * (2 : ℝ) ^ (-(K : ℝ)) := by
  set L : ℝ := 2 * 4 ^ (H + 1 + 1) with hL
  have hL0 : 0 < L := by positivity
  obtain ⟨K₁, hK₁⟩ := exists_window L one_pos
  refine ⟨max K₁ H, fun K hK z hz => ?_⟩
  have hKL := (hK₁ K (by omega)).1
  have hz' := (abs_le.1 hz).2
  have hKH : (H : ℝ) ≤ K := by exact_mod_cast (by omega : H ≤ K)
  obtain ⟨μ, -, -, h1, h2, ⟨κ, k0, h3⟩, h4⟩ := windowCost_eq (feasible_of_le (K := K) (z := z) (by linarith))
  refine ⟨by rw [h1]; exact ENNReal.ofReal_ne_top, ?_⟩
  rw [h1, ENNReal.toReal_ofReal h2]
  have h5 : windowErr K ≤ 9 * (2 : ℝ) ^ (-(K : ℝ)) := by
    rw [Real.rpow_neg (by norm_num), Real.rpow_natCast]; exact windowErr_le K
  have h6 := limitDual_growth (H + 1) hL0.le
  push_cast at h6
  have hκ : κ ≤ L := by
    by_contra hh
    push Not at hh
    have h7 := windowDual_scale K κ (θ := L / κ) (by positivity) ((div_le_one (hL0.trans hh)).2 hh.le)
    rw [div_mul_cancel₀ _ (hL0.trans hh).ne'] at h7
    have h8 := (limitDual_bounds hL0.le hKL).2
    have h9 : L * (H + 1 / 2) ≤ L / κ * windowDual K κ := by
      have : (4 : ℝ) ^ (H + 1 + 1) = L / 2 := by rw [hL]; ring
      rw [this] at h6; linarith
    rw [div_mul_eq_mul_div, le_div_iff₀ (hL0.trans hh), mul_assoc] at h9
    have h10 := le_of_mul_le_mul_left h9 hL0
    have h11 := mul_le_mul_of_nonneg_left hz' k0
    linarith [hL0.trans hh]
  rw [abs_le]
  constructor
  · have : leadF z ≤ forestCost K μ + windowErr K := by
      refine leadF_le fun l hl => ?_
      by_cases hlL : l ≤ L
      · linarith [h4 l hl, (limitDual_bounds hl (hlL.trans hKL)).1]
      · push Not at hlL
        have h7 := limitDual_growth (H + 1) hl
        push_cast at h7
        have h8 := mul_le_mul_of_nonneg_left hz' hl
        have : (4 : ℝ) ^ (H + 1 + 1) = L / 2 := by rw [hL]; ring
        rw [this] at h7
        linarith [windowErr_nonneg K]
    linarith
  · have h7 := le_leadF z k0
    have h8 := (limitDual_bounds k0 (hκ.trans hKL)).2
    linarith [windowErr_nonneg K]

end VoteTrees
