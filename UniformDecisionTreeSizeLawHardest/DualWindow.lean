/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import UniformDecisionTreeSizeLawHardest.Window
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Order.Filter.AtTopBot.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The odd vote at a price, compared with the window

The comparisons (10) and (11) of Section 12 of the written proof, at a fixed price instead of a fixed reward. Here
`m = n + n'`, one split costs `1 / c_n`, and the advantage is measured from `C_m(n)` in the unit `u_n u_{n'}`. The value of
the odd vote at the price `l` lies between two sums over the prefixes at depth `2 (n - K)`, which differ by
the cost of a band of prefixes. Both tend to the value `Ψ_K` of the window, up to an error of order `K 4^(-K)`.
-/

@[expose] public section

noncomputable section

namespace VoteTrees

open Finset Filter Topology

/-- The gain of a node of margin zero at depth `j` for the vote of `2m + 1` bits. -/
def gainAt (m j : ℕ) : ℝ := if Even j then splitGain m (j / 2) else 0

theorem gainAt_nonneg (m j : ℕ) : 0 ≤ gainAt m j := by
  unfold gainAt; split_ifs
  · exact (splitGain_pos _ _).le
  · exact le_rfl

theorem gainAt_even (m i : ℕ) : gainAt m (2 * i) = splitGain m i := by
  rw [gainAt, ite_eq_left ⟨i, by ring⟩]; congr 1; omega

theorem gainAt_odd (m i : ℕ) : gainAt m (2 * i + 1) = 0 := by rw [gainAt, ite_eq_right (by simp)]

theorem sum_gainAt (m M : ℕ) (b : ℕ → ℝ) :
    ∑ j ∈ range (2 * M), gainAt m j * b j = ∑ i ∈ range M, splitGain m i * b (2 * i) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [show 2 * (M + 1) = 2 * M + 1 + 1 by ring, sum_range_succ, sum_range_succ, sum_range_succ, ih, gainAt_even,
      gainAt_odd]; ring

/-- The price per unit of advantage that belongs to the normalized price `1`. -/
def unitPrice (n n' : ℕ) : ℝ := (n.centralBinom : ℝ) / (centralProb n * centralProb n')

theorem centralBinom_pos' (n : ℕ) : (0 : ℝ) < n.centralBinom := by exact_mod_cast n.centralBinom_pos

theorem unitPrice_pos (n n' : ℕ) : 0 < unitPrice n n' :=
  div_pos (centralBinom_pos' n) (mul_pos (centralProb_pos n) (centralProb_pos n'))

theorem unitPrice_eq (n n' : ℕ) : unitPrice n n' = 4 ^ n / centralProb n' := by
  have := centralProb_pos n
  have := centralProb_pos n'
  rw [unitPrice, centralBinom_eq]; field_simp

theorem unitPrice_mul_splitGain (n n' : ℕ) : unitPrice n n' * splitGain (n + n') n = 1 := by
  have := centralProb_pos n'
  rw [unitPrice_eq, splitGain, Nat.add_sub_cancel_left]; field_simp

/-- The largest value of `l (advantage - C_m(n)) / (u_n u_{n'}) - (splits) / c_n` for the vote of `2 (n + n') + 1` bits. -/
def oddDual (n n' : ℕ) (l : ℝ) : ℝ :=
  best (fun j => l * unitPrice n n' * gainAt (n + n') j) (2 * (n + n') + 1) 0 / n.centralBinom -
    l * (arcMass (n + n') n / (centralProb n * centralProb n'))

/-- The normalized value of one shape. -/
theorem val_gainAt (m : ℕ) (c : ℝ) {S : Shape} (h : S.depth ≤ 2 * m + 1) :
    S.val (fun j => c * gainAt m j) 0 = c * adv m S - S.nodes := by
  rw [S.val_eq _ _ (show S.depth ≤ 2 * (m + 1) by omega), adv, mul_sum]
  have e : ∑ j ∈ range (2 * (m + 1)), c * gainAt m j * (S.bal j 0 : ℝ) =
      ∑ j ∈ range (2 * (m + 1)), gainAt m j * (c * S.bal j 0 : ℝ) := sum_congr rfl fun j _ => by ring
  rw [e, sum_gainAt]
  congr 1
  exact sum_congr rfl fun j _ => by ring

theorem le_oddDual (n n' : ℕ) (l : ℝ) {S : Shape} (h : S.depth ≤ 2 * (n + n') + 1) :
    l * ((adv (n + n') S - arcMass (n + n') n) / (centralProb n * centralProb n')) - S.nodes / n.centralBinom ≤
      oddDual n n' l := by
  have h1 := S.val_le_best (fun j => l * unitPrice n n' * gainAt (n + n') j) 0 h
  rw [val_gainAt _ _ h] at h1
  have h2 := div_le_div_of_nonneg_right h1 (centralBinom_pos' n).le
  have h3 := centralBinom_pos' n
  have h4 : (l * unitPrice n n' * adv (n + n') S - S.nodes) / n.centralBinom =
      l * (adv (n + n') S / (centralProb n * centralProb n')) - S.nodes / n.centralBinom := by
    rw [unitPrice]; field_simp
  rw [h4] at h2
  rw [oddDual, sub_div, mul_sub]; linarith

theorem exists_eq_oddDual (n n' : ℕ) (l : ℝ) : ∃ S : Shape, S.depth ≤ 2 * (n + n') + 1 ∧
    S.val (fun j => l * unitPrice n n' * gainAt (n + n') j) 0 =
      best (fun j => l * unitPrice n n' * gainAt (n + n') j) (2 * (n + n') + 1) 0 ∧
    l * ((adv (n + n') S - arcMass (n + n') n) / (centralProb n * centralProb n')) - S.nodes / n.centralBinom =
      oddDual n n' l := by
  obtain ⟨S, s1, s2⟩ := exists_val_eq_best (fun j => l * unitPrice n n' * gainAt (n + n') j) (2 * (n + n') + 1) 0
  refine ⟨S, s1, s2, ?_⟩
  rw [oddDual, ← s2, val_gainAt _ _ s1]
  have h3 := centralBinom_pos' n
  rw [unitPrice]; field_simp; ring

/-- The rewards of the window for finite `n'`. -/
def tailRew (n' K j : ℕ) : ℝ := winRew K j * (centralProb (n' + K - j / 2) / centralProb n')

theorem tailRew_nonneg (n' K j : ℕ) : 0 ≤ tailRew n' K j :=
  mul_nonneg (winRew_nonneg K j) (div_pos (centralProb_pos _) (centralProb_pos _)).le

theorem tail_eq {n n' K : ℕ} (hK : K ≤ n) (j : ℕ) :
    unitPrice n n' * gainAt (n + n') (j + 2 * (n - K)) = tailRew n' K j := by
  have hu := centralProb_pos n'
  rw [tailRew]
  rcases Nat.even_or_odd' j with ⟨l, rfl | rfl⟩
  · rw [show 2 * l + 2 * (n - K) = 2 * (l + (n - K)) by ring, gainAt_even, winRew_even, unitPrice_eq, splitGain,
      show n + n' - (l + (n - K)) = n' + K - 2 * l / 2 by omega]
    have e : (4 : ℝ) ^ n = 4 ^ ((K : ℤ) - l) * 4 ^ (l + (n - K)) := by
      rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (by norm_num)]
      congr 1; push_cast [Nat.cast_sub hK]; ring
    rw [e]; field_simp
  · rw [show 2 * l + 1 + 2 * (n - K) = 2 * (l + (n - K)) + 1 by ring, gainAt_odd, winRew_odd]; ring

/-- Beyond the window no node pays for itself. -/
theorem tail_le_one {n n' K : ℕ} (hK : K ≤ n) {l : ℝ} (h0 : 0 ≤ l) (h1 : l ≤ 2 ^ (K + 1)) {j : ℕ}
    (hj : j < 2 * n' - 2 * K) : l * tailRew n' K (j + (4 * K + 1)) ≤ 1 := by
  rw [← tail_eq hK]
  rcases Nat.even_or_odd' (j + (4 * K + 1) + 2 * (n - K)) with ⟨i, hi | hi⟩
  · rw [hi, gainAt_even]
    obtain ⟨b, hb⟩ : ∃ b, i = n + (K + 1 + b) := ⟨i - n - (K + 1), by omega⟩
    have h2 := splitGain_le_pow (m := n + n') (i := n) (k := K + 1 + b) (by omega)
    rw [← hb] at h2
    have h3 := unitPrice_mul_splitGain n n'
    have h4 := unitPrice_pos n n'
    have h5 := mul_le_mul_of_nonneg_left h2 h4.le
    rw [h3] at h5
    have h6 : (1 : ℝ) ≤ 2 ^ b := one_le_pow₀ (by norm_num)
    have h7 : l ≤ 2 ^ (K + 1 + b) := by
      rw [pow_add]; exact h1.trans (le_mul_of_one_le_right (by positivity) h6)
    have h8 := mul_le_mul_of_nonneg_right h7 (mul_pos h4 (splitGain_pos (n + n') i)).le
    linarith
  · rw [hi, gainAt_odd]; simp

/-- The sum over the prefixes as a sum over the roots of the window. -/
theorem spread_window {K M : ℕ} (hM : 2 * K ≤ M) (h : ℤ → ℝ) (hh : ∀ s : ℤ, (4 * K + 1 : ℕ) ≤ |s| → h s = 0) :
    spread h (2 * M) 0 = ∑ k : Fin (4 * K + 1), ((2 * M).choose (M - 2 * K + k) : ℝ) * h (rootMargin K k) := by
  simp only [rootMargin]
  rw [spread_eq, Fin.sum_univ_eq_sum_range
    (fun k => ((2 * M).choose (M - 2 * K + k) : ℝ) * h (2 * ((k : ℤ) - 2 * (K : ℤ)))) (4 * K + 1)]
  have e : ∑ k ∈ range (4 * K + 1), ((2 * M).choose (M - 2 * K + k) : ℝ) * h (2 * ((k : ℤ) - 2 * (K : ℤ))) =
      ∑ i ∈ (range (4 * K + 1)).image fun k => M - 2 * K + k,
        ((2 * M).choose i : ℝ) * h (0 + 2 * i - ((2 * M : ℕ) : ℤ)) := by
    rw [sum_image (fun a _ b _ hab => by simpa using hab)]
    refine sum_congr rfl fun k _ => ?_
    congr 2
    push_cast [Nat.cast_sub hM]; ring
  rw [e]
  symm
  refine sum_subset (fun i hi => ?_) fun i hi hi' => ?_
  · obtain ⟨k, hk, rfl⟩ := mem_image.1 hi
    have := mem_range.1 hk
    exact mem_range.2 (by omega)
  · have h1 := mem_range.1 hi
    have h2 : i < M - 2 * K ∨ M - 2 * K + (4 * K + 1) ≤ i := by
      by_contra hc
      push Not at hc
      exact hi' (mem_image.2 ⟨i - (M - 2 * K), mem_range.2 (by omega), by omega⟩)
    rw [hh, mul_zero]
    rcases h2 with h2 | h2
    · rw [abs_of_nonpos (by push_cast; omega)]; push_cast; omega
    · rw [abs_of_nonneg (by push_cast; omega)]; push_cast; omega

/-- The common part of the two bounds. -/
def windowValue (n n' K : ℕ) (l : ℝ) : ℝ :=
  ∑ k : Fin (4 * K + 1), ((2 * (n - K)).choose (n - K - 2 * K + k) : ℝ) / n.centralBinom *
      best (fun j => l * tailRew n' K j) (4 * K + 1) (rootMargin K k) -
    l * ((arcMass (n + n') n - arcMass (n + n') (n - K)) / (centralProb n * centralProb n'))

theorem oddDual_bounds {n n' K : ℕ} (hn : 3 * K ≤ n) (hn' : K ≤ n') {l : ℝ} (h0 : 0 ≤ l) (h1 : l ≤ 2 ^ (K + 1)) :
    windowValue n n' K l - (8 * K + 9) * ((n - K).centralBinom / n.centralBinom) ≤ oddDual n n' l ∧
      oddDual n n' l ≤ windowValue n n' K l := by
  set W : ℕ → ℝ := fun j => l * unitPrice n n' * gainAt (n + n') j with hW
  have hW0 : ∀ j, 0 ≤ W j := fun j => mul_nonneg (mul_nonneg h0 (unitPrice_pos _ _).le) (gainAt_nonneg _ _)
  have hc := centralBinom_pos' n
  have htail : (fun j => W (j + 2 * (n - K))) = fun j => l * tailRew n' K j := by
    funext j; rw [hW]; simp only; rw [mul_assoc, tail_eq (by omega)]
  have hR : 2 * (n + n') + 1 = 2 * (n - K) + (4 * K + 1 + (2 * n' - 2 * K)) := by omega
  have hbest : best (fun j => l * tailRew n' K j) (4 * K + 1 + (2 * n' - 2 * K)) =
      best (fun j => l * tailRew n' K j) (4 * K + 1) := by
    funext q
    exact best_add_eq _ _ (fun s => best_eq_zero (fun j hj => tail_le_one (n := n) (by omega) h0 h1 hj) s) q
  have htop : ∑ j ∈ range (2 * (n - K)), W j * (walk j 0 : ℝ) =
      l * unitPrice n n' * arcMass (n + n') (n - K) := by
    have e : ∑ j ∈ range (2 * (n - K)), W j * (walk j 0 : ℝ) =
        ∑ j ∈ range (2 * (n - K)), gainAt (n + n') j * (l * unitPrice n n' * walk j 0) :=
      sum_congr rfl fun j _ => by rw [hW]; ring
    rw [e, sum_gainAt, arcMass, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [walk_even, ← centralBinom_mul_splitGain]; ring
  have hspread := spread_window (K := K) (M := n - K) (by omega) (best (fun j => l * tailRew n' K j) (4 * K + 1))
    fun s hs => best_eq_zero_of_margin _ hs
  have hwin : windowValue n n' K l = (l * unitPrice n n' * arcMass (n + n') (n - K) +
      spread (best (fun j => l * tailRew n' K j) (4 * K + 1)) (2 * (n - K)) 0) / n.centralBinom -
        l * (arcMass (n + n') n / (centralProb n * centralProb n')) := by
    have e : ∑ k : Fin (4 * K + 1), ((2 * (n - K)).choose (n - K - 2 * K + k) : ℝ) / n.centralBinom *
        best (fun j => l * tailRew n' K j) (4 * K + 1) (rootMargin K k) =
        (∑ k : Fin (4 * K + 1), ((2 * (n - K)).choose (n - K - 2 * K + k) : ℝ) *
          best (fun j => l * tailRew n' K j) (4 * K + 1) (rootMargin K k)) / n.centralBinom := by
      rw [sum_div]; exact sum_congr rfl fun k _ => by ring
    rw [windowValue, hspread, e, unitPrice]
    field_simp; ring
  constructor
  · have h2 := le_best_add W (2 * (n - K)) (A := 4 * K) (R := 4 * K + 1) le_rfl 0
    rw [htail, htop] at h2
    have h3 := h2.trans (best_mono W 0 (show 2 * (n - K) + (4 * K + 1) ≤ 2 * (n + n') + 1 by omega))
    have h4 := band_le_central (4 * K) (n - K)
    rw [hwin, oddDual, ← mul_div_assoc (8 * (K : ℝ) + 9), sub_right_comm, ← sub_div]
    refine sub_le_sub_right (div_le_div_of_nonneg_right ?_ hc.le) _
    push_cast at h4
    linarith
  · have h2 := best_add_le hW0 (2 * (n - K)) (4 * K + 1 + (2 * n' - 2 * K)) 0
    rw [htail, htop, hbest, ← hR] at h2
    rw [hwin, oddDual]
    exact sub_le_sub_right (div_le_div_of_nonneg_right h2 hc.le) _

/-! ## Limits of the coefficients -/

theorem tendsto_centralProb_add (a : ℕ) :
    Tendsto (fun n : ℕ => centralProb (n + a) / centralProb n) atTop (𝓝 1) := by
  induction a with
  | zero =>
    refine tendsto_const_nhds.congr fun n => ?_
    rw [add_zero, div_self (centralProb_pos n).ne']
  | succ a ih =>
    have h1 : Tendsto (fun n : ℕ => 1 - 1 / (2 * ((n + a : ℕ) : ℝ) + 2)) atTop (𝓝 (1 - 0)) := by
      refine tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop ?_)
      refine tendsto_atTop_add_const_right _ _ (Tendsto.const_mul_atTop (by norm_num) ?_)
      exact tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat a)
    have h2 := ih.mul h1
    rw [sub_zero, one_mul] at h2
    refine h2.congr fun n => ?_
    have := (centralProb_pos n).ne'
    rw [← add_assoc, centralProb_succ]
    have : (2 * ((n + a : ℕ) : ℝ) + 2) ≠ 0 := by positivity
    field_simp; ring

theorem tendsto_centralProb_shift (a b : ℕ) :
    Tendsto (fun n : ℕ => centralProb (n + a - b) / centralProb n) atTop (𝓝 1) := by
  rcases le_total b a with h | h
  · obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le h
    refine (tendsto_centralProb_add c).congr fun n => ?_
    congr 2; omega
  · obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le h
    have h1 := ((tendsto_centralProb_add c).comp (tendsto_sub_atTop_nat c)).inv₀ one_ne_zero
    rw [inv_one] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop c] with n hn
    simp only [Function.comp]
    rw [inv_div, Nat.sub_add_cancel hn]
    congr 2; omega

theorem tendsto_choose_add (a : ℕ) :
    Tendsto (fun M : ℕ => ((2 * M).choose (M + a) : ℝ) / M.centralBinom) atTop (𝓝 1) := by
  induction a with
  | zero =>
    refine tendsto_const_nhds.congr fun M => ?_
    rw [add_zero, ← Nat.centralBinom_eq_two_mul_choose, div_self (centralBinom_pos' M).ne']
  | succ a ih =>
    have h1 : Tendsto (fun M : ℕ => 1 - (2 * a + 1) / ((M : ℝ) + (a + 1))) atTop (𝓝 (1 - 0)) := by
      refine tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop ?_)
      exact tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    have h2 := ih.mul h1
    rw [sub_zero, one_mul] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_ge_atTop a] with M hM
    have h3 := Nat.choose_succ_right_eq (2 * M) (M + a)
    have h4 : (((2 * M).choose (M + a + 1) : ℕ) : ℝ) * (M + a + 1) = (2 * M).choose (M + a) * (M - a) := by
      have : ((2 * M - (M + a) : ℕ) : ℝ) = M - a := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      rw [← this]; exact_mod_cast h3
    have hc := centralBinom_pos' M
    have h5 : (0 : ℝ) < (M : ℝ) + a + 1 := by positivity
    rw [← add_assoc M a 1, eq_div_iff h5.ne' |>.2 h4]
    field_simp; ring

theorem tendsto_choose_window (K : ℕ) (k : Fin (4 * K + 1)) :
    Tendsto (fun n : ℕ => ((2 * (n - K)).choose (n - K - 2 * K + k) : ℝ) / n.centralBinom) atTop (𝓝 (1 / 4 ^ K)) := by
  have h1 : Tendsto (fun M : ℕ => ((2 * M).choose (M - 2 * K + k) : ℝ) / M.centralBinom) atTop (𝓝 1) := by
    rcases le_total (2 * K) (k : ℕ) with h | h
    · refine (tendsto_choose_add ((k : ℕ) - 2 * K)).congr' ?_
      filter_upwards [eventually_ge_atTop (2 * K)] with M hM
      congr 3; omega
    · refine (tendsto_choose_add (2 * K - (k : ℕ))).congr' ?_
      filter_upwards [eventually_ge_atTop (2 * K)] with M hM
      rw [← Nat.choose_symm (show M + (2 * K - (k : ℕ)) ≤ 2 * M by omega)]
      congr 3; omega
  have h2 := (h1.comp (tendsto_sub_atTop_nat K)).mul ((tendsto_centralProb_shift 0 K).mul_const (1 / 4 ^ K))
  rw [one_mul, one_mul] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_ge_atTop K] with n hn
  simp only [Function.comp, add_zero]
  have hc := centralBinom_pos' (n - K)
  have hu := centralProb_pos n
  have hu' := centralProb_pos (n - K)
  have e : (4 : ℝ) ^ n = 4 ^ (n - K) * 4 ^ K := by rw [← pow_add]; congr 1; omega
  rw [div_mul_eq_mul_div, div_eq_div_iff hc.ne' (centralBinom_pos' n).ne', centralBinom_eq n, centralBinom_eq (n - K), e]
  field_simp

/-- The difference between the finite window and its limit, for the price `1`. -/
def windowGap (K : ℕ) (p : ℕ × ℕ) : ℝ :=
  ∑ k : Fin (4 * K + 1), (((2 * (p.1 - K)).choose (p.1 - K - 2 * K + k) : ℝ) / p.1.centralBinom *
      ∑ j ∈ range (4 * K + 1), 2 ^ j * |tailRew p.2 K j - winRew K j| +
    |((2 * (p.1 - K)).choose (p.1 - K - 2 * K + k) : ℝ) / p.1.centralBinom - 1 / 4 ^ K| *
      ∑ j ∈ range (4 * K + 1), 2 ^ j * winRew K j) +
  |(arcMass (p.1 + p.2) p.1 - arcMass (p.1 + p.2) (p.1 - K)) / (centralProb p.1 * centralProb p.2) - K|

theorem arcMass_window {n n' K : ℕ} (hn : K ≤ n) :
    (arcMass (n + n') n - arcMass (n + n') (n - K)) / (centralProb n * centralProb n') =
      ∑ i ∈ range K, centralProb (n + i - K) / centralProb n * (centralProb (n' + K - i) / centralProb n') := by
  have h1 : arcMass (n + n') n = arcMass (n + n') (n - K) +
      ∑ i ∈ range K, centralProb (n - K + i) * centralProb (n + n' - (n - K + i)) := by
    rw [arcMass, arcMass, ← sum_range_add (fun j => centralProb j * centralProb (n + n' - j)), Nat.sub_add_cancel hn]
  rw [h1, add_sub_cancel_left, sum_div]
  refine sum_congr rfl fun i hi => ?_
  have hi := mem_range.1 hi
  rw [div_mul_div_comm, show n - K + i = n + i - K by omega, show n + n' - (n + i - K) = n' + K - i by omega]

theorem tendsto_windowGap (K : ℕ) : Tendsto (windowGap K) (atTop ×ˢ atTop) (𝓝 0) := by
  have h1 : ∀ k : Fin (4 * K + 1), Tendsto (fun p : ℕ × ℕ =>
      ((2 * (p.1 - K)).choose (p.1 - K - 2 * K + k) : ℝ) / p.1.centralBinom) (atTop ×ˢ atTop) (𝓝 (1 / 4 ^ K)) :=
    fun k => (tendsto_choose_window K k).comp tendsto_fst
  have h2 : ∀ j, Tendsto (fun p : ℕ × ℕ => tailRew p.2 K j) (atTop ×ˢ atTop) (𝓝 (winRew K j)) := by
    intro j
    have := ((tendsto_centralProb_shift K (j / 2)).const_mul (winRew K j)).comp
      (tendsto_snd (f := (atTop : Filter ℕ)) (g := (atTop : Filter ℕ)))
    rw [mul_one] at this; exact this
  have h3 : Tendsto (fun p : ℕ × ℕ => ∑ j ∈ range (4 * K + 1), 2 ^ j * |tailRew p.2 K j - winRew K j|)
      (atTop ×ˢ atTop) (𝓝 0) := by
    have : Tendsto (fun p : ℕ × ℕ => ∑ j ∈ range (4 * K + 1), (2 : ℝ) ^ j * |tailRew p.2 K j - winRew K j|)
        (atTop ×ˢ atTop) (𝓝 (∑ j ∈ range (4 * K + 1), (2 : ℝ) ^ j * |winRew K j - winRew K j|)) :=
      tendsto_finsetSum _ fun j _ => (((h2 j).sub_const _).abs).const_mul _
    simpa using this
  have h4 : Tendsto (fun p : ℕ × ℕ =>
      (arcMass (p.1 + p.2) p.1 - arcMass (p.1 + p.2) (p.1 - K)) / (centralProb p.1 * centralProb p.2))
      (atTop ×ˢ atTop) (𝓝 (K : ℝ)) := by
    have : Tendsto (fun p : ℕ × ℕ => ∑ i ∈ range K, centralProb (p.1 + i - K) / centralProb p.1 *
        (centralProb (p.2 + K - i) / centralProb p.2)) (atTop ×ˢ atTop) (𝓝 (∑ i ∈ range K, (1 : ℝ) * 1)) :=
      tendsto_finsetSum _ fun i _ => ((tendsto_centralProb_shift i K).comp tendsto_fst).mul
        ((tendsto_centralProb_shift K i).comp tendsto_snd)
    simp only [mul_one, sum_const, card_range, nsmul_eq_mul] at this
    refine this.congr' ?_
    filter_upwards [tendsto_fst.eventually (eventually_ge_atTop K)] with p hp
    rw [arcMass_window hp]
  have h5 := (tendsto_finsetSum univ fun k (_ : k ∈ univ) =>
    ((h1 k).mul h3).add ((((h1 k).sub_const (1 / 4 ^ K)).abs).mul_const (∑ j ∈ range (4 * K + 1), 2 ^ j * winRew K j))).add
      ((h4.sub_const (K : ℝ)).abs)
  simp only [sub_self, abs_zero, mul_zero, zero_mul, add_zero, sum_const_zero] at h5
  exact h5

theorem windowValue_close (K : ℕ) (p : ℕ × ℕ) {l : ℝ} (h0 : 0 ≤ l) :
    |windowValue p.1 p.2 K l - windowDual K l| ≤ l * windowGap K p := by
  set a : Fin (4 * K + 1) → ℝ := fun k => ((2 * (p.1 - K)).choose (p.1 - K - 2 * K + k) : ℝ) / p.1.centralBinom with ha
  set Y := ∑ j ∈ range (4 * K + 1), 2 ^ j * |tailRew p.2 K j - winRew K j| with hY
  set X := ∑ j ∈ range (4 * K + 1), 2 ^ j * winRew K j with hX
  set Z := (arcMass (p.1 + p.2) p.1 - arcMass (p.1 + p.2) (p.1 - K)) / (centralProb p.1 * centralProb p.2) with hZ
  have h1 : ∀ k, |a k * best (fun j => l * tailRew p.2 K j) (4 * K + 1) (rootMargin K k) -
      best (fun j => l * winRew K j) (4 * K + 1) (rootMargin K k) / 4 ^ K| ≤
      l * (a k * Y + |a k - 1 / 4 ^ K| * X) := by
    intro k
    have a0 : 0 ≤ a k := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have hs : ∀ u v : ℕ → ℝ, ∑ j ∈ range (4 * K + 1), 2 ^ j * |l * u j - l * v j| =
        l * ∑ j ∈ range (4 * K + 1), 2 ^ j * |u j - v j| := by
      intro u v
      rw [mul_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [← mul_sub, abs_mul, abs_of_nonneg h0]; ring
    have b1 := best_sub_le (fun j => l * tailRew p.2 K j) (fun j => l * winRew K j) (4 * K + 1) (rootMargin K k)
    have b2 := best_sub_le (fun j => l * winRew K j) (fun j => l * tailRew p.2 K j) (4 * K + 1) (rootMargin K k)
    rw [hs] at b1 b2
    have e : ∑ j ∈ range (4 * K + 1), (2 : ℝ) ^ j * |winRew K j - tailRew p.2 K j| = Y :=
      sum_congr rfl fun j _ => by rw [abs_sub_comm]
    rw [e] at b2
    have b3 := best_le_sum (fun j => mul_nonneg h0 (winRew_nonneg K j)) (4 * K + 1) (rootMargin K k)
    have e2 : ∑ j ∈ range (4 * K + 1), (2 : ℝ) ^ j * (l * winRew K j) = l * X := by
      rw [hX, mul_sum]; exact sum_congr rfl fun j _ => by ring
    rw [e2] at b3
    have b4 := best_nonneg (fun j => l * winRew K j) (4 * K + 1) (rootMargin K k)
    set B' := best (fun j => l * tailRew p.2 K j) (4 * K + 1) (rootMargin K k)
    set B := best (fun j => l * winRew K j) (4 * K + 1) (rootMargin K k)
    have e3 : a k * B' - B / 4 ^ K = a k * (B' - B) + (a k - 1 / 4 ^ K) * B := by ring
    rw [e3]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg a0, abs_of_nonneg b4]
    have c1 : |B' - B| ≤ l * Y := abs_le.2 ⟨by linarith, by linarith⟩
    have c2 := mul_le_mul_of_nonneg_left c1 a0
    have c3 := mul_le_mul_of_nonneg_left b3 (abs_nonneg (a k - 1 / 4 ^ K))
    linarith
  have e : windowValue p.1 p.2 K l - windowDual K l =
      ∑ k, (a k * best (fun j => l * tailRew p.2 K j) (4 * K + 1) (rootMargin K k) -
        best (fun j => l * winRew K j) (4 * K + 1) (rootMargin K k) / 4 ^ K) - l * (Z - K) := by
    rw [windowValue, windowDual, sum_sub_distrib, sum_div]; ring
  rw [e]
  refine (abs_sub _ _).trans ?_
  have h2 := (abs_sum_le_sum_abs (fun k => a k * best (fun j => l * tailRew p.2 K j) (4 * K + 1) (rootMargin K k) -
        best (fun j => l * winRew K j) (4 * K + 1) (rootMargin K k) / 4 ^ K) univ).trans (sum_le_sum fun k _ => h1 k)
  rw [← mul_sum] at h2
  rw [abs_mul l, abs_of_nonneg h0, windowGap, mul_add]
  exact add_le_add h2 le_rfl

/-- The error of the window. -/
def windowErr (K : ℕ) : ℝ := (8 * K + 9) / 4 ^ K

/-- The comparison of the odd vote with the window, uniformly in the price. -/
theorem oddDual_window (K : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ p : ℕ × ℕ in atTop ×ˢ atTop, ∀ l : ℝ, 0 ≤ l → l ≤ 2 ^ (K + 1) →
      windowDual K l - windowErr K - δ ≤ oddDual p.1 p.2 l ∧ oddDual p.1 p.2 l ≤ windowDual K l + δ := by
  have h1 : Tendsto (fun p : ℕ × ℕ => (2 : ℝ) ^ (K + 1) * windowGap K p) (atTop ×ˢ atTop) (𝓝 0) := by
    simpa using (tendsto_windowGap K).const_mul ((2 : ℝ) ^ (K + 1))
  have h2 : Tendsto (fun p : ℕ × ℕ => (8 * (K : ℝ) + 9) * ((p.1 - K).centralBinom / p.1.centralBinom))
      (atTop ×ˢ atTop) (𝓝 (windowErr K)) := by
    have h3 := ((tendsto_choose_window K ⟨2 * K, by omega⟩).const_mul (8 * (K : ℝ) + 9)).comp
      (tendsto_fst (f := (atTop : Filter ℕ)) (g := (atTop : Filter ℕ)))
    rw [windowErr, div_eq_mul_one_div]
    refine h3.congr' ?_
    filter_upwards [tendsto_fst.eventually (eventually_ge_atTop (3 * K))] with p hp
    simp only [Function.comp]
    rw [Nat.centralBinom_eq_two_mul_choose (p.1 - K), show p.1 - K - 2 * K + 2 * K = p.1 - K by omega]
  filter_upwards [h1.eventually (gt_mem_nhds (show (0 : ℝ) < δ / 2 by positivity)),
    h2.eventually (gt_mem_nhds (show windowErr K < windowErr K + δ / 2 by linarith)),
    tendsto_fst.eventually (eventually_ge_atTop (3 * K)), tendsto_snd.eventually (eventually_ge_atTop K)]
    with p p1 p2 p3 p4 l l0 l1
  obtain ⟨b1, b2⟩ := oddDual_bounds p3 p4 l0 l1
  have b3 := windowValue_close K p l0
  have b4 : 0 ≤ windowGap K p := by
    unfold windowGap
    refine add_nonneg (sum_nonneg fun k _ => add_nonneg (mul_nonneg (by positivity) (sum_nonneg fun _ _ => by positivity))
      (mul_nonneg (abs_nonneg _) (sum_nonneg fun j _ => mul_nonneg (by positivity) (winRew_nonneg K j)))) (abs_nonneg _)
  have b5 := mul_le_mul_of_nonneg_right l1 b4
  rw [abs_le] at b3
  constructor <;> linarith [b3.1, b3.2]

end VoteTrees
