/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import UniformDecisionTreeSizeLawHardest.DualWindow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The limit of the odd vote

The limit in Section 12 of the written proof. The values at a price converge, uniformly on bounded sets of prices, to a
function `limitDual`, and `leadF z = sup_{l ≥ 0} (l z - limitDual l)` is the limit of the optimal sizes. The bound for the
optimal prices replaces the bound for the slopes of the finite problems.
-/

@[expose] public section

noncomputable section

namespace VoteTrees

open Finset Filter Topology

theorem windowErr_le (K : ℕ) : windowErr K ≤ 9 / 2 ^ K := by
  have h1 : ((K + 1 : ℕ) : ℝ) ≤ ((2 ^ K : ℕ) : ℝ) := by exact_mod_cast K.lt_two_pow_self
  push_cast at h1
  have h2 : (4 : ℝ) ^ K = 2 ^ K * 2 ^ K := by rw [← mul_pow]; norm_num
  have h3 : (0 : ℝ) < 2 ^ K := by positivity
  rw [windowErr, h2, div_le_div_iff₀ (by positivity) h3]
  nlinarith

theorem windowErr_nonneg (K : ℕ) : 0 ≤ windowErr K := by unfold windowErr; positivity

theorem exists_window (L : ℝ) {δ : ℝ} (hδ : 0 < δ) : ∃ K₀ : ℕ, ∀ K, K₀ ≤ K → L ≤ 2 ^ (K + 1) ∧ windowErr K ≤ δ := by
  obtain ⟨a, ha⟩ := pow_unbounded_of_one_lt L (show (1 : ℝ) < 2 by norm_num)
  obtain ⟨b, hb⟩ := pow_unbounded_of_one_lt (9 / δ) (show (1 : ℝ) < 2 by norm_num)
  refine ⟨max a b, fun K hK => ⟨ha.le.trans (pow_le_pow_right₀ (by norm_num) (by omega)), (windowErr_le K).trans ?_⟩⟩
  have h1 : (2 : ℝ) ^ b ≤ 2 ^ K := pow_le_pow_right₀ (by norm_num) (by omega)
  rw [div_lt_iff₀ hδ] at hb
  rw [div_le_iff₀ (by positivity)]
  nlinarith

/-- Two windows give nearly the same value. -/
theorem windowDual_compare {K L : ℕ} {l : ℝ} (h0 : 0 ≤ l) (hK : l ≤ 2 ^ (K + 1)) (hL : l ≤ 2 ^ (L + 1)) :
    windowDual K l - windowErr K ≤ windowDual L l := by
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  obtain ⟨p, h1, h2⟩ := ((oddDual_window K (half_pos hδ)).and (oddDual_window L (half_pos hδ))).exists
  linarith [(h1 l h0 hK).1, (h2 l h0 hL).2]

/-- `Ψ(l)`, the limit of the values at the price `l`. -/
def limitDual (l : ℝ) : ℝ := ⨅ K : {K : ℕ // l ≤ 2 ^ (K + 1)}, windowDual K l

theorem limitDual_bounds {K : ℕ} {l : ℝ} (h0 : 0 ≤ l) (hK : l ≤ 2 ^ (K + 1)) :
    windowDual K l - windowErr K ≤ limitDual l ∧ limitDual l ≤ windowDual K l := by
  haveI : Nonempty {K : ℕ // l ≤ 2 ^ (K + 1)} := ⟨⟨K, hK⟩⟩
  have h1 : ∀ L : {K : ℕ // l ≤ 2 ^ (K + 1)}, windowDual K l - windowErr K ≤ windowDual L l :=
    fun L => windowDual_compare h0 hK L.2
  exact ⟨le_ciInf h1, ciInf_le ⟨_, by rintro _ ⟨L, rfl⟩; exact h1 L⟩ (⟨K, hK⟩ : {K : ℕ // l ≤ 2 ^ (K + 1)})⟩

/-- The values of the odd vote converge uniformly on bounded sets of prices. -/
theorem oddDual_close (L : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ p : ℕ × ℕ in atTop ×ˢ atTop, ∀ l : ℝ, 0 ≤ l → l ≤ L → |oddDual p.1 p.2 l - limitDual l| ≤ δ := by
  obtain ⟨K, hK⟩ := exists_window L (half_pos hδ)
  obtain ⟨h1, h2⟩ := hK K le_rfl
  filter_upwards [oddDual_window K (half_pos hδ)] with p hp l h0 hl
  obtain ⟨h3, h4⟩ := hp l h0 (hl.trans h1)
  obtain ⟨h5, h6⟩ := limitDual_bounds h0 (hl.trans h1)
  rw [abs_le]; constructor <;> linarith

/-- For every fixed `h` the value is at least `l h - 4^(h + 1)` once `n` and `n'` are large. -/
theorem oddDual_growth (h : ℕ) :
    ∀ᶠ p : ℕ × ℕ in atTop ×ˢ atTop, ∀ l : ℝ, 0 ≤ l → l * h - 4 ^ (h + 1) ≤ oddDual p.1 p.2 l := by
  have h1 : Tendsto (fun p : ℕ × ℕ => ∑ i ∈ range (h + 1), centralProb (p.1 + i) / centralProb p.1 *
      (centralProb (p.2 + 0 - i) / centralProb p.2)) (atTop ×ˢ atTop) (𝓝 (∑ i ∈ range (h + 1), (1 : ℝ) * 1)) :=
    tendsto_finsetSum _ fun i _ => ((tendsto_centralProb_add i).comp tendsto_fst).mul
      ((tendsto_centralProb_shift 0 i).comp tendsto_snd)
  simp only [mul_one, sum_const, card_range, nsmul_eq_mul] at h1
  push_cast at h1
  filter_upwards [h1.eventually (lt_mem_nhds (show (h : ℝ) < h + 1 by linarith)),
    tendsto_snd.eventually (eventually_ge_atTop (h + 1))] with p p1 p2 l hl
  obtain ⟨n, n'⟩ := p
  simp only at p1 p2 ⊢
  obtain ⟨P, q1, q2, q3⟩ := exists_pruned_vote (m := n + n') (j := n + h) (by omega)
  have hw := mul_pos (centralProb_pos n) (centralProb_pos n')
  have hc := centralBinom_pos' n
  have h2 : arcMass (n + n') (n + h + 1) ≤ adv (n + n') P := by
    rw [arcMass, adv]
    have e : ∑ j ∈ range (n + h + 1), centralProb j * centralProb (n + n' - j) =
        ∑ j ∈ range (n + h + 1), (P.bal (2 * j) 0 : ℝ) * splitGain (n + n') j := by
      refine sum_congr rfl fun j hj => ?_
      rw [q3 j (by have := mem_range.1 hj; omega), centralBinom_mul_splitGain]
    rw [e]
    exact sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (by omega)) fun j _ _ =>
      mul_nonneg (Nat.cast_nonneg _) (splitGain_pos _ _).le
  have h3 : arcMass (n + n') (n + h + 1) = arcMass (n + n') n + centralProb n * centralProb n' *
      ∑ i ∈ range (h + 1), centralProb (n + i) / centralProb n * (centralProb (n' + 0 - i) / centralProb n') := by
    rw [arcMass, arcMass, add_assoc, sum_range_add, mul_sum]
    congr 1
    refine sum_congr rfl fun i hi => ?_
    have hi := mem_range.1 hi
    have a1 := (centralProb_pos n).ne'
    have a2 := (centralProb_pos n').ne'
    rw [show n + n' - (n + i) = n' + 0 - i by omega]
    field_simp
  have h4 : (h : ℝ) ≤ (adv (n + n') P - arcMass (n + n') n) / (centralProb n * centralProb n') := by
    rw [le_div_iff₀ hw]
    have := mul_le_mul_of_nonneg_left p1.le hw.le
    linarith
  have h5 : (P.nodes : ℝ) / n.centralBinom ≤ 4 ^ (h + 1) := by
    rw [div_le_iff₀ hc]
    have h6 : ∀ i, (n + i).centralBinom ≤ 4 ^ i * n.centralBinom := by
      intro i
      induction i with
      | zero => simp
      | succ i ih => have := (centralBinom_succ_bounds (n + i)).2; rw [← add_assoc, pow_succ]; nlinarith
    have h7 := h6 (h + 1)
    rw [← add_assoc] at h7
    exact_mod_cast (by omega : P.nodes ≤ 4 ^ (h + 1) * n.centralBinom)
  have h6 := le_oddDual n n' l (S := P) (by omega)
  have h7 := mul_le_mul_of_nonneg_left h4 hl
  linarith

theorem limitDual_growth (h : ℕ) {l : ℝ} (h0 : 0 ≤ l) : l * h - 4 ^ (h + 1) ≤ limitDual l := by
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  obtain ⟨p, h1, h2⟩ := ((oddDual_growth h).and (oddDual_close l hδ)).exists
  linarith [h1 l h0, (abs_le.1 (h2 l h0 le_rfl)).2]

theorem limitDual_zero : limitDual 0 = 0 := by
  have h1 : ∀ K, windowDual K 0 = 0 := by
    intro K
    simp [windowDual, best_const_zero]
  refine le_antisymm ?_ (le_of_forall_pos_le_add fun δ hδ => ?_)
  · exact (limitDual_bounds (K := 0) le_rfl (by positivity)).2.trans (h1 0).le
  · obtain ⟨K, hK⟩ := exists_window 0 hδ
    have := (limitDual_bounds (K := K) (l := 0) le_rfl (by positivity)).1
    rw [h1] at this
    linarith [(hK K le_rfl).2]

/-! ## The function `F` -/

/-- `F(z) = sup_{l ≥ 0} (l z - Ψ(l))`. -/
def leadF (z : ℝ) : ℝ := ⨆ l : {l : ℝ // 0 ≤ l}, (l : ℝ) * z - limitDual l

theorem bddAbove_leadF (z : ℝ) : BddAbove (Set.range fun l : {l : ℝ // 0 ≤ l} => (l : ℝ) * z - limitDual l) := by
  obtain ⟨h, hh⟩ := exists_nat_ge z
  refine ⟨4 ^ (h + 1), ?_⟩
  rintro _ ⟨⟨l, hl⟩, rfl⟩
  have h1 := limitDual_growth h hl
  have h2 := mul_le_mul_of_nonneg_left hh hl
  simp only
  linarith

theorem le_leadF (z : ℝ) {l : ℝ} (hl : 0 ≤ l) : l * z - limitDual l ≤ leadF z :=
  le_ciSup (bddAbove_leadF z) (⟨l, hl⟩ : {l : ℝ // 0 ≤ l})

theorem leadF_le {z B : ℝ} (h : ∀ l : ℝ, 0 ≤ l → l * z - limitDual l ≤ B) : leadF z ≤ B := by
  haveI : Nonempty {l : ℝ // 0 ≤ l} := ⟨⟨0, le_rfl⟩⟩
  exact ciSup_le fun l => h l l.2

theorem leadF_nonneg (z : ℝ) : 0 ≤ leadF z := by
  have := le_leadF z le_rfl
  rwa [limitDual_zero, zero_mul, sub_zero] at this

/-- The required advantage relative to `C_m(n)` in the unit `u_n u_{n'}`. -/
def relAdv (n n' : ℕ) (ε : ℝ) : ℝ := (1 - 2 * ε - arcMass (n + n') n) / (centralProb n * centralProb n')

/-- The optimal size of the odd vote as a maximum over prices. -/
theorem randSize_dual (n n' : ℕ) {ε : ℝ} (h0 : 0 ≤ ε) :
    (∀ l : ℝ, 0 ≤ l → l * relAdv n n' ε - oddDual n n' l ≤
      (randSize ε (vote (2 * (n + n') + 1) (2 * (n + n') + 1)) - 1) / n.centralBinom) ∧
    ∃ l : ℝ, 0 ≤ l ∧ (randSize ε (vote (2 * (n + n') + 1) (2 * (n + n') + 1)) - 1) / n.centralBinom =
      l * relAdv n n' ε - oddDual n n' l := by
  obtain ⟨κ, k0, A, B, hAB, hB, hp, hq, β, b0, b1, h1, h2, h3⟩ := exists_randSize_vote h0 (2 * (n + n') + 1)
  have hw := mul_pos (centralProb_pos n) (centralProb_pos n')
  have hc := centralBinom_pos' n
  have h4 : (0 : ℝ) < 4 ^ (n + n') := by positivity
  have hloss : ∀ U : Shape, (U.loss (vote (2 * (n + n') + 1) (2 * (n + n') + 1)) : ℝ) =
      4 ^ (n + n') * (1 - adv (n + n') U) := by
    intro U; rw [adv_eq]; field_simp; ring
  have e1 : (2 : ℝ) ^ (2 * (n + n') + 1) = 2 * 4 ^ (n + n') := by rw [pow_succ, pow_mul]; norm_num; ring
  rw [h3, relAdv]
  simp only [hloss, e1] at h1 h2 hp hq
  have h5 : 1 - 2 * ε ≤ (1 - β) * adv (n + n') A + β * adv (n + n') B := by
    by_contra hh; push Not at hh; nlinarith
  constructor
  · intro l hl
    have a1 := mul_le_mul_of_nonneg_left (le_oddDual n n' l (hAB.depth_le.trans hB)) (sub_nonneg.2 b1)
    have a2 := mul_le_mul_of_nonneg_left (le_oddDual n n' l hB) b0
    have a3 := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (sub_le_sub_right h5 (arcMass (n + n') n)) hw.le) hl
    have e2 : l * (((1 - β) * adv (n + n') A + β * adv (n + n') B - arcMass (n + n') n) /
          (centralProb n * centralProb n')) - (1 + ((1 - β) * A.nodes + β * B.nodes) - 1) / n.centralBinom =
        (1 - β) * (l * ((adv (n + n') A - arcMass (n + n') n) / (centralProb n * centralProb n')) -
          A.nodes / n.centralBinom) +
        β * (l * ((adv (n + n') B - arcMass (n + n') n) / (centralProb n * centralProb n')) -
          B.nodes / n.centralBinom) := by ring
    linarith
  · set l := κ * 4 ^ (n + n') * (centralProb n * centralProb n') / n.centralBinom with hl
    have hl0 : 0 ≤ l := by positivity
    have hval : ∀ U : Shape, l * ((adv (n + n') U - arcMass (n + n') n) / (centralProb n * centralProb n')) -
        U.nodes / n.centralBinom = (κ * 4 ^ (n + n') * (1 - arcMass (n + n') n) -
          (U.nodes + κ * (4 ^ (n + n') * (1 - adv (n + n') U)))) / n.centralBinom := by
      intro U
      have a1 := (centralProb_pos n).ne'
      have a2 := (centralProb_pos n').ne'
      rw [hl]; field_simp; ring
    have hA : l * ((adv (n + n') A - arcMass (n + n') n) / (centralProb n * centralProb n')) -
        A.nodes / n.centralBinom = oddDual n n' l := by
      refine le_antisymm (le_oddDual n n' l (hAB.depth_le.trans hB)) ?_
      obtain ⟨S, s1, -, s2⟩ := exists_eq_oddDual n n' l
      rw [← s2, hval, hval]
      exact div_le_div_of_nonneg_right (by linarith [hp S s1]) hc.le
    have hB' : l * ((adv (n + n') B - arcMass (n + n') n) / (centralProb n * centralProb n')) -
        B.nodes / n.centralBinom = oddDual n n' l := by
      rw [← hA, hval, hval, hq]
    refine ⟨l, hl0, ?_⟩
    have e3 : l * (((1 - β) * adv (n + n') A + β * adv (n + n') B - (1 - 2 * ε)) / (centralProb n * centralProb n')) =
        0 := by
      have : κ * (4 ^ (n + n') * ((1 - β) * adv (n + n') A + β * adv (n + n') B - (1 - 2 * ε))) = 0 := by linarith
      have e5 : l * (((1 - β) * adv (n + n') A + β * adv (n + n') B - (1 - 2 * ε)) / (centralProb n * centralProb n')) =
          κ * (4 ^ (n + n') * ((1 - β) * adv (n + n') A + β * adv (n + n') B - (1 - 2 * ε))) / n.centralBinom := by
        have a1 := (centralProb_pos n).ne'
        have a2 := (centralProb_pos n').ne'
        rw [hl]; field_simp
      rw [e5, this, zero_div]
    have e4 : oddDual n n' l = (1 - β) * oddDual n n' l + β * oddDual n n' l := by ring
    rw [e4]
    nth_rewrite 1 [← hA]
    rw [← hB']
    have e6 : l * (((1 - β) * adv (n + n') A + β * adv (n + n') B - (1 - 2 * ε)) / (centralProb n * centralProb n')) =
      (1 - β) * (l * ((adv (n + n') A - arcMass (n + n') n) / (centralProb n * centralProb n'))) +
      β * (l * ((adv (n + n') B - arcMass (n + n') n) / (centralProb n * centralProb n'))) -
      l * ((1 - 2 * ε - arcMass (n + n') n) / (centralProb n * centralProb n')) := by ring
    rw [e3] at e6
    have e7 : (1 + ((1 - β) * (A.nodes : ℝ) + β * B.nodes) - 1) / n.centralBinom =
      (1 - β) * (A.nodes / n.centralBinom) + β * (B.nodes / n.centralBinom) := by ring
    rw [e7]; linarith

/-- The optimal size of the odd vote converges to `F`, uniformly for bounded relative advantages. -/
theorem randSize_limit (H : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ p : ℕ × ℕ in atTop ×ˢ atTop, ∀ ε : ℝ, 0 ≤ ε → |relAdv p.1 p.2 ε| ≤ H →
      |(randSize ε (vote (2 * (p.1 + p.2) + 1) (2 * (p.1 + p.2) + 1)) - 1) / p.1.centralBinom -
        leadF (relAdv p.1 p.2 ε)| ≤ δ := by
  filter_upwards [oddDual_growth (H + 1), oddDual_close (4 ^ (H + 1 + 1)) hδ] with p p1 p2 ε h0 hz
  obtain ⟨h1, l, hl, h2⟩ := randSize_dual p.1 p.2 h0
  set X := (randSize ε (vote (2 * (p.1 + p.2) + 1) (2 * (p.1 + p.2) + 1)) - 1) / p.1.centralBinom
  set z := relAdv p.1 p.2 ε
  have hz' := (abs_le.1 hz).2
  have hX : 0 ≤ X := div_nonneg (by linarith [one_le_randSize h0 (vote (2 * (p.1 + p.2) + 1) (2 * (p.1 + p.2) + 1))])
    (Nat.cast_nonneg _)
  rw [abs_le]
  constructor
  · have : leadF z ≤ X + δ := by
      refine leadF_le fun k hk => ?_
      by_cases hkL : k ≤ 4 ^ (H + 1 + 1)
      · linarith [h1 k hk, (abs_le.1 (p2 k hk hkL)).2]
      · push Not at hkL
        have h3 := limitDual_growth (H + 1) hk
        have h4 := mul_le_mul_of_nonneg_left hz' hk
        push_cast at h3
        linarith
    linarith
  · have h3 := p1 l hl
    have h4 := mul_le_mul_of_nonneg_left hz' hl
    push_cast at h3
    have h5 : l ≤ 4 ^ (H + 1 + 1) := by linarith
    linarith [le_leadF z hl, (abs_le.1 (p2 l hl h5)).1]

end VoteTrees
