/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import UniformDecisionTreeSizeLawHardest.OddEven
public import UniformDecisionTreeSizeLawHardest.Predictor
public import UniformDecisionTreeSizeLawHardest.Quantile
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The finite size bounds

The lower bound at the end of Section 8 and the upper bound of Section 10 of the written proof. The upper bound reads
`min(2p - 1, d)` bits. The lower bound compares the balanced splits of an optimal mixture for an odd vote with their
number in the full tree, and the even votes follow from (9).
-/

@[expose] public section

noncomputable section

namespace VoteTrees

open Finset

/-- The value `u_{m-i} 4^(-i)` of one balanced split at depth `2i`. -/
def splitGain (m i : ℕ) : ℝ := centralProb (m - i) / 4 ^ i

theorem splitGain_pos (m i : ℕ) : 0 < splitGain m i := div_pos (centralProb_pos _) (by positivity)

/-- A balanced split one level further down is worth at most half as much. -/
theorem splitGain_succ_le {m i : ℕ} (h : i < m) : 2 * splitGain m (i + 1) ≤ splitGain m i := by
  have h1 : m - i = m - (i + 1) + 1 := by omega
  have h2 := (centralBinom_succ_bounds (m - (i + 1))).1
  rw [← h1] at h2
  have h3 : (2 : ℝ) * (m - (i + 1)).centralBinom ≤ (m - i).centralBinom := by exact_mod_cast h2
  rw [centralBinom_eq, centralBinom_eq] at h3
  have h4 : (4 : ℝ) ^ (m - i) = 4 * 4 ^ (m - (i + 1)) := by rw [h1, pow_succ]; ring
  rw [h4] at h3
  have h5 : (0 : ℝ) < 4 ^ (m - (i + 1)) := by positivity
  have h6 : centralProb (m - (i + 1)) ≤ 2 * centralProb (m - i) := by
    by_contra hc; push Not at hc; nlinarith
  unfold splitGain
  rw [pow_succ, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
  have : (0 : ℝ) < 4 ^ i := by positivity
  nlinarith

theorem splitGain_anti {m i j : ℕ} (hij : i ≤ j) (hj : j ≤ m) : splitGain m j ≤ splitGain m i := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j hij ih =>
    have h1 := splitGain_succ_le (show j < m by omega)
    have h2 := splitGain_pos m (j + 1)
    linarith [ih (by omega)]

theorem splitGain_le_pow {m i k : ℕ} (h : i + k ≤ m) : 2 ^ k * splitGain m (i + k) ≤ splitGain m i := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 := splitGain_succ_le (show i + k < m by omega)
    have h2 := ih (by omega)
    have h3 : (0 : ℝ) < 2 ^ k := by positivity
    rw [← add_assoc, pow_succ]
    nlinarith

theorem centralBinom_mul_splitGain (m i : ℕ) : (i.centralBinom : ℝ) * splitGain m i = centralProb i * centralProb (m - i) := by
  rw [centralBinom_eq, splitGain]; field_simp

/-- The advantage of a shape for the odd vote, `1` minus twice its error. -/
def adv (m : ℕ) (S : Shape) : ℝ := ∑ i ∈ range (m + 1), (S.bal (2 * i) 0 : ℝ) * splitGain m i

theorem adv_eq (m : ℕ) (S : Shape) : adv m S = 1 - (S.loss (vote (2 * m + 1) (2 * m + 1)) : ℝ) / 4 ^ m := by
  have h1 := loss_vote_odd m S
  have h2 : (S.loss (vote (2 * m + 1) (2 * m + 1)) : ℝ) +
      ∑ i ∈ range (m + 1), (S.bal (2 * i) 0 : ℝ) * (m - i).centralBinom = 4 ^ m := by exact_mod_cast h1
  have h3 : ∑ i ∈ range (m + 1), (S.bal (2 * i) 0 : ℝ) * (m - i).centralBinom = 4 ^ m * adv m S := by
    rw [adv, mul_sum]
    refine sum_congr rfl fun i hi => ?_
    have hi := mem_range.1 hi
    rw [centralBinom_eq, splitGain, show (4 : ℝ) ^ m = 4 ^ (m - i) * 4 ^ i by rw [← pow_add]; congr 1; omega]
    field_simp
  rw [h3] at h2
  field_simp; linarith

theorem bal_le_centralBinom (S : Shape) (i : ℕ) : S.bal (2 * i) 0 ≤ i.centralBinom :=
  (S.bal_le_walk _ _).trans (walk_even i).le

/-- The number of balanced splits of a finite set of depths is at most the number of all splits. -/
theorem sum_bal_le (S : Shape) (s : Finset ℕ) : ∑ i ∈ s, S.bal (2 * i) 0 ≤ S.nodes := by
  classical
  have h1 : ∑ i ∈ s, S.bal (2 * i) 0 ≤ ∑ i ∈ s, S.splitsAt (2 * i) := sum_le_sum fun i _ => S.bal_le_splitsAt _ _
  refine h1.trans ?_
  have h2 : ∑ i ∈ s, S.splitsAt (2 * i) = ∑ j ∈ s.image (2 * ·), S.splitsAt j := by
    rw [sum_image]; intro a _ b _ h; simpa using h
  rw [h2, Shape.nodes_eq_sum (r := S.depth + (s.image (2 * ·)).sup id + 1) (S := S) (by omega)]
  refine sum_le_sum_of_subset fun j hj => ?_
  have := le_sup (f := id) hj
  simp only [id] at this
  exact mem_range.2 (by omega)

/-- The linear bound for the advantage at the price of a balanced split at depth `2q`. -/
theorem adv_le {m q : ℕ} (hq : q ≤ m) (S : Shape) :
    adv m S ≤ arcMass m (q + 1) + splitGain m q * ((S.nodes : ℝ) - q.centralBinom) := by
  have h1 : range (m + 1) = range (q + 1) ∪ (Finset.Ico (q + 1) (m + 1)) := by
    rw [Finset.range_eq_Ico, Finset.range_eq_Ico, Finset.Ico_union_Ico_eq_Ico (by omega) (by omega)]
  have h2 : Disjoint (range (q + 1)) (Finset.Ico (q + 1) (m + 1)) := by
    rw [Finset.range_eq_Ico]; exact Finset.Ico_disjoint_Ico_consecutive 0 (q + 1) (m + 1)
  have h3 : ∑ i ∈ range (q + 1), (S.bal (2 * i) 0 : ℝ) * splitGain m i ≤
      arcMass m (q + 1) - splitGain m q * q.centralBinom + splitGain m q * ∑ i ∈ range (q + 1), (S.bal (2 * i) 0 : ℝ) := by
    rw [arcMass, sum_range_succ, sum_range_succ, sum_range_succ _ q, mul_add]
    have h4 : ∑ i ∈ range q, (S.bal (2 * i) 0 : ℝ) * splitGain m i ≤
        ∑ i ∈ range q, centralProb i * centralProb (m - i) := by
      refine sum_le_sum fun i _ => ?_
      rw [← centralBinom_mul_splitGain]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast bal_le_centralBinom S i) (splitGain_pos _ _).le
    have h5 : 0 ≤ splitGain m q * ∑ i ∈ range q, (S.bal (2 * i) 0 : ℝ) :=
      mul_nonneg (splitGain_pos _ _).le (sum_nonneg fun _ _ => Nat.cast_nonneg _)
    have h6 := centralBinom_mul_splitGain m q
    linarith
  have h4 : ∑ i ∈ Finset.Ico (q + 1) (m + 1), (S.bal (2 * i) 0 : ℝ) * splitGain m i ≤
      splitGain m q * ∑ i ∈ Finset.Ico (q + 1) (m + 1), (S.bal (2 * i) 0 : ℝ) := by
    rw [mul_sum]
    refine sum_le_sum fun i hi => ?_
    have hi := Finset.mem_Ico.1 hi
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (splitGain_anti (by omega) (by omega)) (Nat.cast_nonneg _)
  have h5 : ∑ i ∈ range (q + 1), (S.bal (2 * i) 0 : ℝ) + ∑ i ∈ Finset.Ico (q + 1) (m + 1), (S.bal (2 * i) 0 : ℝ) ≤
      S.nodes := by
    rw [← sum_union h2]; exact_mod_cast sum_bal_le S _
  rw [adv, h1, sum_union h2]
  have h6 := mul_le_mul_of_nonneg_left h5 (splitGain_pos m q).le
  linarith

/-- The optimal mixture for the odd vote, in terms of the advantage. -/
theorem exists_randSize_adv {ε : ℝ} (h0 : 0 ≤ ε) (m : ℕ) :
    ∃ A B : Shape, A.Le B ∧ B.depth ≤ 2 * m + 1 ∧ ∃ β : ℝ, 0 ≤ β ∧ β ≤ 1 ∧
      1 - 2 * ε ≤ (1 - β) * adv m A + β * adv m B ∧
      randSize ε (vote (2 * m + 1) (2 * m + 1)) = 1 + ((1 - β) * A.nodes + β * B.nodes) := by
  obtain ⟨κ, -, A, B, hAB, hB, -, -, β, b0, b1, h1, -, h2⟩ := exists_randSize_vote h0 (2 * m + 1)
  refine ⟨A, B, hAB, hB, β, b0, b1, ?_, h2⟩
  rw [adv_eq, adv_eq]
  rw [pow_succ, pow_mul, show (2 : ℝ) ^ 2 = 4 by norm_num] at h1
  have h4 : (0 : ℝ) < 4 ^ m := by positivity
  have : ((1 - β) * A.loss (vote (2 * m + 1) (2 * m + 1)) + β * B.loss (vote (2 * m + 1) (2 * m + 1))) / 4 ^ m ≤
      2 * ε := by rw [div_le_iff₀ h4]; linarith
  rw [add_div] at this
  have e1 : (1 - β) * (1 - (A.loss (vote (2 * m + 1) (2 * m + 1)) : ℝ) / 4 ^ m) +
      β * (1 - (B.loss (vote (2 * m + 1) (2 * m + 1)) : ℝ) / 4 ^ m) =
      1 - ((1 - β) * A.loss (vote (2 * m + 1) (2 * m + 1)) / 4 ^ m +
        β * B.loss (vote (2 * m + 1) (2 * m + 1)) / 4 ^ m) := by ring
  rw [e1]; linarith

/-- If the required advantage exceeds `C_m(q + 1)`, then the odd vote needs more than `c_q` leaves on average. -/
theorem centralBinom_lt_randSize {ε : ℝ} (h0 : 0 ≤ ε) {m q : ℕ} (hq : q ≤ m) (h : arcMass m (q + 1) < 1 - 2 * ε) :
    (q.centralBinom : ℝ) < randSize ε (vote (2 * m + 1) (2 * m + 1)) := by
  obtain ⟨A, B, -, -, β, b0, b1, h1, h2⟩ := exists_randSize_adv h0 m
  have h3 := mul_le_mul_of_nonneg_left (adv_le hq A) (sub_nonneg.2 b1)
  have h4 := mul_le_mul_of_nonneg_left (adv_le hq B) b0
  have h5 : 0 < splitGain m q * (((1 - β) * A.nodes + β * B.nodes) - q.centralBinom) := by linarith
  have h6 := (mul_pos_iff_of_pos_left (splitGain_pos m q)).1 h5
  linarith

/-- The lower bound for the vote of all bits. -/
theorem le_randSize_vote (d : ℕ) {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε < 1 / 2) :
    max 1 (((baseLevel d ε - 1).centralBinom : ℝ) / 2) ≤ randSize ε (vote d d) := by
  refine max_le (one_le_randSize h0 _) ?_
  have h1' := one_le_randSize h0 (vote d d)
  rcases Nat.eq_zero_or_pos (baseLevel d ε) with hn | hn
  · rw [hn]; simp; linarith
  obtain ⟨h2, h3⟩ := arcLevel_isLeast h0 d
  have h4 := arcLevel_le h0 d
  have h5 := (arcLevel_bounds h0 h1 d).1
  have h6 : arcMass (d / 2) (baseLevel d ε - 1 + 1) < 1 - 2 * ε := by
    by_contra hc
    push Not at hc
    have := h3 hc
    omega
  have h7 := centralBinom_lt_randSize h0 (show baseLevel d ε - 1 ≤ d / 2 by omega) h6
  rcases Nat.even_or_odd d with he | ho
  · have e : 2 * (d / 2) = d := Nat.two_mul_div_two_of_even he
    have h8 := randSize_odd_le h0 (d / 2)
    have h9 : randSize ε (vote (2 * (d / 2)) (2 * (d / 2))) = randSize ε (vote d d) := by rw [e]
    linarith
  · have e : 2 * (d / 2) + 1 = d := Nat.two_mul_div_two_add_one_of_odd ho
    have h9 : randSize ε (vote (2 * (d / 2) + 1) (2 * (d / 2) + 1)) = randSize ε (vote d d) := by rw [e]
    have : (0 : ℝ) ≤ (baseLevel d ε - 1).centralBinom := Nat.cast_nonneg _
    linarith

/-- For every ordered monotone target the full tree of depth `min(2p - 1, d)` has error at most `ε`, with `p` the
required level. -/
theorem loss_full_level {d : ℕ} (hd : 1 ≤ d) {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε < 1 / 2)
    {f : (Fin d → Bool) → Bool} (hf : IsOrderedMonotone f) :
    ((Shape.full (min (2 * arcLevel d ε - 1) d)).loss f : ℝ) ≤ 2 ^ d * ε := by
  obtain ⟨h2, -⟩ := arcLevel_isLeast h0 d
  have h4 := arcLevel_le h0 d
  have h5 := (arcLevel_bounds h0 h1 d).1
  simp only [Set.mem_ofPred_eq] at h2
  set p := arcLevel d ε with hp
  rw [arcMass_eq _ _ h4] at h2
  have h6 : (0 : ℝ) < 4 ^ (d / 2) := by positivity
  rw [le_div_iff₀ h6] at h2
  rcases Nat.even_or_odd d with he | ho
  · obtain ⟨m, rfl⟩ : ∃ m, d = 2 * m := ⟨d / 2, (Nat.two_mul_div_two_of_even he).symm⟩
    rw [show 2 * m / 2 = m by omega] at h2 h4
    by_cases hpm : p = m + 1
    · rw [show min (2 * p - 1) (2 * m) = 2 * m by omega, Shape.loss_full, Nat.cast_zero]
      positivity
    · rw [show min (2 * p - 1) (2 * m) = 2 * p - 1 by omega]
      have h7 := loss_full_le_worst (r := 2 * p - 1) (s := 2 * (m - p) + 1) ⟨m - p, rfl⟩ (by omega) (by omega) hf
      rw [show 2 * p - 1 + (2 * (m - p) + 1) = 2 * m by omega] at h7
      have h8 := loss_full_vote_even (m := m) (p := p - 1) (by omega) (r := 2 * p - 1) (by omega) (by omega)
      rw [show p - 1 + 1 = p by omega] at h8
      have h9 : (2 : ℝ) * (Shape.full (2 * p - 1)).loss (vote (2 * m) (2 * m)) +
          ((∑ i ∈ range p, i.centralBinom * (m - i).centralBinom : ℕ) : ℝ) = 4 ^ m := by exact_mod_cast h8
      have h10 : ((Shape.full (2 * p - 1)).loss f : ℝ) ≤ (Shape.full (2 * p - 1)).loss (vote (2 * m) (2 * m)) := by
        exact_mod_cast h7
      rw [pow_mul, show (2 : ℝ) ^ 2 = 4 by norm_num]
      linarith
  · obtain ⟨m, rfl⟩ := ho
    rw [show (2 * m + 1) / 2 = m by omega] at h2 h4
    rw [show min (2 * p - 1) (2 * m + 1) = 2 * p - 1 by omega]
    have h7 := loss_full_le_vote ⟨m, rfl⟩ hf (2 * p - 1)
    have h8 := loss_full_vote_odd (m := m) (p := p) h4 (r := 2 * p - 1) (by omega) (by omega)
    have h9 : ((Shape.full (2 * p - 1)).loss (vote (2 * m + 1) (2 * m + 1)) : ℝ) +
        ((∑ i ∈ range p, i.centralBinom * (m - i).centralBinom : ℕ) : ℝ) = 4 ^ m := by exact_mod_cast h8
    have h10 : ((Shape.full (2 * p - 1)).loss f : ℝ) ≤ (Shape.full (2 * p - 1)).loss (vote (2 * m + 1) (2 * m + 1)) := by
      exact_mod_cast h7
    rw [pow_succ, pow_mul, show (2 : ℝ) ^ 2 = 4 by norm_num]
    linarith

/-- The upper bound for one target. -/
theorem treeSize_le_level {d : ℕ} (hd : 1 ≤ d) {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε < 1 / 2)
    {f : (Fin d → Bool) → Bool} (hf : HasAdmissibleOrder f) : treeSize ε f ≤ (arcLevel d ε).centralBinom := by
  obtain ⟨σ, c, hσ⟩ := hf
  obtain ⟨S, s1, s2, s3⟩ := exists_small_shape (r := min (2 * arcLevel d ε - 1) d) (min_le_right _ _) hσ
  have h2 := loss_full_level hd h0 h1 hσ
  have h3 : ((S.loss fun y => f (recode σ c y)) : ℝ) ≤ 2 ^ d * ε := le_trans (by exact_mod_cast s2) h2
  refine (treeSize_le_shape f σ c (s1.trans (min_le_right _ _)) h3).trans (s3.trans ?_)
  have h5 := (arcLevel_bounds h0 h1 d).1
  set p := arcLevel d ε with hp
  have h6 : min (2 * p - 1) d + 1 ≤ 2 * p := by omega
  refine (Nat.choose_le_choose _ h6).trans ?_
  rw [Nat.centralBinom_eq_two_mul_choose]
  have := Nat.choose_le_middle ((min (2 * p - 1) d + 1) / 2) (2 * p)
  rwa [show 2 * p / 2 = p by omega] at this

/-- **Finite bounds.** Let `d ≥ 1`, `0 ≤ ε < 1/2`, and let `C` be the class of all halfspaces or the class `R_d`. Put
`m = ⌊d/2⌋`, `t = cos²(π ε)`, `n = ⌊m t⌋` and `c_j = binom(2j, j)`. Then `C_m(m + 1) = 1`, the least `p` with
`C_m(p) ≥ 1 - 2 ε` exists and satisfies `n + 1 ≤ p ≤ n + 2`, and
`max(1, c_{n-1}/2) ≤ R_ε(V_d) ≤ T_ε(V_d) ≤ M_ε(C) ≤ c_p ≤ c_{n+2}`. For `n = 0` the left end is `1`. There the Lean term
`n - 1` is `0`, and `max(1, c_0/2) = 1`. -/
theorem finite_size_bounds {d : ℕ} (hd : 1 ≤ d) {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε < 1 / 2)
    {C : Set ((Fin d → Bool) → Bool)} (hC : IsTargetClass C) :
    arcMass (d / 2) (d / 2 + 1) = 1 ∧
    IsLeast {i | 1 - 2 * ε ≤ arcMass (d / 2) i} (arcLevel d ε) ∧
    baseLevel d ε + 1 ≤ arcLevel d ε ∧ arcLevel d ε ≤ baseLevel d ε + 2 ∧
    max 1 (((baseLevel d ε - 1).centralBinom : ℝ) / 2) ≤ randSize ε (vote d d) ∧
    randSize ε (vote d d) ≤ (treeSize ε (vote d d) : ℝ) ∧
    treeSize ε (vote d d) ≤ worstTreeSize C ε ∧
    worstTreeSize C ε ≤ (arcLevel d ε).centralBinom ∧
    (arcLevel d ε).centralBinom ≤ (baseLevel d ε + 2).centralBinom := by
  obtain ⟨h2, h3⟩ := arcLevel_bounds h0 h1 d
  refine ⟨arcMass_top _, arcLevel_isLeast h0 d, h2, h3, le_randSize_vote d h0 h1, randSize_le_treeSize h0 _,
    le_worstTreeSize ε (threshold_mem hC _ _), ?_, centralBinom_mono h3⟩
  obtain ⟨f, hf, hf'⟩ := (worstTreeSize_isGreatest hC.nonempty ε).1
  rw [← hf']
  exact treeSize_le_level hd h0 h1 (hC.admissible hf)

end VoteTrees
