/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import UniformDecisionTreeSizeLawHardest.Phase
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The leading factor

The asymptotic formulas of Section 13 of the written proof. The formula for the odd randomized vote is the uniform limit
at the phase. The equality in (9) gives the even dimensions, the rounding bound gives the deterministic trees, and the
comparison gives both classes.
-/

@[expose] public section

noncomputable section

namespace VoteTrees

open Finset Filter Topology

variable {a b : ℝ}

/-- The odd randomized vote at the phase, for `2 ⌊d/2⌋ + 1` bits. -/
theorem tendsto_oddVote (ha : 0 < a) (hab : a ≤ b) (hb : b < 1 / 2) :
    Tendsto (fun p : ℕ × ℝ => randSize p.2 (vote (2 * (p.1 / 2) + 1) (2 * (p.1 / 2) + 1)) /
      (baseLevel p.1 p.2).centralBinom - leadF (phase p.1 p.2)) (unifErr a b) (𝓝 0) := by
  have hn := tendsto_baseLevel (a := a) (b := b) ha hb
  have hn' := tendsto_coLevel (a := a) (b := b) ha hb
  have hz := tendsto_relAdv_sub_phase ha hab hb
  rw [Metric.tendsto_nhds]
  intro δ hδ
  have hu := (isCompact_Icc (a := (-1 : ℝ)) (b := 3)).uniformContinuousOn_of_continuous continuous_leadF.continuousOn
  obtain ⟨η, η0, hη⟩ := Metric.uniformContinuousOn_iff.1 hu (δ / 3) (by positivity)
  have hc : Tendsto (fun p : ℕ × ℝ => 1 / ((baseLevel p.1 p.2).centralBinom : ℝ)) (unifErr a b) (𝓝 0) := by
    refine tendsto_const_nhds.div_atTop (tendsto_atTop_mono (fun p => ?_) (tendsto_natCast_atTop_atTop.comp hn))
    have : ∀ i : ℕ, i ≤ i.centralBinom := by
      intro i
      induction i with
      | zero => simp
      | succ i ih => have := (centralBinom_succ_bounds i).1; have := i.centralBinom_pos; omega
    exact Nat.cast_le.2 (this (baseLevel p.1 p.2))
  filter_upwards [eventually_range a b, (hn.prodMk hn').eventually (randSize_limit 3 (show (0 : ℝ) < δ / 3 by positivity)),
    (Metric.tendsto_nhds.1 hz) (min η 1) (lt_min η0 one_pos), (Metric.tendsto_nhds.1 hc) (δ / 3) (by positivity)]
    with p hp h1 h2 h3
  have h0 := ha.le.trans hp.1
  have h0' := hp.2.trans_lt hb
  obtain ⟨g1, g2⟩ := phase_bounds h0 h0' p.1
  rw [Real.dist_eq, sub_zero] at h2 h3 ⊢
  have h4 := abs_lt.1 (h2.trans_le (min_le_right _ _))
  have h5 := h1 p.2 h0 (by rw [abs_le]; norm_num; constructor <;> linarith [h4.1, h4.2])
  have hm : baseLevel p.1 p.2 + (p.1 / 2 - baseLevel p.1 p.2) = p.1 / 2 := by
    have := baseLevel_le h0 h0' p.1; omega
  have hsame : ∀ m : ℕ, m = p.1 / 2 → randSize p.2 (vote (2 * m + 1) (2 * m + 1)) =
      randSize p.2 (vote (2 * (p.1 / 2) + 1) (2 * (p.1 / 2) + 1)) := by rintro m rfl; rfl
  rw [hsame _ hm] at h5
  have h6 := hη (relAdv (baseLevel p.1 p.2) (p.1 / 2 - baseLevel p.1 p.2) p.2)
    ⟨by linarith [h4.1], by linarith [h4.2]⟩ (phase p.1 p.2) ⟨by linarith, by linarith⟩
    (by rw [Real.dist_eq]; exact h2.trans_le (min_le_left _ _))
  rw [Real.dist_eq] at h6
  rw [sub_div] at h5
  have h7 := abs_le.1 h5
  have h8 := abs_lt.1 h6
  have h9 := abs_lt.1 h3
  rw [abs_lt]
  constructor <;> linarith [h7.1, h7.2, h8.1, h8.2, h9.1, h9.2]

theorem parityFactor_bounds (d : ℕ) : 1 ≤ parityFactor d ∧ parityFactor d ≤ 2 := by
  rw [parityFactor]; split_ifs <;> norm_num

theorem leadUnit_pos (d : ℕ) (ε : ℝ) : 0 < leadUnit d ε :=
  div_pos (centralBinom_pos' _) (by linarith [(parityFactor_bounds d).1])

/-- The vote of all bits at the phase, for randomized trees. -/
theorem tendsto_randVote (ha : 0 < a) (hab : a ≤ b) (hb : b < 1 / 2) :
    Tendsto (fun p : ℕ × ℝ => randSize p.2 (vote p.1 p.1) / leadUnit p.1 p.2 - leadF (phase p.1 p.2))
      (unifErr a b) (𝓝 0) := by
  have h1 : Tendsto (fun p : ℕ × ℝ => centralProb (p.1 / 2)) (unifErr a b) (𝓝 0) :=
    (tendsto_centralProb.comp (Nat.tendsto_div_const_atTop (by norm_num))).comp tendsto_fst
  refine (tendsto_oddVote ha hab hb).congr' ?_
  filter_upwards [eventually_range a b, h1.eventually (gt_mem_nhds (show (0 : ℝ) < 1 - 2 * b by linarith))] with p hp h2
  congr 1
  have h0 := ha.le.trans hp.1
  rcases Nat.even_or_odd p.1 with he | ho
  · have hd : 2 * (p.1 / 2) = p.1 := Nat.two_mul_div_two_of_even he
    have h3 := randSize_odd_eq h0 (m := p.1 / 2) (by
      rw [centralBinom_eq]
      exact mul_lt_mul_of_pos_left (by linarith [hp.2]) (by positivity))
    have h4 : randSize p.2 (vote (2 * (p.1 / 2)) (2 * (p.1 / 2))) = randSize p.2 (vote p.1 p.1) := by rw [hd]
    rw [h3, h4, leadUnit, parityFactor, ite_eq_right (Nat.not_odd_iff_even.2 he)]
    field_simp
  · have hd : 2 * (p.1 / 2) + 1 = p.1 := Nat.two_mul_div_two_add_one_of_odd ho
    have h4 : randSize p.2 (vote (2 * (p.1 / 2) + 1) (2 * (p.1 / 2) + 1)) = randSize p.2 (vote p.1 p.1) := by rw [hd]
    rw [h4, leadUnit, parityFactor, ite_eq_left ho, div_one]

theorem sq_le_centralBinom (i : ℕ) : i ^ 2 ≤ 2 * i.centralBinom := by
  have h : i ^ 2 ≤ 2 * 2 ^ i ∧ 2 * i + 1 ≤ 3 * 2 ^ i := by
    induction i with
    | zero => norm_num
    | succ i ih =>
      obtain ⟨h1, h2⟩ := ih
      rw [pow_succ 2 i]
      constructor
      · rcases Nat.lt_or_ge i 3 with h | h
        · interval_cases i <;> norm_num
        · nlinarith
      · omega
  have h2 : 2 ^ i ≤ i.centralBinom := by
    clear h
    induction i with
    | zero => simp
    | succ i ih => have := (centralBinom_succ_bounds i).1; rw [pow_succ]; omega
  omega

/-- The rounding cost is negligible. -/
theorem tendsto_dim_div_unit (ha : 0 < a) (hab : a ≤ b) (hb : b < 1 / 2) :
    Tendsto (fun p : ℕ × ℝ => (p.1 : ℝ) / leadUnit p.1 p.2) (unifErr a b) (𝓝 0) := by
  have hn := tendsto_baseLevel (a := a) (b := b) ha hb
  obtain ⟨c, c0, hc⟩ := half_le_levels ha hab hb
  have h1 : Tendsto (fun p : ℕ × ℝ => (8 / c + 4) * (2 / ((baseLevel p.1 p.2 : ℕ) : ℝ))) (unifErr a b) (𝓝 0) := by
    simpa using (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hn) :
      Tendsto (fun p : ℕ × ℝ => 2 / ((baseLevel p.1 p.2 : ℕ) : ℝ)) (unifErr a b) (𝓝 0)).const_mul (8 / c + 4)
  refine squeeze_zero' (Eventually.of_forall fun p => div_nonneg (Nat.cast_nonneg _) (leadUnit_pos _ _).le) ?_ h1
  filter_upwards [eventually_range a b, hn.eventually (eventually_ge_atTop 1)] with p hp p1
  have g1 := (hc p.1 p.2 hp).1
  have r1 : (1 : ℝ) ≤ baseLevel p.1 p.2 := by exact_mod_cast p1
  have h2 : ((baseLevel p.1 p.2 : ℕ) : ℝ) ^ 2 ≤ 2 * (baseLevel p.1 p.2).centralBinom := by
    exact_mod_cast sq_le_centralBinom (baseLevel p.1 p.2)
  have h3 : (p.1 : ℝ) ≤ 2 * ((p.1 / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast (by omega : p.1 ≤ 2 * (p.1 / 2) + 1)
  set n := baseLevel p.1 p.2
  have h4 : ((p.1 / 2 : ℕ) : ℝ) ≤ 2 * n / c := by rw [le_div_iff₀ c0]; linarith
  have h5 : (p.1 : ℝ) ≤ (4 / c + 1) * n := by
    have : 2 * (2 * (n : ℝ) / c) = 4 / c * n := by ring
    linarith
  have h6 := (parityFactor_bounds p.1).2
  have h7 : (n : ℝ) ^ 2 / 4 ≤ leadUnit p.1 p.2 := by
    rw [leadUnit, le_div_iff₀ (by linarith [(parityFactor_bounds p.1).1])]
    have := mul_le_mul_of_nonneg_left h6 (show (0 : ℝ) ≤ (n : ℝ) ^ 2 / 4 by positivity)
    linarith
  rw [div_le_iff₀ (leadUnit_pos _ _)]
  have h8 := mul_le_mul_of_nonneg_left h7 (show 0 ≤ (8 / c + 4) * (2 / (n : ℝ)) by positivity)
  refine le_trans ?_ h8
  have e : (8 / c + 4) * (2 / (n : ℝ)) * ((n : ℝ) ^ 2 / 4) = (4 / c + 2) * n := by field_simp; ring
  rw [e]; linarith

/-- A size within one dimension of the randomized vote has the same leading term. -/
theorem tendsto_of_near (ha : 0 < a) (hab : a ≤ b) (hb : b < 1 / 2) {X : ℕ × ℝ → ℝ}
    {P : ℕ → Prop} (hX : ∀ᶠ p in unifErr a b, P p.1 → randSize p.2 (vote p.1 p.1) ≤ X p ∧
      X p ≤ randSize p.2 (vote p.1 p.1) + p.1) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ p in unifErr a b, P p.1 → |X p / leadUnit p.1 p.2 - leadF (phase p.1 p.2)| ≤ δ := by
  filter_upwards [hX, (Metric.tendsto_nhds.1 (tendsto_randVote ha hab hb)) (δ / 2) (by positivity),
    (Metric.tendsto_nhds.1 (tendsto_dim_div_unit ha hab hb)) (δ / 2) (by positivity)] with p h1 h2 h3 hP
  obtain ⟨h4, h5⟩ := h1 hP
  rw [Real.dist_eq, sub_zero, abs_lt] at h2 h3
  have h6 := div_le_div_of_nonneg_right h4 (leadUnit_pos p.1 p.2).le
  have h7 := div_le_div_of_nonneg_right h5 (leadUnit_pos p.1 p.2).le
  rw [add_div] at h7
  rw [abs_le]
  constructor <;> linarith [h2.1, h2.2, h3.2]

theorem ceil_bound {x : ℝ} (hx : 0 ≤ x) {T d : ℕ} (hd : 1 ≤ d) (h : T ≤ ⌈x⌉₊ + (d - 1)) : (T : ℝ) ≤ x + d := by
  have h1 := Nat.ceil_lt_add_one hx
  have h2 : (T : ℝ) ≤ ((⌈x⌉₊ + (d - 1) : ℕ) : ℝ) := by exact_mod_cast h
  rw [Nat.cast_add, Nat.cast_sub hd] at h2
  push_cast at h2; linarith

/-- **The leading factor.** There is a function `F` on the real line with the following properties.
1. `F` is continuous, convex and positive, and `F(z + 1) = 4 F(z)` for all real `z`.
2. On some interval of length `1/4` it is affine with slope `2`.
3. The function `4^(-z) F(z)` is not constant. By 1 it is continuous and has the period `1`.
4. Let `0 < a ≤ b < 1/2`. As `d → ∞`, uniformly for `a ≤ ε ≤ b`, the quotients of `T_ε(V_d)` and of `R_ε(V_d)` by
   `binom(2n, n) / b_d` differ from `F({m t} + 1/4 + t/2)` by `o(1)`, where `m = ⌊d/2⌋`, `t = cos²(π ε)` and
   `n = ⌊m t⌋`, and `b_d` is `1` for odd and `2` for even `d`. For odd `d` the same holds for `M_ε(C)` and `W_ε(C)`,
   for both classes `C`.
5. For every integer `H ≥ 1` there is a constant `A > 0` such that for all sufficiently large `K` and all real `z` with
   `|z| ≤ H`, the finite minimum `Q_K(z)` is not `∞` and `|Q_K(z) - F(z)| ≤ A * 2^(-K)`. -/
theorem leading_factor :
    ∃ F : ℝ → ℝ, Continuous F ∧ ConvexOn ℝ Set.univ F ∧ (∀ z, 0 < F z) ∧ (∀ z, F (z + 1) = 4 * F z) ∧
      (∃ z₀ : ℝ, ∀ z ∈ Set.Icc z₀ (z₀ + 1 / 4), F z = F z₀ + 2 * (z - z₀)) ∧
      (¬ ∃ c : ℝ, ∀ z : ℝ, (4 : ℝ) ^ (-z) * F z = c) ∧
      (∀ a b : ℝ, 0 < a → a ≤ b → b < 1 / 2 → ∀ δ : ℝ, 0 < δ → ∃ D : ℕ, ∀ d : ℕ, D ≤ d →
        ∀ ε ∈ Set.Icc a b,
          |(treeSize ε (vote d d) : ℝ) / leadUnit d ε - F (phase d ε)| ≤ δ ∧
          |randSize ε (vote d d) / leadUnit d ε - F (phase d ε)| ≤ δ ∧
          (Odd d → ∀ C : Set ((Fin d → Bool) → Bool), IsTargetClass C →
            |(worstTreeSize C ε : ℝ) / leadUnit d ε - F (phase d ε)| ≤ δ ∧
            |worstRandSize C ε / leadUnit d ε - F (phase d ε)| ≤ δ)) ∧
      ∀ H : ℕ, 1 ≤ H → ∃ A : ℝ, 0 < A ∧ ∃ K₀ : ℕ, ∀ K : ℕ, K₀ ≤ K → ∀ z : ℝ, |z| ≤ H →
        windowCost K z ≠ ⊤ ∧ |(windowCost K z).toReal - F z| ≤ A * (2 : ℝ) ^ (-(K : ℝ)) := by
  refine ⟨leadF, continuous_leadF, convexOn_leadF, leadF_pos, leadF_add_one, exists_linear_interval, leadF_not_exponential,
    fun a b ha hab hb δ hδ => ?_, fun H _ => ?_⟩
  · have hd : ∀ᶠ p : ℕ × ℝ in unifErr a b, 1 ≤ p.1 := tendsto_fst.eventually (eventually_ge_atTop 1)
    have hT := tendsto_of_near ha hab hb (X := fun p => (treeSize p.2 (vote p.1 p.1) : ℝ)) (P := fun _ => True) (by
      filter_upwards [eventually_range a b, hd] with p hp hd _
      have h0 := ha.le.trans hp.1
      refine ⟨randSize_le_treeSize h0 _, ceil_bound (by linarith [one_le_randSize h0 (vote p.1 p.1)]) hd ?_⟩
      exact rounding_bound hd h0 (hp.2.trans_lt hb) _ ⟨1, _, isAdmissible_threshold _ _ _⟩) hδ
    have hR := tendsto_of_near ha hab hb (X := fun p => randSize p.2 (vote p.1 p.1)) (P := fun _ => True)
      (Eventually.of_forall fun p _ => ⟨le_rfl, by linarith [Nat.cast_nonneg (α := ℝ) p.1]⟩) hδ
    -- the two classes in odd dimensions
    have key : ∀ᶠ p : ℕ × ℝ in unifErr a b, Odd p.1 → ∀ C : Set ((Fin p.1 → Bool) → Bool), IsTargetClass C →
        worstRandSize C p.2 = randSize p.2 (vote p.1 p.1) ∧
        randSize p.2 (vote p.1 p.1) ≤ (worstTreeSize C p.2 : ℝ) ∧
        (worstTreeSize C p.2 : ℝ) ≤ randSize p.2 (vote p.1 p.1) + p.1 := by
      filter_upwards [eventually_range a b, hd] with p hp hd ho C hC
      have h0 := ha.le.trans hp.1
      obtain ⟨c1, c2, c3, c4⟩ := comparison_to_vote hd h0 (hp.2.trans_lt hb) hC
      have hb' : voteBudget p.1 p.2 = randSize p.2 (vote p.1 p.1) := by
        rw [voteBudget, parityFactor, ite_eq_left ho, one_mul]
      rw [hb'] at c2 c3
      refine ⟨le_antisymm c2 c1, (randSize_le_treeSize h0 _).trans (by exact_mod_cast (c4 ho).1), ?_⟩
      exact ceil_bound (by linarith [one_le_randSize h0 (vote p.1 p.1)]) hd
        (c3.trans (Nat.add_le_add_left (min_le_left _ _) _))
    have hM : ∀ s : ∀ d : ℕ, Set ((Fin d → Bool) → Bool), (∀ d, IsTargetClass (s d)) → ∀ᶠ p : ℕ × ℝ in unifErr a b,
        Odd p.1 → |(worstTreeSize (s p.1) p.2 : ℝ) / leadUnit p.1 p.2 - leadF (phase p.1 p.2)| ≤ δ := fun s hs =>
      tendsto_of_near ha hab hb (X := fun p => (worstTreeSize (s p.1) p.2 : ℝ)) (P := Odd)
        (key.mono fun p hp ho => (hp ho _ (hs p.1)).2) hδ
    have h := hT.and (hR.and (key.and ((hM (fun d => {f | IsHalfspace f}) fun _ => Or.inl rfl).and
      (hM (fun d => {f | HasAdmissibleOrder f}) fun _ => Or.inr rfl))))
    obtain ⟨D, hD⟩ := unifErr_iff.1 h
    refine ⟨D, fun d hd ε hε => ?_⟩
    obtain ⟨t1, t2, t3, t4, t5⟩ := hD d hd ε hε
    refine ⟨t1 trivial, t2 trivial, fun ho C hC => ⟨?_, ?_⟩⟩
    · rcases hC with rfl | rfl
      · exact t4 ho
      · exact t5 ho
    · rw [(t3 ho C hC).1]; exact t2 trivial
  · obtain ⟨K₀, hK₀⟩ := windowCost_close H
    exact ⟨9, by norm_num, K₀, hK₀⟩

end VoteTrees
