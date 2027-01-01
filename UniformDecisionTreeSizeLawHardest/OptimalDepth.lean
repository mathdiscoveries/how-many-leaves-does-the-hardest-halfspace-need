/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import UniformDecisionTreeSizeLawHardest.DepthCap
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The depth of an optimal vote tree, and the factor for even dimensions

The last part of Section 11 of the written proof. Among the shapes within the leaf budget take one with the least
error. If it is too deep, exchange some deepest nodes for a missing balanced node with its ancestors. The second part
computes both optima at the error `(1 - u_m)/2`.
-/

@[expose] public section

noncomputable section

namespace VoteTrees

open Finset

/-- A missing node with margin zero can be added together with its missing ancestors. -/
theorem Shape.exists_add_prefix (S : Shape) (j : ℕ) (q : ℤ) (h : S.bal j q < walk j q) :
    ∃ S' : Shape, S.Le S' ∧ S'.nodes ≤ S.nodes + (j + 1) ∧ S'.depth ≤ max S.depth (j + 1) ∧
      S.bal j q + 1 ≤ S'.bal j q := by
  induction j generalizing S q with
  | zero =>
    cases S with
    | leaf =>
      refine ⟨.node .leaf .leaf, trivial, by simp [nodes], by simp [depth], ?_⟩
      simp only [bal, walk] at h ⊢
      split_ifs at h ⊢ <;> omega
    | node a b => simp [bal, walk] at h
  | succ j ih =>
    have key : ∀ a b : Shape, (Shape.node a b).bal (j + 1) q < walk (j + 1) q →
        ∃ a' b' : Shape, a.Le a' ∧ b.Le b' ∧ a'.nodes + b'.nodes ≤ a.nodes + b.nodes + (j + 1) ∧
          max a'.depth b'.depth ≤ max (max a.depth b.depth) (j + 1) ∧
          (Shape.node a b).bal (j + 1) q + 1 ≤ (Shape.node a' b').bal (j + 1) q := by
      intro a b hab
      simp only [bal, walk] at hab ⊢
      by_cases ha : a.bal j (q - 1) < walk j (q - 1)
      · obtain ⟨a', h1, h2, h3, h4⟩ := ih a (q - 1) ha
        exact ⟨a', b, h1, b.le_refl, by omega, by omega, by omega⟩
      · obtain ⟨b', h1, h2, h3, h4⟩ := ih b (q + 1) (by omega)
        exact ⟨a, b', a.le_refl, h1, by omega, by omega, by omega⟩
    cases S with
    | leaf =>
      obtain ⟨a', b', -, -, h1, h2, h3⟩ := key .leaf .leaf (by simpa [bal] using h)
      refine ⟨.node a' b', trivial, ?_, ?_, ?_⟩
      · simp only [nodes] at h1 ⊢; omega
      · simp only [depth] at h2 ⊢; omega
      · simpa [bal] using h3
    | node a b =>
      obtain ⟨a', b', h1, h2, h3, h4, h5⟩ := key a b h
      refine ⟨.node a' b', ⟨h1, h2⟩, ?_, ?_, h5⟩
      · simp only [nodes]; omega
      · simp only [depth]; omega

/-- Between two nested shapes there is one of every size. -/
theorem Shape.exists_between {T S : Shape} (h : T.Le S) (k : ℕ) (h1 : T.nodes ≤ k) (h2 : k ≤ S.nodes) :
    ∃ U : Shape, T.Le U ∧ U.Le S ∧ U.nodes = k := by
  induction S generalizing T k with
  | leaf =>
    cases T with
    | leaf => exact ⟨.leaf, trivial, trivial, by simp only [nodes] at h2 ⊢; omega⟩
    | node a b => exact h.elim
  | node c e hc he =>
    by_cases hk : k = 0
    · subst hk
      cases T with
      | leaf => exact ⟨.leaf, trivial, trivial, rfl⟩
      | node a b => simp [nodes] at h1
    have key : ∀ a b : Shape, a.Le c → b.Le e → a.nodes + b.nodes + 1 ≤ k →
        ∃ a' b', a.Le a' ∧ a'.Le c ∧ b.Le b' ∧ b'.Le e ∧ a'.nodes + b'.nodes + 1 = k := by
      intro a b ha hb hab
      simp only [nodes] at h2
      have n1 := ha.nodes_le
      have n2 := hb.nodes_le
      obtain ⟨a', a1, a2, a3⟩ := hc ha (min c.nodes (k - 1 - b.nodes)) (by omega) (by omega)
      obtain ⟨b', b1, b2, b3⟩ := he hb (k - 1 - a'.nodes) (by omega) (by omega)
      exact ⟨a', b', a1, a2, b1, b2, by omega⟩
    cases T with
    | leaf =>
      obtain ⟨a', b', -, a2, -, b2, h3⟩ := key .leaf .leaf trivial trivial (by simp only [nodes]; omega)
      exact ⟨.node a' b', trivial, ⟨a2, b2⟩, by simp only [nodes]; omega⟩
    | node a b =>
      obtain ⟨a', b', a1, a2, b1, b2, h3⟩ := key a b h.1 h.2 (by simp only [nodes] at h1; omega)
      exact ⟨.node a' b', ⟨a1, b1⟩, ⟨a2, b2⟩, by simp only [nodes]; omega⟩

/-- A shape has at least one internal node at every depth below its own depth. -/
theorem Shape.nodes_deep (S : Shape) (r s : ℕ) (h : r + s ≤ S.depth) :
    (S.inf (full r)).nodes + s ≤ S.nodes := by
  have h1 : (S.inf (full r)).depth ≤ r := (inf_le_right _ _).depth_le.trans (depth_full r).le
  rw [nodes_eq_sum h1, nodes_eq_sum (S := S) (Nat.le_refl S.depth)]
  have h2 : range S.depth = range r ∪ Finset.Ico r S.depth := by
    rw [Finset.range_eq_Ico, Finset.range_eq_Ico, Finset.Ico_union_Ico_eq_Ico (by omega) (by omega)]
  have h3 : Disjoint (range r) (Finset.Ico r S.depth) := by
    rw [Finset.range_eq_Ico]; exact Finset.Ico_disjoint_Ico_consecutive 0 r _
  rw [h2, sum_union h3]
  refine add_le_add (sum_le_sum fun j _ => (inf_le_left _ _).splitsAt_le j) ?_
  have h4 : ∀ j ∈ Finset.Ico r S.depth, 1 ≤ S.splitsAt j := by
    intro j hj
    have := (Finset.mem_Ico.1 hj).2
    by_contra hh
    have := (S.depth_le_iff j).2 (by omega)
    omega
  have h5 := Finset.card_nsmul_le_sum _ _ 1 h4
  rw [Nat.card_Ico, smul_eq_mul, mul_one] at h5
  exact le_trans (by omega) h5

/-- The balanced nodes that a smaller shape lacks are among all nodes that it lacks. -/
theorem Shape.bal_add_splitsAt_le {U S : Shape} (h : U.Le S) (j : ℕ) (q : ℤ) :
    S.bal j q + U.splitsAt j ≤ S.splitsAt j + U.bal j q := by
  induction S generalizing U j q with
  | leaf =>
    cases U with
    | leaf => simp [bal]
    | node a b => exact h.elim
  | node c e hc he =>
    cases U with
    | leaf => simpa [bal, splitsAt] using (Shape.node c e).bal_le_splitsAt j q
    | node a b =>
      cases j with
      | zero => simp only [bal, splitsAt]; omega
      | succ j =>
        have h1 := hc h.1 j (q - 1)
        have h2 := he h.2 j (q + 1)
        simp only [bal, splitsAt]; omega

theorem Shape.bal_sub_le_splitsAt_sub (S : Shape) {U : Shape} (h : U.Le S) (j : ℕ) :
    (S.bal j 0 : ℝ) - U.bal j 0 ≤ (S.splitsAt j : ℝ) - U.splitsAt j := by
  have h1 : ((S.bal j 0 + U.splitsAt j : ℕ) : ℝ) ≤ ((S.splitsAt j + U.bal j 0 : ℕ) : ℝ) := by
    exact_mod_cast bal_add_splitsAt_le h j 0
  push_cast at h1; linarith

theorem Shape.sum_even_splits_sub_le {U S : Shape} (h : U.Le S) (s : Finset ℕ) :
    ∑ l ∈ s, ((S.splitsAt (2 * l) : ℝ) - U.splitsAt (2 * l)) ≤ (S.nodes : ℝ) - U.nodes := by
  set R := S.depth + U.depth + (s.image (2 * ·)).sup id + 1 with hR
  rw [nodes_eq_sum (S := S) (r := R) (by omega), nodes_eq_sum (S := U) (r := R) (by omega)]
  push_cast
  rw [← sum_sub_distrib]
  have h5 : ∑ i ∈ s, ((S.splitsAt (2 * i) : ℝ) - U.splitsAt (2 * i)) =
      ∑ k ∈ s.image (2 * ·), ((S.splitsAt k : ℝ) - U.splitsAt k) := by
    rw [sum_image]; intro a _ b _ h; simpa using h
  rw [h5]
  refine sum_le_sum_of_subset_of_nonneg (fun k hk => ?_) fun k _ _ => ?_
  · have := le_sup (f := id) hk
    simp only [id] at this
    exact mem_range.2 (by omega)
  · rw [sub_nonneg]; exact_mod_cast h.splitsAt_le k

/-- **The depth of an optimal vote tree.** Let `d` be odd, `0 ≤ ε < 1/2`, and let `i` be the least integer with
`binom(2i, i) ≥ T_ε(V_d)`. Some tree with error at most `ε` against `V_d` and exactly `T_ε(V_d)` leaves has depth at
most `4i + 2 ⌈log₂(2i + 1)⌉ + 2`. -/
theorem odd_vote_depth {d : ℕ} (hd : Odd d) {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε < 1 / 2) :
    ∃ g : DTree d, g.ReadOnce ∧ err g (vote d d) ≤ ε ∧ g.leaves = treeSize ε (vote d d) ∧
      g.depth ≤ 4 * centralIndex (treeSize ε (vote d d)) +
        2 * ⌈Real.logb 2 (2 * (centralIndex (treeSize ε (vote d d)) : ℝ) + 1)⌉₊ + 2 := by
  obtain ⟨m, rfl⟩ := hd
  set L := treeSize ε (vote (2 * m + 1) (2 * m + 1)) with hL
  set i := centralIndex (L : ℝ) with hi
  have hiL : L ≤ i.centralBinom := by
    have : (L : ℝ) ≤ i.centralBinom := (centralIndex_isLeast _).1
    exact_mod_cast this
  have hF := recode_one_fun (vote (2 * m + 1) (2 * m + 1))
  -- a shape with the least error within the budget
  obtain ⟨S₀, a1, a2, a3⟩ := exists_treeSize_shape h0 (isAdmissible_threshold (2 * m + 1) (2 * m + 1) ((2 * m + 1 + 1) / 2))
  change ((S₀.loss fun y => vote (2 * m + 1) (2 * m + 1) (recode 1 (fun _ => false) y) : ℕ) : ℝ) ≤ _ at a2
  change L = _ at a3
  rw [hF] at a2
  have hfin : {S : Shape | S.depth ≤ 2 * m + 1 ∧ S.nodes + 1 ≤ L}.Finite :=
    (Shape.finite_depth_le (2 * m + 1)).subset fun S hS => hS.1
  obtain ⟨S, ⟨s1, s2⟩, hmin⟩ := Set.exists_min_image _ (fun S : Shape => S.loss (vote (2 * m + 1) (2 * m + 1))) hfin
    ⟨S₀, a1, a3.ge⟩
  have hS : (S.loss (vote (2 * m + 1) (2 * m + 1)) : ℝ) ≤ 2 ^ (2 * m + 1) * ε := by
    refine le_trans ?_ a2
    exact_mod_cast hmin S₀ ⟨a1, a3.ge⟩
  have hSL : S.nodes + 1 = L := by
    refine le_antisymm s2 ?_
    refine treeSize_le_shape (ε := ε) _ 1 (fun _ => false) s1 ?_
    rw [hF]; exact hS
  suffices hdepth : S.depth ≤ 4 * i + 2 * ⌈Real.logb 2 (2 * (i : ℝ) + 1)⌉₊ + 2 by
    obtain ⟨g, g1, g2, g3⟩ := exists_tree (vote (2 * m + 1) (2 * m + 1)) 1 (fun _ => false) S s1
    rw [hF] at g3
    refine ⟨g, g1.readOnce, ?_, ?_, ?_⟩
    · rw [err_eq, g3, div_le_iff₀ (by positivity)]; linarith
    · rw [leaves_eq_nodes fun j => (g2 j).symm]; exact hSL
    · rw [depth_eq_depth fun j => (g2 j).symm]; exact hdepth
  by_contra hc
  push Not at hc
  set a := ⌈Real.logb 2 (2 * (i : ℝ) + 1)⌉₊ with ha
  have him : i ≤ m := by omega
  have hpow : (2 * (i : ℝ) + 1) ≤ 2 ^ a := by
    have := Nat.le_ceil (Real.logb 2 (2 * (i : ℝ) + 1))
    rwa [Real.logb_le_iff_le_rpow (by norm_num) (by positivity), Real.rpow_natCast] at this
  set k := i + a + 1 with hk
  set T := S.inf (Shape.full (2 * k)) with hT
  have h1 : T.nodes + (2 * i + 1) ≤ S.nodes := S.nodes_deep (2 * k) (2 * i + 1) (by omega)
  obtain ⟨U, u1, u2, u3⟩ := Shape.exists_between (T := T) (Shape.inf_le_left S (Shape.full (2 * k)))
    (S.nodes - (2 * i + 1)) (by omega) (by omega)
  -- the balanced nodes above depth `2k` are kept
  have hkeep : ∀ l < k, U.bal (2 * l) 0 = S.bal (2 * l) 0 := by
    intro l hl
    refine le_antisymm (u2.bal_le _ _) (le_trans ?_ (u1.bal_le _ _))
    have h2 := S.bal_sup (Shape.full (2 * k)) (2 * l) 0
    rw [← hT] at h2
    have h3 : (S.sup (Shape.full (2 * k))).bal (2 * l) 0 ≤ (Shape.full (2 * k)).bal (2 * l) 0 := by
      rw [Shape.bal_full (by omega)]; exact Shape.bal_le_walk _ _ _
    omega
  have hg0 := splitGain_pos m i
  have hlost : adv m S - adv m U ≤ splitGain m i / 2 := by
    set g := splitGain m i / 2 ^ (a + 1) with hg
    have hgpos : 0 < g := by positivity
    have h2 : adv m S - adv m U ≤ g * (((S.nodes : ℕ) : ℝ) - U.nodes) := by
      have hb : ∀ l, l ≤ m → k ≤ l → splitGain m l ≤ g := by
        intro l hl hkl
        refine (splitGain_anti hkl hl).trans ?_
        have := splitGain_le_pow (m := m) (i := i) (k := a + 1) (by omega)
        rw [hg, le_div_iff₀ (by positivity), hk, add_assoc]; linarith
      have h3 : ∀ l ∈ range (m + 1), (S.bal (2 * l) 0 : ℝ) * splitGain m l - (U.bal (2 * l) 0 : ℝ) * splitGain m l ≤
          g * ((S.splitsAt (2 * l) : ℝ) - U.splitsAt (2 * l)) := by
        intro l hl
        have hl := mem_range.1 hl
        have h5 : ((U.splitsAt (2 * l) : ℕ) : ℝ) ≤ S.splitsAt (2 * l) := by exact_mod_cast u2.splitsAt_le _
        by_cases hlk : l < k
        · rw [hkeep l hlk, sub_self]; exact mul_nonneg hgpos.le (by linarith)
        · have h6 := S.bal_sub_le_splitsAt_sub u2 (2 * l)
          have h7 : (0 : ℝ) ≤ (S.bal (2 * l) 0 : ℝ) - U.bal (2 * l) 0 := by
            rw [sub_nonneg]; exact_mod_cast u2.bal_le _ _
          rw [← sub_mul, mul_comm]
          exact mul_le_mul (hb l (by omega) (by omega)) h6 h7 hgpos.le
      rw [adv, adv, ← sum_sub_distrib]
      refine (sum_le_sum h3).trans ?_
      rw [← mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ hgpos.le
      have := Shape.sum_even_splits_sub_le u2 (range (m + 1))
      exact this
    have h4 : ((S.nodes : ℕ) : ℝ) - U.nodes = 2 * i + 1 := by
      have : S.nodes = U.nodes + (2 * i + 1) := by omega
      rw [this]; push_cast; ring
    rw [h4] at h2
    refine h2.trans ?_
    rw [hg, pow_succ, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  -- add a missing balanced node at level `i`
  have hmiss : U.bal (2 * i) 0 < walk (2 * i) 0 := by
    rw [walk_even, hkeep i (by omega)]
    have := sum_bal_le S {i}
    rw [sum_singleton] at this
    omega
  obtain ⟨V, v1, v2, v3, v4⟩ := U.exists_add_prefix (2 * i) 0 hmiss
  have hgain : adv m U + splitGain m i ≤ adv m V := by
    have h5 : ∀ l ∈ range (m + 1), 0 ≤ (V.bal (2 * l) 0 : ℝ) * splitGain m l - (U.bal (2 * l) 0 : ℝ) * splitGain m l := by
      intro l _
      rw [← sub_mul]
      refine mul_nonneg (sub_nonneg.2 ?_) (splitGain_pos _ _).le
      exact_mod_cast v1.bal_le _ _
    have h6 := single_le_sum h5 (mem_range.2 (Nat.lt_succ_of_le him))
    rw [sum_sub_distrib] at h6
    have h7 : (U.bal (2 * i) 0 : ℝ) + 1 ≤ V.bal (2 * i) 0 := by exact_mod_cast v4
    have h8 := mul_le_mul_of_nonneg_right h7 hg0.le
    rw [adv, adv]
    linarith
  have hV := hmin V ⟨by have := u2.depth_le; omega, by omega⟩
  have hV' : (S.loss (vote (2 * m + 1) (2 * m + 1)) : ℝ) ≤ V.loss (vote (2 * m + 1) (2 * m + 1)) := by exact_mod_cast hV
  have h9 : adv m V ≤ adv m S := by
    rw [adv_eq, adv_eq]
    have := div_le_div_of_nonneg_right hV' (show (0 : ℝ) ≤ 4 ^ m by positivity)
    linarith
  linarith

/-- **The randomized factor `2` for even dimensions is optimal.** Let `d = 2m` with `m ≥ 1`, and `ε = (1 - u_m) / 2` with
`u_m = binom(2m, m) / 4^m`, which lies in `[0, 1/2)`. Then `R_ε(V_d) = 1` and `R_ε(V_{d-1}) = 2 - 1/d`, where `V_{d-1}` is
the vote of the first `d - 1` of the `d` bits. So `W_ε(C) ≥ (2 - 1/d) R_ε(V_d)` for both classes `C`. -/
theorem even_factor_sharp {m : ℕ} (hm : 1 ≤ m) :
    0 ≤ (1 - centralProb m) / 2 ∧ (1 - centralProb m) / 2 < 1 / 2 ∧
    randSize ((1 - centralProb m) / 2) (vote (2 * m) (2 * m)) = 1 ∧
    randSize ((1 - centralProb m) / 2) (vote (2 * m) (2 * m - 1)) = 2 - 1 / ((2 * m : ℕ) : ℝ) ∧
    ∀ C : Set ((Fin (2 * m) → Bool) → Bool), IsTargetClass C →
      (2 - 1 / ((2 * m : ℕ) : ℝ)) * randSize ((1 - centralProb m) / 2) (vote (2 * m) (2 * m)) ≤
        worstRandSize C ((1 - centralProb m) / 2) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have hu0 := centralProb_pos (k + 1)
  have hu1 := centralProb_le_one (k + 1)
  set ε := (1 - centralProb (k + 1)) / 2 with hε
  have h0 : 0 ≤ ε := by rw [hε]; linarith
  have h1 : ε < 1 / 2 := by rw [hε]; linarith
  have e4 : (2 : ℝ) ^ (2 * (k + 1)) = 4 ^ (k + 1) := by rw [pow_mul]; norm_num
  have hone : randSize ε (vote (2 * (k + 1)) (2 * (k + 1))) = 1 := by
    refine le_antisymm ?_ (one_le_randSize h0 _)
    have hl : (2 * Shape.leaf.loss (vote (2 * (k + 1)) (2 * (k + 1))) : ℝ) + (k + 1).centralBinom = 4 ^ (k + 1) := by
      have := loss_vote_even (k + 1) Shape.leaf
      simp only [Shape.bal, zero_mul, sum_const_zero, mul_zero, add_zero] at this
      exact_mod_cast this
    have := randSize_vote_le (d := 2 * (k + 1)) h0 (A := .leaf) (B := .leaf) (Nat.zero_le _) (Nat.zero_le _) (β := 0)
      le_rfl zero_le_one (by
        rw [e4, hε]
        rw [centralBinom_eq] at hl
        linarith)
    simpa [Shape.nodes] using this
  have hu : centralProb (k + 1) = centralProb k * (1 - 1 / ((2 * (k + 1) : ℕ) : ℝ)) := by
    rw [centralProb_succ]; push_cast; congr 1; field_simp; ring
  have hq0 : (0 : ℝ) ≤ 1 - 1 / ((2 * (k + 1) : ℕ) : ℝ) := by
    have : (1 : ℝ) / ((2 * (k + 1) : ℕ) : ℝ) ≤ 1 := by
      rw [div_le_one (by positivity)]; exact_mod_cast (by omega : 1 ≤ 2 * (k + 1))
    linarith
  -- the balanced vote with one ignored bit
  have hext : vote (2 * (k + 1)) (2 * (k + 1) - 1) = ext (vote (2 * k + 1) (2 * k + 1)) := vote_ext le_rfl
  have hloss : ∀ S : Shape, (S.loss (vote (2 * (k + 1)) (2 * (k + 1) - 1)) : ℝ) = 2 * 4 ^ k * (1 - adv k S) := by
    intro S
    rw [hext, Shape.loss_ext, adv_eq]; push_cast; field_simp; ring
  have hadv : ∀ S : Shape, adv k S ≤ centralProb k * S.nodes := by
    intro S
    have := adv_le (Nat.zero_le k) S
    simp only [zero_add, arcMass, range_one, sum_singleton, centralProb_zero, one_mul, Nat.sub_zero, splitGain, pow_zero,
      div_one, Nat.centralBinom_zero, Nat.cast_one] at this
    linarith
  have hF := recode_one_fun (vote (2 * (k + 1)) (2 * (k + 1) - 1))
  have htwo : randSize ε (vote (2 * (k + 1)) (2 * (k + 1) - 1)) = 2 - 1 / ((2 * (k + 1) : ℕ) : ℝ) := by
    refine le_antisymm ?_ ?_
    · have h2 := randSize_le_shapes h0 (vote (2 * (k + 1)) (2 * (k + 1) - 1)) 1 (fun _ => false) (A := .leaf)
        (B := .node .leaf .leaf) (Nat.zero_le _) (by simp only [Shape.depth]; omega) hq0 (by
          have : (0 : ℝ) ≤ 1 / ((2 * (k + 1) : ℕ) : ℝ) := by positivity
          linarith) (by
          rw [hF, hloss, hloss, e4, hε, hu]
          have a1 : adv k .leaf = 0 := by simp [adv, Shape.bal]
          have a2 : adv k (.node .leaf .leaf) = centralProb k := by
            rw [adv, sum_eq_single 0]
            · simp [Shape.bal, splitGain]
            · intro b _ hb
              obtain ⟨c, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
              rw [show 2 * (c + 1) = 2 * c + 1 + 1 by ring]
              simp [Shape.bal]
            · simp
          rw [a1, a2, pow_succ]
          linarith)
      refine h2.trans (le_of_eq ?_)
      simp only [Shape.nodes]; push_cast; ring
    · obtain ⟨κ, -, A, B, -, -, -, -, β, b0, b1, h2, -, h3⟩ :=
        exists_randSize_eq h0 (isAdmissible_threshold (2 * (k + 1)) (2 * (k + 1) - 1) ((2 * (k + 1) - 1 + 1) / 2))
      change (1 - β) * ((A.loss fun y => vote (2 * (k + 1)) (2 * (k + 1) - 1) (recode 1 (fun _ => false) y) : ℕ) : ℝ) +
        β * ((B.loss fun y => vote (2 * (k + 1)) (2 * (k + 1) - 1) (recode 1 (fun _ => false) y) : ℕ) : ℝ) ≤ _ at h2
      change randSize ε (vote (2 * (k + 1)) (2 * (k + 1) - 1)) = _ at h3
      rw [hF, hloss, hloss, e4, hε, pow_succ] at h2
      rw [h3]
      have h4 : (0 : ℝ) < 4 ^ k := by positivity
      have h5 : centralProb (k + 1) ≤ (1 - β) * adv k A + β * adv k B := by
        by_contra hh; push Not at hh; nlinarith
      have h6 := mul_le_mul_of_nonneg_left (hadv A) (sub_nonneg.2 b1)
      have h7 := mul_le_mul_of_nonneg_left (hadv B) b0
      have h8 : centralProb k * (1 - 1 / ((2 * (k + 1) : ℕ) : ℝ)) ≤ centralProb k * ((1 - β) * A.nodes + β * B.nodes) := by
        rw [← hu]; linarith
      have h9 := le_of_mul_le_mul_left h8 (centralProb_pos k)
      linarith
  refine ⟨h0, h1, hone, htwo, fun C hC => ?_⟩
  rw [hone, mul_one, ← htwo]
  exact le_worstRandSize ε (threshold_mem hC _ _)

end VoteTrees
