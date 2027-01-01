/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import UniformDecisionTreeSizeLawHardest.Priced
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The finite problems

The problems `Q_K` of Section 12 of the written proof and their price form. If `Q_K(z)` is finite, it is attained, which is
one of the assertions of `optima_attained`. The proof finds a mixture of two forests of deterministic trees that are both
optimal at one price, and `windowCost_eq` gives the exact value `max_λ (λ z - Ψ_K(λ))` with an explicit function `Ψ_K`.
-/

@[expose] public section

noncomputable section

namespace VoteTrees

open Finset

/-- The shape of a tree. -/
def DTree.shape {d : ℕ} : DTree d → Shape
  | DTree.leaf _ => .leaf
  | DTree.node _ zero one => .node zero.shape one.shape

theorem DTree.splitsAt_shape {d : ℕ} (g : DTree d) (j : ℕ) : g.shape.splitsAt j = g.splitsAt j := by
  induction g generalizing j with
  | leaf b => simp [shape, Shape.splitsAt, splitsAt]
  | node i a b ha hb => cases j <;> simp [shape, Shape.splitsAt, splitsAt, ha, hb]

/-- Every shape of small depth is the shape of an ordered tree. -/
theorem exists_ordered_of_shape {d : ℕ} (S : Shape) (j : ℕ) (h : j + S.depth ≤ d) :
    ∃ g : DTree d, g.OrderedFrom 1 j ∧ g.shape = S := by
  induction S generalizing j with
  | leaf => exact ⟨.leaf false, trivial, rfl⟩
  | node a b ha hb =>
    simp only [Shape.depth] at h
    obtain ⟨g, g1, g2⟩ := ha (j + 1) (by omega)
    obtain ⟨k, k1, k2⟩ := hb (j + 1) (by omega)
    exact ⟨.node ⟨j, by omega⟩ g k, ⟨rfl, g1, k1⟩, by rw [DTree.shape, g2, k2]⟩

/-- The rewards in the window: `4^(K - l)` at depth `2l` and zero at odd depths. -/
def winRew (K j : ℕ) : ℝ := if Even j then (4 : ℝ) ^ ((K : ℤ) - ((j / 2 : ℕ) : ℤ)) else 0

theorem winRew_nonneg (K j : ℕ) : 0 ≤ winRew K j := by unfold winRew; split_ifs <;> positivity

theorem winRew_even (K l : ℕ) : winRew K (2 * l) = (4 : ℝ) ^ ((K : ℤ) - l) := by
  rw [winRew, ite_eq_left ⟨l, by ring⟩]; congr 2; omega

theorem winRew_odd (K l : ℕ) : winRew K (2 * l + 1) = 0 := by
  rw [winRew, ite_eq_right (by simp)]

/-- The reward of a tree in terms of its shape. -/
theorem zeroReward_eq {d : ℕ} (K : ℕ) (g : DTree d) (j : ℕ) (s : ℤ) (l : ℝ) :
    l * g.zeroReward K j s - g.shape.nodes = g.shape.val (fun i => l * winRew K (i + j)) s := by
  induction g generalizing j s with
  | leaf b => simp [DTree.zeroReward, DTree.shape, Shape.nodes, Shape.val]
  | node i a b ha hb =>
    have h1 := ha (j + 1) (s - 1)
    have h2 := hb (j + 1) (s + 1)
    have e : ∀ j, (fun i => l * winRew K (i + (j + 1))) = fun i => (fun i => l * winRew K (i + j)) (i + 1) := by
      intro j; funext i; simp only; congr 2; ring
    rw [e] at h1 h2
    have h3 : (if s = 0 then l * winRew K (0 + j) else 0) =
        l * (if s = 0 ∧ Even j then (4 : ℝ) ^ ((K : ℤ) - ((j / 2 : ℕ) : ℤ)) else 0) := by
      rw [zero_add, winRew]
      by_cases hs : s = 0 <;> by_cases hj : Even j <;> simp [hs, hj]
    rw [DTree.zeroReward, DTree.shape, Shape.val, ← h1, ← h2, h3]
    simp only [Shape.nodes]; push_cast; ring

/-- The number of internal nodes of an ordered tree of the window. -/
theorem sum_splits_eq {d : ℕ} {g : DTree d} (hg : g.ReadOnce) :
    ∑ j ∈ range d, (g.splitsAt j : ℝ) = g.shape.nodes := by
  have h : g.shape.depth ≤ d := by
    rw [Shape.depth_le_iff, DTree.splitsAt_shape, ← DTree.depth_le_iff]; exact hg.depth_le
  rw [Shape.nodes_eq_sum h]; push_cast
  exact sum_congr rfl fun j _ => by rw [DTree.splitsAt_shape]

theorem DTree.ReadOnce.shape_depth {d : ℕ} {g : DTree d} (hg : g.ReadOnce) : g.shape.depth ≤ d := by
  rw [Shape.depth_le_iff, DTree.splitsAt_shape, ← DTree.depth_le_iff]; exact hg.depth_le

/-- The margin of the root with the index `k`. -/
def rootMargin (K : ℕ) (k : Fin (4 * K + 1)) : ℤ := 2 * (((k : ℕ) : ℤ) - 2 * (K : ℤ))

/-- `Ψ_K(λ)`, the largest value of `λ (reward - K) - cost` in the window. -/
def windowDual (K : ℕ) (l : ℝ) : ℝ :=
  (∑ k : Fin (4 * K + 1), best (fun j => l * winRew K j) (4 * K + 1) (rootMargin K k)) / 4 ^ K - l * K

/-- Weak duality in the window. -/
theorem le_forestCost {K : ℕ} {μ : Fin (4 * K + 1) → PMF (DTree (4 * K + 1))} (hμ : IsWindowForest K μ) {z l : ℝ}
    (hl : 0 ≤ l) (h : (K : ℝ) + z ≤ forestReward K μ) : l * z - windowDual K l ≤ forestCost K μ := by
  have h1 : ∀ k, l * mean (μ k) (fun g => g.zeroReward K 0 (rootMargin K k)) -
      mean (μ k) (fun g => ∑ j ∈ range (4 * K + 1), (g.splitsAt j : ℝ)) ≤
      best (fun j => l * winRew K j) (4 * K + 1) (rootMargin K k) := by
    intro k
    have hr := (hμ k).isRandomTree
    rw [mean_eq_sum hr, mean_eq_sum hr, mul_sum, ← sum_sub_distrib]
    have h2 : ∀ g ∈ (finite_readOnce (d := 4 * K + 1)).toFinset,
        l * ((μ k g).toReal * g.zeroReward K 0 (rootMargin K k)) -
          (μ k g).toReal * ∑ j ∈ range (4 * K + 1), (g.splitsAt j : ℝ) ≤
        (μ k g).toReal * best (fun j => l * winRew K j) (4 * K + 1) (rootMargin K k) := by
      intro g hg
      have hg := finite_readOnce.mem_toFinset.1 hg
      rw [sum_splits_eq hg]
      have h3 := zeroReward_eq K g 0 (rootMargin K k) l
      have h4 := g.shape.val_le_best (fun j => l * winRew K j) (rootMargin K k) hg.shape_depth
      simp only [add_zero] at h3
      rw [← h3] at h4
      have h5 := mul_le_mul_of_nonneg_left h4 (ENNReal.toReal_nonneg (a := μ k g))
      linarith
    refine (sum_le_sum h2).trans ?_
    rw [← sum_mul, sum_weights hr, one_mul]
  have h2 := sum_le_sum fun k (_ : k ∈ univ) => h1 k
  rw [sum_sub_distrib, ← mul_sum] at h2
  have h3 := div_le_div_of_nonneg_right h2 (show (0 : ℝ) ≤ 4 ^ K by positivity)
  rw [sub_div, mul_div_assoc] at h3
  have h4 := mul_le_mul_of_nonneg_left h hl
  have e1 : forestReward K μ = (∑ k, mean (μ k) fun g => g.zeroReward K 0 (rootMargin K k)) / 4 ^ K := rfl
  have e2 : forestCost K μ = (∑ k, mean (μ k) fun g => ∑ j ∈ range (4 * K + 1), (g.splitsAt j : ℝ)) / 4 ^ K := rfl
  rw [windowDual]
  rw [← e1, ← e2] at h3
  linarith

/-- The reward of a shape in the window. -/
def Shape.winReward (S : Shape) (K : ℕ) (s : ℤ) : ℝ := ∑ j ∈ range (4 * K + 1), winRew K j * S.bal j s

theorem zeroReward_shape {K : ℕ} {g : DTree (4 * K + 1)} (hg : g.ReadOnce) (s : ℤ) :
    g.zeroReward K 0 s = g.shape.winReward K s := by
  have h1 := zeroReward_eq K g 0 s 1
  rw [Shape.val_eq _ _ _ hg.shape_depth] at h1
  simp only [add_zero, one_mul] at h1
  rw [Shape.winReward]; linarith

theorem Shape.winReward_le_full {S : Shape} {K : ℕ} (h : S.depth ≤ 4 * K + 1) (s : ℤ) :
    S.winReward K s ≤ (full (4 * K + 1)).winReward K s :=
  sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (by exact_mod_cast (le_full h).bal_le j s) (winRew_nonneg K j)

/-- The deterministic forests. -/
def forests (K : ℕ) : Finset (Fin (4 * K + 1) → Shape) :=
  Fintype.piFinset fun _ => (Shape.finite_depth_le (4 * K + 1)).toFinset

theorem mem_forests {K : ℕ} {T : Fin (4 * K + 1) → Shape} : T ∈ forests K ↔ ∀ k, (T k).depth ≤ 4 * K + 1 := by
  simp [forests, Fintype.mem_piFinset]

/-- Strong duality in the window: if the requirement can be met, then an optimal choice exists, and its cost is given by one
price. -/
theorem exists_window_opt {K : ℕ} {z : ℝ}
    (h : ∃ T ∈ forests K, (K : ℝ) + z ≤ (∑ k, (T k).winReward K (rootMargin K k)) / 4 ^ K) :
    ∃ μ, IsWindowForest K μ ∧ (K : ℝ) + z ≤ forestReward K μ ∧
      ∃ κ : ℝ, 0 ≤ κ ∧ forestCost K μ = κ * z - windowDual K κ := by
  obtain ⟨κ, k0, A, hA, B, hB, hmin, heq, hx, hlast⟩ := exists_edge (forests K)
    (fun T => (∑ k, ((T k).nodes : ℝ)) / 4 ^ K) (fun T => (∑ k, (T k).winReward K (rootMargin K k)) / 4 ^ K) _ h
  obtain ⟨β, b0, b1, h1, h2⟩ := exists_weight (κ := κ) (hlast.imp (fun h => ⟨by rw [h.2], h.1⟩) id) hx
  rw [mem_forests] at hA hB
  have hval : ∀ T ∈ forests K, (∑ k, ((T k).nodes : ℝ)) / 4 ^ K -
      κ * ((∑ k, (T k).winReward K (rootMargin K k)) / 4 ^ K) =
      -(∑ k, (T k).val (fun j => κ * winRew K j) (rootMargin K k)) / 4 ^ K := by
    intro T hT
    rw [mem_forests] at hT
    rw [← mul_div_assoc, ← sub_div, mul_sum, ← sum_sub_distrib, ← sum_neg_distrib]
    congr 1
    refine sum_congr rfl fun k _ => ?_
    rw [Shape.val_eq _ _ _ (hT k), Shape.winReward, mul_sum]
    have : ∑ j ∈ range (4 * K + 1), κ * winRew K j * ((T k).bal j (rootMargin K k) : ℝ) =
        ∑ j ∈ range (4 * K + 1), κ * (winRew K j * ((T k).bal j (rootMargin K k) : ℝ)) :=
      sum_congr rfl fun j _ => by ring
    rw [this]; ring
  -- the value at the optimal price
  have hopt : (∑ k, ((A k).nodes : ℝ)) / 4 ^ K - κ * ((∑ k, (A k).winReward K (rootMargin K k)) / 4 ^ K) =
      -(∑ k, best (fun j => κ * winRew K j) (4 * K + 1) (rootMargin K k)) / 4 ^ K := by
    refine le_antisymm ?_ ?_
    · choose T t1 t2 using fun k => exists_val_eq_best (fun j => κ * winRew K j) (4 * K + 1) (rootMargin K k)
      have h3 := hmin T (mem_forests.2 t1)
      rw [hval T (mem_forests.2 t1)] at h3
      simp only [t2] at h3
      exact h3
    · rw [hval A (mem_forests.2 hA)]
      refine div_le_div_of_nonneg_right (neg_le_neg (sum_le_sum fun k _ => ?_)) (by positivity)
      exact (A k).val_le_best _ _ (hA k)
  -- the mixture
  choose a a1 a2 using fun k => exists_ordered_of_shape (d := 4 * K + 1) (A k) 0 (by simpa using hA k)
  choose b b1' b2 using fun k => exists_ordered_of_shape (d := 4 * K + 1) (B k) 0 (by simpa using hB k)
  choose μ m1 m2 using fun k => exists_mixture_two b0 b1 (a k) (b k)
  have hF : IsWindowForest K μ := by
    intro k g hg
    rcases m1 k g hg with rfl | rfl
    · exact a1 k
    · exact b1' k
  have hR : forestReward K μ = (1 - β) * ((∑ k, (A k).winReward K (rootMargin K k)) / 4 ^ K) +
      β * ((∑ k, (B k).winReward K (rootMargin K k)) / 4 ^ K) := by
    have : forestReward K μ = (∑ k, mean (μ k) fun g => g.zeroReward K 0 (rootMargin K k)) / 4 ^ K := rfl
    rw [this, ← mul_div_assoc, ← mul_div_assoc, ← add_div, mul_sum, mul_sum, ← sum_add_distrib]
    congr 1
    refine sum_congr rfl fun k _ => ?_
    rw [m2, zeroReward_shape (a1 k).readOnce, zeroReward_shape (b1' k).readOnce, a2, b2]
  have hC : forestCost K μ = (1 - β) * ((∑ k, ((A k).nodes : ℝ)) / 4 ^ K) + β * ((∑ k, ((B k).nodes : ℝ)) / 4 ^ K) := by
    rw [forestCost, ← mul_div_assoc, ← mul_div_assoc, ← add_div, mul_sum, mul_sum, ← sum_add_distrib]
    congr 1
    refine sum_congr rfl fun k _ => ?_
    rw [m2, sum_splits_eq (a1 k).readOnce, sum_splits_eq (b1' k).readOnce, a2, b2]
  refine ⟨μ, hF, by rw [hR]; exact h1, κ, k0, ?_⟩
  rw [windowDual, hC]
  rw [neg_div] at hopt
  set P := (∑ k, best (fun j => κ * winRew K j) (4 * K + 1) (rootMargin K k)) / 4 ^ K
  set nA := (∑ k, ((A k).nodes : ℝ)) / 4 ^ K
  set nB := (∑ k, ((B k).nodes : ℝ)) / 4 ^ K
  set rA := (∑ k, (A k).winReward K (rootMargin K k)) / 4 ^ K
  set rB := (∑ k, (B k).winReward K (rootMargin K k)) / 4 ^ K
  have h5 : β * (nB - κ * rB) = β * (nA - κ * rA) := by rw [heq]
  linarith

/-- The value of the finite problem, whenever the requirement can be met. -/
theorem windowCost_eq {K : ℕ} {z : ℝ}
    (h : ∃ T ∈ forests K, (K : ℝ) + z ≤ (∑ k, (T k).winReward K (rootMargin K k)) / 4 ^ K) :
    ∃ μ, IsWindowForest K μ ∧ (K : ℝ) + z ≤ forestReward K μ ∧ windowCost K z = ENNReal.ofReal (forestCost K μ) ∧
      0 ≤ forestCost K μ ∧ (∃ κ : ℝ, 0 ≤ κ ∧ forestCost K μ = κ * z - windowDual K κ) ∧
      ∀ l : ℝ, 0 ≤ l → l * z - windowDual K l ≤ forestCost K μ := by
  obtain ⟨μ, m1, m2, κ, k0, m3⟩ := exists_window_opt h
  refine ⟨μ, m1, m2, le_antisymm (iInf₂_le μ ⟨m1, m2⟩) (le_iInf₂ fun ν hν => ENNReal.ofReal_le_ofReal ?_), ?_, ⟨κ, k0, m3⟩,
    fun l hl => le_forestCost m1 hl m2⟩
  · rw [m3]; exact le_forestCost hν.1 k0 hν.2
  · refine div_nonneg (sum_nonneg fun k _ => ?_) (by positivity)
    rw [mean_eq_sum (m1 k).isRandomTree]
    exact sum_nonneg fun g _ => mul_nonneg ENNReal.toReal_nonneg (sum_nonneg fun _ _ => Nat.cast_nonneg _)

/-- A finite value means that the requirement can be met by a deterministic forest. -/
theorem feasible_of_ne_top {K : ℕ} {z : ℝ} (h : windowCost K z ≠ ⊤) :
    ∃ T ∈ forests K, (K : ℝ) + z ≤ (∑ k, (T k).winReward K (rootMargin K k)) / 4 ^ K := by
  obtain ⟨μ, m1, m2⟩ : ∃ μ, IsWindowForest K μ ∧ (K : ℝ) + z ≤ forestReward K μ := by
    by_contra hc
    push Not at hc
    refine h (iInf₂_eq_top.2 fun μ hμ => absurd hμ.2 (not_le.2 (hc μ hμ.1)))
  refine ⟨fun _ => Shape.full (4 * K + 1), mem_forests.2 fun _ => (Shape.depth_full _).le, m2.trans ?_⟩
  refine div_le_div_of_nonneg_right (sum_le_sum fun k _ => ?_) (by positivity)
  have hr := (m1 k).isRandomTree
  rw [mean_eq_sum hr]
  calc _ ≤ ∑ g ∈ (finite_readOnce (d := 4 * K + 1)).toFinset,
        (μ k g).toReal * (Shape.full (4 * K + 1)).winReward K (rootMargin K k) := by
        refine sum_le_sum fun g hg => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
        have hg := finite_readOnce.mem_toFinset.1 hg
        refine (zeroReward_shape hg _).trans_le ?_
        exact Shape.winReward_le_full hg.shape_depth _
    _ = _ := by rw [← sum_mul, sum_weights hr, one_mul]

/-- The full forest has the reward `2K + 1`. -/
theorem feasible_of_le {K : ℕ} {z : ℝ} (hz : z ≤ K + 1) :
    ∃ T ∈ forests K, (K : ℝ) + z ≤ (∑ k, (T k).winReward K (rootMargin K k)) / 4 ^ K := by
  refine ⟨fun _ => Shape.full (4 * K + 1), mem_forests.2 fun _ => (Shape.depth_full _).le, ?_⟩
  rw [le_div_iff₀ (by positivity)]
  simp only [Shape.winReward]
  rw [sum_comm]
  have h1 : ∀ l ∈ range (2 * K + 1), (4 : ℝ) ^ K ≤
      ∑ k : Fin (4 * K + 1), winRew K (2 * l) * ((Shape.full (4 * K + 1)).bal (2 * l) (rootMargin K k) : ℝ) := by
    intro l hl
    have hl := mem_range.1 hl
    rw [← mul_sum, winRew_even]
    have h2 : (4 : ℝ) ^ l ≤ ∑ k : Fin (4 * K + 1), ((Shape.full (4 * K + 1)).bal (2 * l) (rootMargin K k) : ℝ) := by
      have h3 : (4 : ℕ) ^ l ≤ ∑ k : Fin (4 * K + 1), (Shape.full (4 * K + 1)).bal (2 * l) (rootMargin K k) := by
        rw [show 4 ^ l = 2 ^ (2 * l) by rw [pow_mul]; norm_num, ← Nat.sum_range_choose, Finset.sum_range]
        have h4 : ∀ i : Fin (2 * l + 1), (2 * l).choose i =
            (Shape.full (4 * K + 1)).bal (2 * l) (rootMargin K ⟨i + (2 * K - l), by omega⟩) := by
          intro i
          rw [Shape.bal_full (by omega), rootMargin, ← walk_eq_choose]
          congr 1
          push_cast [Nat.cast_sub (show l ≤ 2 * K by omega)]; ring
        rw [sum_congr rfl fun i _ => h4 i]
        rw [← sum_image (s := univ) (g := fun i : Fin (2 * l + 1) => (⟨i + (2 * K - l), by omega⟩ : Fin (4 * K + 1)))
          (f := fun k => (Shape.full (4 * K + 1)).bal (2 * l) (rootMargin K k))]
        · exact sum_le_sum_of_subset (subset_univ _)
        · intro i _ j _ h
          simp only [Fin.mk.injEq] at h
          exact Fin.ext (by omega)
      exact_mod_cast h3
    calc (4 : ℝ) ^ K = 4 ^ ((K : ℤ) - l) * 4 ^ l := by
          rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (by norm_num)]; congr 1; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)
  have h2 := sum_le_sum h1
  rw [sum_const, card_range, nsmul_eq_mul] at h2
  have h3 : ∑ l ∈ range (2 * K + 1), ∑ k : Fin (4 * K + 1), winRew K (2 * l) *
        ((Shape.full (4 * K + 1)).bal (2 * l) (rootMargin K k) : ℝ) ≤
      ∑ j ∈ range (4 * K + 1), ∑ k : Fin (4 * K + 1), winRew K j *
        ((Shape.full (4 * K + 1)).bal j (rootMargin K k) : ℝ) := by
    rw [← sum_image (s := range (2 * K + 1)) (g := fun l => 2 * l)
      (f := fun j => ∑ k : Fin (4 * K + 1), winRew K j * ((Shape.full (4 * K + 1)).bal j (rootMargin K k) : ℝ))]
    · refine sum_le_sum_of_subset_of_nonneg (fun j hj => ?_) fun j _ _ =>
        sum_nonneg fun k _ => mul_nonneg (winRew_nonneg K j) (Nat.cast_nonneg _)
      obtain ⟨l, hl, rfl⟩ := mem_image.1 hj
      have := mem_range.1 hl
      exact mem_range.2 (by omega)
    · intro a _ b _ h; simpa using h
  refine le_trans ?_ (h2.trans h3)
  push_cast
  exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

/-- **The optima are attained.** Let `d ≥ 1`.
1. For `ε ≥ 0` and every target `f` the numbers `T_ε(f)` and `R_ε(f)` are minima, and so is `D_r(f)` for every `r`.
2. For `ε ≥ 0` and both classes `C` the numbers `M_ε(C)` and `W_ε(C)` are maxima, and so is the worst error at each
   depth.
3. If `Q_K(z)` is finite, it is the cost of some choice of distributions with a reward of at least `K + z`. -/
theorem optima_attained {d : ℕ} (hd : 1 ≤ d) :
    (∀ (ε : ℝ) (f : (Fin d → Bool) → Bool), 0 ≤ ε →
      IsLeast {L | ∃ g : DTree d, g.ReadOnce ∧ err g f ≤ ε ∧ g.leaves = L} (treeSize ε f) ∧
      IsLeast {L | ∃ G : PMF (DTree d), IsRandomTree G ∧ meanErr G f ≤ ε ∧ meanLeaves G = L} (randSize ε f)) ∧
    (∀ (r : ℕ) (f : (Fin d → Bool) → Bool),
      IsLeast {e | ∃ g : DTree d, g.ReadOnce ∧ g.depth ≤ r ∧ err g f = e} (depthErr r f)) ∧
    (∀ C : Set ((Fin d → Bool) → Bool), IsTargetClass C →
      (∀ ε : ℝ, 0 ≤ ε → IsGreatest (treeSize ε '' C) (worstTreeSize C ε) ∧
        IsGreatest (randSize ε '' C) (worstRandSize C ε)) ∧
      ∀ r : ℕ, IsGreatest (depthErr r '' C) (worstDepthErr C r)) ∧
    ∀ (K : ℕ) (z : ℝ), windowCost K z ≠ ⊤ →
      ∃ μ : Fin (4 * K + 1) → PMF (DTree (4 * K + 1)), IsWindowForest K μ ∧ (K : ℝ) + z ≤ forestReward K μ ∧
        windowCost K z = ENNReal.ofReal (forestCost K μ) := by
  refine ⟨fun ε f h0 => ⟨treeSize_isLeast h0 f, randSize_isLeast h0 f⟩, fun r f => depthErr_isLeast r f, fun C hC =>
    ⟨fun ε _ => ⟨worstTreeSize_isGreatest hC.nonempty ε, worstRandSize_isGreatest hC.nonempty ε⟩,
      worstDepthErr_isGreatest hC.nonempty⟩, fun K z hz => ?_⟩
  obtain ⟨μ, m1, m2, m3, -⟩ := windowCost_eq (feasible_of_ne_top hz)
  exact ⟨μ, m1, m2, m3⟩

end VoteTrees
