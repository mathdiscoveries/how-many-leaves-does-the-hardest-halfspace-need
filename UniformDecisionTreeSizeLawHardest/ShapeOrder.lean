/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import UniformDecisionTreeSizeLawHardest.Edge
public import UniformDecisionTreeSizeLawHardest.Relabel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Nested shapes and optimal mixtures of two of them

A shape is a set of internal nodes of the full binary tree that contains all ancestors of its members. Unions and
intersections of such sets are of this kind, and both the number of nodes and the loss are additive for them. So an
optimal mixture can be supported on a nested pair of shapes (`exists_nested_opt`). The last part translates between
randomized trees and shapes.
-/

@[expose] public section

noncomputable section

namespace VoteTrees

open Finset

variable {d n : ℕ}

namespace Shape

/-- The union of the internal nodes. -/
def sup : Shape → Shape → Shape
  | leaf, T => T
  | node a b, leaf => node a b
  | node a b, node c e => node (a.sup c) (b.sup e)

/-- The common internal nodes. -/
def inf : Shape → Shape → Shape
  | leaf, _ => leaf
  | node _ _, leaf => leaf
  | node a b, node c e => node (a.inf c) (b.inf e)

/-- Every internal node of the first shape is one of the second. -/
def Le : Shape → Shape → Prop
  | leaf, _ => True
  | node _ _, leaf => False
  | node a b, node c e => a.Le c ∧ b.Le e

theorem le_refl (S : Shape) : S.Le S := by
  induction S with
  | leaf => trivial
  | node a b ha hb => exact ⟨ha, hb⟩

theorem inf_le_sup (S T : Shape) : (S.inf T).Le (S.sup T) := by
  induction S generalizing T with
  | leaf => trivial
  | node a b ha hb =>
    cases T with
    | leaf => trivial
    | node c e => exact ⟨ha c, hb e⟩

theorem le_sup_right (S T : Shape) : T.Le (S.sup T) := by
  induction S generalizing T with
  | leaf => exact T.le_refl
  | node a b ha hb =>
    cases T with
    | leaf => trivial
    | node c e => exact ⟨ha c, hb e⟩

theorem le_sup_left (S T : Shape) : S.Le (S.sup T) := by
  induction S generalizing T with
  | leaf => trivial
  | node a b ha hb =>
    cases T with
    | leaf => exact (node a b).le_refl
    | node c e => exact ⟨ha c, hb e⟩

theorem nodes_sup (S T : Shape) : (S.sup T).nodes + (S.inf T).nodes = S.nodes + T.nodes := by
  induction S generalizing T with
  | leaf => simp [sup, inf, nodes]
  | node a b ha hb =>
    cases T with
    | leaf => simp [sup, inf, nodes]
    | node c e => have h1 := ha c; have h2 := hb e; simp only [sup, inf, nodes]; omega

theorem splitsAt_sup (S T : Shape) (j : ℕ) :
    (S.sup T).splitsAt j + (S.inf T).splitsAt j = S.splitsAt j + T.splitsAt j := by
  induction S generalizing T j with
  | leaf => simp [sup, inf, splitsAt]
  | node a b ha hb =>
    cases T with
    | leaf => simp [sup, inf, splitsAt]
    | node c e =>
      cases j with
      | zero => rfl
      | succ j => have h1 := ha c j; have h2 := hb e j; simp only [sup, inf, splitsAt]; omega

theorem loss_sup (S T : Shape) (f : (Fin n → Bool) → Bool) :
    (S.sup T).loss f + (S.inf T).loss f = S.loss f + T.loss f := by
  induction S generalizing T n with
  | leaf => simp [sup, inf, add_comm]
  | node a b ha hb =>
    cases T with
    | leaf => simp [sup, inf]
    | node c e =>
      cases n with
      | zero => rfl
      | succ n =>
        have h1 := ha c (sec false f)
        have h2 := hb e (sec true f)
        simp only [sup, inf, loss]; omega

theorem depth_sup (S T : Shape) : (S.sup T).depth = max S.depth T.depth := by
  induction S generalizing T with
  | leaf => simp [sup, depth]
  | node a b ha hb =>
    cases T with
    | leaf => simp [sup, depth]
    | node c e => simp only [sup, depth, ha, hb]; omega

theorem Le.depth_le {S T : Shape} (h : S.Le T) : S.depth ≤ T.depth := by
  induction S generalizing T with
  | leaf => simp [depth]
  | node a b ha hb =>
    cases T with
    | leaf => exact h.elim
    | node c e => have h1 := ha h.1; have h2 := hb h.2; simp only [depth]; omega

theorem Le.splitsAt_le {S T : Shape} (h : S.Le T) (j : ℕ) : S.splitsAt j ≤ T.splitsAt j := by
  induction S generalizing T j with
  | leaf => simp [splitsAt]
  | node a b ha hb =>
    cases T with
    | leaf => exact h.elim
    | node c e =>
      cases j with
      | zero => exact le_rfl
      | succ j => exact add_le_add (ha h.1 j) (hb h.2 j)

theorem Le.nodes_le {S T : Shape} (h : S.Le T) : S.nodes ≤ T.nodes := by
  induction S generalizing T with
  | leaf => simp [nodes]
  | node a b ha hb =>
    cases T with
    | leaf => exact h.elim
    | node c e => have h1 := ha h.1; have h2 := hb h.2; simp only [nodes]; omega

theorem Le.eq_of_nodes_le {S T : Shape} (h : S.Le T) (h' : T.nodes ≤ S.nodes) : S = T := by
  induction S generalizing T with
  | leaf =>
    cases T with
    | leaf => rfl
    | node c e => simp [nodes] at h'
  | node a b ha hb =>
    cases T with
    | leaf => exact h.elim
    | node c e =>
      have h1 := h.1.nodes_le
      have h2 := h.2.nodes_le
      simp only [nodes] at h'
      rw [ha h.1 (by omega), hb h.2 (by omega)]

theorem Le.loss_le {S T : Shape} (h : S.Le T) (f : (Fin n → Bool) → Bool) : T.loss f ≤ S.loss f := by
  induction S generalizing T n with
  | leaf => exact T.loss_le_leaf f
  | node a b ha hb =>
    cases T with
    | leaf => exact h.elim
    | node c e =>
      cases n with
      | zero => exact le_rfl
      | succ n => exact add_le_add (ha h.1 _) (hb h.2 _)

theorem finite_depth_le (r : ℕ) : {S : Shape | S.depth ≤ r}.Finite := by
  induction r with
  | zero =>
    refine (Set.finite_singleton leaf).subset fun S hS => ?_
    cases S with
    | leaf => rfl
    | node a b => simp [depth] at hS
  | succ r ih =>
    refine ((Set.finite_singleton leaf).union ((ih.prod ih).image fun u => node u.1 u.2)).subset fun S hS => ?_
    cases S with
    | leaf => exact Or.inl rfl
    | node a b =>
      simp only [Set.mem_ofPred_eq, depth, Nat.succ_le_succ_iff, max_le_iff] at hS
      exact Or.inr ⟨(a, b), ⟨hS.1, hS.2⟩, rfl⟩

/-- The full tree of depth `r`. -/
def full : ℕ → Shape
  | 0 => leaf
  | r + 1 => node (full r) (full r)

theorem depth_full (r : ℕ) : (full r).depth = r := by
  induction r with
  | zero => rfl
  | succ r ih => simp [full, depth, ih]

theorem le_full {S : Shape} {r : ℕ} (h : S.depth ≤ r) : S.Le (full r) := by
  induction S generalizing r with
  | leaf => trivial
  | node a b ha hb =>
    cases r with
    | zero => simp [depth] at h
    | succ r =>
      simp only [depth, Nat.succ_le_succ_iff, max_le_iff] at h
      exact ⟨ha h.1, hb h.2⟩

theorem loss_full (f : (Fin n → Bool) → Bool) : (full n).loss f = 0 := by
  induction n with
  | zero => exact loss_zero_bits _ f
  | succ n ih => simp [full, loss, ih]

/-- An optimal mixture under a depth cap can be taken on a nested pair of shapes, both optimal at a common price for a
mistake. -/
theorem exists_nested_opt (r : ℕ) (f : (Fin n → Bool) → Bool) (e : ℝ)
    (he : ∃ U : Shape, U.depth ≤ r ∧ (U.loss f : ℝ) ≤ e) :
    ∃ κ : ℝ, 0 ≤ κ ∧ ∃ A B : Shape, A.Le B ∧ B.depth ≤ r ∧
      (∀ U : Shape, U.depth ≤ r → (A.nodes : ℝ) + κ * A.loss f ≤ U.nodes + κ * U.loss f) ∧
      (B.nodes : ℝ) + κ * B.loss f = A.nodes + κ * A.loss f ∧
      ∃ β : ℝ, 0 ≤ β ∧ β ≤ 1 ∧ (1 - β) * A.loss f + β * B.loss f ≤ e ∧
        κ * ((1 - β) * A.loss f + β * B.loss f - e) = 0 := by
  obtain ⟨U, hU, hU'⟩ := he
  obtain ⟨κ, hκ, S, hS, T, hT, h1, h2, h3, h4⟩ := exists_edge (finite_depth_le r).toFinset
    (fun S => (S.nodes : ℝ)) (fun S => -(S.loss f : ℝ)) (-e) ⟨U, (finite_depth_le r).mem_toFinset.2 hU, by linarith⟩
  have hS' : S.depth ≤ r := (finite_depth_le r).mem_toFinset.1 hS
  have hT' : T.depth ≤ r := (finite_depth_le r).mem_toFinset.1 hT
  have h5 : ∀ U : Shape, U.depth ≤ r → (S.nodes : ℝ) + κ * S.loss f ≤ U.nodes + κ * U.loss f := fun U hU => by
    have := h1 U ((finite_depth_le r).mem_toFinset.2 hU); linarith
  rcases h4 with ⟨h4, h6⟩ | h4
  · subst h6
    exact ⟨κ, hκ, S, S, S.le_refl, hS', h5, rfl, 0, le_rfl, zero_le_one, by linarith, by rw [h4]; ring⟩
  · have hd : (S.sup T).depth ≤ r := by rw [depth_sup]; exact max_le hS' hT'
    have hd' : (S.inf T).depth ≤ r := (S.inf_le_sup T).depth_le.trans hd
    have h6 : ((S.sup T).nodes : ℝ) + (S.inf T).nodes = S.nodes + T.nodes := by exact_mod_cast S.nodes_sup T
    have h7 : ((S.sup T).loss f : ℝ) + (S.inf T).loss f = S.loss f + T.loss f := by exact_mod_cast S.loss_sup T f
    have h8 := h5 _ hd
    have h9 := h5 _ hd'
    have h10 : κ * ((S.sup T).loss f : ℝ) + κ * (S.inf T).loss f = κ * S.loss f + κ * T.loss f := by
      linear_combination κ * h7
    have h11 : ((S.sup T).loss f : ℝ) ≤ T.loss f := by exact_mod_cast (S.le_sup_right T).loss_le f
    have h12 : -((S.inf T).loss f : ℝ) < -e := by linarith
    obtain ⟨β, b1, b2, b3, b4⟩ := exists_weight (κ := κ) (Or.inr h12)
      (show -e ≤ -((S.sup T).loss f : ℝ) by linarith)
    exact ⟨κ, hκ, S.inf T, S.sup T, S.inf_le_sup T, hd, fun U hU => by linarith [h5 U hU], by linarith, β, b1, b2,
      by linarith, by linear_combination -b4⟩

end Shape

/-! ## Randomized trees and shapes -/

/-- A price inequality for all shapes up to a depth gives a lower bound for every randomized tree up to this depth. -/
theorem price_le_mean {f : (Fin d → Bool) → Bool} {σ : Equiv.Perm (Fin d)} {c : Fin d → Bool}
    (hf : IsAdmissible f σ c) {r : ℕ} {κ v : ℝ} (hκ : 0 ≤ κ)
    (h : ∀ U : Shape, U.depth ≤ r → v ≤ U.nodes + κ * U.loss fun y => f (recode σ c y))
    {G : PMF (DTree d)} (hG : IsRandomTree G) (hr : ∀ g ∈ G.support, g.depth ≤ r) :
    v + 1 ≤ meanLeaves G + κ * 2 ^ d * meanErr G f := by
  have h2 : ∀ g ∈ (finite_readOnce (d := d)).toFinset, (G g).toReal * (v + 1) ≤
      (G g).toReal * ((g.leaves : ℝ) + κ * 2 ^ d * err g f) := by
    intro g hg
    by_cases h3 : g ∈ G.support
    · refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
      obtain ⟨S, h4, h5⟩ := exists_shape hf g (finite_readOnce.mem_toFinset.1 hg)
      have h6 := h S (depth_eq_depth h4 ▸ hr g h3)
      have h7 : (g.leaves : ℝ) = S.nodes + 1 := by exact_mod_cast leaves_eq_nodes h4
      have h8 : (S.loss (fun y => f (recode σ c y)) : ℝ) ≤ mistakes g f := by exact_mod_cast h5
      have h9 : (2 : ℝ) ^ d * err g f = mistakes g f := by rw [err_eq]; field_simp
      have h10 := mul_le_mul_of_nonneg_left h8 hκ
      rw [mul_assoc, h9]; linarith
    · rw [PMF.mem_support_iff, not_not] at h3
      simp [h3]
  have h3 := sum_le_sum h2
  rw [← sum_mul, sum_weights hG, one_mul, ← mean_eq_sum hG fun g => (g.leaves : ℝ) + κ * 2 ^ d * err g f,
    mean_add hG, mean_const_mul] at h3
  exact h3

/-- A finite mixture of shapes as a randomized ordered tree. -/
theorem exists_mixture_shapes {ι : Type*} [Fintype ι] (w : ι → ℝ) (h0 : ∀ i, 0 ≤ w i) (h1 : ∑ i, w i = 1)
    (S : ι → Shape) (hS : ∀ i, (S i).depth ≤ d) (f : (Fin d → Bool) → Bool) (σ : Equiv.Perm (Fin d))
    (c : Fin d → Bool) : ∃ G : PMF (DTree d), IsRandomOrderedTree σ G ∧
      (∀ g ∈ G.support, ∃ i, w i ≠ 0 ∧ g.depth = (S i).depth) ∧
      meanLeaves G = 1 + ∑ i, w i * (S i).nodes ∧
      meanErr G f = (∑ i, w i * ((S i).loss fun y => f (recode σ c y))) / 2 ^ d ∧
      ∀ j, meanSplits G j = ∑ i, w i * (S i).splitsAt j := by
  choose g h2 h3 h4 using fun i => exists_tree f σ c (S i) (hS i)
  obtain ⟨G, h5, h6⟩ := exists_mixture w h0 h1 g
  refine ⟨G, fun k hk => ?_, fun k hk => ?_, ?_, ?_, fun j => ?_⟩
  · obtain ⟨i, -, rfl⟩ := h5 k hk; exact h2 i
  · obtain ⟨i, hi, rfl⟩ := h5 k hk; exact ⟨i, hi, depth_eq_depth fun j => (h3 i j).symm⟩
  · rw [meanLeaves, h6, ← h1, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [leaves_eq_nodes fun j => (h3 i j).symm]; push_cast; ring
  · rw [meanErr, h6, sum_div]
    refine sum_congr rfl fun i _ => ?_
    rw [err_eq, h4 i]; ring
  · rw [meanSplits, h6]
    exact sum_congr rfl fun i _ => by rw [h3]

/-- An upper bound for the randomized optimum from two shapes. -/
theorem randSize_le_shapes {ε : ℝ} (h0 : 0 ≤ ε) (f : (Fin d → Bool) → Bool) (σ : Equiv.Perm (Fin d))
    (c : Fin d → Bool) {A B : Shape} (hA : A.depth ≤ d) (hB : B.depth ≤ d) {β : ℝ} (h1 : 0 ≤ β) (h2 : β ≤ 1)
    (h3 : (1 - β) * (A.loss fun y => f (recode σ c y)) + β * (B.loss fun y => f (recode σ c y)) ≤ 2 ^ d * ε) :
    randSize ε f ≤ 1 + ((1 - β) * A.nodes + β * B.nodes) := by
  obtain ⟨G, h4, -, h5, h6, -⟩ := exists_mixture_shapes (fun b : Bool => if b = true then β else 1 - β)
    (fun b => by cases b <;> simp <;> linarith) (by simp) (fun b => if b = true then B else A)
    (fun b => by cases b <;> simpa) f σ c
  have h7 := randSize_le h0 G h4.isRandomTree (by
    rw [h6, div_le_iff₀ (by positivity), Fintype.sum_bool]
    simp only [ite_true, Bool.false_eq_true, ite_false]; linarith)
  rw [h5, Fintype.sum_bool] at h7
  simp only [ite_true, Bool.false_eq_true, ite_false] at h7
  linarith

/-- The randomized optimum of a target with an admissible order: the optimal nested pair and its price. -/
theorem exists_randSize_eq {ε : ℝ} (h0 : 0 ≤ ε) {f : (Fin d → Bool) → Bool} {σ : Equiv.Perm (Fin d)}
    {c : Fin d → Bool} (hf : IsAdmissible f σ c) :
    ∃ κ : ℝ, 0 ≤ κ ∧ ∃ A B : Shape, A.Le B ∧ B.depth ≤ d ∧
      (∀ U : Shape, U.depth ≤ d → (A.nodes : ℝ) + κ * (A.loss fun y => f (recode σ c y)) ≤
        U.nodes + κ * U.loss fun y => f (recode σ c y)) ∧
      (B.nodes : ℝ) + κ * (B.loss fun y => f (recode σ c y)) =
        A.nodes + κ * (A.loss fun y => f (recode σ c y)) ∧
      ∃ β : ℝ, 0 ≤ β ∧ β ≤ 1 ∧
        (1 - β) * (A.loss fun y => f (recode σ c y)) + β * (B.loss fun y => f (recode σ c y)) ≤ 2 ^ d * ε ∧
        κ * ((1 - β) * (A.loss fun y => f (recode σ c y)) + β * (B.loss fun y => f (recode σ c y)) -
          2 ^ d * ε) = 0 ∧
        randSize ε f = 1 + ((1 - β) * A.nodes + β * B.nodes) := by
  obtain ⟨κ, hκ, A, B, h1, h2, h3, h4, β, h5, h6, h7, h8⟩ := Shape.exists_nested_opt d
    (fun y => f (recode σ c y)) (2 ^ d * ε) ⟨Shape.full d, (Shape.depth_full d).le, by
      rw [Shape.loss_full]; push_cast; positivity⟩
  refine ⟨κ, hκ, A, B, h1, h2, h3, h4, β, h5, h6, h7, h8, le_antisymm
    (randSize_le_shapes h0 f σ c (h1.depth_le.trans h2) h2 h5 h6 h7) ?_⟩
  obtain ⟨G, g1, g2, g3⟩ := (randSize_isLeast h0 f).1
  have h9 := price_le_mean hf hκ h3 g1 fun g hg => (g1 g hg).depth_le
  have h10 := mul_le_mul_of_nonneg_left g2 (show 0 ≤ κ * 2 ^ d by positivity)
  rw [← g3]
  linear_combination h9 + h10 + β * h4 - h8

theorem treeSize_le_shape {ε : ℝ} (f : (Fin d → Bool) → Bool) (σ : Equiv.Perm (Fin d)) (c : Fin d → Bool)
    {S : Shape} (hS : S.depth ≤ d) (h : ((S.loss fun y => f (recode σ c y)) : ℝ) ≤ 2 ^ d * ε) :
    treeSize ε f ≤ S.nodes + 1 := by
  obtain ⟨g, h1, h2, h3⟩ := exists_tree f σ c S hS
  rw [← leaves_eq_nodes fun j => (h2 j).symm]
  refine treeSize_le g h1.readOnce ?_
  rw [err_eq, h3, div_le_iff₀ (by positivity)]; linarith

theorem exists_treeSize_shape {ε : ℝ} (h0 : 0 ≤ ε) {f : (Fin d → Bool) → Bool} {σ : Equiv.Perm (Fin d)}
    {c : Fin d → Bool} (hf : IsAdmissible f σ c) : ∃ S : Shape, S.depth ≤ d ∧
      ((S.loss fun y => f (recode σ c y)) : ℝ) ≤ 2 ^ d * ε ∧ treeSize ε f = S.nodes + 1 := by
  obtain ⟨g, h1, h2, h3⟩ := (treeSize_isLeast h0 f).1
  obtain ⟨S, h4, h5⟩ := exists_shape hf g h1
  refine ⟨S, depth_eq_depth h4 ▸ h1.depth_le, ?_, by rw [← h3, leaves_eq_nodes h4]⟩
  rw [err_eq, div_le_iff₀ (by positivity)] at h2
  have h6 : (S.loss (fun y => f (recode σ c y)) : ℝ) ≤ mistakes g f := by exact_mod_cast h5
  linarith

theorem recode_one (y : Fin d → Bool) : recode 1 (fun _ => false) y = y := by
  ext i; simp [recode]; rfl

/-- An ordered monotone target is admissible as it is. -/
theorem IsOrderedMonotone.isAdmissible {f : (Fin d → Bool) → Bool} (hf : IsOrderedMonotone f) :
    IsAdmissible f 1 fun _ => false := by
  unfold IsAdmissible; simpa only [recode_one] using hf

end VoteTrees
