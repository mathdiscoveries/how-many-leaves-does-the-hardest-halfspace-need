/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import UniformDecisionTreeSizeLawHardest.Defs
public import Mathlib.Data.Set.Finite.Lattice
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Basic facts about trees, means and the three optima
-/

@[expose] public section

noncomputable section

namespace VoteTrees

open Finset

variable {d : ℕ}

/-! ## Single trees -/

theorem DTree.one_le_leaves (g : DTree d) : 1 ≤ g.leaves := by
  induction g with
  | leaf b => exact le_rfl
  | node i a b ha hb => simp only [DTree.leaves]; omega

theorem DTree.depth_lt_leaves (g : DTree d) : g.depth < g.leaves := by
  induction g with
  | leaf b => simp [DTree.depth, DTree.leaves]
  | node i a b ha hb =>
    have h1 := a.one_le_leaves
    have h2 := b.one_le_leaves
    simp only [DTree.leaves, DTree.depth]
    omega

/-- Needed for the bounds on the number of nodes of a tree of bounded depth. -/
theorem DTree.splitsAt_le (g : DTree d) (j : ℕ) : g.splitsAt j ≤ 2 ^ j := by
  induction g generalizing j with
  | leaf b => simp [DTree.splitsAt]
  | node i a b ha hb =>
    cases j with
    | zero => simp [DTree.splitsAt]
    | succ j =>
      have h1 := ha j
      have h2 := hb j
      simp only [DTree.splitsAt, pow_succ]
      omega

/-- An ordered tree asks at each node a bit that comes later in the order than the bits above it. -/
theorem DTree.OrderedFrom.le_of_mem {σ : Equiv.Perm (Fin d)} {g : DTree d} {j : ℕ} (h : g.OrderedFrom σ j)
    {i : Fin d} (hi : i ∈ g.queries) : j ≤ ((σ.symm i : Fin d) : ℕ) := by
  induction g generalizing j with
  | leaf b => simp [DTree.queries] at hi
  | node k a b ha hb =>
    obtain ⟨h0, h1, h2⟩ := h
    simp only [DTree.queries, mem_insert, mem_union] at hi
    rcases hi with rfl | hi | hi
    · exact h0.ge
    · exact (Nat.le_succ j).trans (ha h1 hi)
    · exact (Nat.le_succ j).trans (hb h2 hi)

theorem DTree.OrderedFrom.readOnce {σ : Equiv.Perm (Fin d)} {g : DTree d} {j : ℕ} (h : g.OrderedFrom σ j) :
    g.ReadOnce := by
  induction g generalizing j with
  | leaf b => trivial
  | node k a b ha hb =>
    obtain ⟨h0, h1, h2⟩ := h
    refine ⟨fun hk => ?_, fun hk => ?_, ha h1, hb h2⟩
    · have := h1.le_of_mem hk; omega
    · have := h2.le_of_mem hk; omega

theorem finite_depth_le (n : ℕ) : {g : DTree d | g.depth ≤ n}.Finite := by
  induction n with
  | zero =>
    refine ((Set.finite_univ (α := Bool)).image DTree.leaf).subset fun g hg => ?_
    cases g with
    | leaf b => exact ⟨b, trivial, rfl⟩
    | node i a b => simp [DTree.depth] at hg
  | succ n ih =>
    refine (((Set.finite_univ (α := Bool)).image DTree.leaf).union
      ((Set.finite_univ (α := Fin d)).prod (ih.prod ih) |>.image
        fun u => DTree.node u.1 u.2.1 u.2.2)).subset fun g hg => ?_
    cases g with
    | leaf b => exact Or.inl ⟨b, trivial, rfl⟩
    | node i a b =>
      simp only [Set.mem_ofPred_eq, DTree.depth] at hg
      exact Or.inr ⟨(i, a, b), ⟨trivial, by simp only [Set.mem_ofPred_eq]; omega,
        by simp only [Set.mem_ofPred_eq]; omega⟩, rfl⟩

theorem DTree.ReadOnce.depth_le_card {g : DTree d} (h : g.ReadOnce) : g.depth ≤ g.queries.card := by
  induction g with
  | leaf b => simp [DTree.depth]
  | node i a b ha hb =>
    obtain ⟨h1, h2, h3, h4⟩ := h
    have h5 : i ∉ a.queries ∪ b.queries := by simp [h1, h2]
    have h6 := card_le_card (subset_union_left (s₁ := a.queries) (s₂ := b.queries))
    have h7 := card_le_card (subset_union_right (s₁ := a.queries) (s₂ := b.queries))
    have h8 := ha h3
    have h9 := hb h4
    simp only [DTree.depth, DTree.queries, card_insert_of_notMem h5]
    omega

theorem finite_readOnce : {g : DTree d | g.ReadOnce}.Finite :=
  (finite_depth_le d).subset fun g (hg : g.ReadOnce) =>
    hg.depth_le_card.trans ((card_le_univ _).trans (by simp))

/-- A tree knows only the bits on its path: their number is at most the depth. -/
theorem DTree.exists_support (g : DTree d) (x : Fin d → Bool) :
    ∃ S : Finset (Fin d), S.card ≤ g.depth ∧ ∀ y : Fin d → Bool, (∀ i ∈ S, y i = x i) → g.eval y = g.eval x := by
  induction g with
  | leaf b => exact ⟨∅, by simp, fun _ _ => rfl⟩
  | node i a b ha hb =>
    obtain ⟨S, hS, hS'⟩ := ha
    obtain ⟨U, hU, hU'⟩ := hb
    by_cases hx : x i = true
    · refine ⟨insert i U, (card_insert_le _ _).trans (by simp only [DTree.depth]; omega), fun y hy => ?_⟩
      have h1 : y i = true := (hy i (mem_insert_self _ _)).trans hx
      simp only [DTree.eval, h1, hx, ite_true]
      exact hU' y fun k hk => hy k (mem_insert_of_mem hk)
    · refine ⟨insert i S, (card_insert_le _ _).trans (by simp only [DTree.depth]; omega), fun y hy => ?_⟩
      have h1 : ¬ y i = true := by rw [hy i (mem_insert_self _ _)]; exact hx
      simp only [DTree.eval, h1, hx]
      exact hS' y fun k hk => hy k (mem_insert_of_mem hk)

/-! ## The error -/

theorem err_nonneg (g : DTree d) (f : (Fin d → Bool) → Bool) : 0 ≤ err g f := by
  unfold err; positivity

theorem eval_eq_of_err_le_zero {g : DTree d} {f : (Fin d → Bool) → Bool} (h : err g f ≤ 0) (x : Fin d → Bool) :
    g.eval x = f x := by
  have h1 : err g f = 0 := le_antisymm h (err_nonneg g f)
  rw [err, div_eq_zero_iff] at h1
  rcases h1 with h1 | h1
  · have h2 := card_eq_zero.1 (Nat.cast_eq_zero.1 h1)
    by_contra hx
    exact absurd (h2 ▸ mem_filter.2 ⟨mem_univ x, hx⟩) (notMem_empty x)
  · exact absurd h1 (by positivity)

/-- An exact tree that asks the bits of a list, starting from the known values `v` of the other bits. -/
theorem exists_exact_list (f : (Fin d → Bool) → Bool) (l : List (Fin d)) (hl : l.Nodup) (v : Fin d → Bool) :
    ∃ g : DTree d, g.ReadOnce ∧ (∀ i ∈ g.queries, i ∈ l) ∧
      ∀ x : Fin d → Bool, (∀ i, i ∉ l → x i = v i) → g.eval x = f x := by
  induction l generalizing v with
  | nil =>
    refine ⟨DTree.leaf (f v), trivial, by simp [DTree.queries], fun x hx => ?_⟩
    rw [show x = v from funext fun i => hx i (by simp)]; rfl
  | cons a l ih =>
    obtain ⟨ha, hl'⟩ := List.nodup_cons.1 hl
    obtain ⟨g0, h1, h2, h3⟩ := ih hl' (Function.update v a false)
    obtain ⟨g1, h4, h5, h6⟩ := ih hl' (Function.update v a true)
    refine ⟨DTree.node a g0 g1, ⟨fun h => ha (h2 a h), fun h => ha (h5 a h), h1, h4⟩, fun i hi => ?_,
      fun x hx => ?_⟩
    · simp only [DTree.queries, mem_insert, mem_union] at hi
      rcases hi with rfl | hi | hi
      · simp
      · exact List.mem_cons_of_mem _ (h2 i hi)
      · exact List.mem_cons_of_mem _ (h5 i hi)
    · have h7 : ∀ b, x a = b → ∀ i, i ∉ l → x i = Function.update v a b i := by
        intro b hb i hi
        by_cases h : i = a
        · subst h; rw [Function.update_self, hb]
        · rw [Function.update_of_ne h]; exact hx i (by simp [h, hi])
      rcases h8 : x a with _ | _
      · simp only [DTree.eval, h8]; exact h3 x (h7 _ h8)
      · simp only [DTree.eval, h8]; exact h6 x (h7 _ h8)

theorem exists_exact (f : (Fin d → Bool) → Bool) : ∃ g : DTree d, g.ReadOnce ∧ err g f ≤ 0 := by
  obtain ⟨g, h1, -, h3⟩ := exists_exact_list f (List.finRange d) (List.nodup_finRange d) fun _ => false
  refine ⟨g, h1, ?_⟩
  have h4 : ∀ x, g.eval x = f x := fun x => h3 x fun i hi => absurd (List.mem_finRange i) hi
  simp [err, h4]

/-! ## Means over randomized trees -/

theorem mean_pure (g : DTree d) (F : DTree d → ℝ) : mean (PMF.pure g) F = F g := by
  classical
  rw [mean, tsum_eq_single g]
  · simp
  · intro b hb; simp [hb]

/-- The mean is a finite sum, because only finitely many trees ask no bit twice on a path. -/
theorem mean_eq_sum {G : PMF (DTree d)} (hG : IsRandomTree G) (F : DTree d → ℝ) :
    mean G F = ∑ g ∈ finite_readOnce.toFinset, (G g).toReal * F g := by
  refine tsum_eq_sum fun g hg => ?_
  have h1 : g ∉ G.support := fun h => hg (finite_readOnce.mem_toFinset.2 (hG g h))
  rw [PMF.mem_support_iff, not_not] at h1
  simp [h1]

theorem sum_weights {G : PMF (DTree d)} (hG : IsRandomTree G) :
    ∑ g ∈ finite_readOnce.toFinset, (G g).toReal = 1 := by
  have h1 := mean_eq_sum hG fun _ => 1
  simp only [mul_one] at h1
  rw [← h1, mean]
  simp only [mul_one]
  rw [← ENNReal.tsum_toReal_eq fun g => G.apply_ne_top g, G.tsum_coe, ENNReal.toReal_one]

theorem mean_const {G : PMF (DTree d)} (hG : IsRandomTree G) (c : ℝ) : mean G (fun _ => c) = c := by
  rw [mean_eq_sum hG, ← sum_mul, sum_weights hG, one_mul]

theorem mean_mono {G : PMF (DTree d)} (hG : IsRandomTree G) {F H : DTree d → ℝ}
    (h : ∀ g, g.ReadOnce → F g ≤ H g) : mean G F ≤ mean G H := by
  rw [mean_eq_sum hG, mean_eq_sum hG]
  exact sum_le_sum fun g hg =>
    mul_le_mul_of_nonneg_left (h g (finite_readOnce.mem_toFinset.1 hg)) ENNReal.toReal_nonneg

theorem mean_const_mul {G : PMF (DTree d)} (c : ℝ) (F : DTree d → ℝ) :
    mean G (fun g => c * F g) = c * mean G F := by
  simp only [mean]
  rw [← tsum_mul_left]
  exact tsum_congr fun g => by ring

theorem mean_add {G : PMF (DTree d)} (hG : IsRandomTree G) (F H : DTree d → ℝ) :
    mean G (fun g => F g + H g) = mean G F + mean G H := by
  rw [mean_eq_sum hG, mean_eq_sum hG, mean_eq_sum hG, ← sum_add_distrib]
  exact sum_congr rfl fun g _ => by ring

theorem isRandomTree_pure {g : DTree d} (h : g.ReadOnce) : IsRandomTree (PMF.pure g) := by
  intro k hk
  rw [PMF.support_pure, Set.mem_singleton_iff] at hk
  exact hk ▸ h

theorem IsRandomOrderedTree.isRandomTree {σ : Equiv.Perm (Fin d)} {G : PMF (DTree d)}
    (h : IsRandomOrderedTree σ G) : IsRandomTree G := fun g hg => (h g hg).readOnce

theorem one_le_meanLeaves {G : PMF (DTree d)} (hG : IsRandomTree G) : 1 ≤ meanLeaves G := by
  have h1 := mean_mono hG (F := fun _ => 1) (H := fun g => (g.leaves : ℝ))
    fun g _ => by exact_mod_cast g.one_le_leaves
  rwa [mean_const hG] at h1

/-! ## Values of the optima from an example and a lower bound -/

theorem treeSize_eq {ε : ℝ} {f : (Fin d → Bool) → Bool} (g : DTree d) (h1 : g.ReadOnce) (h2 : err g f ≤ ε)
    (h3 : ∀ k : DTree d, k.ReadOnce → err k f ≤ ε → g.leaves ≤ k.leaves) : treeSize ε f = g.leaves := by
  refine le_antisymm (Nat.sInf_le ⟨g, h1, h2, rfl⟩) (le_csInf ⟨_, g, h1, h2, rfl⟩ ?_)
  rintro L ⟨k, hk, hk', rfl⟩
  exact h3 k hk hk'

theorem treeSize_le {ε : ℝ} {f : (Fin d → Bool) → Bool} (g : DTree d) (h1 : g.ReadOnce) (h2 : err g f ≤ ε) :
    treeSize ε f ≤ g.leaves := Nat.sInf_le ⟨g, h1, h2, rfl⟩

theorem randSize_eq {ε : ℝ} {f : (Fin d → Bool) → Bool} (G : PMF (DTree d)) (h1 : IsRandomTree G)
    (h2 : meanErr G f ≤ ε)
    (h3 : ∀ K : PMF (DTree d), IsRandomTree K → meanErr K f ≤ ε → meanLeaves G ≤ meanLeaves K) :
    randSize ε f = meanLeaves G := by
  have h4 : IsLeast {L | ∃ G : PMF (DTree d), IsRandomTree G ∧ meanErr G f ≤ ε ∧ meanLeaves G = L}
      (meanLeaves G) := by
    refine ⟨⟨G, h1, h2, rfl⟩, ?_⟩
    rintro L ⟨K, hK, hK', rfl⟩
    exact h3 K hK hK'
  exact h4.csInf_eq

theorem depthErr_eq {r : ℕ} {f : (Fin d → Bool) → Bool} (g : DTree d) (h1 : g.ReadOnce) (h2 : g.depth ≤ r)
    (h3 : ∀ k : DTree d, k.ReadOnce → k.depth ≤ r → err g f ≤ err k f) : depthErr r f = err g f := by
  have h4 : IsLeast {e | ∃ g : DTree d, g.ReadOnce ∧ g.depth ≤ r ∧ err g f = e} (err g f) := by
    refine ⟨⟨g, h1, h2, rfl⟩, ?_⟩
    rintro L ⟨k, hk, hk', rfl⟩
    exact h3 k hk hk'
  exact h4.csInf_eq

/-! ## An exact tree for a vote has many leaves -/

/-- The path of the input `1, ..., 1` must contain at least `⌈d/2⌉` bits. -/
theorem lt_leaves_of_exact {g : DTree d} (h : err g (vote d d) ≤ 0) : (d + 1) / 2 < g.leaves := by
  obtain ⟨S, hS, hS'⟩ := g.exists_support fun _ => true
  have h1 := hS' (fun i => decide (i ∈ S)) fun i hi => by simp [hi]
  rw [eval_eq_of_err_le_zero h, eval_eq_of_err_le_zero h] at h1
  have h2 : vote d d (fun _ => true) = true := by
    simp only [vote, threshold, ones, decide_eq_true_eq]
    simp
    omega
  rw [h2] at h1
  simp only [vote, threshold, ones, decide_eq_true_eq] at h1
  have h3 : (univ.filter fun i : Fin d => (i : ℕ) < d ∧ i ∈ S) = S := by
    ext i; simp
  rw [h3] at h1
  exact (h1.trans hS).trans_lt g.depth_lt_leaves

end VoteTrees
