/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import UniformDecisionTreeSizeLawHardest.Shapes
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# From trees to shapes and back

`DTree.relabel` renames the bits of a tree and can exchange the answers. It moves trees between the original bits and the
transformed coordinates of an admissible order, and removes a bit that a tree does not ask. With `exists_shape_root` this
gives the exchange step of the written proof: `exists_shape` turns a tree into the shape of an ordered tree, and
`exists_tree` turns a shape into an ordered tree with optimal labels. The file also contains the node counts, the removal
of repeated questions, and the admissible orders of halfspaces.
-/

@[expose] public section

noncomputable section

namespace VoteTrees

open Finset

variable {d n : ℕ}

/-- The number of inputs on which `g` and `f` differ. -/
def mistakes (g : DTree d) (f : (Fin d → Bool) → Bool) : ℕ :=
  (univ.filter fun x : Fin d → Bool => g.eval x ≠ f x).card

theorem err_eq (g : DTree d) (f : (Fin d → Bool) → Bool) : err g f = (mistakes g f : ℝ) / 2 ^ d := rfl

/-- Bit `i` is renamed to `e i`, and its two answers are exchanged if `s i` is true. -/
def DTree.relabel (e : Fin d → Fin n) (s : Fin d → Bool) : DTree d → DTree n
  | .leaf b => .leaf b
  | .node i a b => if s i = true then .node (e i) (b.relabel e s) (a.relabel e s)
      else .node (e i) (a.relabel e s) (b.relabel e s)

theorem DTree.eval_relabel (e : Fin d → Fin n) (s : Fin d → Bool) (g : DTree d) (x : Fin n → Bool) :
    (g.relabel e s).eval x = g.eval fun i => xor (x (e i)) (s i) := by
  induction g with
  | leaf b => rfl
  | node i a b ha hb =>
    by_cases h : s i = true
    · simp only [DTree.relabel, h, ite_true, DTree.eval, ha, hb]
      cases x (e i) <;> simp
    · simp only [DTree.relabel, h, Bool.false_eq_true, ite_false, DTree.eval, ha, hb, Bool.bne_false]

theorem DTree.asked_relabel (e : Fin d → Fin n) (s : Fin d → Bool) (g : DTree d) (x : Fin n → Bool) :
    (g.relabel e s).asked x = g.asked fun i => xor (x (e i)) (s i) := by
  induction g with
  | leaf b => rfl
  | node i a b ha hb =>
    by_cases h : s i = true
    · simp only [DTree.relabel, h, ite_true, DTree.asked, ha, hb]
      cases x (e i) <;> simp
    · simp only [DTree.relabel, h, Bool.false_eq_true, ite_false, DTree.asked, ha, hb, Bool.bne_false]

theorem DTree.splitsAt_relabel (e : Fin d → Fin n) (s : Fin d → Bool) (g : DTree d) (j : ℕ) :
    (g.relabel e s).splitsAt j = g.splitsAt j := by
  induction g generalizing j with
  | leaf b => rfl
  | node i a b ha hb =>
    by_cases h : s i = true <;> cases j <;> simp [DTree.relabel, h, DTree.splitsAt, ha, hb, add_comm]

theorem DTree.queries_relabel (e : Fin d → Fin n) (s : Fin d → Bool) (g : DTree d) :
    (g.relabel e s).queries = g.queries.image e := by
  induction g with
  | leaf b => rfl
  | node i a b ha hb =>
    by_cases h : s i = true
    · simp only [DTree.relabel, h, ite_true, DTree.queries, ha, hb, image_insert, image_union]
      rw [union_comm]
    · simp [DTree.relabel, h, DTree.queries, ha, hb, image_insert, image_union]

theorem DTree.ReadOnce.relabel {e : Fin d → Fin n} (he : Function.Injective e) (s : Fin d → Bool) {g : DTree d}
    (hg : g.ReadOnce) : (g.relabel e s).ReadOnce := by
  induction g with
  | leaf b => trivial
  | node i a b ha hb =>
    obtain ⟨h1, h2, h3, h4⟩ := hg
    have h5 : e i ∉ (a.relabel e s).queries := by
      rw [DTree.queries_relabel, mem_image]; rintro ⟨k, hk, hk'⟩; exact h1 (he hk' ▸ hk)
    have h6 : e i ∉ (b.relabel e s).queries := by
      rw [DTree.queries_relabel, mem_image]; rintro ⟨k, hk, hk'⟩; exact h2 (he hk' ▸ hk)
    by_cases h : s i = true
    · simp only [DTree.relabel, h, ite_true, DTree.ReadOnce]; exact ⟨h6, h5, hb h4, ha h3⟩
    · simp only [DTree.relabel, h, Bool.false_eq_true, ite_false, DTree.ReadOnce]; exact ⟨h5, h6, ha h3, hb h4⟩

theorem DTree.readOnce_of_relabel {e : Fin d → Fin n} (s : Fin d → Bool) {g : DTree d}
    (hg : (g.relabel e s).ReadOnce) : g.ReadOnce := by
  induction g with
  | leaf b => trivial
  | node i a b ha hb =>
    by_cases h : s i = true
    · simp only [DTree.relabel, h, ite_true, DTree.ReadOnce, DTree.queries_relabel] at hg
      obtain ⟨h1, h2, h3, h4⟩ := hg
      exact ⟨fun hh => h2 (mem_image_of_mem e hh), fun hh => h1 (mem_image_of_mem e hh), ha h4, hb h3⟩
    · simp only [DTree.relabel, h, Bool.false_eq_true, ite_false, DTree.ReadOnce, DTree.queries_relabel] at hg
      obtain ⟨h1, h2, h3, h4⟩ := hg
      exact ⟨fun hh => h1 (mem_image_of_mem e hh), fun hh => h2 (mem_image_of_mem e hh), ha h3, hb h4⟩

/-- A tree that does not ask bit `i` is a tree on the other bits. -/
theorem DTree.exists_drop (i : Fin (n + 1)) (g : DTree (n + 1)) (h : i ∉ g.queries) :
    ∃ k : DTree n, g = k.relabel i.succAbove fun _ => false := by
  induction g with
  | leaf b => exact ⟨.leaf b, rfl⟩
  | node j a b ha hb =>
    simp only [DTree.queries, mem_insert, mem_union, not_or] at h
    obtain ⟨a', rfl⟩ := ha h.2.1
    obtain ⟨b', rfl⟩ := hb h.2.2
    obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq (Ne.symm h.1)
    exact ⟨.node j' a' b', by simp [DTree.relabel]⟩

theorem DTree.eval_drop (i : Fin (n + 1)) (k : DTree n) (b : Bool) (y : Fin n → Bool) :
    (k.relabel i.succAbove fun _ => false).eval (ins i b y) = k.eval y := by
  rw [DTree.eval_relabel]; simp [ins_succAbove]

theorem DTree.asked_drop (i : Fin (n + 1)) (k : DTree n) (b : Bool) (y : Fin n → Bool) :
    (k.relabel i.succAbove fun _ => false).asked (ins i b y) = k.asked y := by
  rw [DTree.asked_relabel]; simp [ins_succAbove]

/-- The mistakes below a root question split according to its answer. -/
theorem mistakes_node (i : Fin (n + 1)) (a b : DTree n) (f : (Fin (n + 1) → Bool) → Bool) :
    mistakes (.node i (a.relabel i.succAbove fun _ => false) (b.relabel i.succAbove fun _ => false)) f =
      mistakes a (res i false f) + mistakes b (res i true f) := by
  rw [mistakes, card_ins i]
  simp only [DTree.eval, ins_same, DTree.eval_drop, ite_true, Bool.false_eq_true, ite_false]
  rfl

theorem mistakes_leaf_false (f : (Fin n → Bool) → Bool) : mistakes (.leaf false) f = cnt f := by
  refine congrArg card (filter_congr fun x _ => ?_)
  cases h : f x <;> simp [DTree.eval]

theorem mistakes_leaf_true (f : (Fin n → Bool) → Bool) : mistakes (.leaf true) f = 2 ^ n - cnt f := by
  rw [← card_false]
  refine congrArg card (filter_congr fun x _ => ?_)
  cases h : f x <;> simp [DTree.eval]

theorem loss_leaf_le (b : Bool) (f : (Fin n → Bool) → Bool) : Shape.leaf.loss f ≤ mistakes (.leaf b) f := by
  have h1 := mistakes_leaf_false f
  have h2 := mistakes_leaf_true f
  cases b <;> simp only [Shape.loss] <;> omega

theorem exists_leaf (f : (Fin n → Bool) → Bool) : ∃ b, mistakes (.leaf b) f = Shape.leaf.loss f := by
  have h2 := mistakes_leaf_false f
  have h3 := mistakes_leaf_true f
  simp only [Shape.loss]
  rcases le_total (cnt f) (2 ^ n - cnt f) with h | h
  · exact ⟨false, by omega⟩
  · exact ⟨true, by omega⟩

/-- Step 1 of the written proof in the transformed coordinates, for a whole tree. -/
theorem exists_shape_one (g : DTree n) (hg : g.ReadOnce) (f : (Fin n → Bool) → Bool) (hf : IsOrderedMonotone f) :
    ∃ S : Shape, (∀ j, S.splitsAt j = g.splitsAt j) ∧ S.loss f ≤ mistakes g f := by
  induction n with
  | zero =>
    cases g with
    | leaf b => exact ⟨.leaf, fun _ => rfl, loss_leaf_le b f⟩
    | node i a b => exact i.elim0
  | succ n ih =>
    cases g with
    | leaf b => exact ⟨.leaf, fun _ => rfl, loss_leaf_le b f⟩
    | node i a b =>
      obtain ⟨h1, h2, h3, h4⟩ := hg
      obtain ⟨a, rfl⟩ := a.exists_drop i h1
      obtain ⟨b, rfl⟩ := b.exists_drop i h2
      obtain ⟨S₀, h5, h6⟩ := ih a (DTree.readOnce_of_relabel _ h3) _ (hf.res i false)
      obtain ⟨S₁, h7, h8⟩ := ih b (DTree.readOnce_of_relabel _ h4) _ (hf.res i true)
      obtain ⟨S, h9, h10⟩ := exists_shape_root n i f hf S₀ S₁
      refine ⟨S, fun j => ?_, ?_⟩
      · rw [h9]
        cases j with
        | zero => rfl
        | succ j => simp only [Shape.splitsAt, DTree.splitsAt, DTree.splitsAt_relabel, h5, h7]
      · rw [mistakes_node]; omega

/-- The shape `S` with optimal labels, as a tree that asks the bits `0, 1, ...` in this order. -/
theorem exists_tree_one (S : Shape) (hS : S.depth ≤ n) (f : (Fin n → Bool) → Bool) :
    ∃ g : DTree n, g.OrderedFrom 1 0 ∧ (∀ j, g.splitsAt j = S.splitsAt j) ∧ mistakes g f = S.loss f := by
  induction S generalizing n with
  | leaf => obtain ⟨b, hb⟩ := exists_leaf f; exact ⟨.leaf b, trivial, fun _ => rfl, hb⟩
  | node A B hA hB =>
    cases n with
    | zero => simp [Shape.depth] at hS
    | succ n =>
      simp only [Shape.depth, Nat.succ_le_succ_iff, max_le_iff] at hS
      obtain ⟨a, h1, h2, h3⟩ := hA hS.1 (sec false f)
      obtain ⟨b, h4, h5, h6⟩ := hB hS.2 (sec true f)
      have h7 : ∀ (g : DTree n) (j : ℕ), g.OrderedFrom 1 j →
          (g.relabel (Fin.succAbove 0) fun _ => false).OrderedFrom 1 (j + 1) := by
        intro g
        induction g with
        | leaf b => intros; trivial
        | node i a b ha hb =>
          rintro j ⟨h1, h2, h3⟩
          simp only [DTree.relabel, Bool.false_eq_true, ite_false]
          refine ⟨?_, ha _ h2, hb _ h3⟩
          change ((Fin.succAbove 0 i : Fin (n + 1)) : ℕ) = j + 1
          rw [Fin.succAbove_zero, Fin.val_succ]
          exact congrArg (· + 1) h1
      refine ⟨.node 0 _ _, ⟨rfl, h7 a 0 h1, h7 b 0 h4⟩, fun j => ?_, ?_⟩
      · cases j with
        | zero => rfl
        | succ j => simp only [Shape.splitsAt, DTree.splitsAt, DTree.splitsAt_relabel, h2, h5]
      · rw [mistakes_node, res_zero, res_zero, h3, h6]; rfl

/-! ## Transformed coordinates -/

/-- The bijection from the transformed coordinates to the original inputs. Its inverse gives the transformed coordinates of
an input. -/
def recodeEquiv (σ : Equiv.Perm (Fin d)) (c : Fin d → Bool) : (Fin d → Bool) ≃ (Fin d → Bool) where
  toFun := recode σ c
  invFun x := fun k => xor (x (σ k)) (c (σ k))
  left_inv y := by ext k; simp [recode]
  right_inv x := by ext k; simp [recode]

theorem mistakes_recode (σ : Equiv.Perm (Fin d)) (c : Fin d → Bool) {g k : DTree d} {f : (Fin d → Bool) → Bool}
    (h : ∀ y, k.eval y = g.eval (recode σ c y)) : mistakes k (fun y => f (recode σ c y)) = mistakes g f := by
  simp only [mistakes, card_filter, h]
  exact (recodeEquiv σ c).sum_comp fun x => if g.eval x ≠ f x then 1 else 0

/-- A tree without repeated questions gives a shape with the same number of nodes at every depth and no larger loss
against the target in an admissible order. -/
theorem exists_shape {f : (Fin d → Bool) → Bool} {σ : Equiv.Perm (Fin d)} {c : Fin d → Bool} (hf : IsAdmissible f σ c)
    (g : DTree d) (hg : g.ReadOnce) :
    ∃ S : Shape, (∀ j, S.splitsAt j = g.splitsAt j) ∧ S.loss (fun y => f (recode σ c y)) ≤ mistakes g f := by
  obtain ⟨S, h1, h2⟩ := exists_shape_one (g.relabel σ.symm c) (hg.relabel σ.symm.injective c) _ hf
  refine ⟨S, fun j => by rw [h1, DTree.splitsAt_relabel], h2.trans_eq (mistakes_recode σ c fun y => ?_)⟩
  rw [DTree.eval_relabel]; rfl

/-- A shape of depth at most `d` gives an ordered tree whose number of mistakes is the loss of the shape. -/
theorem exists_tree (f : (Fin d → Bool) → Bool) (σ : Equiv.Perm (Fin d)) (c : Fin d → Bool) (S : Shape)
    (hS : S.depth ≤ d) : ∃ g : DTree d, g.OrderedFrom σ 0 ∧ (∀ j, g.splitsAt j = S.splitsAt j) ∧
      mistakes g f = S.loss (fun y => f (recode σ c y)) := by
  obtain ⟨k, h1, h2, h3⟩ := exists_tree_one S hS fun y => f (recode σ c y)
  refine ⟨k.relabel σ fun i => c (σ i), ?_, fun j => by rw [DTree.splitsAt_relabel, h2], ?_⟩
  · have h4 : ∀ (k : DTree d) (j : ℕ), k.OrderedFrom 1 j → (k.relabel σ fun i => c (σ i)).OrderedFrom σ j := by
      intro k
      induction k with
      | leaf b => intros; trivial
      | node i a b ha hb =>
        rintro j ⟨h1, h2, h3⟩
        by_cases h : c (σ i) = true
        · simp only [DTree.relabel, h, ite_true]
          exact ⟨by rw [Equiv.symm_apply_apply]; exact h1, hb _ h3, ha _ h2⟩
        · simp only [DTree.relabel, h, Bool.false_eq_true, ite_false]
          exact ⟨by rw [Equiv.symm_apply_apply]; exact h1, ha _ h2, hb _ h3⟩
    exact h4 k 0 h1
  · rw [← h3]
    refine (mistakes_recode σ c fun y => ?_).symm
    rw [DTree.eval_relabel]
    congr 1; ext i; simp [recode]

theorem DTree.ReadOnce.depth_le {g : DTree d} (h : g.ReadOnce) : g.depth ≤ d :=
  h.depth_le_card.trans ((card_le_univ _).trans (by simp))

/-- **Order within a target.** Let `d ≥ 1` and let the order `σ` with the complemented bits `c` be admissible for `f`.
Every tree that asks no bit twice on a path can be replaced by an ordered tree for the order `σ` with the same number
of internal nodes at every depth and no larger error against `f`. -/
theorem exists_ordered_tree {d : ℕ} (hd : 1 ≤ d) (f : (Fin d → Bool) → Bool) (σ : Equiv.Perm (Fin d))
    (c : Fin d → Bool) (hf : IsAdmissible f σ c) (g : DTree d) (hg : g.ReadOnce) :
    ∃ g' : DTree d, g'.OrderedFrom σ 0 ∧ (∀ j, g'.splitsAt j = g.splitsAt j) ∧ err g' f ≤ err g f := by
  obtain ⟨S, h1, h2⟩ := exists_shape hf g hg
  obtain ⟨k, h3, h4, h5⟩ := exists_tree f σ c S (depth_eq_depth h1 ▸ hg.depth_le)
  refine ⟨k, h3, fun j => (h4 j).trans (h1 j), ?_⟩
  rw [err_eq, err_eq, h5]
  gcongr

/-! ## Node counts -/

theorem card_asked (g : DTree n) (hg : g.ReadOnce) (j : ℕ) :
    (univ.filter fun x : Fin n → Bool => j < g.asked x).card * 2 ^ j = g.splitsAt j * 2 ^ n := by
  induction n generalizing j with
  | zero =>
    cases g with
    | leaf b => simp [DTree.asked, DTree.splitsAt]
    | node i a b => exact i.elim0
  | succ n ih =>
    cases g with
    | leaf b => simp [DTree.asked, DTree.splitsAt]
    | node i a b =>
      obtain ⟨h1, h2, h3, h4⟩ := hg
      obtain ⟨a, rfl⟩ := a.exists_drop i h1
      obtain ⟨b, rfl⟩ := b.exists_drop i h2
      cases j with
      | zero => simp [DTree.asked, DTree.splitsAt]
      | succ j =>
        have h5 := ih a (DTree.readOnce_of_relabel _ h3) j
        have h6 := ih b (DTree.readOnce_of_relabel _ h4) j
        rw [card_ins i]
        simp only [DTree.asked, ins_same, DTree.asked_drop, ite_true, Bool.false_eq_true, ite_false,
          Nat.add_lt_add_iff_right, DTree.splitsAt, DTree.splitsAt_relabel]
        rw [pow_succ, pow_succ]
        linear_combination 2 * h5 + 2 * h6

/-- **Leaves, node counts and the number of questions.** Let `g` be a tree that asks no bit twice on a path, on `d` bits.
Its number of leaves is `1 + ∑_{j<d} a_j(g)`. For a uniform input `X` and every `j` the probability that `g` asks more
than `j` questions on `X` is `2^(-j) a_j(g)`. For a randomized tree `G` the same two identities hold for the means. -/
theorem node_counts {d : ℕ} :
    (∀ g : DTree d, g.ReadOnce →
      g.leaves = 1 + ∑ j ∈ Finset.range d, g.splitsAt j ∧
      ∀ j : ℕ, ((Finset.univ.filter fun x : Fin d → Bool => j < g.asked x).card : ℝ) / 2 ^ d =
        (g.splitsAt j : ℝ) / 2 ^ j) ∧
    ∀ G : PMF (DTree d), IsRandomTree G →
      meanLeaves G = 1 + ∑ j ∈ Finset.range d, meanSplits G j ∧
      ∀ j : ℕ, (mean G fun g =>
          ((Finset.univ.filter fun x : Fin d → Bool => j < g.asked x).card : ℝ) / 2 ^ d) =
        meanSplits G j / 2 ^ j := by
  have h1 : ∀ g : DTree d, g.ReadOnce →
      g.leaves = 1 + ∑ j ∈ Finset.range d, g.splitsAt j ∧
      ∀ j : ℕ, ((Finset.univ.filter fun x : Fin d → Bool => j < g.asked x).card : ℝ) / 2 ^ d =
        (g.splitsAt j : ℝ) / 2 ^ j := by
    refine fun g hg => ⟨DTree.leaves_eq_sum hg.depth_le, fun j => ?_⟩
    rw [div_eq_div_iff (by positivity) (by positivity)]
    exact_mod_cast card_asked g hg j
  refine ⟨h1, fun G hG => ⟨?_, fun j => ?_⟩⟩
  · have h2 : ∀ g ∈ (finite_readOnce (d := d)).toFinset, (g.leaves : ℝ) = 1 + ∑ j ∈ range d, (g.splitsAt j : ℝ) := by
      intro g hg
      rw [(h1 g (finite_readOnce.mem_toFinset.1 hg)).1]; push_cast; rfl
    simp only [meanLeaves, meanSplits, mean_eq_sum hG]
    rw [sum_comm, ← sum_weights hG, ← sum_add_distrib]
    refine sum_congr rfl fun g hg => ?_
    rw [h2 g hg, mul_add, mul_one, mul_sum]
  · rw [meanSplits, mean_eq_sum hG, mean_eq_sum hG, sum_div]
    refine sum_congr rfl fun g hg => ?_
    rw [(h1 g (finite_readOnce.mem_toFinset.1 hg)).2 j]; ring

/-! ## Repeated questions -/

theorem exists_pruned (g : DTree d) (K : Finset (Fin d)) (v : Fin d → Bool) :
    ∃ k : DTree d, k.ReadOnce ∧ Disjoint K k.queries ∧ k.leaves ≤ g.leaves ∧
      ∀ x, (∀ i ∈ K, x i = v i) → k.eval x = g.eval x := by
  induction g generalizing K v with
  | leaf b => exact ⟨.leaf b, trivial, by simp [DTree.queries], le_rfl, fun _ _ => rfl⟩
  | node i a b ha hb =>
    by_cases hi : i ∈ K
    · rcases h : v i with _ | _
      · obtain ⟨k, h1, h2, h3, h4⟩ := ha K v
        refine ⟨k, h1, h2, by simp only [DTree.leaves]; omega, fun x hx => ?_⟩
        rw [h4 x hx]; simp [DTree.eval, hx i hi, h]
      · obtain ⟨k, h1, h2, h3, h4⟩ := hb K v
        refine ⟨k, h1, h2, by simp only [DTree.leaves]; omega, fun x hx => ?_⟩
        rw [h4 x hx]; simp [DTree.eval, hx i hi, h]
    · obtain ⟨k, h1, h2, h3, h4⟩ := ha (insert i K) (Function.update v i false)
      obtain ⟨l, h5, h6, h7, h8⟩ := hb (insert i K) (Function.update v i true)
      rw [disjoint_insert_left] at h2 h6
      refine ⟨.node i k l, ⟨h2.1, h6.1, h1, h5⟩, ?_, by simp only [DTree.leaves]; omega, fun x hx => ?_⟩
      · simp only [DTree.queries, disjoint_insert_right, disjoint_union_right]
        exact ⟨hi, h2.2, h6.2⟩
      · have h9 : ∀ b, x i = b → ∀ j ∈ insert i K, x j = Function.update v i b j := by
          intro b hb j hj
          by_cases h : j = i
          · subst h; rw [Function.update_self, hb]
          · rw [Function.update_of_ne h]; exact hx j (mem_of_mem_insert_of_ne hj h)
        rcases h10 : x i with _ | _
        · simp only [DTree.eval, h10]; exact h4 x (h9 _ h10)
        · simp only [DTree.eval, h10]; exact h8 x (h9 _ h10)

/-- **Repeated questions do not help.** For every `ε ≥ 0` and every target `f`, the least number of leaves `T_ε(f)` does not
change if the trees may ask a bit again on a path. The equality below is stated for every real `ε`. For `ε < 0` no tree has
error at most `ε`, so both sets are empty and both sides are `0`, the value of `sInf` on the empty set. -/
theorem treeSize_eq_unrestricted {d : ℕ} (ε : ℝ) (f : (Fin d → Bool) → Bool) :
    treeSize ε f = sInf {L | ∃ g : DTree d, err g f ≤ ε ∧ g.leaves = L} := by
  have h1 : ∀ g : DTree d, ∃ k : DTree d, k.ReadOnce ∧ k.leaves ≤ g.leaves ∧ err k f = err g f := by
    intro g
    obtain ⟨k, h1, -, h2, h3⟩ := exists_pruned g ∅ fun _ => false
    refine ⟨k, h1, h2, ?_⟩
    have h4 : ∀ x, k.eval x = g.eval x := fun x => h3 x (by simp)
    simp only [err, h4]
  rcases Set.eq_empty_or_nonempty {L | ∃ g : DTree d, err g f ≤ ε ∧ g.leaves = L} with h2 | h2
  · rw [h2, treeSize]
    congr 1
    refine Set.eq_empty_of_subset_empty fun L ⟨g, _, h4, h5⟩ => ?_
    rw [← h2]; exact ⟨g, h4, h5⟩
  · refine le_antisymm (le_csInf h2 ?_) ?_
    · rintro L ⟨g, hg, rfl⟩
      obtain ⟨k, h3, h4, h5⟩ := h1 g
      exact (treeSize_le k h3 (h5.le.trans hg)).trans h4
    · obtain ⟨L, g, hg, rfl⟩ := h2
      obtain ⟨k, h3, h4, h5⟩ := h1 g
      refine le_csInf ⟨_, k, h3, h5.le.trans hg, rfl⟩ ?_
      rintro L ⟨k, -, h7, rfl⟩
      exact Nat.sInf_le ⟨k, h7, rfl⟩

/-! ## Halfspaces -/

/-- Nonnegative weights that do not increase give an ordered monotone target. -/
theorem isOrderedMonotone_of_weights (f : (Fin d → Bool) → Bool) (w : Fin d → ℝ) (θ : ℝ) (h0 : ∀ i, 0 ≤ w i)
    (h1 : ∀ i j, i ≤ j → w j ≤ w i) (hf : ∀ x, f x = true ↔ θ ≤ ∑ i, if x i = true then w i else 0) :
    IsOrderedMonotone f := by
  have key : ∀ x y : Fin d → Bool,
      (∑ i, if x i = true then w i else 0) ≤ (∑ i, if y i = true then w i else 0) → f x ≤ f y := by
    intro x y h
    rw [Bool.le_iff_imp, hf, hf]; exact fun h2 => h2.trans h
  refine ⟨fun x y h => key x y (sum_le_sum fun i _ => ?_), fun i j hij x => key _ _ ?_⟩
  · have h3 := h0 i
    by_cases hx : x i = true
    · have hy : y i = true := Bool.eq_true_of_true_le (hx ▸ h i)
      simp [hx, hy]
    · by_cases hy : y i = true <;> simp [hx, hy, h3]
  · have hij' : j ≠ i := hij.ne'
    rw [← add_sum_erase _ _ (mem_univ i), ← add_sum_erase _ _ (mem_univ i),
      ← add_sum_erase _ _ (mem_erase.2 ⟨hij', mem_univ j⟩), ← add_sum_erase _ _ (mem_erase.2 ⟨hij', mem_univ j⟩)]
    have h2 : ∀ k ∈ (univ.erase i).erase j, ∀ a b : Bool,
        Function.update (Function.update x i a) j b k = x k := by
      intro k hk a b
      simp only [mem_erase] at hk
      rw [Function.update_of_ne hk.1, Function.update_of_ne hk.2.1]
    have h3 : ∀ a b : Bool, (∑ k ∈ (univ.erase i).erase j,
        if Function.update (Function.update x i a) j b k = true then w k else 0) =
        ∑ k ∈ (univ.erase i).erase j, if x k = true then w k else 0 := fun a b =>
      sum_congr rfl fun k hk => by rw [h2 k hk]
    rw [h3, h3]
    simp only [Function.update_self, Function.update_of_ne hij'.symm, Bool.false_eq_true, ite_true, ite_false]
    linarith [h1 i j hij.le]

/-- **Halfspaces have admissible orders.** Let `f(x) = 1` exactly if `∑ i, w i * x i ≥ θ`. Complement the bits with negative
weight and take any order `σ` in which the absolute weights do not increase, with ties broken arbitrarily. This order
is admissible for `f`. So every halfspace belongs to `R_d`. -/
theorem halfspace_admissible {d : ℕ} (f : (Fin d → Bool) → Bool) (w : Fin d → ℝ) (θ : ℝ)
    (hf : ∀ x, f x = true ↔ θ ≤ ∑ i, if x i = true then w i else 0) (σ : Equiv.Perm (Fin d))
    (hσ : ∀ i j : Fin d, i ≤ j → |w (σ j)| ≤ |w (σ i)|) :
    IsAdmissible f σ (fun i => decide (w i < 0)) ∧ HasAdmissibleOrder f := by
  have h1 : IsAdmissible f σ (fun i => decide (w i < 0)) := by
    refine isOrderedMonotone_of_weights _ (fun k => |w (σ k)|) (θ - ∑ k, if w (σ k) < 0 then w (σ k) else 0)
      (fun _ => abs_nonneg _) hσ fun y => ?_
    rw [hf, sub_le_iff_le_add, ← sum_add_distrib, ← Equiv.sum_comp σ]
    refine Eq.to_iff (congrArg _ (sum_congr rfl fun k _ => ?_))
    simp only [recode, Equiv.symm_apply_apply]
    by_cases h : w (σ k) < 0
    · cases h3 : y k <;> simp [h, abs_of_neg h]
    · cases h3 : y k <;> simp [h, abs_of_nonneg (not_lt.1 h)]
  exact ⟨h1, σ, _, h1⟩

/-- Every halfspace has an admissible order: sort the absolute weights. -/
theorem IsHalfspace.hasAdmissibleOrder {f : (Fin d → Bool) → Bool} (hf : IsHalfspace f) : HasAdmissibleOrder f := by
  obtain ⟨w, θ, h⟩ := hf
  refine (halfspace_admissible f w θ h (Tuple.sort fun i => -|w i|) fun i j hij => ?_).2
  have := Tuple.monotone_sort (fun i => -|w i|) hij
  simpa using this

end VoteTrees
