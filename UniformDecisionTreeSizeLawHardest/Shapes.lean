/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import UniformDecisionTreeSizeLawHardest.Basic
public import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Shapes of ordered trees and their loss

An ordered tree asks the next bit at every internal node, and its best labels are determined by the target. So only its
shape matters. `Shape.loss S f` is the number of inputs on which the tree of shape `S` with optimal labels, asking the
bits `0, 1, ...` in this order, differs from `f`. The restrictions of a target to a value of its first bit are `sec`, to
a value of an arbitrary bit `res`.
-/

@[expose] public section

noncomputable section

namespace VoteTrees

open Finset

/-- The shape of a binary tree. -/
inductive Shape where
  /-- A single leaf. -/
  | leaf : Shape
  /-- A split with the shapes below the answers `0` and `1`. -/
  | node (zero one : Shape) : Shape

namespace Shape

/-- The number of internal nodes. -/
def nodes : Shape → ℕ
  | leaf => 0
  | node a b => a.nodes + b.nodes + 1

/-- The number of internal nodes at depth `j`. -/
def splitsAt : Shape → ℕ → ℕ
  | leaf, _ => 0
  | node _ _, 0 => 1
  | node a b, j + 1 => a.splitsAt j + b.splitsAt j

/-- The largest depth of a leaf. -/
def depth : Shape → ℕ
  | leaf => 0
  | node a b => max a.depth b.depth + 1

theorem depth_le_iff (S : Shape) (r : ℕ) : S.depth ≤ r ↔ S.splitsAt r = 0 := by
  induction S generalizing r with
  | leaf => simp [depth, splitsAt]
  | node a b ha hb =>
    cases r with
    | zero => simp [depth, splitsAt]
    | succ r => simp [depth, splitsAt, ← ha, ← hb]

theorem splitsAt_of_depth_le {S : Shape} {r : ℕ} (h : S.depth ≤ r) : S.splitsAt r = 0 := (S.depth_le_iff r).1 h

theorem nodes_eq_sum {S : Shape} {r : ℕ} (h : S.depth ≤ r) : S.nodes = ∑ j ∈ range r, S.splitsAt j := by
  induction S generalizing r with
  | leaf => simp [nodes, splitsAt]
  | node a b ha hb =>
    cases r with
    | zero => simp [depth] at h
    | succ r =>
      simp only [depth, Nat.succ_le_succ_iff, max_le_iff] at h
      rw [sum_range_succ']
      simp only [splitsAt, nodes, sum_add_distrib, ha h.1, hb h.2]

theorem splitsAt_le (S : Shape) (j : ℕ) : S.splitsAt j ≤ 2 ^ j := by
  induction S generalizing j with
  | leaf => simp [splitsAt]
  | node a b ha hb =>
    cases j with
    | zero => simp [splitsAt]
    | succ j => have h1 := ha j; have h2 := hb j; simp only [splitsAt, pow_succ]; omega

end Shape

theorem DTree.depth_le_iff {d : ℕ} (g : DTree d) (r : ℕ) : g.depth ≤ r ↔ g.splitsAt r = 0 := by
  induction g generalizing r with
  | leaf b => simp [DTree.depth, DTree.splitsAt]
  | node i a b ha hb =>
    cases r with
    | zero => simp [DTree.depth, DTree.splitsAt]
    | succ r => simp [DTree.depth, DTree.splitsAt, ← ha, ← hb]

theorem DTree.leaves_eq_sum {d : ℕ} {g : DTree d} {r : ℕ} (h : g.depth ≤ r) :
    g.leaves = 1 + ∑ j ∈ range r, g.splitsAt j := by
  induction g generalizing r with
  | leaf b => simp [DTree.leaves, DTree.splitsAt]
  | node i a b ha hb =>
    cases r with
    | zero => simp [DTree.depth] at h
    | succ r =>
      simp only [DTree.depth, Nat.succ_le_succ_iff, max_le_iff] at h
      rw [sum_range_succ']
      simp only [DTree.splitsAt, DTree.leaves, sum_add_distrib, ha h.1, hb h.2]
      omega

/-- Trees and shapes with the same number of nodes at each depth have the same size. -/
theorem leaves_eq_nodes {d : ℕ} {g : DTree d} {S : Shape} (h : ∀ j, S.splitsAt j = g.splitsAt j) :
    g.leaves = S.nodes + 1 := by
  rw [DTree.leaves_eq_sum le_rfl, Shape.nodes_eq_sum ((S.depth_le_iff _).2 ((h _).trans ((g.depth_le_iff _).1 le_rfl))),
    add_comm]
  simp only [h]

theorem depth_eq_depth {d : ℕ} {g : DTree d} {S : Shape} (h : ∀ j, S.splitsAt j = g.splitsAt j) :
    g.depth = S.depth := by
  refine eq_of_forall_ge_iff fun r => ?_
  rw [DTree.depth_le_iff, Shape.depth_le_iff, h]

/-! ## Restrictions -/

variable {n : ℕ}

/-- The input with first bit `b` and the other bits `y`. -/
def cns (b : Bool) (y : Fin n → Bool) : Fin (n + 1) → Bool := Fin.cons b y

/-- The input with bit `j` equal to `b` and the other bits `y`, in their order. -/
def ins (j : Fin (n + 1)) (b : Bool) (y : Fin n → Bool) : Fin (n + 1) → Bool := Fin.insertNth j b y

/-- The restriction of `f` to the inputs with first bit `b`. -/
def sec (b : Bool) (f : (Fin (n + 1) → Bool) → Bool) : (Fin n → Bool) → Bool := fun y => f (cns b y)

/-- The restriction of `f` to the inputs with bit `j` equal to `b`. -/
def res (j : Fin (n + 1)) (b : Bool) (f : (Fin (n + 1) → Bool) → Bool) : (Fin n → Bool) → Bool :=
  fun y => f (ins j b y)

/-- The number of inputs with value `1`. -/
def cnt (f : (Fin n → Bool) → Bool) : ℕ := (univ.filter fun x : Fin n → Bool => f x = true).card

theorem ins_zero (b : Bool) (y : Fin n → Bool) : ins 0 b y = cns b y := Fin.insertNth_zero' b y

theorem ins_same (j : Fin (n + 1)) (b : Bool) (y : Fin n → Bool) : ins j b y j = b := by
  simp [ins]

theorem ins_succAbove (j : Fin (n + 1)) (b : Bool) (y : Fin n → Bool) (k : Fin n) :
    ins j b y (j.succAbove k) = y k := by simp [ins]

theorem ins_succ_cns (j : Fin (n + 1)) (a b : Bool) (y : Fin n → Bool) :
    ins j.succ b (cns a y) = cns a (ins j b y) := Fin.insertNth_succ_cons j b a y

@[simp] theorem cns_zero (b : Bool) (y : Fin n → Bool) : cns b y 0 = b := rfl

@[simp] theorem cns_succ (b : Bool) (y : Fin n → Bool) (k : Fin n) : cns b y k.succ = y k := rfl

theorem cns_tail (x : Fin (n + 1) → Bool) : cns (x 0) (fun k => x k.succ) = x := Fin.cons_self_tail x

theorem res_zero (b : Bool) (f : (Fin (n + 1) → Bool) → Bool) : res 0 b f = sec b f :=
  funext fun y => congrArg f (ins_zero b y)

theorem sec_res (j : Fin (n + 1)) (a b : Bool) (f : (Fin (n + 2) → Bool) → Bool) :
    sec a (res j.succ b f) = res j b (sec a f) := funext fun y => congrArg f (ins_succ_cns j a b y)

/-- The inputs split according to the value of bit `j`. -/
def insEquiv (j : Fin (n + 1)) : Bool × (Fin n → Bool) ≃ (Fin (n + 1) → Bool) :=
  Fin.insertNthEquiv (fun _ => Bool) j

theorem insEquiv_apply (j : Fin (n + 1)) (p : Bool × (Fin n → Bool)) : insEquiv j p = ins j p.1 p.2 := rfl

/-- Sums over all inputs split according to the value of bit `j`. -/
theorem sum_ins {M : Type*} [AddCommMonoid M] (j : Fin (n + 1)) (F : (Fin (n + 1) → Bool) → M) :
    ∑ x, F x = ∑ y, F (ins j false y) + ∑ y, F (ins j true y) := by
  rw [← (insEquiv j).sum_comp, Fintype.sum_prod_type, Fintype.sum_bool, add_comm]
  rfl

theorem sum_cns {M : Type*} [AddCommMonoid M] (F : (Fin (n + 1) → Bool) → M) :
    ∑ x, F x = ∑ y, F (cns false y) + ∑ y, F (cns true y) := by
  rw [sum_ins 0]; simp only [ins_zero]

theorem card_ins (j : Fin (n + 1)) (P : (Fin (n + 1) → Bool) → Prop) [DecidablePred P] :
    (univ.filter P).card =
      (univ.filter fun y => P (ins j false y)).card + (univ.filter fun y => P (ins j true y)).card := by
  simp only [card_filter]; exact sum_ins j _

theorem cnt_res (j : Fin (n + 1)) (f : (Fin (n + 1) → Bool) → Bool) :
    cnt f = cnt (res j false f) + cnt (res j true f) := card_ins j fun x => f x = true

theorem cnt_sec (f : (Fin (n + 1) → Bool) → Bool) : cnt f = cnt (sec false f) + cnt (sec true f) := by
  rw [cnt_res 0, res_zero, res_zero]

theorem cnt_le (f : (Fin n → Bool) → Bool) : cnt f ≤ 2 ^ n :=
  (card_le_univ _).trans (by simp)

theorem cnt_mono {f g : (Fin n → Bool) → Bool} (h : f ≤ g) : cnt f ≤ cnt g :=
  card_le_card fun x hx => by
    simp only [mem_filter, mem_univ, true_and] at hx ⊢
    have := h x; rw [hx] at this; exact Bool.eq_true_of_true_le this

theorem card_false (f : (Fin n → Bool) → Bool) :
    (univ.filter fun x : Fin n → Bool => f x = false).card = 2 ^ n - cnt f := by
  have h1 := card_filter_add_card_filter_not (s := (univ : Finset (Fin n → Bool))) fun x => f x = true
  simp only [Bool.not_eq_true] at h1
  have h2 : (univ : Finset (Fin n → Bool)).card = 2 ^ n := by simp
  unfold cnt; omega

/-! ## Loss -/

/-- The number of mistakes of the ordered tree of shape `S` with optimal labels against `f`. When no bit is left, there
are none. -/
def Shape.loss : Shape → ∀ {n : ℕ}, ((Fin n → Bool) → Bool) → ℕ
  | .leaf, n, f => min (cnt f) (2 ^ n - cnt f)
  | .node _ _, 0, _ => 0
  | .node a b, _ + 1, f => a.loss (sec false f) + b.loss (sec true f)

theorem sec_mono {f g : (Fin (n + 1) → Bool) → Bool} (h : f ≤ g) (b : Bool) : sec b f ≤ sec b g :=
  fun y => h (cns b y)

/-- Changing the target from `0` to `1` on some inputs changes the loss by at most the number of these inputs. -/
theorem Shape.loss_lipschitz (S : Shape) {f g : (Fin n → Bool) → Bool} (h : f ≤ g) :
    S.loss f + cnt f ≤ S.loss g + cnt g ∧ S.loss g + cnt f ≤ S.loss f + cnt g := by
  induction S generalizing n with
  | leaf =>
    have h1 := cnt_mono h
    have h2 := cnt_le g
    simp only [Shape.loss]; omega
  | node a b ha hb =>
    cases n with
    | zero => have h1 := cnt_mono h; simp only [Shape.loss]; omega
    | succ n =>
      have h1 := ha (sec_mono h false)
      have h2 := hb (sec_mono h true)
      simp only [Shape.loss, cnt_sec f, cnt_sec g]; omega

theorem Shape.loss_le_leaf (S : Shape) (f : (Fin n → Bool) → Bool) : S.loss f ≤ Shape.leaf.loss f := by
  induction S generalizing n with
  | leaf => exact le_rfl
  | node a b ha hb =>
    cases n with
    | zero => simp [Shape.loss]
    | succ n =>
      have h1 := ha (sec false f)
      have h2 := hb (sec true f)
      have h3 := cnt_le (sec false f)
      have h4 := cnt_le (sec true f)
      have h5 := cnt_sec f
      have h6 : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by ring
      simp only [Shape.loss] at h1 h2 ⊢; omega

theorem Shape.loss_zero_bits (S : Shape) (f : (Fin 0 → Bool) → Bool) : S.loss f = 0 := by
  have h1 := cnt_le f
  cases S with
  | leaf => simp only [Shape.loss]; simp at h1 ⊢; omega
  | node a b => rfl

/-! ## Ordered monotone targets and their restrictions -/

theorem ins_mono (j : Fin (n + 1)) (b : Bool) {x y : Fin n → Bool} (h : x ≤ y) : ins j b x ≤ ins j b y := by
  intro k
  rcases Fin.eq_self_or_eq_succAbove j k with rfl | ⟨k, rfl⟩
  · simp [ins_same]
  · simp only [ins_succAbove]; exact h k

theorem ins_mono_bit (j : Fin (n + 1)) (y : Fin n → Bool) : ins j false y ≤ ins j true y := by
  intro k
  rcases Fin.eq_self_or_eq_succAbove j k with rfl | ⟨k, rfl⟩
  · simp [ins_same]
  · simp only [ins_succAbove]; exact le_rfl

theorem ins_update (j : Fin (n + 1)) (b : Bool) (y : Fin n → Bool) (k : Fin n) (v : Bool) :
    ins j b (Function.update y k v) = Function.update (ins j b y) (j.succAbove k) v :=
  Fin.insertNth_update (α := fun _ => Bool) j b k v y

theorem IsOrderedMonotone.res {f : (Fin (n + 1) → Bool) → Bool} (hf : IsOrderedMonotone f) (j : Fin (n + 1))
    (b : Bool) : IsOrderedMonotone (res j b f) := by
  refine ⟨fun x y h => hf.1 (ins_mono j b h), fun i k hik x => ?_⟩
  simp only [VoteTrees.res, ins_update]
  exact hf.2 _ _ (Fin.strictMono_succAbove j hik) _

theorem IsOrderedMonotone.sec {f : (Fin (n + 1) → Bool) → Bool} (hf : IsOrderedMonotone f) (b : Bool) :
    IsOrderedMonotone (sec b f) := by rw [← res_zero]; exact hf.res 0 b

theorem res_le {f : (Fin (n + 1) → Bool) → Bool} (hf : Monotone f) (j : Fin (n + 1)) :
    res j false f ≤ res j true f := fun y => hf (ins_mono_bit j y)

theorem sec_le {f : (Fin (n + 1) → Bool) → Bool} (hf : Monotone f) : sec false f ≤ sec true f := by
  rw [← res_zero, ← res_zero]; exact res_le hf 0

/-- Of the two mixed values of the first bit and a later bit, the one with a one in the first bit is better. -/
theorem res_sec_le {f : (Fin (n + 2) → Bool) → Bool} (hf : IsOrderedMonotone f) (j : Fin (n + 1)) :
    res j true (sec false f) ≤ res j false (sec true f) := by
  intro y
  have h1 := hf.2 0 j.succ (Fin.succ_pos j) (cns false (ins j false y))
  have h2 : ∀ a b c d : Bool, Function.update (Function.update (cns a (ins j b y)) 0 c) j.succ d =
      cns c (ins j d y) := by
    intro a b c d
    ext k
    refine Fin.cases ?_ (fun k => ?_) k
    · rw [Function.update_of_ne (Fin.succ_ne_zero j).symm, Function.update_self]; rfl
    · by_cases hk : k = j
      · subst hk; rw [Function.update_self, cns_succ, ins_same]
      · obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hk
        rw [Function.update_of_ne (fun h => hk (Fin.succ_injective _ h)),
          Function.update_of_ne (Fin.succ_ne_zero _), cns_succ, cns_succ, ins_succAbove, ins_succAbove]
  rw [h2, h2] at h1
  exact h1

/-! ## Moving the first bit to the root -/

/-- Step 1 of the written proof: a tree that asks bit `j` first and then the other bits in their order can be replaced by
a tree that asks all bits in their order, with the same number of nodes at every depth and no larger loss. -/
theorem exists_shape_root (n : ℕ) (j : Fin (n + 1)) (f : (Fin (n + 1) → Bool) → Bool) (hf : IsOrderedMonotone f)
    (S₀ S₁ : Shape) : ∃ S : Shape, (∀ k, S.splitsAt k = (Shape.node S₀ S₁).splitsAt k) ∧
      S.loss f ≤ S₀.loss (res j false f) + S₁.loss (res j true f) := by
  induction n generalizing S₀ S₁ with
  | zero =>
    refine ⟨Shape.node S₀ S₁, fun _ => rfl, ?_⟩
    obtain rfl : j = 0 := Fin.ext (by omega)
    rw [res_zero, res_zero]; rfl
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) j
    · refine ⟨Shape.node S₀ S₁, fun _ => rfl, ?_⟩
      rw [res_zero, res_zero]; rfl
    have l1 : res j false (sec false f) ≤ res j true (sec false f) := res_le (hf.sec false).1 j
    have l2 := res_sec_le hf j
    have l3 : res j false (sec true f) ≤ res j true (sec true f) := res_le (hf.sec true).1 j
    have c1 := cnt_sec (res j.succ false f)
    have c2 := cnt_sec (res j.succ true f)
    have c3 := cnt_res j (sec false f)
    have c4 := cnt_res j (sec true f)
    rw [sec_res, sec_res] at c1 c2
    have m1 := cnt_mono l1
    have m2 := cnt_mono l2
    have m3 := cnt_mono l3
    have b0 := cnt_le (res j true (sec true f))
    have hp : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by ring
    cases S₀ with
    | leaf =>
      cases S₁ with
      | leaf =>
        refine ⟨Shape.node .leaf .leaf, fun _ => rfl, ?_⟩
        simp only [Shape.loss]; omega
      | node A B =>
        obtain ⟨X, hX, hX'⟩ := ih j (sec false f) (hf.sec false) A B
        obtain ⟨Y, hY, hY'⟩ := ih j (sec true f) (hf.sec true) A B
        have e1 := A.loss_lipschitz l1
        have e2 := B.loss_lipschitz (l2.trans l3)
        have e3 := A.loss_lipschitz l2
        have e4 : (Shape.node A B).loss (res j.succ true f) =
          A.loss (res j true (sec false f)) + B.loss (res j true (sec true f)) := by
          simp only [Shape.loss, sec_res]
        by_cases hc : cnt (res j.succ false f) ≤ 2 ^ (n + 1) - cnt (res j.succ false f)
        · refine ⟨Shape.node .leaf Y, fun k => ?_, ?_⟩
          · cases k with
            | zero => rfl
            | succ k => simp only [Shape.splitsAt]; rw [hY]
          · rw [e4]; simp only [Shape.loss]; omega
        · refine ⟨Shape.node X .leaf, fun k => ?_, ?_⟩
          · cases k with
            | zero => rfl
            | succ k => simp only [Shape.splitsAt]; rw [hX, add_comm]
          · rw [e4]; simp only [Shape.loss]; omega
    | node A B =>
      cases S₁ with
      | leaf =>
        obtain ⟨X, hX, hX'⟩ := ih j (sec false f) (hf.sec false) A B
        obtain ⟨Y, hY, hY'⟩ := ih j (sec true f) (hf.sec true) A B
        have e1 := A.loss_lipschitz (l1.trans l2)
        have e2 := B.loss_lipschitz l2
        have e3 := B.loss_lipschitz l3
        have e4 : (Shape.node A B).loss (res j.succ false f) =
          A.loss (res j false (sec false f)) + B.loss (res j false (sec true f)) := by
          simp only [Shape.loss, sec_res]
        by_cases hc : cnt (res j.succ true f) ≤ 2 ^ (n + 1) - cnt (res j.succ true f)
        · refine ⟨Shape.node .leaf Y, fun k => ?_, ?_⟩
          · cases k with
            | zero => rfl
            | succ k => simp only [Shape.splitsAt]; rw [hY, add_comm]
          · rw [e4]; simp only [Shape.loss]; omega
        · refine ⟨Shape.node X .leaf, fun k => ?_, ?_⟩
          · cases k with
            | zero => rfl
            | succ k => simp only [Shape.splitsAt]; rw [hX]
          · rw [e4]; simp only [Shape.loss]; omega
      | node C D =>
        obtain ⟨X, hX, hX'⟩ := ih j (sec false f) (hf.sec false) A C
        obtain ⟨Y, hY, hY'⟩ := ih j (sec true f) (hf.sec true) B D
        refine ⟨Shape.node X Y, fun k => ?_, ?_⟩
        · cases k with
          | zero => rfl
          | succ k =>
            simp only [Shape.splitsAt]; rw [hX, hY]
            cases k with
            | zero => rfl
            | succ k => simp only [Shape.splitsAt]; omega
        · simp only [Shape.loss, sec_res]; omega

end VoteTrees
