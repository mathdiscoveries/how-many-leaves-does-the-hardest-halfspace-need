/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import UniformDecisionTreeSizeLawHardest.DepthLaw
public import UniformDecisionTreeSizeLawHardest.ZeroErrorMax
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A small tree for the majority after the first bits

The first half of Section 10 of the written proof. The more likely value of an ordered monotone target given its first `r`
bits is itself an ordered monotone function of these bits. So it has an exact tree with at most
`binom(r + 1, ⌊(r + 1)/2⌋)` leaves by the zero-error bound, and this tree has the least error of all trees of depth `r`.
-/

@[expose] public section

noncomputable section

namespace VoteTrees

open Finset

variable {d : ℕ}

/-- The input `z` with its first `r` bits replaced by those of `x`. -/
def over (r : ℕ) (x z : Fin d → Bool) : Fin d → Bool := fun k => if (k : ℕ) < r then x k else z k

/-- If changing the first bits from those of `x` to those of `y` never lowers the value of `f`, then it does not lower the
more likely value of `f` either. -/
theorem firstRule_le {r : ℕ} {f : (Fin d → Bool) → Bool} {x y : Fin d → Bool}
    (h : ∀ z, (∀ k : Fin d, (k : ℕ) < r → z k = x k) → f z ≤ f (over r y z)) :
    firstRule r f x ≤ firstRule r f y := by
  have inj : ∀ (x y : Fin d → Bool), Set.InjOn (over r y) {z | ∀ k : Fin d, (k : ℕ) < r → z k = x k} := by
    intro x y z hz w hw hzw
    funext k
    by_cases hk : (k : ℕ) < r
    · rw [hz k hk, hw k hk]
    · have := congrFun hzw k; simpa [over, hk] using this
  have h1 : (univ.filter fun z : Fin d → Bool => ∀ k : Fin d, (k : ℕ) < r → z k = y k).card ≤
      (univ.filter fun z : Fin d → Bool => ∀ k : Fin d, (k : ℕ) < r → z k = x k).card := by
    refine card_le_card_of_injOn (over r x) (fun z hz => ?_) fun z hz w hw h => ?_
    · simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq]
      intro k hk; simp [over, hk]
    · exact inj y x (by simpa using hz) (by simpa using hw) h
  have h2 : (univ.filter fun z : Fin d → Bool => (∀ k : Fin d, (k : ℕ) < r → z k = x k) ∧ f z = true).card ≤
      (univ.filter fun z : Fin d → Bool => (∀ k : Fin d, (k : ℕ) < r → z k = y k) ∧ f z = true).card := by
    refine card_le_card_of_injOn (over r y) (fun z hz => ?_) fun z hz w hw h => ?_
    · simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hz ⊢
      refine ⟨fun k hk => by simp [over, hk], ?_⟩
      have := h z hz.1
      rw [hz.2] at this
      exact Bool.eq_true_of_true_le this
    · simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hz hw
      exact inj x y hz.1 hw.1 h
  simp only [firstRule]
  intro h3
  rw [decide_eq_true_eq] at h3 ⊢
  omega

/-- The more likely value given the first `r` bits, as a function of these bits. -/
def prefixTarget {r : ℕ} (f : (Fin d → Bool) → Bool) (y : Fin r → Bool) : Bool :=
  firstRule r f fun k => if h : (k : ℕ) < r then y ⟨k, h⟩ else false

theorem isOrderedMonotone_prefixTarget {r : ℕ} (hr : r ≤ d) {f : (Fin d → Bool) → Bool} (hf : IsOrderedMonotone f) :
    IsOrderedMonotone (prefixTarget (r := r) f) := by
  constructor
  · intro x y hxy
    refine firstRule_le fun z hz => hf.1 fun k => ?_
    by_cases hk : (k : ℕ) < r
    · have := hz k hk
      simp only [hk, dite_true] at this
      simp only [over, hk, ite_true, dite_true, this]
      exact hxy _
    · simp [over, hk]
  · intro i j hij x
    refine firstRule_le fun z hz => ?_
    have h1 := hf.2 (Fin.castLE hr i) (Fin.castLE hr j) (Fin.lt_def.2 (Fin.lt_def.1 hij)) z
    have hne : (i : ℕ) ≠ j := by simpa [Fin.ext_iff] using hij.ne
    convert h1 using 2
    · funext k
      by_cases hk : (k : ℕ) < r
      · have h2 := hz k hk
        simp only [hk, dite_true] at h2
        by_cases hj : (k : ℕ) = j
        · simp only [Function.update_apply, Fin.ext_iff, Fin.val_castLE, hj, ite_true] at h2 ⊢; exact h2
        · by_cases hi : (k : ℕ) = i
          · simp only [Function.update_apply, Fin.ext_iff, Fin.val_castLE, hi, hne, ite_true, ite_false] at h2 ⊢
            exact h2
          · simp only [Function.update_apply, Fin.ext_iff, Fin.val_castLE, hi, hj, ite_false]
      · have h3 : (k : ℕ) ≠ i := by have := i.2; omega
        have h4 : (k : ℕ) ≠ j := by have := j.2; omega
        simp only [Function.update_apply, Fin.ext_iff, Fin.val_castLE, h3, h4, ite_false]
    · funext k
      by_cases hk : (k : ℕ) < r
      · have h2 := hz k hk
        simp only [hk, dite_true] at h2
        simp only [over, hk, ite_true, dite_true]
        by_cases hj : (k : ℕ) = j
        · simp only [Function.update_apply, Fin.ext_iff, Fin.val_castLE, hj, ite_true]
        · by_cases hi : (k : ℕ) = i
          · simp only [Function.update_apply, Fin.ext_iff, Fin.val_castLE, hi, hne, ite_true, ite_false]
          · simp only [Function.update_apply, Fin.ext_iff, Fin.val_castLE, hi, hj, ite_false] at h2 ⊢
            exact h2.symm
      · have h3 : (k : ℕ) ≠ i := by have := i.2; omega
        have h4 : (k : ℕ) ≠ j := by have := j.2; omega
        simp only [over, hk, Function.update_apply, Fin.ext_iff, Fin.val_castLE, h3, h4, ite_false]

theorem prefixTarget_apply {r : ℕ} (hr : r ≤ d) (f : (Fin d → Bool) → Bool) (x : Fin d → Bool) :
    prefixTarget f (fun k : Fin r => x (Fin.castLE hr k)) = firstRule r f x := by
  have h : ∀ z : Fin d → Bool, (∀ k : Fin d, (k : ℕ) < r → z k =
      if h : (k : ℕ) < r then x (Fin.castLE hr ⟨k, h⟩) else false) ↔ ∀ k : Fin d, (k : ℕ) < r → z k = x k := by
    intro z
    refine forall₂_congr fun k hk => ?_
    simp only [hk, dite_true]; rfl
  simp only [prefixTarget, firstRule, h]

/-- The least error of a tree of depth at most `r` is attained with few leaves. -/
theorem exists_small_shape {r : ℕ} (hr : r ≤ d) {f : (Fin d → Bool) → Bool} (hf : IsOrderedMonotone f) :
    ∃ S : Shape, S.depth ≤ r ∧ S.loss f ≤ (Shape.full r).loss f ∧ S.nodes + 1 ≤ (r + 1).choose ((r + 1) / 2) := by
  have h1 := isOrderedMonotone_prefixTarget hr hf
  obtain ⟨S, s1, s2, s3⟩ := exists_treeSize_shape (ε := 0) le_rfl h1.isAdmissible
  simp only [recode_one, mul_zero] at s2
  have h2 := (treeSize_zero_monotone_iff _ h1.1).1
  obtain ⟨g, g1, g2, g3⟩ := exists_tree_one S s1 (prefixTarget f)
  have g4 : mistakes g (prefixTarget f) = 0 := by
    rw [g3]; exact_mod_cast le_antisymm s2 (Nat.cast_nonneg _)
  have g5 : ∀ y, g.eval y = prefixTarget f y := by
    intro y
    have := filter_eq_empty_iff.1 (card_eq_zero.1 g4) (mem_univ y)
    simpa using this
  have hinj : Function.Injective (Fin.castLE hr) := Fin.castLE_injective hr
  obtain ⟨S', t1, t2⟩ := exists_shape_one (g.relabel (Fin.castLE hr) fun _ => false) (g1.readOnce.relabel hinj _) f hf
  have t3 : ∀ j, S'.splitsAt j = S.splitsAt j := fun j => by rw [t1, DTree.splitsAt_relabel, g2]
  have t4 : mistakes (g.relabel (Fin.castLE hr) fun _ => false) f = (Shape.full r).loss f := by
    rw [← card_firstRule r hr]
    refine congrArg card (filter_congr fun x _ => ?_)
    rw [DTree.eval_relabel, g5]
    simp only [Bool.xor_false, prefixTarget_apply]
  have t5 : S'.depth ≤ r := by rw [S'.depth_le_iff, t3, ← S.depth_le_iff]; exact s1
  refine ⟨S', t5, t2.trans t4.le, ?_⟩
  rw [Shape.nodes_eq_sum t5, sum_congr rfl fun j _ => t3 j, ← Shape.nodes_eq_sum s1, ← s3]
  exact h2

end VoteTrees
