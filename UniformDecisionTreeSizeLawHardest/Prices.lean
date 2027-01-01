/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import UniformDecisionTreeSizeLawHardest.Support
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Prices for the depths

The first part of Section 6 of the written proof. Every internal node has a nonnegative price that depends on its depth,
and every mistake costs `1`. `exists_price_bound` constructs a concave function of the number of positive inputs that
bounds the optimal cost of every ordered monotone target from above, with equality at the thresholds of all bits. The
written proof keeps this function symmetric. Here symmetry is used once at the end (`price_compare`), where the target
and its dual have the same optimal cost.
-/

@[expose] public section

noncomputable section

namespace VoteTrees

open Finset

/-- The total price of the internal nodes, where a node at depth `j` has the price `c j`. -/
def Shape.price : Shape → (ℕ → ℝ) → ℝ
  | .leaf, _ => 0
  | .node a b, c => c 0 + a.price (fun j => c (j + 1)) + b.price fun j => c (j + 1)

theorem Shape.price_eq_sum (S : Shape) (c : ℕ → ℝ) {r : ℕ} (h : S.depth ≤ r) :
    S.price c = ∑ j ∈ range r, c j * S.splitsAt j := by
  induction S generalizing c r with
  | leaf => simp [price, splitsAt]
  | node a b ha hb =>
    cases r with
    | zero => simp [depth] at h
    | succ r =>
      simp only [depth, Nat.succ_le_succ_iff, max_le_iff] at h
      rw [sum_range_succ', price, ha _ h.1, hb _ h.2]
      simp only [splitsAt]; push_cast
      simp only [mul_add, sum_add_distrib]; ring

theorem Shape.price_nonneg (S : Shape) {c : ℕ → ℝ} (hc : ∀ j, 0 ≤ c j) : 0 ≤ S.price c := by
  induction S generalizing c with
  | leaf => exact le_rfl
  | node a b ha hb =>
    have h1 := ha fun j => hc (j + 1)
    have h2 := hb fun j => hc (j + 1)
    simp only [price]; linarith [hc 0]

theorem Shape.price_mirror (S : Shape) (c : ℕ → ℝ) : S.mirror.price c = S.price c := by
  induction S generalizing c with
  | leaf => rfl
  | node a b ha hb => simp only [mirror, price, ha, hb]; ring

/-! ## Concave functions -/

theorem conc_inf' {ι : Type*} {s : Finset ι} (hs : s.Nonempty) {T : ℕ} {F : ι → ℕ → ℝ} (h : ∀ i ∈ s, Conc T (F i)) :
    Conc T fun n => s.inf' hs fun i => F i n := by
  intro n hn
  obtain ⟨i, hi, h1⟩ := exists_mem_eq_inf' hs fun i => F i (n + 1)
  beta_reduce
  rw [h1]
  exact (add_le_add (inf'_le (fun i => F i n) hi) (inf'_le (fun i => F i (n + 2)) hi)).trans (h i hi n hn)

theorem conc_min {T : ℕ} {F G : ℕ → ℝ} (hF : Conc T F) (hG : Conc T G) : Conc T fun n => min (F n) (G n) := by
  intro n hn
  have h1 := hF n hn
  have h2 := hG n hn
  beta_reduce
  rcases min_choice (F (n + 1)) (G (n + 1)) with h | h <;> rw [h]
  · exact (add_le_add (min_le_left _ _) (min_le_left _ _)).trans h1
  · exact (add_le_add (min_le_right _ _) (min_le_right _ _)).trans h2

theorem conc_affine (T : ℕ) (a b : ℝ) : Conc T fun n => a + b * n := by
  intro n _; push_cast; exact le_of_eq (by ring)

/-- A concave function is at least the smaller of its values at two points that surround the argument. -/
theorem Conc.min_le {T : ℕ} (hT : 1 ≤ T) {G : ℕ → ℝ} (hG : Conc T G) {v u w : ℕ} (h1 : v ≤ u) (h2 : u ≤ w)
    (h3 : w ≤ T) : min (G v) (G w) ≤ G u := by
  obtain ⟨T, rfl⟩ : ∃ t, T = t + 1 := ⟨T - 1, by omega⟩
  rcases Nat.eq_or_lt_of_le (h1.trans h2) with h4 | h4
  · have : v = u := by omega
    subst this; exact min_le_left _ _
  have h1' : (v : ℝ) ≤ u := by exact_mod_cast h1
  have h2' : (u : ℝ) ≤ w := by exact_mod_cast h2
  have h4' : (v : ℝ) < w := by exact_mod_cast h4
  have key : ((w : ℝ) - u) * G v + (u - v) * G w ≤ (w - v) * G u := by
    rw [hinge_repr G T (n := v) (by omega), hinge_repr G T (n := u) (by omega), hinge_repr G T (n := w) h3]
    have h5 : ∀ z ∈ range T, (2 * G (z + 1) - G z - G (z + 2)) * (((w : ℝ) - u) * min (v : ℝ) ((z + 1 : ℕ) : ℝ) +
        (u - v) * min (w : ℝ) ((z + 1 : ℕ) : ℝ)) ≤
        (2 * G (z + 1) - G z - G (z + 2)) * ((w - v) * min (u : ℝ) ((z + 1 : ℕ) : ℝ)) := by
      intro z hz
      have h6 := hG z (by have := mem_range.1 hz; omega)
      refine mul_le_mul_of_nonneg_left ?_ (by linarith)
      generalize ((z + 1 : ℕ) : ℝ) = q
      have a1 : 0 ≤ (w : ℝ) - u := by linarith
      have a2 : 0 ≤ (u : ℝ) - v := by linarith
      rcases min_choice (u : ℝ) q with h | h <;> rw [h]
      · have := mul_le_mul_of_nonneg_left (min_le_left (v : ℝ) q) a1
        have := mul_le_mul_of_nonneg_left (min_le_left (w : ℝ) q) a2
        linarith
      · have := mul_le_mul_of_nonneg_left (min_le_right (v : ℝ) q) a1
        have := mul_le_mul_of_nonneg_left (min_le_right (w : ℝ) q) a2
        linarith
    have h6 := sum_le_sum h5
    simp only [mul_add, sum_add_distrib] at h6
    simp only [mul_add, mul_sum]
    have e : ∀ (r : ℝ) (y : ℝ), ∑ z ∈ range T, r * ((2 * G (z + 1) - G z - G (z + 2)) * min y ((z + 1 : ℕ) : ℝ)) =
        ∑ z ∈ range T, (2 * G (z + 1) - G z - G (z + 2)) * (r * min y ((z + 1 : ℕ) : ℝ)) := fun r y =>
      sum_congr rfl fun z _ => by ring
    rw [e, e, e]
    linear_combination h6
  by_contra h
  rw [not_le, lt_min_iff] at h
  have h7 : 0 < (w : ℝ) - v := by linarith
  rcases eq_or_lt_of_le h1' with h8 | h8
  · have : v = u := by exact_mod_cast h8
    subst this; exact lt_irrefl _ h.1
  · have h9 := mul_le_mul_of_nonneg_left h.1.le (sub_nonneg.2 h2')
    have h10 := mul_lt_mul_of_pos_left h.2 (sub_pos.2 h8)
    linarith

/-! ## The bound -/

theorem lowT_of_le {n i : ℕ} (h : n + 1 ≤ i) : lowT n i = lowT n (n + 1) := by
  unfold lowT; congr 1; omega

/-- Section 6 of the written proof: a concave upper bound for the optimal cost of the ordered monotone targets that is
exact at the thresholds of all bits. -/
theorem exists_price_bound (n : ℕ) (c : ℕ → ℝ) (hc : ∀ j, 0 ≤ c j) : ∃ G : ℕ → ℝ, Conc (2 ^ n) G ∧
    (∀ f : (Fin n → Bool) → Bool, IsOrderedMonotone f →
      ∃ S : Shape, S.depth ≤ n ∧ S.price c + S.loss f ≤ G (cnt f)) ∧
    ∀ (i : ℕ) (S : Shape), G (cnt (lowT n i)) ≤ S.price c + S.loss (lowT n i) := by
  induction n generalizing c with
  | zero =>
    refine ⟨fun _ => 0, fun _ _ => by simp, fun f _ => ⟨.leaf, le_rfl, ?_⟩, fun i S => ?_⟩
    · rw [Shape.loss_zero_bits]; simp [Shape.price]
    · have := S.price_nonneg hc
      positivity
  | succ n ih =>
    obtain ⟨G, hG, ub, lb⟩ := ih (fun j => c (j + 1)) fun j => hc (j + 1)
    choose l hl using exists_line hG
    let L : ℕ → ℕ → ℝ := fun i v => c 0 + (G (cnt (lowT n (i - 1))) + G (cnt (lowT n i)) +
      l i * ((v : ℝ) - cnt (lowT (n + 1) i)))
    have hne : (range (n + 3)).Nonempty := ⟨0, mem_range.2 (by omega)⟩
    let U : ℕ → ℝ := fun v => (range (n + 3)).inf' hne fun i => L i v
    have hS : Conc (2 ^ (n + 1)) fun v => min (v : ℝ) (2 ^ (n + 1) - v) := by
      refine conc_min ?_ ?_
      · have := conc_affine (2 ^ (n + 1)) 0 1; simpa using this
      · have := conc_affine (2 ^ (n + 1)) (2 ^ (n + 1)) (-1)
        intro m hm; have := this m hm; push_cast at this ⊢; linarith
    have hL : ∀ i, Conc (2 ^ (n + 1)) (L i) := by
      intro i m _; simp only [L]; push_cast; exact le_of_eq (by ring)
    have hU : Conc (2 ^ (n + 1)) U := conc_inf' hne fun i _ => hL i
    have leafcost : ∀ f : (Fin (n + 1) → Bool) → Bool,
        (Shape.leaf.loss f : ℝ) = min (cnt f : ℝ) (2 ^ (n + 1) - cnt f) := by
      intro f
      simp only [Shape.loss]
      rw [Nat.cast_min, Nat.cast_sub (cnt_le f)]; push_cast; rfl
    refine ⟨fun v => min (min (v : ℝ) (2 ^ (n + 1) - v)) (U v), conc_min hS hU, fun f hf => ?_, fun i S => ?_⟩
    · rcases min_choice (min (cnt f : ℝ) (2 ^ (n + 1) - cnt f)) (U (cnt f)) with h | h
      · refine ⟨.leaf, Nat.zero_le _, ?_⟩
        beta_reduce
        rw [h, leafcost]; simp [Shape.price]
      · obtain ⟨A, a1, a2⟩ := ub _ (hf.sec false)
        obtain ⟨B, b1, b2⟩ := ub _ (hf.sec true)
        refine ⟨.node A B, by simp only [Shape.depth]; omega, ?_⟩
        beta_reduce
        rw [h]
        refine le_inf' _ _ fun i _ => ?_
        have h2 := hl i f hf
        simp only [Shape.price, Shape.loss, L]; push_cast
        linarith
    · -- it is enough to consider `i ≤ n + 2`
      obtain ⟨i', hi, hi'⟩ : ∃ i', i' < n + 3 ∧ lowT (n + 1) i = lowT (n + 1) i' := by
        rcases Nat.lt_or_ge i (n + 3) with h | h
        · exact ⟨i, h, rfl⟩
        · exact ⟨n + 2, by omega, lowT_of_le (by omega)⟩
      rw [hi']
      cases S with
      | leaf =>
        refine (min_le_left _ _).trans ?_
        rw [leafcost]; simp [Shape.price]
      | node A B =>
        refine (min_le_right _ _).trans ((inf'_le (fun i => L i (cnt (lowT (n + 1) i'))) (mem_range.2 hi)).trans ?_)
        have h1 := lb (i' - 1) A
        have h2 := lb i' B
        simp only [L, Shape.price, Shape.loss, sec_lowT_false, sec_lowT_true]
        push_cast; linarith

/-- The comparison at one vector of prices: a target is at most as expensive as every threshold whose size is at least as
close to the middle. -/
theorem price_compare {n : ℕ} {c : ℕ → ℝ} (hc : ∀ j, 0 ≤ c j) {f : (Fin n → Bool) → Bool} (hf : IsOrderedMonotone f)
    (i : ℕ) (h : |(cnt (lowT n i) : ℝ) - 2 ^ n / 2| ≤ |(cnt f : ℝ) - 2 ^ n / 2|) (S : Shape) :
    ∃ S' : Shape, S'.depth ≤ n ∧ S'.price c + S'.loss f ≤ S.price c + S.loss (lowT n i) := by
  obtain ⟨G, hG, ub, lb⟩ := exists_price_bound n c hc
  have h1 := lb i S
  obtain ⟨A, a1, a2⟩ := ub f hf
  obtain ⟨B, b1, b2⟩ := ub (dual f) (isOrderedMonotone_dual hf)
  have c1 := cnt_le f
  have c2 : cnt (dual f) + cnt f = 2 ^ n := by rw [cnt_dual]; omega
  have c2' : (cnt (dual f) : ℝ) + cnt f = 2 ^ n := by exact_mod_cast c2
  have h2 : min (G (cnt f)) (G (cnt (dual f))) ≤ G (cnt (lowT n i)) := by
    rw [abs_le] at h
    rcases le_total (cnt f : ℝ) (2 ^ n / 2) with h3 | h3
    · rw [abs_of_nonpos (by linarith)] at h
      refine hG.min_le Nat.one_le_two_pow ?_ ?_ (by omega)
      · exact_mod_cast (by linarith : (cnt f : ℝ) ≤ cnt (lowT n i))
      · exact_mod_cast (by linarith : (cnt (lowT n i) : ℝ) ≤ cnt (dual f))
    · rw [abs_of_nonneg (by linarith)] at h
      rw [min_comm]
      refine hG.min_le Nat.one_le_two_pow ?_ ?_ c1
      · exact_mod_cast (by linarith : (cnt (dual f) : ℝ) ≤ cnt (lowT n i))
      · exact_mod_cast (by linarith : (cnt (lowT n i) : ℝ) ≤ cnt f)
  rcases min_choice (G (cnt f)) (G (cnt (dual f))) with h3 | h3 <;> rw [h3] at h2
  · exact ⟨A, a1, a2.trans (h2.trans h1)⟩
  · refine ⟨B.mirror, by rwa [Shape.depth_mirror], ?_⟩
    have e : B.mirror.loss f = B.loss (dual f) := by rw [← Shape.loss_mirror B, dual_dual]
    rw [Shape.price_mirror, e]; exact b2.trans (h2.trans h1)

end VoteTrees
