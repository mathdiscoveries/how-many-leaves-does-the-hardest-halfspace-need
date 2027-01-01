/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import UniformDecisionTreeSizeLawHardest.ZeroError
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Zero error: equality and the largest exact size

For a target that is nondecreasing in every bit, equality in the bound passes to every restriction. A
target whose restrictions are all thresholds is a threshold when there are at least three bits, and with two bits the
only other targets return one of the bits.
-/

@[expose] public section

noncomputable section

namespace VoteTrees

open Finset

variable {d n : ℕ}

theorem wt_update_swap (x : Fin d → Bool) {p q : Fin d} (hpq : p ≠ q) (hp : x p = true) (hq : x q = false) :
    wt (Function.update (Function.update x p false) q true) = wt x := by
  have h1 : ∀ z : Fin d → Bool, wt z = (if z p = true then 1 else 0) + ((if z q = true then 1 else 0) +
      ∑ i ∈ (univ.erase p).erase q, if z i = true then 1 else 0) := by
    intro z
    rw [wt, card_filter, ← add_sum_erase _ _ (mem_univ p), ← add_sum_erase _ _ (mem_erase.2 ⟨hpq.symm, mem_univ q⟩)]
  rw [h1, h1 x, Function.update_of_ne hpq, Function.update_self, Function.update_self, hp, hq]
  have h2 : ∀ i ∈ (univ.erase p).erase q, Function.update (Function.update x p false) q true i = x i := by
    intro i hi
    simp only [mem_erase] at hi
    rw [Function.update_of_ne hi.1, Function.update_of_ne hi.2.1]
  rw [sum_congr rfl fun i hi => by rw [h2 i hi]]
  simp

/-- A monotone target that depends only on the number of ones is a threshold. -/
theorem eq_threshold_of_symm (f : (Fin d → Bool) → Bool) (hf : Monotone f)
    (h : ∀ x y, wt x = wt y → f x = f y) : ∃ k ≤ d + 1, f = threshold d d k := by
  rcases const_or f hf with ⟨b, rfl⟩ | ⟨-, h1⟩
  · exact const_eq_threshold b
  · obtain ⟨k, ⟨x, hx, hx'⟩, hk'⟩ : ∃ k, IsLeast {k | ∃ x, wt x = k ∧ f x = true} k :=
      ⟨_, Nat.sInf_mem (s := {k | ∃ x, wt x = k ∧ f x = true}) ⟨_, _, rfl, h1⟩, fun k hk => Nat.sInf_le hk⟩
    refine ⟨k, hx ▸ (wt_le x).trans d.le_succ, funext fun y => ?_⟩
    rw [Bool.eq_iff_iff, threshold_self_iff]
    refine ⟨fun hy => hk' ⟨y, rfl, hy⟩, fun hy => ?_⟩
    obtain ⟨s, hs, hs'⟩ := exists_subset_card_eq (s := univ.filter fun i => y i = true) (n := k) hy
    have h2 : wt (fun i => decide (i ∈ s)) = k := by simp [wt, hs']
    have h3 : f (fun i => decide (i ∈ s)) = true := by rw [h _ x (h2.trans hx.symm), hx']
    refine Bool.eq_true_of_true_le (h3 ▸ hf fun i => ?_)
    by_cases hi : i ∈ s
    · simp [(mem_filter.1 (hs hi)).2]
    · simp [hi]

theorem res_eq_of_threshold {f : (Fin (n + 1) → Bool) → Bool} {i : Fin (n + 1)} {b : Bool}
    (h : ∃ k ≤ n + 1, res i b f = threshold n n k) {x y : Fin (n + 1) → Bool} (hx : x i = b) (hy : y i = b)
    (hw : wt x = wt y) : f x = f y := by
  obtain ⟨k, -, hk⟩ := h
  have h1 : ∀ z : Fin (n + 1) → Bool, z i = b → ∃ u, z = ins i b u := by
    intro z hz
    obtain ⟨⟨c, u⟩, hu⟩ := (insEquiv i).surjective z
    rw [insEquiv_apply] at hu
    simp only at hu
    have : c = b := by rw [← hz, ← hu, ins_same]
    exact ⟨u, by rw [← hu, this]⟩
  obtain ⟨u, rfl⟩ := h1 x hx
  obtain ⟨v, rfl⟩ := h1 y hy
  rw [wt_ins, wt_ins, Nat.add_left_cancel_iff] at hw
  have e1 : f (ins i b u) = threshold n n k u := congrFun hk u
  have e2 : f (ins i b v) = threshold n n k v := congrFun hk v
  rw [e1, e2, Bool.eq_iff_iff, threshold_self_iff, threshold_self_iff, hw]

/-- With at least three bits a target is a threshold if all its restrictions are. -/
theorem eq_threshold_of_res (f : (Fin (n + 1) → Bool) → Bool) (hf : Monotone f) (hn : 2 ≤ n)
    (h : ∀ i b, ∃ k ≤ n + 1, res i b f = threshold n n k) : ∃ k ≤ n + 1 + 1, f = threshold (n + 1) (n + 1) k := by
  refine eq_threshold_of_symm f hf fun x y hw => ?_
  by_cases h1 : ∃ i, x i = y i
  · obtain ⟨i, hi⟩ := h1
    exact res_eq_of_threshold (h i (y i)) hi rfl hw
  · push Not at h1
    have h2 : ∀ i, y i = !x i := fun i => by have := h1 i; cases hx : x i <;> cases hy : y i <;> simp_all
    have h3 : wt x + wt x = n + 1 := by
      have h4 : wt y = (univ.filter fun i => x i = false).card := by simp [wt, h2]
      rw [card_zeros] at h4
      have := wt_le x; omega
    have h5 : 0 < (univ.filter fun i => x i = true).card := by change 0 < wt x; omega
    obtain ⟨p, hp⟩ := card_pos.1 h5
    have h6 : 0 < (univ.filter fun i => x i = false).card := by rw [card_zeros]; omega
    obtain ⟨q, hq⟩ := card_pos.1 h6
    have hp := (mem_filter.1 hp).2
    have hq := (mem_filter.1 hq).2
    have hpq : p ≠ q := fun h => by rw [h, hq] at hp; exact absurd hp (by simp)
    obtain ⟨r, hr⟩ : ∃ r : Fin (n + 1), r ∉ ({p, q} : Finset (Fin (n + 1))) := by
      by_contra hc
      push Not at hc
      have h7 : (univ : Finset (Fin (n + 1))).card ≤ ({p, q} : Finset (Fin (n + 1))).card :=
        card_le_card fun i _ => hc i
      have := card_le_two (a := p) (b := q)
      rw [card_univ, Fintype.card_fin] at h7; omega
    simp only [mem_insert, mem_singleton, not_or] at hr
    have h8 := wt_update_swap x hpq hp hq
    rw [← res_eq_of_threshold (h r (x r)) (x := Function.update (Function.update x p false) q true) (y := x)
      (by rw [Function.update_of_ne hr.2, Function.update_of_ne hr.1]) rfl h8]
    refine res_eq_of_threshold (h p false) ?_ (by rw [h2, hp]; rfl) (h8.trans hw)
    rw [Function.update_of_ne hpq, Function.update_self]

/-- Equality forces equality for both restrictions to every bit. -/
theorem eq_of_treeSize_eq (f : (Fin (n + 1) → Bool) → Bool) (hf : Monotone f) (h0 : f (fun _ => false) = false)
    (h1 : f (fun _ => true) = true) (h : (treeSize 0 f : ℝ) = sizeBound f) (i : Fin (n + 1)) :
    treeSize 0 f = treeSize 0 (res i false f) + treeSize 0 (res i true f) ∧
      ∀ b, (treeSize 0 (res i b f) : ℝ) = sizeBound (res i b f) := by
  have hm : ∀ i b, Monotone (res i b f) := fun i b x y h => hf (ins_mono i b h)
  have h2 := sizeBound_average f (by simp [layerMean_zero, h0]) (layerMean_top f h1)
  have h3 : ∀ i, (treeSize 0 f : ℝ) ≤ treeSize 0 (res i false f) + treeSize 0 (res i true f) := fun i => by
    exact_mod_cast treeSize_zero_le f i
  have h4 : ∀ i, (treeSize 0 f : ℝ) ≤ sizeBound (res i false f) + sizeBound (res i true f) := fun i => by
    linarith [h3 i, treeSize_zero_le_sizeBound _ (hm i false), treeSize_zero_le_sizeBound _ (hm i true)]
  have h5 : ∑ _i : Fin (n + 1), (treeSize 0 f : ℝ) = ∑ i, (sizeBound (res i false f) + sizeBound (res i true f)) := by
    rw [h2, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, h]; push_cast; ring
  have h6 := (sum_eq_sum_iff_of_le fun i _ => h4 i).1 h5 i (mem_univ i)
  have h7 := treeSize_zero_le_sizeBound _ (hm i false)
  have h8 := treeSize_zero_le_sizeBound _ (hm i true)
  have h9 := h3 i
  refine ⟨?_, fun b => ?_⟩
  · have : (treeSize 0 f : ℝ) = treeSize 0 (res i false f) + treeSize 0 (res i true f) := by linarith
    exact_mod_cast this
  · cases b <;> linarith

theorem threshold_of_eq (f : (Fin d → Bool) → Bool) (hf : Monotone f) (h : (treeSize 0 f : ℝ) = sizeBound f) :
    ∃ k ≤ d + 1, f = threshold d d k := by
  induction d with
  | zero =>
    obtain ⟨b, rfl⟩ : ∃ b, f = fun _ => b := ⟨f fun _ => false, funext fun x => congrArg f (Subsingleton.elim _ _)⟩
    exact const_eq_threshold b
  | succ n ih =>
    rcases const_or f hf with ⟨b, rfl⟩ | ⟨h0, h1⟩
    · exact const_eq_threshold b
    have h2 := eq_of_treeSize_eq f hf h0 h1 h
    have hr : ∀ i b, ∃ k ≤ n + 1, res i b f = threshold n n k := fun i b =>
      ih _ (fun x y h => hf (ins_mono i b h)) ((h2 i).2 b)
    rcases Nat.lt_or_ge n 2 with hn | hn
    · interval_cases n
      · -- one bit
        refine eq_threshold_of_symm f hf fun x y hw => ?_
        congr 1; funext i
        have e : ∀ z : Fin 1 → Bool, z = ins 0 (z 0) (fun k => k.elim0) := by
          intro z; funext i; fin_cases i; rw [Fin.zero_eta, ins_same]
        have hi : i = 0 := Fin.ext (by omega)
        rw [e x, e y, wt_ins, wt_ins] at hw
        subst hi
        have key : ∀ a b : Bool, a.toNat = b.toNat → a = b := by decide
        exact key _ _ (Nat.add_right_cancel hw)
      · -- two bits
        set u : Fin 2 → Bool := ins 0 false fun _ => true with hu
        set v : Fin 2 → Bool := ins 0 true fun _ => false with hv
        by_cases huv : f u = f v
        · refine eq_threshold_of_symm f hf fun x y hw => ?_
          have hc : ∀ z : Fin 2 → Bool, z = (fun _ => false) ∨ z = (fun _ => true) ∨ z = u ∨ z = v := by
            have : ∀ z : Fin 2 → Bool, z = (fun _ => false) ∨ z = (fun _ => true) ∨ z = ![false, true] ∨
              z = ![true, false] := by decide
            have e1 : u = ![false, true] := by funext i; fin_cases i <;> rfl
            have e2 : v = ![true, false] := by funext i; fin_cases i <;> rfl
            rw [e1, e2]; exact this
          have w0 : wt (fun _ : Fin 2 => false) = 0 := by decide
          have w1 : wt (fun _ : Fin 2 => true) = 2 := by decide
          have w2 : wt u = 1 := by rw [hu, wt_ins]; decide
          have w3 : wt v = 1 := by rw [hv, wt_ins]; decide
          rcases hc x with rfl | rfl | h | h <;> rcases hc y with rfl | rfl | h' | h' <;> simp_all
        · exfalso
          -- the target returns one of the two bits
          have k0 := (h2 0).1
          have k1 := (h2 1).1
          have hv' : v = ins 1 false fun _ => true := by funext i; fin_cases i <;> rfl
          have hu' : u = ins 1 true fun _ => false := by funext i; fin_cases i <;> rfl
          have c0 : ∀ i, (fun _ => false : Fin 2 → Bool) = ins i false fun _ => false := by decide
          have c1 : ∀ i, (fun _ => true : Fin 2 → Bool) = ins i true fun _ => true := by decide
          have hconst : ∀ i b, res i b f (fun _ => false) = res i b f (fun _ => true) → treeSize 0 (res i b f) = 1 := by
            intro i b hh
            have : res i b f = fun _ => res i b f (fun _ => true) := by
              funext z
              have : z = (fun _ => false) ∨ z = fun _ => true := by revert z; decide
              rcases this with rfl | rfl
              · exact hh
              · rfl
            rw [this]; exact treeSize_const _
          have a0 : res 0 false f (fun _ => false) = false := by rw [res, ← c0]; exact h0
          have a1 : res 0 false f (fun _ => true) = f u := rfl
          have a2 : res 0 true f (fun _ => false) = f v := rfl
          have a3 : res 0 true f (fun _ => true) = true := by rw [res, ← c1]; exact h1
          have b0 : res 1 false f (fun _ => false) = false := by rw [res, ← c0]; exact h0
          have b1 : res 1 false f (fun _ => true) = f v := by rw [res, ← hv']
          have b2 : res 1 true f (fun _ => false) = f u := by rw [res, ← hu']
          have b3 : res 1 true f (fun _ => true) = true := by rw [res, ← c1]; exact h1
          cases hfu : f u <;> cases hfv : f v
          · exact huv (hfu.trans hfv.symm)
          · have t0 := hconst 0 false (by rw [a0, a1, hfu])
            have t1 := hconst 0 true (by rw [a2, a3, hfv])
            have t2 := two_le_treeSize (f := res 1 false f) (x := fun _ => false) (y := fun _ => true)
              (by rw [b0, b1, hfv]; simp)
            have t3 := two_le_treeSize (f := res 1 true f) (x := fun _ => false) (y := fun _ => true)
              (by rw [b2, b3, hfu]; simp)
            omega
          · have t0 := hconst 1 false (by rw [b0, b1, hfv])
            have t1 := hconst 1 true (by rw [b2, b3, hfu])
            have t2 := two_le_treeSize (f := res 0 false f) (x := fun _ => false) (y := fun _ => true)
              (by rw [a0, a1, hfu]; simp)
            have t3 := two_le_treeSize (f := res 0 true f) (x := fun _ => false) (y := fun _ => true)
              (by rw [a2, a3, hfv]; simp)
            omega
          · exact huv (hfu.trans hfv.symm)
    · exact eq_threshold_of_res f hf hn hr

/-- **Zero error, the bound.** Let `d ≥ 1` and let `f` be nondecreasing in every bit. Then `T_0(f) ≤ B(f)`, with equality
exactly if `f` is the threshold `x_1 + ... + x_d ≥ k` for some `0 ≤ k ≤ d + 1`. The two constants are among these. -/
theorem zero_error_bound {d : ℕ} (hd : 1 ≤ d) (f : (Fin d → Bool) → Bool) (hf : Monotone f) :
    (treeSize 0 f : ℝ) ≤ sizeBound f ∧
      ((treeSize 0 f : ℝ) = sizeBound f ↔ ∃ k ≤ d + 1, f = threshold d d k) := by
  refine ⟨treeSize_zero_le_sizeBound f hf, threshold_of_eq f hf, ?_⟩
  rintro ⟨k, hk, rfl⟩
  rw [treeSize_threshold hk, sizeBound_threshold hk]

/-! ## The maximum -/

/-- The bound is a convex combination of binomial coefficients, so it is at most the middle one. -/
theorem sizeBound_le_middle (f : (Fin d → Bool) → Bool) (hf : Monotone f) :
    sizeBound f ≤ (d + 1).choose ((d + 1) / 2) := by
  have h1 : ∀ j ∈ range (d + 2), (layerMean f j - if j = 0 then 0 else layerMean f (j - 1)) * ((d + 1).choose j : ℝ) ≤
      (layerMean f j - if j = 0 then 0 else layerMean f (j - 1)) * ((d + 1).choose ((d + 1) / 2) : ℝ) := by
    intro j _
    refine mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.choose_le_middle _ _) ?_
    split_ifs with h
    · simpa using layerMean_nonneg f j
    · obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
      rw [Nat.add_sub_cancel, sub_nonneg]; exact layerMean_mono f hf k
  have h2 : ∀ m, ∑ j ∈ range (m + 1), (layerMean f j - if j = 0 then 0 else layerMean f (j - 1)) = layerMean f m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [sum_range_succ, ih]; simp
  refine (sum_le_sum h1).trans_eq ?_
  rw [← sum_mul, h2 (d + 1), layerMean_of_lt f (Nat.lt_succ_self d), one_mul]

theorem choose_lt_middle {N k : ℕ} (h : k ≤ N) (h1 : k ≠ N / 2) (h2 : k ≠ N - N / 2) :
    N.choose k < N.choose (N / 2) := by
  have key : ∀ k, 2 * k + 1 < N → N.choose k < N.choose (k + 1) := by
    intro k hk
    have h3 := Nat.choose_succ_right_eq N k
    have h4 : 0 < N.choose k := Nat.choose_pos (by omega)
    by_contra h5
    have h6 : N.choose (k + 1) * (k + 1) ≤ N.choose k * (k + 1) := Nat.mul_le_mul_right _ (not_lt.1 h5)
    have h7 : N.choose k * (k + 1) < N.choose k * (N - k) := Nat.mul_lt_mul_of_pos_left (by omega) h4
    omega
  have low : ∀ k, k < N / 2 → 2 * k + 1 < N → N.choose k < N.choose (N / 2) := fun k _ hk =>
    (key k hk).trans_le (Nat.choose_le_middle _ _)
  rcases Nat.lt_or_ge k (N / 2) with h3 | h3
  · exact low k h3 (by omega)
  · rw [← Nat.choose_symm h]; exact low _ (by omega) (by omega)

theorem isCentral_iff {k : ℕ} (hk : k ≤ d + 1) :
    (d + 1).choose k = (d + 1).choose ((d + 1) / 2) ↔ IsCentral (threshold d d k) := by
  constructor
  · intro h
    by_contra hc
    have h1 : k ≠ (d + 1) / 2 := fun h => hc (Or.inl (by rw [h]))
    have h2 : k ≠ d + 1 - (d + 1) / 2 := fun h => hc (Or.inr (by rw [h]; congr 1; omega))
    exact absurd h (choose_lt_middle hk h1 h2).ne
  · intro h
    have h1 : treeSize 0 (threshold d d k) = (d + 1).choose ((d + 1) / 2) := by
      rcases h with h | h
      · rw [h, treeSize_threshold (by omega)]
      · rw [h, treeSize_threshold (by omega), ← Nat.choose_symm (by omega : (d + 1) / 2 ≤ d + 1)]
        congr 1; omega
    rwa [treeSize_threshold hk] at h1

theorem treeSize_zero_monotone_iff (f : (Fin d → Bool) → Bool) (hf : Monotone f) :
    treeSize 0 f ≤ (d + 1).choose ((d + 1) / 2) ∧
      (treeSize 0 f = (d + 1).choose ((d + 1) / 2) ↔ IsCentral f) := by
  have h1 := treeSize_zero_le_sizeBound f hf
  have h2 := sizeBound_le_middle f hf
  refine ⟨by exact_mod_cast h1.trans h2, fun h => ?_, fun h => ?_⟩
  · have h3 : (treeSize 0 f : ℝ) = (d + 1).choose ((d + 1) / 2) := by exact_mod_cast h
    obtain ⟨k, hk, rfl⟩ := threshold_of_eq f hf (le_antisymm h1 (h2.trans h3.ge))
    rw [treeSize_threshold hk] at h
    exact (isCentral_iff hk).1 h
  · rcases id h with rfl | rfl
    · rw [treeSize_threshold (by omega)]
    · rw [treeSize_threshold (by omega)]; exact (isCentral_iff (by omega)).2 h

/-- The deterministic optimum does not depend on the coordinates. -/
theorem treeSize_recode (ε : ℝ) (f : (Fin d → Bool) → Bool) (σ : Equiv.Perm (Fin d)) (c : Fin d → Bool) :
    treeSize ε (fun y => f (recode σ c y)) = treeSize ε f := by
  have hl : ∀ (e : Fin d → Fin d) (s : Fin d → Bool) (g : DTree d), (g.relabel e s).leaves = g.leaves := by
    intro e s g; induction g with
    | leaf b => rfl
    | node j a b ha hb => by_cases h : s j = true <;> simp [DTree.relabel, DTree.leaves, h, ha, hb, add_comm]
  unfold treeSize
  congr 1; ext L; constructor
  · rintro ⟨g, h1, h2, h3⟩
    refine ⟨g.relabel σ fun i => c (σ i), h1.relabel σ.injective _, ?_, (hl _ _ _).trans h3⟩
    rwa [err_eq, ← mistakes_recode σ c (k := g) fun y => ?_]
    rw [DTree.eval_relabel]; congr 1; ext i; simp [recode]
  · rintro ⟨g, h1, h2, h3⟩
    refine ⟨g.relabel σ.symm c, h1.relabel σ.symm.injective _, ?_, (hl _ _ _).trans h3⟩
    rwa [err_eq, mistakes_recode σ c (g := g) fun y => ?_]
    rw [DTree.eval_relabel]; rfl

theorem isHalfspace_flip (k : ℕ) (c : Fin d → Bool) :
    IsHalfspace fun x => threshold d d k fun i => xor (x i) (c i) := by
  refine ⟨fun i => if c i = true then -1 else 1, k - ∑ i, if c i = true then 1 else 0, fun x => ?_⟩
  rw [threshold_iff_sum, sub_le_iff_le_add, ← sum_add_distrib]
  refine Eq.to_iff (congrArg _ (sum_congr rfl fun i _ => ?_))
  cases hx : x i <;> cases hc : c i <;> simp [hc]

/-- **Zero error, the maximum.** Let `d ≥ 1` and let `C` be one of the two classes. The largest `T_0(f)` over all
functions `f` that are nondecreasing in every bit, and `M_0(C)`, are both `binom(d+1, ⌊(d+1)/2⌋)`. Among the
nondecreasing functions the maximizers are precisely the central thresholds. In `C` the maximizers are exactly the
functions that arise from a central threshold by complementing the input bits in some set, which may be empty. -/
theorem zero_error_maximum {d : ℕ} (hd : 1 ≤ d) {C : Set ((Fin d → Bool) → Bool)} (hC : IsTargetClass C) :
    IsGreatest (treeSize 0 '' {f : (Fin d → Bool) → Bool | Monotone f}) ((d + 1).choose ((d + 1) / 2)) ∧
    worstTreeSize C 0 = (d + 1).choose ((d + 1) / 2) ∧
    (∀ f : (Fin d → Bool) → Bool, Monotone f →
      (treeSize 0 f = (d + 1).choose ((d + 1) / 2) ↔ IsCentral f)) ∧
    ∀ f : (Fin d → Bool) → Bool,
      (f ∈ C ∧ treeSize 0 f = (d + 1).choose ((d + 1) / 2)) ↔
        ∃ (g : (Fin d → Bool) → Bool) (c : Fin d → Bool), IsCentral g ∧ f = fun x => g fun i => xor (x i) (c i) := by
  have h1 : treeSize 0 (threshold d d ((d + 1) / 2)) = (d + 1).choose ((d + 1) / 2) := treeSize_threshold (by omega)
  have h2 : ∀ f ∈ C, treeSize 0 f ≤ (d + 1).choose ((d + 1) / 2) := by
    intro f hf
    obtain ⟨σ, c, h⟩ := hC.admissible hf
    rw [← treeSize_recode 0 f σ c]
    exact (treeSize_zero_monotone_iff _ h.1).1
  refine ⟨⟨⟨_, (isOrderedMonotone_threshold d d _).1, h1⟩, ?_⟩, ?_, fun f hf => (treeSize_zero_monotone_iff f hf).2,
    fun f => ⟨?_, ?_⟩⟩
  · rintro L ⟨f, hf, rfl⟩; exact (treeSize_zero_monotone_iff f hf).1
  · obtain ⟨⟨f, hf, h3⟩, -⟩ := worstTreeSize_isGreatest hC.nonempty 0
    exact le_antisymm (h3 ▸ h2 f hf) (h1 ▸ le_worstTreeSize 0 (threshold_mem hC d _))
  · rintro ⟨hf, h3⟩
    obtain ⟨σ, c, h⟩ := hC.admissible hf
    rw [← treeSize_recode 0 f σ c] at h3
    have h4 := (treeSize_zero_monotone_iff _ h.1).2.1 h3
    refine ⟨_, c, h4, funext fun x => ?_⟩
    have h5 : f x = (fun y => f (recode σ c y)) (fun k => xor (x (σ k)) (c (σ k))) := by
      congr 1; ext i; simp [recode]
    have h6 : ∀ k, threshold d d k (fun i => xor (x (σ i)) (c (σ i))) = threshold d d k fun i => xor (x i) (c i) := by
      intro k
      rw [Bool.eq_iff_iff, threshold_self_iff, threshold_self_iff]
      have : wt (fun i => xor (x (σ i)) (c (σ i))) = wt fun i => xor (x i) (c i) := by
        simp only [wt, card_filter]
        exact Equiv.sum_comp σ fun i => if (xor (x i) (c i)) = true then 1 else 0
      rw [this]
    refine h5.trans ?_
    rcases h4 with h4 | h4 <;> exact (congrFun h4 _).trans ((h6 _).trans (congrFun h4 _).symm)
  · rintro ⟨g, c, hg, rfl⟩
    have h3 : ∃ k, g = threshold d d k := by rcases hg with h | h <;> exact ⟨_, h⟩
    obtain ⟨k, rfl⟩ := h3
    refine ⟨?_, ?_⟩
    · rcases hC with rfl | rfl
      · exact isHalfspace_flip k c
      · exact (isHalfspace_flip k c).hasAdmissibleOrder
    · rw [← treeSize_recode 0 _ 1 c]
      have h4 : (fun y : Fin d → Bool => threshold d d k fun i => xor (recode 1 c y i) (c i)) = threshold d d k := by
        funext y; congr 1; funext i; simp [recode]; rfl
      rw [h4]
      exact (treeSize_zero_monotone_iff _ (isOrderedMonotone_threshold d d k).1).2.2 hg

end VoteTrees
