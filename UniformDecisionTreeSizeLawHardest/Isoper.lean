/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import UniformDecisionTreeSizeLawHardest.Thresholds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The cube estimate and the shadow inequality

Sections 2 to 4 of the written proof for ordered monotone targets. `shadow N k u` is the size of the upper shadow of the
first `u` sets of size `k` in the lexicographic order on `N` elements, given by its recursion. Targets that are ordered
monotone satisfy Harper's bound by an induction on the first bit (`harper`), without the compressions of the general
theorem. The product inequality for upper and lower shadows (`shadow_mul_shadow`) follows from the same recursion.
-/

@[expose] public section

namespace VoteTrees

open Finset

/-- The binomial coefficient `binom(N, k)` for an integer `k`. -/
def binZ : ℕ → ℤ → ℤ
  | 0, k => if k = 0 then 1 else 0
  | N + 1, k => binZ N (k - 1) + binZ N k

/-- The number of subsets of an `N`-set with fewer than `k` elements. -/
def lowZ : ℕ → ℤ → ℤ
  | 0, k => if k ≤ 0 then 0 else 1
  | N + 1, k => lowZ N (k - 1) + lowZ N k

/-- The size of the upper shadow of the first `u` of the `k`-subsets of an `N`-set in the lexicographic order. The sets
with the first element come first. -/
def shadow : ℕ → ℤ → ℤ → ℤ
  | 0, _, _ => 0
  | N + 1, k, u => if u ≤ binZ N (k - 1) then shadow N (k - 1) u else binZ N k + shadow N k (u - binZ N (k - 1))

theorem binZ_nonneg (N : ℕ) (k : ℤ) : 0 ≤ binZ N k := by
  induction N generalizing k with
  | zero => simp only [binZ]; split_ifs <;> norm_num
  | succ N ih => exact add_nonneg (ih _) (ih _)

theorem binZ_of_neg {N : ℕ} {k : ℤ} (h : k < 0) : binZ N k = 0 := by
  induction N generalizing k with
  | zero => simp only [binZ]; split_ifs <;> omega
  | succ N ih => simp only [binZ, ih h, ih (by omega : k - 1 < 0)]; rfl

theorem binZ_of_gt {N : ℕ} {k : ℤ} (h : (N : ℤ) < k) : binZ N k = 0 := by
  induction N generalizing k with
  | zero => simp only [binZ]; split_ifs <;> omega
  | succ N ih =>
    push_cast at h
    simp only [binZ, ih (by omega : (N : ℤ) < k), ih (by omega : (N : ℤ) < k - 1)]; rfl

theorem binZ_pos {N : ℕ} {k : ℤ} (h0 : 0 ≤ k) (h1 : k ≤ N) : 0 < binZ N k := by
  induction N generalizing k with
  | zero => simp only [binZ]; split_ifs <;> omega
  | succ N ih =>
    push_cast at h1
    have h2 := binZ_nonneg N k
    have h3 := binZ_nonneg N (k - 1)
    simp only [binZ]
    rcases lt_or_ge (N : ℤ) k with h | h
    · have := ih (k := k - 1) (by omega) (by omega); omega
    · have := ih h0 h; omega

theorem binZ_symm (N : ℕ) (k : ℤ) : binZ N (N - k) = binZ N k := by
  induction N generalizing k with
  | zero => simp only [binZ]; split_ifs <;> omega
  | succ N ih =>
    simp only [binZ]
    have e1 : ((N + 1 : ℕ) : ℤ) - k - 1 = N - k := by push_cast; ring
    have e2 : ((N + 1 : ℕ) : ℤ) - k = N - (k - 1) := by push_cast; ring
    rw [e1, ih, e2, ih, add_comm]

theorem lowZ_succ (N : ℕ) (k : ℤ) : lowZ N (k + 1) = lowZ N k + binZ N k := by
  induction N generalizing k with
  | zero => simp only [lowZ, binZ]; split_ifs <;> omega
  | succ N ih =>
    have h1 := ih k
    have h2 := ih (k - 1)
    rw [sub_add_cancel] at h2
    simp only [lowZ, binZ, add_sub_cancel_right]; omega

theorem lowZ_nonpos {N : ℕ} {k : ℤ} (h : k ≤ 0) : lowZ N k = 0 := by
  induction N generalizing k with
  | zero => simp [lowZ, h]
  | succ N ih => simp only [lowZ, ih h, ih (by omega : k - 1 ≤ 0)]; rfl

theorem lowZ_nonneg (N : ℕ) (k : ℤ) : 0 ≤ lowZ N k := by
  induction N generalizing k with
  | zero => simp only [lowZ]; split_ifs <;> norm_num
  | succ N ih => exact add_nonneg (ih _) (ih _)

theorem lowZ_symm (N : ℕ) (k : ℤ) : lowZ N (N + 1 - k) = 2 ^ N - lowZ N k := by
  induction N generalizing k with
  | zero => simp only [lowZ]; push_cast; split_ifs <;> omega
  | succ N ih =>
    simp only [lowZ]
    have e1 : ((N + 1 : ℕ) : ℤ) + 1 - k - 1 = N + 1 - k := by push_cast; ring
    have e2 : ((N + 1 : ℕ) : ℤ) + 1 - k = N + 1 - (k - 1) := by push_cast; ring
    rw [e1, ih, e2, ih, pow_succ]; ring

theorem lowZ_le (N : ℕ) (k : ℤ) : lowZ N k ≤ 2 ^ N := by
  have h1 := lowZ_symm N k
  have h2 := lowZ_nonneg N (N + 1 - k)
  omega

theorem lowZ_mono_succ (N : ℕ) (k : ℤ) : lowZ N k ≤ lowZ N (k + 1) := by
  rw [lowZ_succ]; have := binZ_nonneg N k; omega

theorem lowZ_mono (N : ℕ) : Monotone (lowZ N) := monotone_int_of_le_succ (lowZ_mono_succ N)

/-- `(N + 1 - k) binom(N, k - 1) = k binom(N, k)`. -/
theorem binZ_ratio (N : ℕ) (k : ℤ) : ((N : ℤ) + 1 - k) * binZ N (k - 1) = k * binZ N k := by
  induction N generalizing k with
  | zero =>
    simp only [binZ]; push_cast
    split_ifs <;> omega
  | succ N ih =>
    have h1 := ih k
    have h2 := ih (k - 1)
    simp only [binZ]; push_cast
    linear_combination h1 + h2

/-! ## The shadow function -/

theorem shadow_zero (N : ℕ) (k : ℤ) : shadow N k 0 = 0 := by
  induction N generalizing k with
  | zero => rfl
  | succ N ih => simp only [shadow, binZ_nonneg, ite_true, ih]

theorem shadow_nonneg (N : ℕ) (k u : ℤ) : 0 ≤ shadow N k u := by
  induction N generalizing k u with
  | zero => exact le_rfl
  | succ N ih =>
    simp only [shadow]; split_ifs
    · exact ih _ _
    · exact add_nonneg (binZ_nonneg _ _) (ih _ _)

theorem shadow_le {N : ℕ} {k u : ℤ} (hu : u ≤ binZ N k) : shadow N k u ≤ binZ N (k + 1) := by
  induction N generalizing k u with
  | zero => exact binZ_nonneg 0 _
  | succ N ih =>
    simp only [binZ, add_sub_cancel_right] at hu ⊢
    simp only [shadow]
    have h1 := binZ_nonneg N (k + 1)
    split_ifs with h
    · have := ih h; rw [sub_add_cancel] at this; omega
    · have := ih (k := k) (u := u - binZ N (k - 1)) (by omega); omega

theorem shadow_mono {N : ℕ} {k u v : ℤ} (h : u ≤ v) (hv : v ≤ binZ N k) : shadow N k u ≤ shadow N k v := by
  induction N generalizing k u v with
  | zero => exact le_rfl
  | succ N ih =>
    simp only [binZ] at hv
    simp only [shadow]
    split_ifs with h1 h2 h2
    · exact ih h h2
    · have h3 := shadow_le (N := N) (k := k - 1) h1
      have h4 := shadow_nonneg N k (v - binZ N (k - 1))
      rw [sub_add_cancel] at h3; omega
    · omega
    · have := ih (k := k) (u := u - binZ N (k - 1)) (v := v - binZ N (k - 1)) (by omega) (by omega); omega

theorem shadow_full {N : ℕ} {k : ℤ} (hk : 0 ≤ k) : shadow N k (binZ N k) = binZ N (k + 1) := by
  induction N generalizing k with
  | zero => simp only [shadow, binZ]; split_ifs <;> omega
  | succ N ih =>
    have e : binZ (N + 1) (k + 1) = binZ N k + binZ N (k + 1) := by simp only [binZ, add_sub_cancel_right]
    have e' : binZ (N + 1) k = binZ N (k - 1) + binZ N k := rfl
    rw [e, shadow]
    by_cases h : binZ (N + 1) k ≤ binZ N (k - 1)
    · have h1 := binZ_nonneg N k
      have h2 : binZ N k = 0 := by omega
      have h3 : (N : ℤ) < k := by
        by_contra h4; have := binZ_pos hk (not_lt.1 h4); omega
      rw [ite_eq_left h, e', h2, add_zero, binZ_of_gt (by omega : (N : ℤ) < k + 1), ih (by omega), sub_add_cancel, h2]
      rfl
    · rw [ite_eq_right h, e', add_sub_cancel_left, ih hk]

/-- The step of the induction in `harper`, in numbers. -/
theorem shadow_step {N : ℕ} {k u v : ℤ} (hu : 0 ≤ u) (hu' : u ≤ binZ N (k - 1)) (hv : 0 ≤ v) (hv' : v ≤ binZ N k)
    (h : shadow N (k - 1) u ≤ v) : shadow (N + 1) k (u + v) ≤ v + shadow N k v := by
  induction N generalizing k u v with
  | zero =>
    simp only [shadow]
    simp only [binZ] at hu' hv' ⊢
    split_ifs at * <;> omega
  | succ N ih =>
    have p0 := binZ_nonneg N (k - 1 - 1)
    have p1 := binZ_nonneg N (k - 1)
    have p2 := binZ_nonneg N k
    simp only [binZ] at hu' hv'
    -- the second child, when it contains all sets with the first element
    have hA : ∀ v0 v1 : ℤ, 0 ≤ v0 → v0 ≤ binZ N (k - 1) → 0 ≤ v1 → v1 ≤ binZ N k → shadow N (k - 1) v0 ≤ v1 →
        (0 < v0 + v1) → shadow (N + 1 + 1) k (binZ N (k - 1 - 1) + v0 + (binZ N (k - 1) + v1)) ≤
          binZ N (k - 1) + v1 + (binZ N k + shadow N k v1) := by
      intro v0 v1 a1 a2 a3 a4 a5 a6
      have := ih (k := k) a1 a2 a3 a4 a5
      rw [shadow, ite_eq_right (by simp only [binZ]; omega)]
      have e : binZ N (k - 1 - 1) + v0 + (binZ N (k - 1) + v1) - binZ (N + 1) (k - 1) = v0 + v1 := by
        simp only [binZ]; ring
      rw [e]; simp only [binZ]; omega
    by_cases c0 : u ≤ binZ N (k - 1 - 1)
    · by_cases c1 : v ≤ binZ N (k - 1)
      · have h1 : shadow N (k - 1 - 1) u ≤ v := by simpa only [shadow, c0, ite_true] using h
        have h2 := ih (k := k - 1) hu c0 hv c1 h1
        rw [shadow, ite_eq_left (by simp only [binZ]; omega)]
        have h3 : shadow (N + 1) k v = shadow N (k - 1) v := by simp only [shadow, c1, ite_true]
        rw [h3]; exact h2
      · have h3 : shadow (N + 1) k v = binZ N k + shadow N k (v - binZ N (k - 1)) := by
          simp only [shadow, c1, ite_false]
        have h4 := shadow_nonneg N k (v - binZ N (k - 1))
        rw [h3, shadow]
        split_ifs with c2
        · have h5 := shadow_le c2
          simp only [binZ, sub_add_cancel] at h5
          omega
        · simp only [binZ] at c2 ⊢
          have h6 := ih (k := k) (u := 0) (v := v - binZ N (k - 1)) le_rfl p1 (by omega) (by omega)
            (by rw [shadow_zero]; omega)
          have h7 := shadow_mono (N := N + 1) (k := k) (u := u + v - (binZ N (k - 1 - 1) + binZ N (k - 1)))
            (v := 0 + (v - binZ N (k - 1))) (by omega) (by simp only [binZ]; omega)
          omega
    · have h1 : binZ N (k - 1) + shadow N (k - 1) (u - binZ N (k - 1 - 1)) ≤ v := by
        simpa only [shadow, c0, ite_false] using h
      have h2 := shadow_nonneg N (k - 1) (u - binZ N (k - 1 - 1))
      have h3 := hA (u - binZ N (k - 1 - 1)) (v - binZ N (k - 1)) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega)
      have e : binZ N (k - 1 - 1) + (u - binZ N (k - 1 - 1)) + (binZ N (k - 1) + (v - binZ N (k - 1))) = u + v := by
        ring
      rw [e] at h3
      have h4 : shadow (N + 1) k v = binZ N k + shadow N k (v - binZ N (k - 1)) := by
        by_cases c1 : v ≤ binZ N (k - 1)
        · have h5 : v = binZ N (k - 1) := by omega
          have hk : 0 ≤ k - 1 := by
            by_contra hk
            have := binZ_of_neg (N := N) (not_le.1 hk); omega
          have h6 := shadow_full (N := N) hk
          rw [sub_add_cancel] at h6
          simp only [shadow, c1, ite_true]
          rw [h5, sub_self, shadow_zero, h6, add_zero]
        · simp only [shadow, c1, ite_false]
      rw [h4]; omega

/-- **The cube estimate.** For an ordered monotone target on `N + 1` bits, the number of positive inputs with first bit
`1` is at least the size of the closed neighborhood of the initial segment whose size is the number of positive inputs
with first bit `0`. -/
theorem harper {N : ℕ} (f : (Fin (N + 1) → Bool) → Bool) (hf : IsOrderedMonotone f) {k u : ℤ} (hu : 0 ≤ u)
    (hu' : u ≤ binZ N k) (h1 : 1 ≤ lowZ N k + u) (h : lowZ N k + u ≤ cnt (sec false f)) :
    lowZ N (k + 1) + shadow N k u ≤ cnt (sec true f) := by
  induction N generalizing k u with
  | zero =>
    have h2 := cnt_mono (sec_le hf.1)
    have h3 := lowZ_le 0 (k + 1)
    simp only [shadow]; norm_num at h3; omega
  | succ N ih =>
    have c0 := cnt_sec (sec false f)
    have c1 := cnt_sec (sec true f)
    have ha := cnt_mono (sec_le (hf.sec false).1)
    have hb := cnt_mono (res_sec_le hf 0)
    rw [res_zero, res_zero] at hb
    have hc := cnt_mono (sec_mono (sec_le hf.1) true)
    have i0 := fun k u => ih (sec false f) (hf.sec false) (k := k) (u := u)
    have i1 := fun k u => ih (sec true f) (hf.sec true) (k := k) (u := u)
    set x0 : ℤ := (cnt (sec false (sec false f)) : ℤ) with hx0
    set x1 : ℤ := (cnt (sec true (sec false f)) : ℤ) with hx1
    set y0 : ℤ := (cnt (sec false (sec true f)) : ℤ) with hy0
    set y1 : ℤ := (cnt (sec true (sec true f)) : ℤ) with hy1
    have ha' : x0 ≤ x1 := Nat.cast_le.2 ha
    have hb' : x1 ≤ y0 := Nat.cast_le.2 hb
    have hc' : x1 ≤ y1 := Nat.cast_le.2 hc
    have c0' : (cnt (sec false f) : ℤ) = x0 + x1 := by rw [c0]; push_cast; rfl
    have c1' : (cnt (sec true f) : ℤ) = y0 + y1 := by rw [c1]; push_cast; rfl
    have hx0' : 0 ≤ x0 := by positivity
    rw [c0'] at h
    rw [c1']
    have l0 := lowZ_succ N (k - 1)
    have l1 := lowZ_succ N k
    rw [sub_add_cancel] at l0
    have b0 := binZ_nonneg N (k - 1)
    have b1 := binZ_nonneg N k
    have b2 := binZ_nonneg N (k + 1)
    have l2 := lowZ_succ N (k + 1)
    have n0 := lowZ_nonneg N (k - 1)
    simp only [binZ] at hu'
    have hl : ∀ j, lowZ (N + 1) j = lowZ N (j - 1) + lowZ N j := fun j => rfl
    rw [hl] at h h1
    rw [hl, add_sub_cancel_right]
    have hs : shadow (N + 1) k u ≤ binZ N k + binZ N (k + 1) := by
      have := shadow_le (N := N + 1) (k := k) (u := u) (by simp only [binZ]; omega)
      simpa only [binZ, add_sub_cancel_right] using this
    by_cases d1 : lowZ N (k + 1) ≤ x1
    · -- the second quarter already contains the whole layer
      rcases lt_or_ge (lowZ N (k + 1)) 1 with d2 | d2
      · have hk : k + 1 ≤ 0 := by
          by_contra hk
          have h5 := lowZ_mono N (show (1 : ℤ) ≤ k + 1 by omega)
          have h6 := lowZ_succ N 0
          rw [lowZ_nonpos le_rfl] at h6
          have h7 := binZ_pos (N := N) (k := 0) le_rfl (by positivity)
          rw [zero_add] at h6; omega
        rw [binZ_of_neg (by omega : k < 0), binZ_of_neg (by omega : k - 1 < 0)] at hu'
        rw [lowZ_nonpos (by omega : k ≤ 0), lowZ_nonpos (by omega : k - 1 ≤ 0)] at h1
        omega
      · have h5 := i1 (k + 1) 0 le_rfl b2 (by omega) (by omega)
        rw [shadow_zero] at h5; omega
    · have d2 : lowZ N k ≤ x1 := by
        by_contra d3
        rcases lt_or_ge x0 1 with d4 | d4
        · have d5 : x0 = 0 := by omega
          have h5 : 1 ≤ x1 := by
            by_contra; have : x1 = 0 := by omega
            omega
          have h6 : lowZ N (k - 1) = 0 ∨ 1 ≤ lowZ N (k - 1) := by omega
          rcases h6 with h6 | h6
          · omega
          · omega
        · rcases lt_or_ge x0 (lowZ N (k - 1)) with d5 | d5
          · omega
          · by_cases d6 : 1 ≤ lowZ N (k - 1)
            · have h5 := i0 (k - 1) 0 le_rfl b0 (by omega) (by omega)
              rw [sub_add_cancel, shadow_zero] at h5; omega
            · have hk : k - 1 ≤ 0 := by
                by_contra hk
                have h5 := lowZ_mono N (show (1 : ℤ) ≤ k - 1 by omega)
                have h6 := lowZ_succ N 0
                rw [lowZ_nonpos le_rfl] at h6
                have h7 := binZ_pos (N := N) (k := 0) le_rfl (by positivity)
                rw [zero_add] at h6; omega
              have h5 := lowZ_mono N (show k ≤ 1 by omega)
              have h6 := lowZ_succ N 0
              rw [lowZ_nonpos le_rfl, zero_add, zero_add] at h6
              have h7 : binZ N 0 ≤ 1 := by
                clear * -
                induction N with
                | zero => simp [binZ]
                | succ N ih => simp only [binZ]; rw [binZ_of_neg (by omega : (0 : ℤ) - 1 < 0)]; omega
              omega
      -- the first quarter has a part of the layer `k - 1`, the second one a part of the layer `k`
      have h5 : lowZ N (k + 1) + shadow N k (x1 - lowZ N k) ≤ y1 := by
        rcases lt_or_ge x1 1 with d3 | d3
        · omega
        · have h6 := i1 k (x1 - lowZ N k) (by omega) (by omega) (by omega) (by omega)
          exact h6
      have h6 : shadow (N + 1) k u ≤ x1 - lowZ N k + shadow N k (x1 - lowZ N k) := by
        rcases lt_or_ge (lowZ N (k - 1)) x0 with d3 | d3
        · have d4 : x0 ≤ lowZ N k := by
            by_contra d4
            by_cases d5 : 1 ≤ lowZ N k
            · have h6 := i0 k 0 le_rfl b1 (by omega) (by omega)
              rw [shadow_zero] at h6; omega
            · have hk : k ≤ 0 := by
                by_contra hk
                have h5 := lowZ_mono N (show (1 : ℤ) ≤ k by omega)
                have h6 := lowZ_succ N 0
                rw [lowZ_nonpos le_rfl] at h6
                have h7 := binZ_pos (N := N) (k := 0) le_rfl (by positivity)
                rw [zero_add] at h6; omega
              have h5 := lowZ_mono N (show k + 1 ≤ 1 by omega)
              have h6 := lowZ_succ N 0
              rw [lowZ_nonpos le_rfl, zero_add, zero_add] at h6
              have h7 : binZ N 0 ≤ 1 := by
                clear * -
                induction N with
                | zero => simp [binZ]
                | succ N ih => simp only [binZ]; rw [binZ_of_neg (by omega : (0 : ℤ) - 1 < 0)]; omega
              omega
          have h7 := i0 (k - 1) (x0 - lowZ N (k - 1)) (by omega) (by omega) (by omega) (by omega)
          rw [sub_add_cancel] at h7
          have h8 := shadow_step (N := N) (k := k) (u := x0 - lowZ N (k - 1)) (v := x1 - lowZ N k) (by omega) (by omega)
            (by omega) (by omega) (by omega)
          have h9 := shadow_mono (N := N + 1) (k := k) (u := u) (v := x0 - lowZ N (k - 1) + (x1 - lowZ N k)) (by omega)
            (by simp only [binZ]; omega)
          omega
        · have h8 := shadow_step (N := N) (k := k) (u := 0) (v := x1 - lowZ N k) le_rfl b0
            (by omega) (by omega) (by rw [shadow_zero]; omega)
          have h9 := shadow_mono (N := N + 1) (k := k) (u := u) (v := 0 + (x1 - lowZ N k)) (by omega)
            (by simp only [binZ]; omega)
          omega
      omega

/-! ## The product of two shadows -/

/-- The share of the next layer that is covered is at least the share of the layer that is present. -/
theorem shadow_lym {N : ℕ} {k u : ℤ} (hu : 0 ≤ u) (hu' : u ≤ binZ N k) :
    ((N : ℤ) - k) * u ≤ (k + 1) * shadow N k u := by
  rcases lt_or_ge k 0 with hk | hk
  · rw [binZ_of_neg hk] at hu'
    obtain rfl : u = 0 := by omega
    rw [shadow_zero]; simp
  induction N generalizing k u with
  | zero =>
    simp only [shadow, binZ] at hu' ⊢
    split_ifs at hu' with h
    · subst h; simp
    · obtain rfl : u = 0 := by omega
      simp
  | succ N ih =>
    simp only [binZ] at hu'
    simp only [shadow]
    split_ifs with h
    · rcases lt_or_ge (k - 1) 0 with hk' | hk'
      · rw [binZ_of_neg hk'] at h
        obtain rfl : u = 0 := by omega
        rw [shadow_zero]; simp
      · have h1 := ih hu h hk'
        have h2 := shadow_nonneg N (k - 1) u
        push_cast; linear_combination h1 + h2
    · have h1 := ih (k := k) (u := u - binZ N (k - 1)) (by omega) (by omega) hk
      have h2 := binZ_ratio N k
      push_cast
      have h3 : u - binZ N (k - 1) ≤ binZ N k := by omega
      linear_combination h1 + h2 + h3

/-- **The shadow inequality.** Two disjoint families of `k`-sets on `N` elements, the first `u` and the last `v` in the
lexicographic order: the product of the upper shadow of the first and the lower shadow of the second is at least
`u v`. The lower shadow is written as the upper shadow of the complements. -/
theorem shadow_mul_shadow {N : ℕ} {k u v : ℤ} (hu : 0 ≤ u) (hv : 0 ≤ v) (h : u + v ≤ binZ N k) :
    u * v ≤ shadow N k u * shadow N (N - k) v := by
  induction N generalizing k u v with
  | zero =>
    have h1 : u = 0 ∨ v = 0 := by
      simp only [binZ] at h; split_ifs at h <;> omega
    rcases h1 with rfl | rfl <;> simp [shadow]
  | succ N ih =>
    simp only [binZ] at h
    have e1 : ((N + 1 : ℕ) : ℤ) - k - 1 = N - k := by push_cast; ring
    have e2 : ((N + 1 : ℕ) : ℤ) - k = N - (k - 1) := by push_cast; ring
    have b1 := binZ_nonneg N (k - 1)
    have b2 := binZ_nonneg N k
    simp only [shadow, e1]
    rw [e2]
    rw [binZ_symm, binZ_symm]
    have s1 := shadow_nonneg N (k - 1) u
    have s2 := shadow_nonneg N (N - k) v
    -- one family inside the sets with the first element, the other one outside
    have r1 : ∀ w, 0 ≤ w → w ≤ binZ N (k - 1) → w * binZ N k ≤ shadow N (k - 1) w * binZ N (k - 1) := by
      intro w hw hw'
      have h1 := shadow_lym hw hw'
      have h2 := binZ_ratio N k
      rcases lt_or_ge 0 k with hk | hk
      · have h3 := mul_le_mul_of_nonneg_right h1 b1
        have h4 : k * (w * binZ N k) ≤ k * (shadow N (k - 1) w * binZ N (k - 1)) := by
          linear_combination h3 - w * h2
        exact le_of_mul_le_mul_left h4 hk
      · rw [binZ_of_neg (by omega : k - 1 < 0)] at hw'
        obtain rfl : w = 0 := by omega
        rw [shadow_zero]; simp
    have r2 : ∀ w, 0 ≤ w → w ≤ binZ N k → w * binZ N (k - 1) ≤ shadow N (N - k) w * binZ N k := by
      intro w hw hw'
      have h1 := shadow_lym (N := N) (k := N - k) hw (by rw [binZ_symm]; exact hw')
      have h2 := binZ_ratio N k
      rcases lt_or_ge k (N + 1) with hk | hk
      · have h3 := mul_le_mul_of_nonneg_right h1 b2
        have h4 : ((N : ℤ) + 1 - k) * (w * binZ N (k - 1)) ≤
            ((N : ℤ) + 1 - k) * (shadow N (N - k) w * binZ N k) := by
          linear_combination h3 + w * h2
        exact le_of_mul_le_mul_left h4 (by omega)
      · rw [binZ_of_gt (by omega : (N : ℤ) < k)] at hw'
        obtain rfl : w = 0 := by omega
        rw [shadow_zero]; simp
    split_ifs with c1 c2 c2
    · rcases lt_or_ge 0 (binZ N (k - 1)) with h3 | h3
      · rcases lt_or_ge 0 (binZ N k) with h4 | h4
        · have h5 := mul_le_mul (r1 u hu c1) (r2 v hv c2) (mul_nonneg hv b1) (mul_nonneg s1 b1)
          have h6 : (u * v) * (binZ N k * binZ N (k - 1)) ≤
              (shadow N (k - 1) u * shadow N (N - k) v) * (binZ N k * binZ N (k - 1)) := by
            linear_combination h5
          exact le_of_mul_le_mul_right h6 (mul_pos h4 h3)
        · obtain rfl : v = 0 := by omega
          simp [shadow_zero]
      · obtain rfl : u = 0 := by omega
        simp [shadow_zero]
    · have h3 := ih (k := k - 1) (u := u) (v := v - binZ N k) hu (by omega) (by omega)
      have h4 := r1 u hu c1
      linear_combination h3 + h4
    · have h3 := ih (k := k) (u := u - binZ N (k - 1)) (v := v) (by omega) hv (by omega)
      have h4 := r2 v hv c2
      linear_combination h3 + h4
    · omega

end VoteTrees
