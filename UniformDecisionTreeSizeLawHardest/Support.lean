/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import UniformDecisionTreeSizeLawHardest.Isoper
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Supporting lines at the threshold sizes

Section 5 of the written proof. For a concave function `G` of the number of positive inputs, the pair of the two
restrictions of a threshold satisfies a supporting-line inequality among the pairs of all ordered monotone targets
(`exists_line`). It is enough to treat the functions `min(u, z)`.
-/

@[expose] public section

noncomputable section

namespace VoteTrees

open Finset

/-- The threshold with fewer than `i` zeros among `n` bits. -/
def lowT (n i : ℕ) : (Fin n → Bool) → Bool := threshold n n (n + 1 - i)

theorem isOrderedMonotone_lowT (n i : ℕ) : IsOrderedMonotone (lowT n i) := isOrderedMonotone_threshold _ _ _

theorem sec_lowT_false (n i : ℕ) : sec false (lowT (n + 1) i) = lowT n (i - 1) := by
  rw [lowT, sec_threshold, lowT]
  rcases Nat.eq_zero_or_pos i with rfl | h
  · rw [threshold_of_lt (by simp), threshold_of_lt (by simp)]
  · congr 1; simp only [Bool.toNat_false]; omega

theorem sec_lowT_true (n i : ℕ) : sec true (lowT (n + 1) i) = lowT n i := by
  rw [lowT, sec_threshold, lowT]; congr 1; simp only [Bool.toNat_true]; omega

theorem cnt_lowT (n i : ℕ) : (cnt (lowT n i) : ℤ) = lowZ n i := by
  induction n generalizing i with
  | zero =>
    rw [lowT, cnt_threshold]
    cases i with
    | zero => simp [upCount, lowZ]
    | succ i => simp [upCount, lowZ]
  | succ n ih =>
    rw [cnt_sec, sec_lowT_false, sec_lowT_true]
    push_cast
    rw [ih, ih]
    cases i with
    | zero => simp only [lowZ]; rw [lowZ_nonpos (by simp), lowZ_nonpos (by simp)]
    | succ i => simp only [lowZ]; push_cast; simp

/-- The pairs of sizes that the cube estimate allows. -/
structure Feasible (N : ℕ) (x y : ℤ) : Prop where
  nonneg : 0 ≤ x
  le : x ≤ y
  le_pow : y ≤ 2 ^ N
  up : ∀ k u, 0 ≤ u → u ≤ binZ N k → 1 ≤ lowZ N k + u → lowZ N k + u ≤ x → lowZ N (k + 1) + shadow N k u ≤ y
  down : ∀ k u, 0 ≤ u → u ≤ binZ N k → 1 ≤ lowZ N k + u → lowZ N k + u ≤ 2 ^ N - y →
    lowZ N (k + 1) + shadow N k u ≤ 2 ^ N - x

theorem isOrderedMonotone_dual {n : ℕ} {f : (Fin n → Bool) → Bool} (hf : IsOrderedMonotone f) :
    IsOrderedMonotone (dual f) := by
  have key : ∀ a b : Bool, a ≤ b → (!b) ≤ (!a) := by decide
  refine ⟨fun x y h => key _ _ (hf.1 fun i => key _ _ (h i)), fun i j hij x => key _ _ ?_⟩
  have h1 := hf.2 i j hij fun k => !x k
  have h2 : ∀ a b : Bool, (fun k => !Function.update (Function.update x i a) j b k) =
      Function.update (Function.update (fun k => !x k) i (!a)) j (!b) := by
    intro a b; funext k
    by_cases h : k = j
    · subst h; simp
    · by_cases h' : k = i
      · subst h'; simp [Function.update_of_ne h]
      · simp [Function.update_of_ne h, Function.update_of_ne h']
  rw [h2, h2]; exact h1

theorem feasible_of {N : ℕ} {f : (Fin (N + 1) → Bool) → Bool} (hf : IsOrderedMonotone f) :
    Feasible N (cnt (sec false f)) (cnt (sec true f)) := by
  have h1 := cnt_le (sec true f)
  have h2 := cnt_le (sec false f)
  refine ⟨by positivity, by exact_mod_cast cnt_mono (sec_le hf.1), by exact_mod_cast h1,
    fun k u h0 h1 h2 h3 => harper f hf h0 h1 h2 h3, fun k u k0 k1 k2 k3 => ?_⟩
  have h3 := harper (dual f) (isOrderedMonotone_dual hf) k0 k1 k2 (by
    rw [sec_dual, cnt_dual, Nat.cast_sub (cnt_le _)]; push_cast; exact k3)
  rw [sec_dual, cnt_dual, Nat.cast_sub (cnt_le _)] at h3
  push_cast at h3; exact h3

/-- The supporting line for `min(u, z)`. -/
theorem exists_line_hinge (N : ℕ) (k z : ℤ) : ∃ l : ℝ, ∀ x y : ℤ, Feasible N x y →
    (min x z : ℝ) + min (y : ℝ) z ≤ min (lowZ N k : ℝ) z + min (lowZ N (k + 1) : ℝ) z +
      l * (x + y - lowZ N k - lowZ N (k + 1)) := by
  have hab : (lowZ N k : ℝ) ≤ lowZ N (k + 1) := by exact_mod_cast lowZ_mono_succ N k
  rcases le_or_gt z (lowZ N k) with h1 | h1
  · have h1' : (z : ℝ) ≤ lowZ N k := by exact_mod_cast h1
    refine ⟨0, fun x y _ => ?_⟩
    rw [min_eq_right h1', min_eq_right (h1'.trans hab)]
    linarith [min_le_right (x : ℝ) z, min_le_right (y : ℝ) z]
  rcases le_or_gt (lowZ N (k + 1)) z with h2 | h2
  · have h2' : (lowZ N (k + 1) : ℝ) ≤ z := by exact_mod_cast h2
    refine ⟨1, fun x y _ => ?_⟩
    rw [min_eq_left h2', min_eq_left (hab.trans h2')]
    linarith [min_le_left (x : ℝ) z, min_le_left (y : ℝ) z]
  -- the corner lies strictly inside the layer
  have hC := lowZ_succ N k
  set m := z - lowZ N k with hm
  have hm0 : 0 < m := by omega
  have hmC : m < binZ N k := by omega
  have hk0 : 0 ≤ k := by
    by_contra h; rw [binZ_of_neg (not_le.1 h)] at hmC; omega
  have hkN : k < N := by
    by_contra h
    rcases lt_or_ge (N : ℤ) k with h3 | h3
    · rw [binZ_of_gt h3] at hmC; omega
    · obtain rfl : k = N := by omega
      have h4 := binZ_symm N 0
      rw [sub_zero] at h4
      have h5 : binZ N 0 = 1 := by
        clear * -
        induction N with
        | zero => simp [binZ]
        | succ N ih => simp only [binZ]; rw [binZ_of_neg (by omega : (0 : ℤ) - 1 < 0), ih]; rfl
      omega
  have hpos : ∀ j, 0 < j → j ≤ binZ N k → 0 < shadow N k j := by
    intro j hj hj'
    have h3 := shadow_lym hj.le hj'
    have h4 : 0 < ((N : ℤ) - k) * j := mul_pos (by omega) hj
    by_contra h5
    have h6 : (k + 1) * shadow N k j ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by omega) (not_lt.1 h5)
    omega
  obtain ⟨j₀, hj₀, hmin⟩ := (Finset.Icc 1 m).exists_min_image (fun j => (shadow N k j : ℝ) / j)
    ⟨1, Finset.mem_Icc.2 ⟨le_rfl, by omega⟩⟩
  have hj₀' := Finset.mem_Icc.1 hj₀
  set δ : ℝ := (shadow N k j₀ : ℝ) / j₀ with hδ
  have hj₀r : (0 : ℝ) < j₀ := by exact_mod_cast (by omega : 0 < j₀)
  have hs₀ : (0 : ℝ) < shadow N k j₀ := by exact_mod_cast hpos j₀ (by omega) (by omega)
  have hδ0 : 0 < δ := div_pos hs₀ hj₀r
  have hup : ∀ j, 0 ≤ j → j ≤ m → δ * j ≤ shadow N k j := by
    intro j h3 h4
    rcases h3.eq_or_lt with rfl | h3
    · rw [shadow_zero]; simp
    · have h5 := hmin j (Finset.mem_Icc.2 ⟨by omega, h4⟩)
      have h6 : (0 : ℝ) < j := by exact_mod_cast h3
      rwa [le_div_iff₀ h6] at h5
  have hdown : ∀ v, 0 ≤ v → v ≤ binZ N k - m → (v : ℝ) ≤ δ * shadow N (N - k) v := by
    intro v h3 h4
    have h5 := shadow_mul_shadow (N := N) (k := k) (u := j₀) (v := v) (by omega) h3 (by omega)
    have h6 : (j₀ : ℝ) * v ≤ shadow N k j₀ * shadow N (N - k) v := by exact_mod_cast h5
    rw [hδ, div_mul_eq_mul_div, le_div_iff₀ hj₀r]; linarith
  have h1' : (lowZ N k : ℝ) < z := by exact_mod_cast h1
  have h2' : (z : ℝ) < lowZ N (k + 1) := by exact_mod_cast h2
  refine ⟨1 / (1 + δ), fun x y hxy => ?_⟩
  have hδ1 : 0 < 1 + δ := by linarith
  rw [min_eq_left h1'.le, min_eq_right h2'.le]
  have goal : ∀ D : ℝ, D * (1 + δ) ≤ x + y - lowZ N k - lowZ N (k + 1) →
      D ≤ 1 / (1 + δ) * (x + y - lowZ N k - lowZ N (k + 1)) := by
    intro D hD
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hδ1]; exact hD
  suffices h : (min (x : ℝ) z + min (y : ℝ) z - lowZ N k - z) * (1 + δ) ≤ x + y - lowZ N k - lowZ N (k + 1) by
    linarith [goal _ h]
  have hl0 := lowZ_nonneg N k
  rcases lt_or_ge (lowZ N k) x with c1 | c1
  · set u := min (x - lowZ N k) m with hu
    have hu0 : 0 < u := lt_min (by omega) hm0
    have hum : u ≤ m := min_le_right _ _
    have hux : u ≤ x - lowZ N k := min_le_left _ _
    have h3 := hxy.up k u hu0.le (by omega) (by omega) (by omega)
    have h4 := hup u hu0.le hum
    have h3' : (lowZ N (k + 1) : ℝ) + shadow N k u ≤ y := by exact_mod_cast h3
    have h5 : min (x : ℝ) z = lowZ N k + u := by
      have : min x z = lowZ N k + u := by omega
      exact_mod_cast this
    have hux' : (u : ℝ) ≤ x - lowZ N k := by exact_mod_cast hux
    have h6 := min_le_right (y : ℝ) z
    rw [h5]
    have h7 : ((lowZ N k : ℝ) + u + min (y : ℝ) z - lowZ N k - z) * (1 + δ) ≤ u * (1 + δ) :=
      mul_le_mul_of_nonneg_right (by linarith) hδ1.le
    linarith
  · have c1' : (x : ℝ) ≤ lowZ N k := by exact_mod_cast c1
    rw [min_eq_left (c1'.trans h1'.le)]
    rcases le_or_gt (lowZ N (k + 1)) y with c2 | c2
    · have c2' : (lowZ N (k + 1) : ℝ) ≤ y := by exact_mod_cast c2
      rw [min_eq_right (h2'.le.trans c2')]
      have : ((x : ℝ) - lowZ N k) * δ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hδ0.le
      linarith
    · have c2' : (y : ℝ) < lowZ N (k + 1) := by exact_mod_cast c2
      set v := min (lowZ N (k + 1) - y) (binZ N k - m) with hv
      have hv0 : 0 < v := lt_min (by omega) (by omega)
      have hv1 : v ≤ lowZ N (k + 1) - y := min_le_left _ _
      have hv2 : v ≤ binZ N k - m := min_le_right _ _
      have s1 := lowZ_symm N (k + 1)
      have s2 := lowZ_symm N k
      rw [add_sub_add_right_eq_sub] at s1
      have h3 := hxy.down (N - k) v hv0.le (by rw [binZ_symm]; omega)
        (by have := lowZ_nonneg N ((N : ℤ) - k); omega) (by rw [s1]; omega)
      rw [show (N : ℤ) - k + 1 = N + 1 - k by ring, s2] at h3
      have h4 := hdown v hv0.le hv2
      have h5 : (shadow N (N - k) v : ℝ) ≤ lowZ N k - x := by exact_mod_cast (by omega)
      have h6 : min (y : ℝ) z = z - (lowZ N (k + 1) - y) + v := by
        have : min y z = z - (lowZ N (k + 1) - y) + v := by omega
        exact_mod_cast this
      have h7 : (v : ℝ) ≤ δ * (lowZ N k - x) := h4.trans (mul_le_mul_of_nonneg_left h5 hδ0.le)
      have h8 : (v : ℝ) ≤ lowZ N (k + 1) - y := by exact_mod_cast hv1
      have h9 := mul_le_mul_of_nonneg_left h8 hδ0.le
      rw [h6]; linarith

/-! ## Concave functions of the size -/

/-- Concavity on the integers `0, ..., T`. -/
def Conc (T : ℕ) (G : ℕ → ℝ) : Prop := ∀ n, n + 2 ≤ T → G n + G (n + 2) ≤ 2 * G (n + 1)

/-- A function on `0, ..., T + 1` is a sum of an affine function and multiples of the functions `min(u, z)`. -/
theorem hinge_repr (G : ℕ → ℝ) (T : ℕ) {n : ℕ} (hn : n ≤ T + 1) :
    G n = G 0 + n * (G (T + 1) - G T) +
      ∑ z ∈ range T, (2 * G (z + 1) - G z - G (z + 2)) * min (n : ℝ) ((z + 1 : ℕ) : ℝ) := by
  induction T generalizing n with
  | zero =>
    rcases n with _ | _ | n
    · simp
    · simp
    · omega
  | succ T ih =>
    rw [sum_range_succ]
    rcases Nat.lt_or_ge n (T + 2) with h | h
    · have h1 : (n : ℝ) ≤ ((T + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : n ≤ T + 1)
      rw [min_eq_left h1, ih (by omega)]
      push_cast; ring_nf
    · obtain rfl : n = T + 2 := by omega
      have h2 := ih (n := T + 1) le_rfl
      have h1 : ∀ z ∈ range T, min ((T + 2 : ℕ) : ℝ) ((z + 1 : ℕ) : ℝ) = min ((T + 1 : ℕ) : ℝ) ((z + 1 : ℕ) : ℝ) := by
        intro z hz
        have := mem_range.1 hz
        rw [min_eq_right (by exact_mod_cast (by omega)), min_eq_right (by exact_mod_cast (by omega))]
      rw [sum_congr rfl fun z hz => by rw [h1 z hz], min_eq_right (by exact_mod_cast (by omega))]
      push_cast at h2 ⊢
      linear_combination h2

/-- Section 5 of the written proof: a supporting line at the pair of the restrictions of a threshold. -/
theorem exists_line {N : ℕ} {G : ℕ → ℝ} (hG : Conc (2 ^ N) G) (i : ℕ) :
    ∃ l : ℝ, ∀ f : (Fin (N + 1) → Bool) → Bool, IsOrderedMonotone f →
      G (cnt (sec false f)) + G (cnt (sec true f)) ≤
        G (cnt (lowT N (i - 1))) + G (cnt (lowT N i)) + l * ((cnt f : ℝ) - cnt (lowT (N + 1) i)) := by
  obtain ⟨T, hT⟩ : ∃ T, 2 ^ N = T + 1 := ⟨2 ^ N - 1, by have : 0 < 2 ^ N := by positivity
                                                        omega⟩
  choose l hl using fun z : ℕ => exists_line_hinge N ((i : ℤ) - 1) ((z + 1 : ℕ) : ℤ)
  have ha : ((cnt (lowT N (i - 1)) : ℕ) : ℤ) = lowZ N ((i : ℤ) - 1) := by
    rw [cnt_lowT]
    cases i with
    | zero => rw [lowZ_nonpos (by simp), lowZ_nonpos (by simp)]
    | succ i => push_cast; simp
  have hb : ((cnt (lowT N i) : ℕ) : ℤ) = lowZ N ((i : ℤ) - 1 + 1) := by rw [cnt_lowT, sub_add_cancel]
  have ha' : ((cnt (lowT N (i - 1)) : ℕ) : ℝ) = (lowZ N ((i : ℤ) - 1) : ℝ) := by exact_mod_cast ha
  have hb' : ((cnt (lowT N i) : ℕ) : ℝ) = (lowZ N ((i : ℤ) - 1 + 1) : ℝ) := by exact_mod_cast hb
  have hc : (cnt (lowT (N + 1) i) : ℝ) = cnt (lowT N (i - 1)) + cnt (lowT N i) := by
    rw [cnt_sec, sec_lowT_false, sec_lowT_true]; push_cast; rfl
  refine ⟨(G (T + 1) - G T) + ∑ z ∈ range T, (2 * G (z + 1) - G z - G (z + 2)) * l z, fun f hf => ?_⟩
  have hc' : (cnt f : ℝ) = cnt (sec false f) + cnt (sec true f) := by rw [cnt_sec f]; push_cast; rfl
  have e : ∀ g : (Fin N → Bool) → Bool, cnt g ≤ T + 1 := fun g => by rw [← hT]; exact cnt_le g
  rw [hinge_repr G T (e (sec false f)), hinge_repr G T (e (sec true f)),
    hinge_repr G T (e (lowT N (i - 1))), hinge_repr G T (e (lowT N i))]
  have h1 : ∀ z ∈ range T, (2 * G (z + 1) - G z - G (z + 2)) *
      (min (cnt (sec false f) : ℝ) ((z + 1 : ℕ) : ℝ) + min (cnt (sec true f) : ℝ) ((z + 1 : ℕ) : ℝ)) ≤
      (2 * G (z + 1) - G z - G (z + 2)) *
      (min (cnt (lowT N (i - 1)) : ℝ) ((z + 1 : ℕ) : ℝ) + min (cnt (lowT N i) : ℝ) ((z + 1 : ℕ) : ℝ) +
        l z * ((cnt f : ℝ) - cnt (lowT (N + 1) i))) := by
    intro z hz
    have h2 := hG z (by have := mem_range.1 hz; omega)
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    have h3 := hl z _ _ (feasible_of hf)
    rw [ha', hb', hc', hc, ha', hb']
    push_cast at h3 ⊢
    linarith
  have h2 := sum_le_sum h1
  simp only [mul_add, sum_add_distrib] at h2
  rw [add_mul, hc, hc']
  rw [hc, hc'] at h2
  have h3 : ∀ z, (2 * G (z + 1) - G z - G (z + 2)) * (l z * ((cnt (sec false f) : ℝ) + cnt (sec true f) -
      (cnt (lowT N (i - 1)) + cnt (lowT N i)))) = (2 * G (z + 1) - G z - G (z + 2)) * l z *
      ((cnt (sec false f) : ℝ) + cnt (sec true f) - (cnt (lowT N (i - 1)) + cnt (lowT N i))) := fun z => by ring
  simp only [h3, ← sum_mul] at h2
  linarith

end VoteTrees
