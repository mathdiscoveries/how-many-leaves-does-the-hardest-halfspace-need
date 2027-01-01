/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import UniformDecisionTreeSizeLawHardest.Basic
public import Mathlib.Topology.Order.Lattice
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# One linear constraint over a finite family

A mixture of finitely many alternatives with costs `a` and rewards `b` is to have the least mean cost subject to one
requirement on the mean reward. `exists_edge` finds a price for the reward and two alternatives that are both optimal at
this price and whose mixture meets the requirement. So the optimum exists, two alternatives suffice, and the price
gives the matching lower bound. The written proof uses compactness of the simplex and complementary perturbations
for the same purpose. The file also constructs finite mixtures as randomized trees.
-/

@[expose] public section

noncomputable section

namespace VoteTrees

open Finset

theorem exists_edge {ι : Type*} (s : Finset ι) (a b : ι → ℝ) (x : ℝ) (h : ∃ j ∈ s, x ≤ b j) :
    ∃ κ : ℝ, 0 ≤ κ ∧ ∃ i ∈ s, ∃ j ∈ s, (∀ k ∈ s, a i - κ * b i ≤ a k - κ * b k) ∧
      a j - κ * b j = a i - κ * b i ∧ x ≤ b j ∧ (κ = 0 ∧ i = j ∨ b i < x) := by
  classical
  have hsn : s.Nonempty := let ⟨j, hj, _⟩ := h; ⟨j, hj⟩
  by_cases h0 : ∃ j ∈ s, x ≤ b j ∧ ∀ k ∈ s, a j ≤ a k
  · obtain ⟨j, hj, h1, h2⟩ := h0
    exact ⟨0, le_rfl, j, hj, j, hj, fun k hk => by simpa using h2 k hk, rfl, h1, Or.inl ⟨rfl, rfl⟩⟩
  push Not at h0
  set u := s.filter fun i => b i < x with hu
  set v := s.filter fun i => x ≤ b i with hv
  have hvn : v.Nonempty := let ⟨j, hj, h1⟩ := h; ⟨j, mem_filter.2 ⟨hj, h1⟩⟩
  have hun : u.Nonempty := by
    obtain ⟨i, hi, h1⟩ := s.exists_min_image a hsn
    refine ⟨i, mem_filter.2 ⟨hi, ?_⟩⟩
    by_contra h2
    obtain ⟨k, hk, h3⟩ := h0 i hi (not_lt.1 h2)
    exact absurd (h1 k hk) (not_le.2 h3)
  let U : ℝ → ℝ := fun κ => u.inf' hun fun i => a i - κ * b i
  let V : ℝ → ℝ := fun κ => v.inf' hvn fun i => a i - κ * b i
  have hU : Continuous U := Continuous.finset_inf'_apply hun fun i _ => by fun_prop
  have hV : Continuous V := Continuous.finset_inf'_apply hvn fun i _ => by fun_prop
  have h1 : U 0 ≤ V 0 := by
    refine le_inf' _ _ fun j hj => ?_
    obtain ⟨hj1, hj2⟩ := mem_filter.1 hj
    obtain ⟨i, hi, h1⟩ := s.exists_min_image a hsn
    have h3 : i ∈ u := by
      refine mem_filter.2 ⟨hi, ?_⟩
      by_contra h2
      obtain ⟨k, hk, h3⟩ := h0 i hi (not_lt.1 h2)
      exact absurd (h1 k hk) (not_le.2 h3)
    refine (inf'_le _ h3).trans ?_
    simpa using h1 j hj1
  obtain ⟨i, hi, hai⟩ := u.exists_min_image a hun
  obtain ⟨j, hj⟩ := hvn
  obtain ⟨i1, hi1, hi1'⟩ := u.exists_max_image b hun
  obtain ⟨hj1, hj2⟩ := mem_filter.1 hj
  obtain ⟨hi2, hi3⟩ := mem_filter.1 hi1
  have hgap : 0 < b j - b i1 := by linarith
  set M : ℝ := max 0 ((a j - a i) / (b j - b i1)) with hM
  have hM0 : 0 ≤ M := le_max_left _ _
  have hM1 : a j - a i ≤ M * (b j - b i1) := (div_le_iff₀ hgap).1 (le_max_right _ _)
  have h2 : V M ≤ U M := by
    refine le_inf' _ _ fun k hk => (inf'_le _ hj).trans ?_
    have h3 := mul_le_mul_of_nonneg_left (hi1' k hk) hM0
    have h4 := hai k hk
    nlinarith
  obtain ⟨κ, hκ, hκ'⟩ : ∃ κ ∈ Set.Icc 0 M, V κ - U κ = 0 := by
    have h3 : ContinuousOn (fun κ => V κ - U κ) (Set.Icc 0 M) := (hV.sub hU).continuousOn
    exact intermediate_value_Icc' hM0 h3 ⟨sub_nonpos.2 h2, sub_nonneg.2 h1⟩
  obtain ⟨p, hp, h5⟩ : ∃ p ∈ u, U κ = a p - κ * b p := exists_mem_eq_inf' (s := u) hun fun i => a i - κ * b i
  obtain ⟨q, hq, h6⟩ : ∃ q ∈ v, V κ = a q - κ * b q :=
    exists_mem_eq_inf' (s := v) ⟨j, hj⟩ fun i => a i - κ * b i
  refine ⟨κ, hκ.1, p, (mem_filter.1 hp).1, q, (mem_filter.1 hq).1, fun k hk => ?_, by linarith,
    (mem_filter.1 hq).2, Or.inr (mem_filter.1 hp).2⟩
  by_cases h7 : b k < x
  · have h8 : k ∈ u := mem_filter.2 ⟨hk, h7⟩
    have h9 : U κ ≤ a k - κ * b k := inf'_le (fun i => a i - κ * b i) h8
    linarith
  · have h8 : k ∈ v := mem_filter.2 ⟨hk, not_lt.1 h7⟩
    have h9 : V κ ≤ a k - κ * b k := inf'_le (fun i => a i - κ * b i) h8
    linarith

/-- The weight of the second alternative in the optimal mixture. -/
theorem exists_weight {κ x p q : ℝ} (i : p = q ∧ κ = 0 ∨ p < x) (h : x ≤ q) :
    ∃ β : ℝ, 0 ≤ β ∧ β ≤ 1 ∧ x ≤ (1 - β) * p + β * q ∧ κ * ((1 - β) * p + β * q - x) = 0 := by
  rcases i with ⟨rfl, rfl⟩ | h1
  · exact ⟨0, le_rfl, zero_le_one, by simpa using h, by simp⟩
  · have h2 : 0 < q - p := by linarith
    have h3 : (1 - (x - p) / (q - p)) * p + (x - p) / (q - p) * q = x := by field_simp; ring
    refine ⟨(x - p) / (q - p), div_nonneg (by linarith) h2.le, (div_le_one h2).2 (by linarith), h3.ge, ?_⟩
    rw [h3]; ring

/-! ## Finite mixtures -/

variable {d : ℕ}

/-- A finite mixture of trees with real weights is a randomized tree, and its means are the weighted sums. -/
theorem exists_mixture {ι : Type*} [Fintype ι] (w : ι → ℝ) (h0 : ∀ i, 0 ≤ w i) (h1 : ∑ i, w i = 1)
    (g : ι → DTree d) : ∃ G : PMF (DTree d), (∀ k ∈ G.support, ∃ i, w i ≠ 0 ∧ k = g i) ∧
      ∀ F : DTree d → ℝ, mean G F = ∑ i, w i * F (g i) := by
  classical
  have h2 : ∑ i, ENNReal.ofReal (w i) = 1 := by
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => h0 i, h1, ENNReal.ofReal_one]
  let P : PMF ι := PMF.ofFintype (fun i => ENNReal.ofReal (w i)) h2
  let G : PMF (DTree d) := P.bind fun i => PMF.pure (g i)
  have h3 : ∀ k, G k = ∑ i, ENNReal.ofReal (w i) * if k = g i then 1 else 0 := by
    intro k
    rw [PMF.bind_apply, tsum_fintype]
    rfl
  refine ⟨G, fun k hk => ?_, fun F => ?_⟩
  · rw [PMF.mem_support_iff, h3] at hk
    obtain ⟨i, -, hi⟩ := exists_ne_zero_of_sum_ne_zero hk
    refine ⟨i, fun h => hi (by simp [h]), ?_⟩
    by_contra h; exact hi (by simp [h])
  · have h4 : ∀ k, (G k).toReal * F k = ∑ i, w i * if k = g i then F (g i) else 0 := by
      intro k
      rw [h3, ENNReal.toReal_sum fun i _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by split_ifs <;> simp),
        sum_mul]
      refine sum_congr rfl fun i _ => ?_
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (h0 i)]
      split_ifs with h
      · simp [h]
      · simp
    have h5 : ∀ i, HasSum (fun k => w i * if k = g i then F (g i) else 0) (w i * F (g i)) := by
      intro i
      refine HasSum.mul_left _ ?_
      convert hasSum_ite_eq (g i) (F (g i)) using 2
    rw [mean, funext h4]
    exact (hasSum_sum fun i _ => h5 i).tsum_eq

/-- The mixture of two trees. -/
theorem exists_mixture_two {β : ℝ} (h0 : 0 ≤ β) (h1 : β ≤ 1) (g h : DTree d) :
    ∃ G : PMF (DTree d), (∀ k ∈ G.support, k = g ∨ k = h) ∧
      ∀ F : DTree d → ℝ, mean G F = (1 - β) * F g + β * F h := by
  obtain ⟨G, h2, h3⟩ := exists_mixture (fun b : Bool => if b = true then β else 1 - β)
    (fun b => by cases b <;> simp <;> linarith) (by simp) fun b => if b = true then h else g
  refine ⟨G, fun k hk => ?_, fun F => by rw [h3]; simp [add_comm]⟩
  obtain ⟨b, -, rfl⟩ := h2 k hk
  cases b <;> simp

/-! ## The optimum for one target -/

/-- An optimal randomized tree exists. This is the existence statement at the start of Section 7 of the
written proof. The proof finds a mixture of at most two trees. -/
theorem exists_rand_opt {ε : ℝ} (h0 : 0 ≤ ε) (f : (Fin d → Bool) → Bool) :
    ∃ G : PMF (DTree d), IsRandomTree G ∧ meanErr G f ≤ ε ∧ ∀ K : PMF (DTree d), IsRandomTree K →
      meanErr K f ≤ ε → meanLeaves G ≤ meanLeaves K := by
  obtain ⟨e, he, he'⟩ := exists_exact f
  obtain ⟨κ, hκ, g, hg, k, hk, h1, h2, h3, h4⟩ := exists_edge (finite_readOnce (d := d)).toFinset
    (fun g => (g.leaves : ℝ)) (fun g => -err g f) (-ε)
    ⟨e, finite_readOnce.mem_toFinset.2 he, by linarith⟩
  obtain ⟨β, h5, h6, h7, h8⟩ := exists_weight (κ := κ) (p := -err g f) (q := -err k f) (x := -ε)
    (h4.imp_left fun h => ⟨by rw [h.2], h.1⟩) h3
  obtain ⟨G, h9, h10⟩ := exists_mixture_two h5 h6 g k
  have hG : IsRandomTree G := fun l hl => by
    rcases h9 l hl with rfl | rfl
    · exact finite_readOnce.mem_toFinset.1 hg
    · exact finite_readOnce.mem_toFinset.1 hk
  refine ⟨G, hG, by rw [meanErr, h10]; linarith, fun K hK hK' => ?_⟩
  have h11 := mean_mono hK (F := fun _ => (g.leaves : ℝ) - κ * -err g f)
    (H := fun l => (l.leaves : ℝ) + κ * err l f) fun l hl => by
      have := h1 l (finite_readOnce.mem_toFinset.2 hl); linarith
  rw [mean_const hK, mean_add hK, mean_const_mul] at h11
  have h12 := mul_le_mul_of_nonneg_left hK' hκ
  rw [meanLeaves, meanLeaves, h10]
  unfold meanErr at h12
  linear_combination h11 + h12 + β * h2 + h8

theorem randSize_isLeast {ε : ℝ} (h0 : 0 ≤ ε) (f : (Fin d → Bool) → Bool) :
    IsLeast {L | ∃ G : PMF (DTree d), IsRandomTree G ∧ meanErr G f ≤ ε ∧ meanLeaves G = L} (randSize ε f) := by
  obtain ⟨G, h1, h2, h3⟩ := exists_rand_opt h0 f
  have h4 : IsLeast {L | ∃ G : PMF (DTree d), IsRandomTree G ∧ meanErr G f ≤ ε ∧ meanLeaves G = L}
      (meanLeaves G) := ⟨⟨G, h1, h2, rfl⟩, by rintro L ⟨K, hK, hK', rfl⟩; exact h3 K hK hK'⟩
  rwa [randSize, h4.csInf_eq]

theorem randSize_le {ε : ℝ} (h0 : 0 ≤ ε) {f : (Fin d → Bool) → Bool} (G : PMF (DTree d)) (h1 : IsRandomTree G)
    (h2 : meanErr G f ≤ ε) : randSize ε f ≤ meanLeaves G := (randSize_isLeast h0 f).2 ⟨G, h1, h2, rfl⟩

theorem treeSize_isLeast {ε : ℝ} (h0 : 0 ≤ ε) (f : (Fin d → Bool) → Bool) :
    IsLeast {L | ∃ g : DTree d, g.ReadOnce ∧ err g f ≤ ε ∧ g.leaves = L} (treeSize ε f) := by
  obtain ⟨e, he, he'⟩ := exists_exact f
  exact ⟨Nat.sInf_mem ⟨_, e, he, he'.trans h0, rfl⟩, fun L hL => Nat.sInf_le hL⟩

theorem depthErr_isLeast (r : ℕ) (f : (Fin d → Bool) → Bool) :
    IsLeast {e | ∃ g : DTree d, g.ReadOnce ∧ g.depth ≤ r ∧ err g f = e} (depthErr r f) := by
  have h1 : {g : DTree d | g.ReadOnce ∧ g.depth ≤ r}.Finite := finite_readOnce.subset fun g hg => hg.1
  obtain ⟨g, hg, h2⟩ := h1.toFinset.exists_min_image (fun g => err g f)
    ⟨.leaf true, h1.mem_toFinset.2 ⟨trivial, by simp [DTree.depth]⟩⟩
  have hg' := h1.mem_toFinset.1 hg
  rw [depthErr_eq g hg'.1 hg'.2 fun k hk hk' => h2 k (h1.mem_toFinset.2 ⟨hk, hk'⟩)]
  refine ⟨⟨g, hg'.1, hg'.2, rfl⟩, ?_⟩
  rintro L ⟨k, hk, hk', rfl⟩
  exact h2 k (h1.mem_toFinset.2 ⟨hk, hk'⟩)

theorem one_le_treeSize {ε : ℝ} (h0 : 0 ≤ ε) (f : (Fin d → Bool) → Bool) : 1 ≤ treeSize ε f := by
  obtain ⟨g, -, -, h⟩ := (treeSize_isLeast h0 f).1
  rw [← h]; exact g.one_le_leaves

theorem one_le_randSize {ε : ℝ} (h0 : 0 ≤ ε) (f : (Fin d → Bool) → Bool) : 1 ≤ randSize ε f := by
  obtain ⟨G, h1, -, h⟩ := (randSize_isLeast h0 f).1
  rw [← h]; exact one_le_meanLeaves h1

theorem randSize_le_treeSize {ε : ℝ} (h0 : 0 ≤ ε) (f : (Fin d → Bool) → Bool) :
    randSize ε f ≤ (treeSize ε f : ℝ) := by
  obtain ⟨g, h1, h2, h⟩ := (treeSize_isLeast h0 f).1
  rw [← h]
  have := randSize_le h0 (PMF.pure g) (isRandomTree_pure h1) (by rw [meanErr, mean_pure]; exact h2)
  rwa [meanLeaves, mean_pure] at this

/-! ## Largest values over a class of targets -/

theorem finite_image {α : Type*} (F : ((Fin d → Bool) → Bool) → α) (C : Set ((Fin d → Bool) → Bool)) :
    (F '' C).Finite := (Set.toFinite C).image F

theorem IsTargetClass.nonempty {C : Set ((Fin d → Bool) → Bool)} (hC : IsTargetClass C) : C.Nonempty := by
  rcases hC with rfl | rfl
  · exact ⟨fun _ => true, 0, 0, fun x => by simp⟩
  · exact ⟨fun _ => true, 1, fun _ => false, fun _ _ _ => le_rfl, fun _ _ _ _ => le_rfl⟩

theorem le_worstTreeSize {C : Set ((Fin d → Bool) → Bool)} (ε : ℝ) {f : (Fin d → Bool) → Bool} (hf : f ∈ C) :
    treeSize ε f ≤ worstTreeSize C ε := le_csSup (finite_image _ C).bddAbove ⟨f, hf, rfl⟩

theorem le_worstRandSize {C : Set ((Fin d → Bool) → Bool)} (ε : ℝ) {f : (Fin d → Bool) → Bool} (hf : f ∈ C) :
    randSize ε f ≤ worstRandSize C ε := le_csSup (finite_image _ C).bddAbove ⟨f, hf, rfl⟩

theorem le_worstDepthErr {C : Set ((Fin d → Bool) → Bool)} (r : ℕ) {f : (Fin d → Bool) → Bool} (hf : f ∈ C) :
    depthErr r f ≤ worstDepthErr C r := le_csSup (finite_image _ C).bddAbove ⟨f, hf, rfl⟩

theorem worstTreeSize_isGreatest {C : Set ((Fin d → Bool) → Bool)} (hC : C.Nonempty) (ε : ℝ) :
    IsGreatest (treeSize ε '' C) (worstTreeSize C ε) :=
  ⟨(hC.image _).csSup_mem (finite_image _ C), fun _ h => le_csSup (finite_image _ C).bddAbove h⟩

theorem worstRandSize_isGreatest {C : Set ((Fin d → Bool) → Bool)} (hC : C.Nonempty) (ε : ℝ) :
    IsGreatest (randSize ε '' C) (worstRandSize C ε) :=
  ⟨(hC.image _).csSup_mem (finite_image _ C), fun _ h => le_csSup (finite_image _ C).bddAbove h⟩

theorem worstDepthErr_isGreatest {C : Set ((Fin d → Bool) → Bool)} (hC : C.Nonempty) (r : ℕ) :
    IsGreatest (depthErr r '' C) (worstDepthErr C r) :=
  ⟨(hC.image _).csSup_mem (finite_image _ C), fun _ h => le_csSup (finite_image _ C).bddAbove h⟩

end VoteTrees
