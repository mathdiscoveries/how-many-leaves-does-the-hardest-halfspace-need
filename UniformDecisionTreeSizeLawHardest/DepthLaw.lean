/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import UniformDecisionTreeSizeLawHardest.Transfer
public import UniformDecisionTreeSizeLawHardest.VoteGains
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The exact depth law

Section 9 of the written proof. The best tree of a given depth reads the first bits of an admissible order. The written
proof finds the worst error at a depth by an induction over two grids of sizes. Here the comparison of prices is applied
to votes on an odd number of bits, with a high price from the given depth on. The other parities reduce to
this case by one ignored bit or by one question at the root, because a vote on an odd number of bits does not
profit from a question after an odd number of questions, and a vote on an even number of bits not from one after an
even number.
-/

@[expose] public section

noncomputable section

namespace VoteTrees

open Finset

variable {d n : ℕ}

theorem Shape.loss_full_le {S : Shape} {r : ℕ} (h : S.depth ≤ r) (f : (Fin n → Bool) → Bool) :
    (full r).loss f ≤ S.loss f := (le_full h).loss_le f

/-- The least error of a tree of depth at most `r` is the loss of the full tree of depth `r`. -/
theorem depthErr_eq_loss {f : (Fin d → Bool) → Bool} {σ : Equiv.Perm (Fin d)} {c : Fin d → Bool}
    (hf : IsAdmissible f σ c) {r : ℕ} (hr : r ≤ d) :
    depthErr r f = ((Shape.full r).loss fun y => f (recode σ c y) : ℝ) / 2 ^ d := by
  obtain ⟨g, h1, h2, h3⟩ := exists_tree f σ c (Shape.full r) ((Shape.depth_full r).trans_le hr)
  rw [← h3, ← err_eq]
  refine depthErr_eq g h1.readOnce
    ((depth_eq_depth fun j => (h2 j).symm).trans_le (Shape.depth_full r).le) fun k hk hk' => ?_
  obtain ⟨S, s1, s2⟩ := exists_shape hf k hk
  have h4 := (Shape.loss_full_le (depth_eq_depth s1 ▸ hk') (fun y => f (recode σ c y))).trans s2
  rw [err_eq, err_eq, h3]
  gcongr

/-! ## Reading the first bits -/

/-- The more likely value of `f` given the first `r` bits, with ties returned as `1`. -/
def firstRule (r : ℕ) (f : (Fin n → Bool) → Bool) (y : Fin n → Bool) : Bool :=
  decide ((univ.filter fun z : Fin n → Bool => ∀ k : Fin n, (k : ℕ) < r → z k = y k).card ≤
    2 * (univ.filter fun z : Fin n → Bool => (∀ k : Fin n, (k : ℕ) < r → z k = y k) ∧ f z = true).card)

theorem card_agree (r : ℕ) (b : Bool) (y : Fin n → Bool) (P : (Fin (n + 1) → Bool) → Prop) [DecidablePred P] :
    (univ.filter fun z : Fin (n + 1) → Bool => (∀ k : Fin (n + 1), (k : ℕ) < r + 1 → z k = cns b y k) ∧ P z).card =
      (univ.filter fun z : Fin n → Bool => (∀ k : Fin n, (k : ℕ) < r → z k = y k) ∧ P (cns b z)).card := by
  have h1 : ∀ (a : Bool) (z : Fin n → Bool), (∀ k : Fin (n + 1), (k : ℕ) < r + 1 → cns a z k = cns b y k) ↔
      a = b ∧ ∀ k : Fin n, (k : ℕ) < r → z k = y k := by
    intro a z
    rw [Fin.forall_fin_succ]
    simp
  rw [card_ins 0]
  simp only [ins_zero, h1]
  cases b <;> simp

theorem firstRule_cns (r : ℕ) (f : (Fin (n + 1) → Bool) → Bool) (b : Bool) (y : Fin n → Bool) :
    firstRule (r + 1) f (cns b y) = firstRule r (sec b f) y := by
  have h1 := card_agree r b y fun _ => True
  have h2 := card_agree r b y fun z => f z = true
  simp only [and_true] at h1
  simp only [firstRule, h1, h2, sec]
  congr!

theorem card_firstRule (r : ℕ) (hr : r ≤ n) (f : (Fin n → Bool) → Bool) :
    (univ.filter fun y : Fin n → Bool => firstRule r f y ≠ f y).card = (Shape.full r).loss f := by
  induction r generalizing n with
  | zero =>
    have h1 : ∀ y, firstRule 0 f y = decide (2 ^ n ≤ 2 * cnt f) := by
      intro y; simp only [firstRule, cnt, Nat.not_lt_zero, false_implies, implies_true, true_and, filter_true, card_univ,
        Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      congr!
    have h2 := cnt_le f
    simp only [h1, Shape.full, Shape.loss]
    by_cases h : 2 ^ n ≤ 2 * cnt f
    · simp only [h, decide_true]
      have := mistakes_leaf_true f
      simp only [mistakes, DTree.eval] at this
      convert this.trans (by omega : 2 ^ n - cnt f = min (cnt f) (2 ^ n - cnt f))
      ext x; simp
    · simp only [h, decide_false]
      have := mistakes_leaf_false f
      simp only [mistakes, DTree.eval] at this
      convert this.trans (by omega : cnt f = min (cnt f) (2 ^ n - cnt f))
      ext x; simp
  | succ r ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [card_ins 0]
      simp only [ins_zero, firstRule_cns, Shape.full, Shape.loss]
      rw [← ih (by omega), ← ih (by omega)]
      rfl

/-- **The best tree of a given depth.** Let `d ≥ 1`, let the order `σ` with the complemented bits `c` be admissible for
`f`, and let `0 ≤ r ≤ d`. The least error of a tree of depth at most `r` is the error of reading the first `r` bits in the
order `σ` and returning the more likely value of `f` given these bits, with ties returned as `1`. -/
theorem depth_law {d : ℕ} (hd : 1 ≤ d) (f : (Fin d → Bool) → Bool) (σ : Equiv.Perm (Fin d))
    (c : Fin d → Bool) (hf : IsAdmissible f σ c) (r : ℕ) (hr : r ≤ d) :
    depthErr r f = prefixErr σ r f := by
  rw [depthErr_eq_loss hf hr, prefixErr, ← card_firstRule r hr]
  congr 2
  have h1 : ∀ P : (Fin d → Bool) → Prop, ∀ _ : DecidablePred P,
      (univ.filter P).card = (univ.filter fun y => P (recode σ c y)).card := by
    intro P _
    simp only [card_filter]
    exact ((recodeEquiv σ c).sum_comp fun x => if P x then 1 else 0).symm
  have h2 : ∀ y z : Fin d → Bool, (∀ k : Fin d, (k : ℕ) < r → recode σ c z (σ k) = recode σ c y (σ k)) ↔
      ∀ k : Fin d, (k : ℕ) < r → z k = y k := by
    intro y z
    simp only [recode, Equiv.symm_apply_apply]
    exact forall₂_congr fun k _ => by cases z k <;> cases y k <;> cases c (σ k) <;> simp
  rw [h1 (fun x => prefixRule σ r f x ≠ f x) inferInstance]
  refine congrArg card (filter_congr fun y _ => ?_)
  have h3 : prefixRule σ r f (recode σ c y) = firstRule r (fun y => f (recode σ c y)) y := by
    rw [prefixRule, firstRule, h1 (fun z => ∀ k : Fin d, (k : ℕ) < r → z (σ k) = recode σ c y (σ k)) inferInstance,
      h1 (fun z => (∀ k : Fin d, (k : ℕ) < r → z (σ k) = recode σ c y (σ k)) ∧ f z = true) inferInstance]
    simp only [h2]
  rw [h3]

/-! ## The full trees on votes -/

theorem loss_full_vote_odd {m p : ℕ} (hp : p ≤ m + 1) {r : ℕ} (h1 : 2 * p ≤ r + 1) (h2 : r ≤ 2 * p) :
    (Shape.full r).loss (vote (2 * m + 1) (2 * m + 1)) +
      ∑ i ∈ range p, i.centralBinom * (m - i).centralBinom = 4 ^ m := by
  rw [← loss_vote_odd m (Shape.full r)]
  congr 1
  rw [← sum_subset (range_subset_range.2 hp)]
  · refine sum_congr rfl fun i hi => ?_
    have := mem_range.1 hi
    rw [Shape.bal_full (by omega), walk_even]
  · intro i _ hi
    rw [mem_range] at hi
    rw [Shape.bal_of_depth_le (by rw [Shape.depth_full]; omega), zero_mul]

theorem loss_full_vote_even {m p : ℕ} (hp : p ≤ m) {r : ℕ} (h1 : 2 * p ≤ r) (h2 : r ≤ 2 * p + 1) :
    2 * (Shape.full r).loss (vote (2 * m) (2 * m)) +
      ∑ i ∈ range (p + 1), i.centralBinom * (m - i).centralBinom = 4 ^ m := by
  rw [← loss_vote_even m (Shape.full r), add_assoc]
  congr 1
  rw [sum_range_succ', add_comm, Nat.centralBinom_zero, one_mul, Nat.sub_zero]
  congr 1
  rw [← sum_subset (range_subset_range.2 hp), mul_sum]
  · refine sum_congr rfl fun i hi => ?_
    have := mem_range.1 hi
    rw [Shape.bal_full (by omega), ← mul_assoc, two_mul_walk, show m - (i + 1) = m - 1 - i by omega]
  · intro i _ hi
    rw [mem_range] at hi
    rw [Shape.bal_of_depth_le (by rw [Shape.depth_full]; omega), zero_mul]

theorem vote_eq_lowT (n : ℕ) : vote n n = lowT n (n + 1 - (n + 1) / 2) := threshold_eq_lowT (by omega)

/-- On an odd number of bits the vote is the hardest target at every depth. The comparison is applied to the price `0`
for the depths below `r` and a high price from `r` on. -/
theorem loss_full_le_vote (hn : Odd n) {f : (Fin n → Bool) → Bool} (hf : IsOrderedMonotone f) (r : ℕ) :
    (Shape.full r).loss f ≤ (Shape.full r).loss (vote n n) := by
  set c : ℕ → ℝ := fun j => if j < r then 0 else 2 ^ n + 1 with hc
  have hc0 : ∀ j, 0 ≤ c j := by intro j; simp only [hc]; split_ifs <;> positivity
  have h1 : (2 : ℝ) * cnt (vote n n) = 2 ^ n := by exact_mod_cast cnt_vote_odd hn
  obtain ⟨S, s1, s2⟩ := price_compare hc0 hf (n + 1 - (n + 1) / 2) (by
    rw [← vote_eq_lowT, show (cnt (vote n n) : ℝ) - 2 ^ n / 2 = 0 by linarith, abs_zero]; exact abs_nonneg _)
    (Shape.full r)
  rw [← vote_eq_lowT] at s2
  have h2 : (Shape.full r).price c = 0 := by
    rw [Shape.price_eq_sum _ _ (Shape.depth_full r).le]
    exact sum_eq_zero fun j hj => by simp [hc, mem_range.1 hj]
  have h3 : ((Shape.full r).loss (vote n n) : ℝ) ≤ 2 ^ n := by
    have h4 := (Shape.full r).loss_le_leaf (vote n n)
    have h5 := cnt_le (vote n n)
    simp only [Shape.loss] at h4
    exact_mod_cast h4.trans ((min_le_left _ _).trans h5)
  rw [h2, zero_add] at s2
  have h4 : S.depth ≤ r := by
    rw [Shape.depth_le_iff]
    by_contra h5
    have h6 : r < S.depth := by
      by_contra h6; exact h5 (Shape.splitsAt_of_depth_le (not_lt.1 h6))
    rw [Shape.price_eq_sum S c le_rfl] at s2
    have h7 := single_le_sum (f := fun j => c j * (S.splitsAt j : ℝ))
      (fun j _ => mul_nonneg (hc0 j) (by positivity)) (mem_range.2 h6)
    have h8 : (1 : ℝ) ≤ S.splitsAt r := by exact_mod_cast Nat.one_le_iff_ne_zero.2 h5
    have h9 : (0 : ℝ) ≤ S.loss f := by positivity
    have h10 : c r = 2 ^ n + 1 := by simp [hc]
    simp only [h10] at h7
    have h11 : (0 : ℝ) < 2 ^ n + 1 := by positivity
    nlinarith
  have h5 := S.price_nonneg hc0
  have h6 : (S.loss f : ℝ) ≤ (Shape.full r).loss (vote n n) := by linarith
  exact (Shape.loss_full_le h4 f).trans (by exact_mod_cast h6)

theorem vote_ext {a : ℕ} (h : a ≤ n) : vote (n + 1) a = ext (vote n a) := (ext_threshold h).symm

/-- The hardest target at the depth `r`. Here `s` is the largest odd number at most `d - r`. -/
theorem loss_full_le_worst {r s : ℕ} (hs : Odd s) (h1 : r + s ≤ d) (h2 : d ≤ r + s + 1)
    {f : (Fin d → Bool) → Bool} (hf : IsOrderedMonotone f) :
    (Shape.full r).loss f ≤ (Shape.full r).loss (vote d (r + s)) := by
  obtain ⟨t, rfl⟩ := hs
  rcases Nat.eq_or_lt_of_le h1 with h3 | h3
  · -- all bits vote
    subst h3
    rcases Nat.even_or_odd' r with ⟨p, rfl | rfl⟩
    · exact loss_full_le_vote ⟨p + t, by ring⟩ hf _
    · obtain ⟨m, hm⟩ : ∃ m, 2 * p + 1 + (2 * t + 1) = 2 * m := ⟨p + t + 1, by ring⟩
      revert f; rw [hm]; intro f hf
      have h4 := loss_full_le_vote (n := 2 * m + 1) ⟨m, rfl⟩ hf.ext (2 * p + 1)
      rw [Shape.loss_ext] at h4
      have h5 := loss_full_vote_odd (m := m) (p := p + 1) (r := 2 * p + 1) (by omega) (by omega) (by omega)
      have h6 := loss_full_vote_even (m := m) (p := p) (r := 2 * p + 1) (by omega) (by omega) (by omega)
      omega
  · obtain rfl : d = r + (2 * t + 1) + 1 := by omega
    rw [vote_ext le_rfl, Shape.loss_ext]
    rcases Nat.even_or_odd' r with ⟨p, rfl | rfl⟩
    · rcases Nat.eq_zero_or_pos p with rfl | hp
      · -- nothing is read
        have h4 := cnt_vote_odd (d := 2 * 0 + (2 * t + 1)) ⟨t, by ring⟩
        have h5 := cnt_le f
        simp only [Nat.mul_zero, Shape.full, Shape.loss] at *
        rw [pow_succ] at *
        omega
      · obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
        obtain ⟨m, hm⟩ : ∃ m, 2 * (q + 1) + (2 * t + 1) = 2 * m + 1 := ⟨q + 1 + t, by ring⟩
        revert f; rw [hm]; intro f hf
        have h4 := loss_full_le_vote (n := 2 * m + 1) ⟨m, rfl⟩ (hf.sec false) (2 * q + 1)
        have h5 := loss_full_le_vote (n := 2 * m + 1) ⟨m, rfl⟩ (hf.sec true) (2 * q + 1)
        have h6 := loss_full_vote_odd (m := m) (p := q + 1) (r := 2 * q + 1) (by omega) (by omega) (by omega)
        have h7 := loss_full_vote_odd (m := m) (p := q + 1) (r := 2 * (q + 1)) (by omega) (by omega) (by omega)
        have h8 : (Shape.full (2 * (q + 1))).loss f =
            (Shape.full (2 * q + 1)).loss (sec false f) + (Shape.full (2 * q + 1)).loss (sec true f) := rfl
        omega
    · obtain ⟨m, hm⟩ : ∃ m, 2 * p + 1 + (2 * t + 1) = 2 * m := ⟨p + t + 1, by ring⟩
      revert f; rw [hm]; intro f hf
      have h4 := loss_full_le_vote (n := 2 * m + 1) ⟨m, rfl⟩ hf (2 * p + 1)
      have h5 := loss_full_vote_odd (m := m) (p := p + 1) (r := 2 * p + 1) (by omega) (by omega) (by omega)
      have h6 := loss_full_vote_even (m := m) (p := p) (r := 2 * p + 1) (by omega) (by omega) (by omega)
      omega

/-! ## The formula -/

theorem pascal_sum (r : ℕ) (F : ℕ → ℕ) : ∑ j ∈ range (r + 2), (r + 1).choose j * F j =
    ∑ j ∈ range (r + 1), r.choose j * F j + ∑ j ∈ range (r + 1), r.choose j * F (j + 1) := by
  rw [sum_range_succ', sum_range_succ' (fun j => r.choose j * F j) r]
  simp only [Nat.choose_succ_succ', add_mul, sum_add_distrib, Nat.choose_zero_right]
  rw [sum_range_succ (fun j => r.choose (j + 1) * F (j + 1)) r, Nat.choose_succ_self]
  ring

theorem loss_full_threshold (n a r k : ℕ) : (Shape.full r).loss (threshold (n + r) (a + r) k) =
    ∑ j ∈ range (r + 1), r.choose j * Shape.leaf.loss (threshold n a (k - j)) := by
  induction r generalizing k with
  | zero => simp [Shape.full]
  | succ r ih =>
    rw [pascal_sum]
    have h1 := ih k
    have h2 := ih (k - 1)
    change (Shape.full r).loss (sec false (threshold (n + r + 1) (a + r + 1) k)) +
      (Shape.full r).loss (sec true (threshold (n + r + 1) (a + r + 1) k)) = _
    rw [sec_threshold, sec_threshold]
    simp only [Bool.toNat_false, Bool.toNat_true, Nat.sub_zero]
    rw [h1, h2]
    congr 1
    refine sum_congr rfl fun j _ => ?_
    rw [Nat.sub_sub, add_comm 1 j]

theorem upCount_eq_sum (s k : ℕ) : upCount s k = ∑ i ∈ (range (s + 1)).filter fun i => k ≤ i, s.choose i := by
  obtain ⟨e, he⟩ : ∃ e, s + 1 ≤ k + e := ⟨s + 1, by omega⟩
  induction e generalizing k with
  | zero =>
    rw [upCount_of_lt (by omega), filter_eq_empty_iff.2 fun i hi => by have := mem_range.1 hi; omega, sum_empty]
  | succ e ih =>
    rw [← upCount_succ_add s k, ih (k + 1) (by omega)]
    rcases Nat.lt_or_ge s k with h | h
    · rw [Nat.choose_eq_zero_of_lt h, filter_eq_empty_iff.2 fun i hi => by have := mem_range.1 hi; omega,
        filter_eq_empty_iff.2 fun i hi => by have := mem_range.1 hi; omega]
      simp
    · have : (range (s + 1)).filter (fun i => k ≤ i) = insert k ((range (s + 1)).filter fun i => k + 1 ≤ i) := by
        ext i; simp only [mem_filter, mem_range, mem_insert]; omega
      rw [this, sum_insert (by simp), add_comm]

theorem restProb_eq (s a j : ℕ) : restProb s a j = (upCount s ((a + 1) / 2 - j) : ℝ) / 2 ^ s := by
  rw [restProb, upCount_eq_sum]
  push_cast
  congr 2
  exact filter_congr fun i _ => by omega

theorem leaf_loss_div {n s : ℕ} (h1 : s ≤ n) (h2 : n ≤ s + 1) (k : ℕ) :
    (Shape.leaf.loss (threshold n s k) : ℝ) / 2 ^ n =
      min ((upCount s k : ℝ) / 2 ^ s) (1 - (upCount s k : ℝ) / 2 ^ s) := by
  have h3 : (cnt (threshold n s k) : ℝ) / 2 ^ n = (upCount s k : ℝ) / 2 ^ s := by
    rcases Nat.eq_or_lt_of_le h1 with rfl | h
    · rw [cnt_threshold]
    · obtain rfl : n = s + 1 := by omega
      rw [← ext_threshold le_rfl, cnt_ext, cnt_threshold, pow_succ]; push_cast; field_simp
  rw [← h3]
  simp only [Shape.loss]
  rw [Nat.cast_min, Nat.cast_sub (cnt_le _), ← min_div_div_right (by positivity), sub_div]
  push_cast
  rw [div_self (by positivity)]

/-- **The worst error at a given depth.** Let `d ≥ 1` and let `C` be one of the two classes. For the depth `d` the worst
error is zero. For `0 ≤ r < d` let `s` be the largest odd integer at most `d - r`, which means that `s` is odd and
`r + s ≤ d ≤ r + s + 1`, and put `a = r + s`. Then the largest `D_r(f)` for `f` in `C` is `D_r(V_a)`, and it equals
`2^(-r) * ∑_{j=0}^r binom(r, j) * min(p_j, 1 - p_j)` with `p_j = P(Z ≥ ⌈a/2⌉ - j)` for a binomial `Z` with `s` trials of
success probability `1/2`. -/
theorem worst_depth_error {d : ℕ} (hd : 1 ≤ d) {C : Set ((Fin d → Bool) → Bool)} (hC : IsTargetClass C) :
    worstDepthErr C d = 0 ∧
    ∀ r s : ℕ, Odd s → r + s ≤ d → d ≤ r + s + 1 →
      worstDepthErr C r = depthErr r (vote d (r + s)) ∧
      depthErr r (vote d (r + s)) =
        (∑ j ∈ Finset.range (r + 1), (r.choose j : ℝ) *
          min (restProb s (r + s) j) (1 - restProb s (r + s) j)) / 2 ^ r := by
  refine ⟨?_, fun r s hs h1 h2 => ⟨?_, ?_⟩⟩
  · obtain ⟨⟨f, hf, h⟩, -⟩ := worstDepthErr_isGreatest hC.nonempty d
    obtain ⟨σ, c, hσ⟩ := hC.admissible hf
    rw [← h, depthErr_eq_loss hσ le_rfl, Shape.loss_full]; simp
  · obtain ⟨⟨f, hf, h⟩, h3⟩ := worstDepthErr_isGreatest hC.nonempty r
    refine le_antisymm ?_ (h3 ⟨_, threshold_mem hC _ _, rfl⟩)
    obtain ⟨σ, c, hσ⟩ := hC.admissible hf
    rw [← h, depthErr_eq_loss hσ (by omega), vote, depthErr_eq_loss (isAdmissible_threshold d _ _) (by omega)]
    simp only [recode_one]
    gcongr
    exact loss_full_le_worst hs h1 h2 hσ
  · rw [vote, depthErr_eq_loss (isAdmissible_threshold d _ _) (by omega)]
    simp only [recode_one]
    obtain ⟨n, rfl⟩ : ∃ n, d = n + r := ⟨d - r, by omega⟩
    have h3 := loss_full_threshold n s r ((r + s + 1) / 2)
    rw [add_comm s r] at h3
    rw [h3]
    push_cast
    rw [pow_add, ← div_div, sum_div]
    congr 1
    refine sum_congr rfl fun j _ => ?_
    rw [mul_div_assoc, leaf_loss_div (by omega) (by omega), restProb_eq]

end VoteTrees
