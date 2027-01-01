/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import UniformDecisionTreeSizeLawHardest.Thresholds
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Which questions help on a vote

The first part of Section 8 of the written proof. The margin of a prefix is the number of its ones minus the number of
its zeros, plus one if the number of voting bits is even. A question lowers the loss only if the margin is zero, and then
by a central binomial coefficient. `Shape.bal S j q` counts the internal nodes of `S` at depth `j` with margin zero when
the root has the margin `q`. The file also contains targets that ignore their last bit.
-/

@[expose] public section

noncomputable section

namespace VoteTrees

open Finset

variable {n : ℕ}

/-! ## Balanced nodes -/

/-- The number of internal nodes at depth `j` with margin zero, when the root has the margin `q`. The margin falls by one
after the answer `0` and rises by one after the answer `1`. -/
def Shape.bal : Shape → ℕ → ℤ → ℕ
  | .leaf, _, _ => 0
  | .node _ _, 0, q => if q = 0 then 1 else 0
  | .node a b, j + 1, q => a.bal j (q - 1) + b.bal j (q + 1)

/-- The number of prefixes of length `j` with margin zero, when the empty prefix has the margin `q`. -/
def walk : ℕ → ℤ → ℕ
  | 0, q => if q = 0 then 1 else 0
  | j + 1, q => walk j (q - 1) + walk j (q + 1)

theorem Shape.bal_le_walk (S : Shape) (j : ℕ) (q : ℤ) : S.bal j q ≤ walk j q := by
  induction S generalizing j q with
  | leaf => simp [bal]
  | node a b ha hb =>
    cases j with
    | zero => exact le_rfl
    | succ j => exact add_le_add (ha _ _) (hb _ _)

theorem Shape.bal_le_splitsAt (S : Shape) (j : ℕ) (q : ℤ) : S.bal j q ≤ S.splitsAt j := by
  induction S generalizing j q with
  | leaf => simp [bal]
  | node a b ha hb =>
    cases j with
    | zero => simp only [bal, splitsAt]; split_ifs <;> omega
    | succ j => exact add_le_add (ha _ _) (hb _ _)

theorem Shape.bal_full {r j : ℕ} (h : j < r) (q : ℤ) : (full r).bal j q = walk j q := by
  induction r generalizing j q with
  | zero => omega
  | succ r ih =>
    cases j with
    | zero => rfl
    | succ j => simp only [full, bal, walk, ih (by omega : j < r)]

theorem Shape.bal_of_depth_le {S : Shape} {j : ℕ} (h : S.depth ≤ j) (q : ℤ) : S.bal j q = 0 := by
  have h1 := S.bal_le_splitsAt j q
  rw [splitsAt_of_depth_le h] at h1; omega

theorem Shape.Le.bal_le {S T : Shape} (h : S.Le T) (j : ℕ) (q : ℤ) : S.bal j q ≤ T.bal j q := by
  induction S generalizing T j q with
  | leaf => simp [bal]
  | node a b ha hb =>
    cases T with
    | leaf => exact h.elim
    | node c e =>
      cases j with
      | zero => exact le_rfl
      | succ j => exact add_le_add (ha h.1 _ _) (hb h.2 _ _)

theorem Shape.bal_sup (S T : Shape) (j : ℕ) (q : ℤ) :
    (S.sup T).bal j q + (S.inf T).bal j q = S.bal j q + T.bal j q := by
  induction S generalizing T j q with
  | leaf => simp [sup, inf, bal]
  | node a b ha hb =>
    cases T with
    | leaf => simp [sup, inf, bal]
    | node c e =>
      cases j with
      | zero => rfl
      | succ j => have h1 := ha c j (q - 1); have h2 := hb e j (q + 1); simp only [sup, inf, bal]; omega

theorem Shape.bal_mirror (S : Shape) (j : ℕ) (q : ℤ) : S.mirror.bal j q = S.bal j (-q) := by
  induction S generalizing j q with
  | leaf => rfl
  | node a b ha hb =>
    cases j with
    | zero => simp [mirror, bal]
    | succ j =>
      simp only [mirror, bal, ha, hb]
      rw [show -(q - 1) = -q + 1 by ring, show -(q + 1) = -q - 1 by ring, add_comm]

theorem walk_of_lt {j : ℕ} {q : ℤ} (h : (j : ℤ) < |q|) : walk j q = 0 := by
  induction j generalizing q with
  | zero =>
    have : q ≠ 0 := by rintro rfl; simp at h
    simp [walk, this]
  | succ j ih =>
    push_cast at h
    rw [lt_abs] at h
    simp only [walk]
    rw [ih (by rw [lt_abs]; omega), ih (by rw [lt_abs]; omega)]

theorem walk_neg (j : ℕ) (q : ℤ) : walk j (-q) = walk j q := by
  induction j generalizing q with
  | zero => simp [walk]
  | succ j ih =>
    simp only [walk]
    rw [show -q - 1 = -(q + 1) by ring, show -q + 1 = -(q - 1) by ring, ih, ih, add_comm]

theorem walk_eq_choose (j k : ℕ) : walk j (2 * k - j) = j.choose k := by
  induction j generalizing k with
  | zero => cases k <;> simp [walk]; omega
  | succ j ih =>
    simp only [walk]
    cases k with
    | zero =>
      rw [walk_of_lt (by rw [lt_abs]; push_cast; omega)]
      have := ih 0
      rw [show (2 * ((0 : ℕ) : ℤ) - ((j + 1 : ℕ) : ℤ) + 1) = 2 * ((0 : ℕ) : ℤ) - j by push_cast; ring, this]; simp
    | succ k =>
      have h1 := ih k
      have h2 := ih (k + 1)
      push_cast at h1 h2 ⊢
      rw [show (2 * ((k : ℤ) + 1) - (j + 1) - 1) = 2 * k - j by ring,
        show (2 * ((k : ℤ) + 1) - (j + 1) + 1) = 2 * (k + 1) - j by ring, h1, h2, Nat.choose_succ_succ']

theorem walk_odd {j : ℕ} {q : ℤ} (h : ¬ Even (q + j)) : walk j q = 0 := by
  induction j generalizing q with
  | zero =>
    have : q ≠ 0 := by rintro rfl; simp at h
    simp [walk, this]
  | succ j ih =>
    push_cast at h
    simp only [walk]
    rw [ih (by rw [Int.even_iff] at h ⊢; omega), ih (by rw [Int.even_iff] at h ⊢; omega)]

theorem walk_even (i : ℕ) : walk (2 * i) 0 = i.centralBinom := by
  have := walk_eq_choose (2 * i) i
  push_cast at this
  rwa [sub_self] at this

theorem two_mul_walk (i : ℕ) : 2 * walk (2 * i + 1) 1 = (i + 1).centralBinom := by
  rw [← walk_even, show 2 * (i + 1) = 2 * i + 1 + 1 by ring]
  simp only [walk]
  have h1 : walk (2 * i) (0 - 1 - 1) = walk (2 * i) (1 + 1) := by rw [← walk_neg]; norm_num
  have h2 : (0 : ℤ) - 1 + 1 = 1 - 1 := by norm_num
  have h3 : (0 : ℤ) + 1 - 1 = 1 - 1 := by norm_num
  have h4 : (0 : ℤ) + 1 + 1 = 1 + 1 := by norm_num
  rw [h1, h2, h3, h4]; omega

/-! ## The loss on a threshold -/

theorem centralBinom_eq_upCount (h : ℕ) : upCount (2 * h) h = upCount (2 * h) (h + 1) + h.centralBinom :=
  (upCount_succ_add (2 * h) h).symm

/-- One question at a threshold with `k` ones needed among `N + 1` bits. The margin is `N + 2 - 2 k`. -/
theorem leaf_loss_step (N k : ℕ) :
    Shape.leaf.loss (threshold (N + 1) (N + 1) k) = Shape.leaf.loss (threshold N N k) +
      Shape.leaf.loss (threshold N N (k - 1)) + if (N : ℤ) + 2 - 2 * k = 0 then (N / 2).centralBinom else 0 := by
  have hp : 2 ^ (N + 1) = 2 ^ N + 2 ^ N := by ring
  have c1 := cnt_le (threshold N N k)
  have c2 := cnt_le (threshold N N (k - 1))
  have e : upCount (N + 1) k = upCount N k + upCount N (k - 1) := rfl
  simp only [Shape.loss, cnt_threshold] at *
  -- the number of inputs above a threshold is at least half exactly up to the middle
  have half : ∀ j, (2 * j ≤ N + 1 → 2 ^ N ≤ 2 * upCount N j) ∧ (N + 1 ≤ 2 * j → 2 * upCount N j ≤ 2 ^ N) := by
    have anti : ∀ i j, i ≤ j → upCount N j ≤ upCount N i := by
      intro i j hij
      induction hij with
      | refl => exact le_rfl
      | @step m _ ih => exact (Nat.le.intro (upCount_succ_add N m)).trans ih
    intro j
    constructor
    · intro h
      have h1 := upCount_symm (m := N) (k := j) (by omega)
      have h2 := anti j (N + 1 - j) (by omega); omega
    · intro h
      rcases Nat.lt_or_ge (N + 1) j with h3 | h3
      · rw [upCount_of_lt (by omega)]; positivity
      · have h1 := upCount_symm (m := N) (k := j) h3
        have h2 := anti (N + 1 - j) j (by omega); omega
  rcases lt_trichotomy ((N : ℤ) + 2) (2 * k) with h | h | h
  · rw [ite_eq_right (by omega)]
    have h1 := (half k).2 (by omega)
    have h2 := (half (k - 1)).2 (by omega)
    omega
  · rw [ite_eq_left (by omega)]
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    obtain rfl : N = 2 * m := by omega
    have h1 := (half (m + 1)).2 (by omega)
    have h2 := (half m).1 (by omega)
    have h3 := centralBinom_eq_upCount m
    have h4 := upCount_symm (m := 2 * m) (k := m) (by omega)
    rw [show 2 * m + 1 - m = m + 1 by omega] at h4
    rw [Nat.add_sub_cancel] at *
    rw [show 2 * m / 2 = m by omega]
    omega
  · rw [ite_eq_right (by omega)]
    have h1 := (half k).1 (by omega)
    have h2 := (half (k - 1)).1 (by omega)
    omega

/-- The loss of a shape on a threshold: every balanced node at depth `j` saves a central binomial coefficient. -/
theorem loss_threshold (N k : ℕ) (S : Shape) : S.loss (threshold N N k) +
    ∑ j ∈ range N, S.bal j ((N : ℤ) + 1 - 2 * k) * ((N - 1 - j) / 2).centralBinom =
      Shape.leaf.loss (threshold N N k) := by
  induction N generalizing k S with
  | zero => rw [Shape.loss_zero_bits, Shape.loss_zero_bits]; simp
  | succ N ih =>
    cases S with
    | leaf => simp [Shape.bal]
    | node a b =>
      have h1 := ih k a
      have h2 := ih (k - 1) b
      rw [sum_range_succ', leaf_loss_step N k]
      change a.loss (sec false _) + b.loss (sec true _) + _ = _
      simp only [sec_threshold, Bool.toNat_false, Bool.toNat_true, Nat.sub_zero, Shape.bal]
      have e1 : ∀ j ∈ range N, (a.bal j (((N + 1 : ℕ) : ℤ) + 1 - 2 * k - 1) + b.bal j (((N + 1 : ℕ) : ℤ) + 1 - 2 * k + 1)) *
          ((N + 1 - 1 - (j + 1)) / 2).centralBinom =
          a.bal j ((N : ℤ) + 1 - 2 * k) * ((N - 1 - j) / 2).centralBinom +
          b.bal j ((N : ℤ) + 1 - 2 * ((k : ℤ) - 1)) * ((N - 1 - j) / 2).centralBinom := by
        intro j _
        rw [show N + 1 - 1 - (j + 1) = N - 1 - j by omega, add_mul,
          show ((N + 1 : ℕ) : ℤ) + 1 - 2 * k - 1 = (N : ℤ) + 1 - 2 * k by push_cast; ring,
          show ((N + 1 : ℕ) : ℤ) + 1 - 2 * k + 1 = (N : ℤ) + 1 - 2 * ((k : ℤ) - 1) by push_cast; ring]
      rw [sum_congr rfl e1, sum_add_distrib]
      have e2 : (if ((N + 1 : ℕ) : ℤ) + 1 - 2 * k = 0 then 1 else 0) * ((N + 1 - 1) / 2).centralBinom =
          if (N : ℤ) + 2 - 2 * k = 0 then (N / 2).centralBinom else 0 := by
        have : ((N + 1 : ℕ) : ℤ) + 1 - 2 * k = (N : ℤ) + 2 - 2 * k := by push_cast; ring
        rw [this]; split_ifs <;> simp
      rw [e2]
      cases k with
      | zero =>
        -- the threshold is constant
        have z1 : ∀ T : Shape, T.loss (threshold N N 0) = 0 := by
          intro T
          have h3 := T.loss_le_leaf (threshold N N 0)
          simp only [Shape.loss, cnt_threshold, upCount_zero_right] at h3; omega
        have z2 : ∀ j ∈ range N, ∀ T : Shape, ∀ q : ℤ, (N : ℤ) + 1 ≤ q → T.bal j q = 0 := by
          intro j hj T q hq
          have h3 := T.bal_le_walk j q
          rw [walk_of_lt (by rw [lt_abs]; have := mem_range.1 hj; omega)] at h3; omega
        have z3 : ∀ T : Shape, ∀ q : ℤ, (N : ℤ) + 1 ≤ q →
            ∑ j ∈ range N, T.bal j q * ((N - 1 - j) / 2).centralBinom = 0 := by
          intro T q hq
          exact sum_eq_zero fun j hj => by rw [z2 j hj T q hq, zero_mul]
        simp only [Nat.zero_sub, z1]
        rw [z3 a _ (by push_cast; omega), z3 b _ (by push_cast; omega)]
        simp only [zero_add]
      | succ k =>
        push_cast at h1 h2 ⊢
        simp only [add_sub_cancel_right] at h1 h2 ⊢
        omega

/-- The odd vote. -/
theorem loss_vote_odd (m : ℕ) (S : Shape) : S.loss (vote (2 * m + 1) (2 * m + 1)) +
    ∑ i ∈ range (m + 1), S.bal (2 * i) 0 * (m - i).centralBinom = 4 ^ m := by
  have h1 := loss_threshold (2 * m + 1) (m + 1) S
  have e0 : ((2 * m + 1 : ℕ) : ℤ) + 1 - 2 * ((m + 1 : ℕ) : ℤ) = 0 := by push_cast; ring
  rw [e0] at h1
  have e1 : vote (2 * m + 1) (2 * m + 1) = threshold (2 * m + 1) (2 * m + 1) (m + 1) := by
    unfold vote; congr 1; omega
  have e2 : Shape.leaf.loss (threshold (2 * m + 1) (2 * m + 1) (m + 1)) = 4 ^ m := by
    simp only [Shape.loss, cnt_threshold]
    have h2 := upCount_symm (m := 2 * m + 1) (k := m + 1) (by omega)
    rw [show 2 * m + 1 + 1 - (m + 1) = m + 1 by omega, pow_succ, pow_mul] at h2
    rw [pow_succ, pow_mul]; norm_num at h2 ⊢; omega
  have e3 : ∀ m : ℕ, ∀ F : ℕ → ℕ, (∀ i, F (2 * i + 1) = 0) →
      ∑ j ∈ range (2 * m + 1), F j = ∑ i ∈ range (m + 1), F (2 * i) := by
    intro m F hF
    induction m with
    | zero => simp
    | succ m ih => rw [show 2 * (m + 1) + 1 = 2 * m + 1 + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih, hF,
        sum_range_succ (fun i => F (2 * i)) (m + 1)]; rfl
  rw [e1, ← e2, ← h1, e3 m (fun j => S.bal j 0 * ((2 * m + 1 - 1 - j) / 2).centralBinom) fun i => by
    have h3 := S.bal_le_walk (2 * i + 1) 0
    rw [walk_odd (by rw [Int.even_iff]; push_cast; omega)] at h3
    rw [Nat.le_zero.1 h3, zero_mul]]
  congr 1
  refine sum_congr rfl fun i hi => ?_
  have := mem_range.1 hi
  congr 2; omega

/-- The even vote. -/
theorem loss_vote_even (m : ℕ) (S : Shape) : 2 * S.loss (vote (2 * m) (2 * m)) + m.centralBinom +
    2 * ∑ i ∈ range m, S.bal (2 * i + 1) 1 * (m - 1 - i).centralBinom = 4 ^ m := by
  have h1 := loss_threshold (2 * m) m S
  have e0 : ((2 * m : ℕ) : ℤ) + 1 - 2 * (m : ℤ) = 1 := by push_cast; ring
  rw [e0] at h1
  have e1 : vote (2 * m) (2 * m) = threshold (2 * m) (2 * m) m := by unfold vote; congr 1; omega
  have e2 : 2 * Shape.leaf.loss (threshold (2 * m) (2 * m) m) + m.centralBinom = 4 ^ m := by
    simp only [Shape.loss, cnt_threshold]
    have h2 := upCount_symm (m := 2 * m) (k := m) (by omega)
    rw [show 2 * m + 1 - m = m + 1 by omega] at h2
    have h3 := centralBinom_eq_upCount m
    rw [show 4 ^ m = 2 ^ (2 * m) by rw [pow_mul]; norm_num]
    omega
  have e3 : ∀ m : ℕ, ∀ F : ℕ → ℕ, (∀ i, F (2 * i) = 0) →
      ∑ j ∈ range (2 * m), F j = ∑ i ∈ range m, F (2 * i + 1) := by
    intro m F hF
    induction m with
    | zero => simp
    | succ m ih => rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih, hF,
        sum_range_succ (fun i => F (2 * i + 1)) m]; rfl
  rw [e3 m (fun j => S.bal j 1 * ((2 * m - 1 - j) / 2).centralBinom) fun i => by
    have h3 := S.bal_le_walk (2 * i) 1
    rw [walk_odd (by rw [Int.even_iff]; push_cast; omega)] at h3
    rw [Nat.le_zero.1 h3, zero_mul]] at h1
  have e4 : ∑ i ∈ range m, S.bal (2 * i + 1) 1 * ((2 * m - 1 - (2 * i + 1)) / 2).centralBinom =
      ∑ i ∈ range m, S.bal (2 * i + 1) 1 * (m - 1 - i).centralBinom := by
    refine sum_congr rfl fun i hi => ?_
    have := mem_range.1 hi
    congr 2; omega
  rw [e4] at h1
  rw [e1]; omega

/-! ## Targets that ignore their last bit -/

/-- The target `f` with one more bit at the end that it ignores. -/
def ext (f : (Fin n → Bool) → Bool) : (Fin (n + 1) → Bool) → Bool := fun x => f fun i => x i.castSucc

theorem sec_ext (b : Bool) (f : (Fin (n + 1) → Bool) → Bool) : sec b (ext f) = ext (sec b f) := by
  funext y
  simp only [sec, ext]
  congr 1; funext i
  refine Fin.cases rfl (fun i => ?_) i
  rw [cns_succ, ← Fin.succ_castSucc, cns_succ]

theorem cnt_ext (f : (Fin n → Bool) → Bool) : cnt (ext f) = 2 * cnt f := by
  induction n with
  | zero =>
    have h : ∀ x : Fin 0 → Bool, f x = f fun _ => false := fun x => congrArg f (Subsingleton.elim _ _)
    have h1 : ext f = fun _ => f fun _ => false := funext fun x => h _
    have h2 : f = fun _ => f fun _ => false := funext h
    rw [h1, h2]
    cases f fun _ => false <;> simp [cnt]
  | succ n ih => rw [cnt_sec, sec_ext, sec_ext, ih, ih, cnt_sec f]; ring

theorem Shape.loss_ext (S : Shape) (f : (Fin n → Bool) → Bool) : S.loss (ext f) = 2 * S.loss f := by
  induction S generalizing n with
  | leaf =>
    simp only [loss, cnt_ext]
    have := cnt_le f
    have h : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
    omega
  | node a b ha hb =>
    cases n with
    | zero =>
      have h1 := (node a b).loss_le_leaf (ext f)
      have h2 := cnt_ext f
      have h3 := cnt_le f
      rw [loss_zero_bits]
      simp only [loss] at h1 ⊢
      rw [loss_zero_bits, loss_zero_bits]
    | succ n => simp only [loss, sec_ext, ha, hb]; ring

theorem ones_castSucc (x : Fin (n + 1) → Bool) {m : ℕ} (hm : m ≤ n) : ones (fun i => x i.castSucc) m = ones x m := by
  rw [ones_eq_sum, ones_eq_sum, Fin.sum_univ_castSucc]
  simp only [Fin.val_castSucc, Fin.val_last]
  rw [ite_eq_right (by omega)]; simp

theorem ext_threshold {m k : ℕ} (hm : m ≤ n) : ext (threshold n m k) = threshold (n + 1) m k := by
  funext x; simp only [ext, threshold, ones_castSucc x hm]

theorem IsOrderedMonotone.ext {f : (Fin n → Bool) → Bool} (hf : IsOrderedMonotone f) :
    IsOrderedMonotone (ext f) := by
  refine ⟨fun x y h => hf.1 fun i => h _, fun i j hij x => ?_⟩
  simp only [VoteTrees.ext]
  refine Fin.lastCases (fun hij => ?_) (fun j hij => ?_) j hij
  · -- the later bit is ignored
    refine hf.1 fun k => ?_
    have hk : k.castSucc ≠ Fin.last n := (Fin.castSucc_lt_last k).ne
    simp only [Function.update_of_ne hk]
    by_cases h : k.castSucc = i
    · subst h; simp
    · simp [Function.update_of_ne h]
  · obtain ⟨i, rfl⟩ : ∃ i', i = Fin.castSucc i' := ⟨⟨i, by have := j.isLt; have : (i : ℕ) < j := hij; omega⟩, rfl⟩
    have h1 : ∀ a b : Bool, (fun k : Fin n => Function.update (Function.update x i.castSucc a) j.castSucc b k.castSucc) =
        Function.update (Function.update (fun k => x k.castSucc) i a) j b := by
      intro a b; funext k
      by_cases h : k = j
      · subst h; simp
      · have h' : k.castSucc ≠ j.castSucc := fun h2 => h (Fin.castSucc_injective _ h2)
        rw [Function.update_of_ne h', Function.update_of_ne h]
        by_cases h2 : k = i
        · subst h2; simp
        · have h3 : k.castSucc ≠ i.castSucc := fun h4 => h2 (Fin.castSucc_injective _ h4)
          rw [Function.update_of_ne h3, Function.update_of_ne h2]
    rw [h1, h1]
    exact hf.2 i j (by simpa using hij) _

end VoteTrees
