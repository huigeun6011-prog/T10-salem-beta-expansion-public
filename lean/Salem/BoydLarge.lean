import Mathlib
import Salem.Defs
import Salem.Parry
import Salem.Quartic

/-!
# Boyd's theorem, case (iv) (paper section 3.1, Theorem 13 (정리 13))

Case (iv): `a + 2 ≤ b ≤ 2a - 3`.  Write `u = 2a - b - 2` (so `1 ≤ u`). The paper's
`k ≥ 2` with `b_{k-1} < b ≤ b_k`, `b_k = (2a-2) - (a-3)/k`, is the integer condition
`(k-1) u < a - 3 ≤ k u` (clear denominators: `b ≤ b_k ↔ a-3 ≤ k(2a-2-b)`).
Digits (`c : ℕ → ℤ`, 1-indexed; period `p = 2k+2`, pre-period `1`):
`c_1 = a-2`; for `2 ≤ i ≤ k+1`: `c_i = g(i) = (i-1) u + [i=k] - [i=2] - (a-3)[i=k+1]`
(for `k ≥ 3` this is the paper's `2a-b-3`, `(i-1)(2a-b-2)`, `(k-1)(2a-b-2)+1`,
`(2k-1)a-kb-(2k-3)`; for `k = 2` it is `2a-b-2`, `3a-2b-1`); for `k+2 ≤ i ≤ 2k+1`:
`c_i = c_{2k+3-i}`; `c_{2k+2} = c_{2k+3} = a-3`; and `c_{n+p} = c_n` for `n ≥ 2`.
-/

namespace Salem

open Finset

private theorem bl_if_pos {P : Prop} [Decidable P] (h : P) {α : Sort*} {x y : α} :
    (if P then x else y) = x := by simp [h]

private theorem bl_if_neg {P : Prop} [Decidable P] (h : ¬P) {α : Sort*} {x y : α} :
    (if P then x else y) = y := by simp [h]

/-! ### A generic periodic series lemma -/

section periodic

/-- If `c` is `p`-periodic from index `2` on and the first `p+1` terms sum to
`1 − t^p + c_1 t^{p+1}`, then `∑_{n ≥ 1} c_n t^n = 1` (for `0 < t < 1`). -/
lemma bl_hasSum_periodic {c : ℕ → ℕ} {t : ℝ} {p : ℕ} (ht0 : 0 < t) (ht1 : t < 1) (hp : 0 < p)
    (hper : ∀ n, 2 ≤ n → c (n + p) = c n)
    (hid : ∑ j ∈ range (p + 1), (c (j + 1) : ℝ) * t ^ (j + 1) = 1 - t ^ p + c 1 * t ^ (p + 1)) :
    HasSum (fun k : ℕ => (c (k + 1) : ℝ) * t ^ (k + 1)) 1 := by
  set f : ℕ → ℝ := fun k => (c (k + 1) : ℝ) * t ^ (k + 1) with hf
  have hnn : ∀ k, 0 ≤ f k := fun k => by positivity
  have hper' : ∀ m n, 2 ≤ n → c (n + m * p) = c n := by
    intro m
    induction m with
    | zero => intro n _; simp
    | succ m ih =>
      intro n hn
      rw [show n + (m + 1) * p = (n + m * p) + p by ring, hper _ (by omega), ih n hn]
  have hF1 : ∀ m : ℕ, ∑ j ∈ range (1 + m * p), f j = 1 - (1 - c 1 * t) * t ^ (m * p) := by
    intro m
    induction m with
    | zero => simp [hf]
    | succ m ih =>
      have hsplit : ∑ j ∈ range (1 + (m + 1) * p), f j
          = ∑ j ∈ range (1 + m * p), f j + ∑ i ∈ range p, f (1 + m * p + i) := by
        rw [show 1 + (m + 1) * p = (1 + m * p) + p by ring, sum_range_add]
      have hblock : ∑ i ∈ range p, f (1 + m * p + i) = t ^ (m * p) * (∑ i ∈ range p, f (1 + i)) := by
        rw [mul_sum]
        refine sum_congr rfl fun i _ => ?_
        simp only [hf]
        rw [show 1 + m * p + i + 1 = (i + 2) + m * p by ring, hper' m (i + 2) (by omega),
          show 1 + i + 1 = i + 2 by ring, pow_add]
        ring
      have hp1 : ∑ i ∈ range p, f (1 + i) = (1 - c 1 * t) * (1 - t ^ p) := by
        have h1 : ∑ j ∈ range (1 + p), f j = ∑ j ∈ range 1, f j + ∑ i ∈ range p, f (1 + i) :=
          sum_range_add f 1 p
        rw [add_comm 1 p] at h1
        have h2 : ∑ j ∈ range 1, f j = c 1 * t := by simp [hf]
        have h3 : ∑ j ∈ range (p + 1), f j = 1 - t ^ p + c 1 * t ^ (p + 1) := hid
        linear_combination (-1 : ℝ) * h1 + h3 - h2
      rw [hsplit, hblock, hp1, ih]
      rw [show (m + 1) * p = m * p + p by ring, pow_add]
      ring
  -- `e = 1 - c 1 * t ≥ 0`, from monotonicity of partial sums
  have hmono : Monotone (fun n => ∑ j ∈ range n, f j) := fun m n h =>
    sum_le_sum_of_subset_of_nonneg (range_mono h) fun i _ _ => hnn i
  have he : 0 ≤ 1 - (c 1 : ℝ) * t := by
    have h01 := hmono (show 1 + 0 * p ≤ 1 + 1 * p by omega)
    simp only [hF1] at h01
    have htp : t ^ (0 * p) = 1 := by simp
    have htp' : t ^ (1 * p) < 1 := by rw [one_mul]; exact pow_lt_one₀ ht0.le ht1 (by omega)
    rw [htp] at h01
    by_contra hneg
    have hneg := lt_of_not_ge hneg
    nlinarith
  have hbound : ∀ n, ∑ j ∈ range n, f j ≤ 1 := by
    intro n
    have h1 := hmono (show n ≤ 1 + n * p by nlinarith [Nat.zero_le (n * p), show 1 ≤ p from hp] )
    simp only [hF1] at h1
    have : 0 ≤ (1 - (c 1 : ℝ) * t) * t ^ (n * p) := by positivity
    linarith
  have hsum : Summable f := summable_of_sum_range_le hnn hbound
  have hlim := hsum.hasSum.tendsto_sum_nat
  have hsub : Filter.Tendsto (fun m : ℕ => 1 + m * p) Filter.atTop Filter.atTop := by
    refine Filter.tendsto_atTop_mono (fun m => ?_) Filter.tendsto_id
    show m ≤ 1 + m * p
    nlinarith [Nat.zero_le (m * p), show 1 ≤ p from hp]
  have h2 := hlim.comp hsub
  have h3 : Filter.Tendsto (fun m : ℕ => 1 - (1 - (c 1 : ℝ) * t) * t ^ (m * p)) Filter.atTop (nhds 1) := by
    have hg : Filter.Tendsto (fun m : ℕ => (t ^ p) ^ m) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (pow_lt_one₀ ht0.le ht1 (by omega))
    have := (hg.const_mul (1 - (c 1 : ℝ) * t)).const_sub 1
    simpa [← pow_mul, mul_comm p] using this
  have h4 : Filter.Tendsto (fun m : ℕ => ∑ j ∈ range (1 + m * p), f j) Filter.atTop (nhds 1) := by
    simpa only [hF1] using h3
  have := tendsto_nhds_unique h2 h4
  rw [← this]
  exact hsum.hasSum

end periodic

/-! ### The digit sequence -/

/-- `g(i)` for `2 ≤ i ≤ k+1`, with `u = 2a-b-2`. -/
def blG (a u : ℤ) (k i : ℕ) : ℤ :=
  ((i : ℤ) - 1) * u + (if i = k then 1 else 0) - (if i = 2 then 1 else 0)
    - (if i = k + 1 then a - 3 else 0)

/-- One period block `c_2, …, c_{2k+3}` (position `n ∈ [2, 2k+3]`). -/
def blBlock (a u : ℤ) (k n : ℕ) : ℤ :=
  if n ≤ k + 1 then blG a u k n else if n ≤ 2 * k + 1 then blG a u k (2 * k + 3 - n) else a - 3

/-- The full digit sequence `c_n` (1-indexed): `c_1 = a-2`, then the block repeated forever. -/
def blSeq (a u : ℤ) (k n : ℕ) : ℤ :=
  if n ≤ 1 then a - 2 else blBlock a u k (2 + (n - 2) % (2 * k + 2))

/-- The digits as natural numbers (`u = 2a-b-2`). -/
def blDigit (a b : ℤ) (k n : ℕ) : ℕ := (blSeq a (2 * a - b - 2) k n).toNat

/-! ### Closed forms of the arithmetic-progression sums -/

section algebra

lemma bl_sumA (t : ℝ) (n : ℕ) :
    (1 - t) ^ 2 * ∑ m ∈ range n, ((m : ℝ) + 1) * t ^ m
      = 1 - ((n : ℝ) + 1) * t ^ n + n * t ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, mul_add, ih]; push_cast; ring

lemma bl_sumB (t : ℝ) (n : ℕ) :
    (1 - t) ^ 2 * ∑ m ∈ range n, ((n : ℝ) - m) * t ^ m
      = n - ((n : ℝ) + 1) * t + t ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : ∑ m ∈ range (n + 1), (((n + 1 : ℕ) : ℝ) - m) * t ^ m
        = ((n : ℝ) + 1) + t * ∑ m ∈ range n, ((n : ℝ) - m) * t ^ m := by
      rw [sum_range_succ', mul_sum, add_comm]
      congr 1
      · simp
      · refine sum_congr rfl fun m _ => ?_
        push_cast; ring
    rw [h, mul_add, ← mul_assoc, mul_comm ((1 - t) ^ 2) t, mul_assoc, ih]
    push_cast; ring

end algebra

/-! ### Values of the sequence on the three blocks -/

section values

variable (a u : ℤ) {k : ℕ}

lemma bl_seq_one : blSeq a u k 1 = a - 2 := by simp [blSeq]

lemma bl_seq_A (hk : 2 ≤ k) {m : ℕ} (hm : m < k) :
    blSeq a u k (m + 2) = ((m : ℤ) + 1) * u + (if m = k - 2 then 1 else 0)
      - (if m = 0 then 1 else 0) - (if m = k - 1 then a - 3 else 0) := by
  have h1 : (m + 2 - 2) % (2 * k + 2) = m := by
    rw [Nat.add_sub_cancel]; exact Nat.mod_eq_of_lt (by omega)
  have h2 : ¬ (m + 2 ≤ 1) := by omega
  rw [blSeq, bl_if_neg h2, h1, blBlock, bl_if_pos (by omega), blG]
  have e1 : (2 + m = k) ↔ (m = k - 2) := by omega
  have e2 : (2 + m = 2) ↔ (m = 0) := by omega
  have e3 : (2 + m = k + 1) ↔ (m = k - 1) := by omega
  simp only [e1, e2, e3]
  push_cast; ring

lemma bl_seq_B (hk : 2 ≤ k) {m : ℕ} (hm : m < k) :
    blSeq a u k (k + m + 2) = ((k : ℤ) - m) * u + (if m = 1 then 1 else 0)
      - (if m = k - 1 then 1 else 0) - (if m = 0 then a - 3 else 0) := by
  have h1 : (k + m + 2 - 2) % (2 * k + 2) = k + m := by
    rw [Nat.add_sub_cancel]; exact Nat.mod_eq_of_lt (by omega)
  have h2 : ¬ (k + m + 2 ≤ 1) := by omega
  rw [blSeq, bl_if_neg h2, h1, blBlock, bl_if_neg (by omega), bl_if_pos (by omega), blG]
  have e0 : 2 * k + 3 - (2 + (k + m)) = k + 1 - m := by omega
  rw [e0]
  have e1 : (k + 1 - m = k) ↔ (m = 1) := by omega
  have e2 : (k + 1 - m = 2) ↔ (m = k - 1) := by omega
  have e3 : (k + 1 - m = k + 1) ↔ (m = 0) := by omega
  simp only [e1, e2, e3]
  have : ((k + 1 - m : ℕ) : ℤ) = (k : ℤ) + 1 - m := by omega
  rw [this]; ring

lemma bl_seq_C1 (hk : 2 ≤ k) : blSeq a u k (2 * k + 2) = a - 3 := by
  have h1 : (2 * k + 2 - 2) % (2 * k + 2) = 2 * k := by
    rw [Nat.add_sub_cancel]; exact Nat.mod_eq_of_lt (by omega)
  rw [blSeq, bl_if_neg (by omega), h1, blBlock, bl_if_neg (by omega), bl_if_neg (by omega)]

lemma bl_seq_C2 (hk : 2 ≤ k) : blSeq a u k (2 * k + 3) = a - 3 := by
  have h1 : (2 * k + 3 - 2) % (2 * k + 2) = 2 * k + 1 := by
    rw [show 2 * k + 3 - 2 = 2 * k + 1 by omega]; exact Nat.mod_eq_of_lt (by omega)
  rw [blSeq, bl_if_neg (by omega), h1, blBlock, bl_if_neg (by omega), bl_if_neg (by omega)]

end values

/-! ### Bounds on the digits (steps (C) and (D)) -/

section bounds

variable {a u : ℤ} {k : ℕ}

/-- Standing hypotheses of case (iv), in integer form: `u = 2a-b-2 ≥ 1`, `k ≥ 2`,
`(k-1) u < a-3 ≤ k u` (i.e. `b_{k-1} < b ≤ b_k`). -/
lemma bl_basic (hu : 1 ≤ u) (hk : 2 ≤ k) (hk1 : ((k : ℤ) - 1) * u < a - 3) :
    5 ≤ a ∧ u < a - 3 := by
  have h1 : (0 : ℤ) ≤ ((k : ℤ) - 2) * u := mul_nonneg (by omega) (by omega)
  have h2 : (1 : ℤ) ≤ ((k : ℤ) - 1) * u := by nlinarith
  constructor <;> nlinarith

lemma bl_G_bound (hu : 1 ≤ u) (hk : 2 ≤ k) (hk1 : ((k : ℤ) - 1) * u < a - 3)
    (hk0 : a - 3 ≤ (k : ℤ) * u) {i : ℕ} (hi2 : 2 ≤ i) (hik : i ≤ k + 1) :
    0 ≤ blG a u k i ∧ blG a u k i ≤ a - 3 ∧ (blG a u k i = a - 3 → i = k ∧ 3 ≤ k) := by
  obtain ⟨ha, hua⟩ := bl_basic hu hk hk1
  have e : ((k : ℤ) - 1) * u = (k : ℤ) * u - u := by ring
  have h2 : (0 : ℤ) ≤ ((k : ℤ) - 2) * u := mul_nonneg (by omega) (by omega)
  have e2 : ((k : ℤ) - 2) * u = (k : ℤ) * u - 2 * u := by ring
  unfold blG
  by_cases hik' : i = k
  · subst hik'
    by_cases h2' : i = 2
    · subst h2'
      simp only [ite_true, bl_if_neg (show ¬ (2 = 2 + 1) by omega)]
      refine ⟨by push_cast; linarith, by push_cast; linarith, fun h => ?_⟩
      exfalso; push_cast at h; linarith
    · have hi3 : 3 ≤ i := by omega
      simp only [ite_true, bl_if_neg h2', bl_if_neg (show ¬ (i = i + 1) by omega)]
      refine ⟨by nlinarith, by linarith, fun _ => ⟨trivial, hi3⟩⟩
  · by_cases h2' : i = 2
    · subst h2'
      simp only [ite_true, bl_if_neg hik', bl_if_neg (show ¬ (2 = k + 1) by omega)]
      refine ⟨by push_cast; linarith, by push_cast; linarith, fun h => ?_⟩
      exfalso; push_cast at h; linarith
    · by_cases h3 : i = k + 1
      · subst h3
        simp only [ite_true, bl_if_neg hik', bl_if_neg h2']
        push_cast
        refine ⟨by linarith, by linarith, fun h => ?_⟩
        exfalso; linarith
      · have hi : i ≤ k - 1 := by omega
        simp only [bl_if_neg hik', bl_if_neg h2', bl_if_neg h3]
        have h4 : ((i : ℤ) - 1) * u ≤ ((k : ℤ) - 2) * u :=
          mul_le_mul_of_nonneg_right (by omega) (by omega)
        have h5 : (0 : ℤ) ≤ ((i : ℤ) - 1) * u := mul_nonneg (by omega) (by omega)
        refine ⟨by linarith, by linarith, fun h => ?_⟩
        exfalso; linarith

lemma bl_block_bound (hu : 1 ≤ u) (hk : 2 ≤ k) (hk1 : ((k : ℤ) - 1) * u < a - 3)
    (hk0 : a - 3 ≤ (k : ℤ) * u) {n : ℕ} (h2 : 2 ≤ n) (h3 : n ≤ 2 * k + 3) :
    0 ≤ blBlock a u k n ∧ blBlock a u k n ≤ a - 3 ∧
      (blBlock a u k n = a - 3 → (3 ≤ k ∧ (n = k ∨ n = k + 3)) ∨ n = 2 * k + 2 ∨ n = 2 * k + 3) := by
  obtain ⟨ha, _⟩ := bl_basic hu hk hk1
  unfold blBlock
  by_cases h : n ≤ k + 1
  · rw [bl_if_pos h]
    obtain ⟨b1, b2, b3⟩ := bl_G_bound hu hk hk1 hk0 h2 h
    exact ⟨b1, b2, fun e => Or.inl ⟨(b3 e).2, Or.inl (b3 e).1⟩⟩
  · by_cases h' : n ≤ 2 * k + 1
    · rw [bl_if_neg h, bl_if_pos h']
      obtain ⟨b1, b2, b3⟩ := bl_G_bound hu hk hk1 hk0 (i := 2 * k + 3 - n) (by omega) (by omega)
      exact ⟨b1, b2, fun e => Or.inl ⟨(b3 e).2, Or.inr (by have := (b3 e).1; omega)⟩⟩
    · rw [bl_if_neg h, bl_if_neg h']
      exact ⟨by linarith, le_refl _, fun _ => Or.inr (by omega)⟩

lemma bl_seq_idx (hn : 2 ≤ n) : blSeq a u k n = blBlock a u k (2 + (n - 2) % (2 * k + 2)) := by
  rw [blSeq, bl_if_neg (by omega)]

lemma bl_seq_periodic (hn : 2 ≤ n) : blSeq a u k (n + (2 * k + 2)) = blSeq a u k n := by
  rw [bl_seq_idx (by omega), bl_seq_idx hn,
    show n + (2 * k + 2) - 2 = (n - 2) + (2 * k + 2) by omega, Nat.add_mod_right]

lemma bl_seq_bound (hu : 1 ≤ u) (hk : 2 ≤ k) (hk1 : ((k : ℤ) - 1) * u < a - 3)
    (hk0 : a - 3 ≤ (k : ℤ) * u) {n : ℕ} (hn : 2 ≤ n) :
    0 ≤ blSeq a u k n ∧ blSeq a u k n ≤ a - 3 := by
  rw [bl_seq_idx hn]
  have := Nat.mod_lt (n - 2) (show 0 < 2 * k + 2 by omega)
  obtain ⟨b1, b2, _⟩ := bl_block_bound hu hk hk1 hk0 (n := 2 + (n - 2) % (2 * k + 2)) (by omega) (by omega)
  exact ⟨b1, b2⟩

lemma bl_seq_nonneg (hu : 1 ≤ u) (hk : 2 ≤ k) (hk1 : ((k : ℤ) - 1) * u < a - 3)
    (hk0 : a - 3 ≤ (k : ℤ) * u) (n : ℕ) : 0 ≤ blSeq a u k n := by
  by_cases hn : 2 ≤ n
  · exact (bl_seq_bound hu hk hk1 hk0 hn).1
  · obtain ⟨ha, _⟩ := bl_basic hu hk hk1
    rw [blSeq, bl_if_pos (by omega)]; omega

/-- Two consecutive digits equal to `a-3` occur only at `c_{2k+2}, c_{2k+3}` (mod the period). -/
lemma bl_seq_pair (hu : 1 ≤ u) (hk : 2 ≤ k) (hk1 : ((k : ℤ) - 1) * u < a - 3)
    (hk0 : a - 3 ≤ (k : ℤ) * u) {n : ℕ} (hn : 2 ≤ n)
    (h1 : blSeq a u k n = a - 3) (h2 : blSeq a u k (n + 1) = a - 3) :
    (n - 2) % (2 * k + 2) = 2 * k := by
  have hj := Nat.mod_lt (n - 2) (show 0 < 2 * k + 2 by omega)
  set j := (n - 2) % (2 * k + 2) with hjdef
  have hn1 : (n + 1 - 2) % (2 * k + 2) = if j + 1 = 2 * k + 2 then 0 else j + 1 := by
    rw [show n + 1 - 2 = (n - 2) + 1 by omega, Nat.add_mod, ← hjdef,
      Nat.mod_eq_of_lt (show 1 < 2 * k + 2 by omega)]
    split_ifs with h
    · rw [h, Nat.mod_self]
    · exact Nat.mod_eq_of_lt (by omega)
  rw [bl_seq_idx hn, ← hjdef] at h1
  rw [bl_seq_idx (by omega), hn1] at h2
  obtain ⟨_, _, c1⟩ := bl_block_bound hu hk hk1 hk0 (n := 2 + j) (by omega) (by omega)
  have c1 := c1 h1
  by_cases hj1 : j + 1 = 2 * k + 2
  · rw [bl_if_pos hj1] at h2
    obtain ⟨_, _, c2⟩ := bl_block_bound hu hk hk1 hk0 (n := 2 + 0) (by omega) (by omega)
    have := c2 h2
    omega
  · rw [bl_if_neg hj1] at h2
    obtain ⟨_, _, c2⟩ := bl_block_bound hu hk hk1 hk0 (n := 2 + (j + 1)) (by omega) (by omega)
    have := c2 h2
    omega

end bounds

/-! ### The sum over one period and the polynomial identity (A) -/

section identity

variable (a u : ℤ) {k : ℕ}

/-- Sum of the first block `c_2 … c_{k+1}` (positions `m+2`, `m < k`). -/
lemma bl_blockA (hk : 2 ≤ k) (t : ℝ) :
    ∑ m ∈ range k, ((blSeq a u k (m + 2) : ℤ) : ℝ) * t ^ (m + 2)
      = (u : ℝ) * t ^ 2 * ∑ m ∈ range k, ((m : ℝ) + 1) * t ^ m + t ^ k - t ^ 2
        - ((a : ℝ) - 3) * t ^ (k + 1) := by
  have h : ∀ m ∈ range k, ((blSeq a u k (m + 2) : ℤ) : ℝ) * t ^ (m + 2)
      = (u : ℝ) * t ^ 2 * (((m : ℝ) + 1) * t ^ m) + (if m = k - 2 then t ^ (m + 2) else 0)
        - (if m = 0 then t ^ (m + 2) else 0)
        - (if m = k - 1 then ((a : ℝ) - 3) * t ^ (m + 2) else 0) := by
    intro m hm
    rw [bl_seq_A a u hk (mem_range.1 hm)]
    push_cast
    split_ifs <;> ring
  rw [sum_congr rfl h, sum_sub_distrib, sum_sub_distrib, sum_add_distrib, ← mul_sum,
    sum_ite_eq', sum_ite_eq', sum_ite_eq']
  simp only [mem_range]
  rw [bl_if_pos (by omega), bl_if_pos (by omega), bl_if_pos (by omega)]
  rw [show k - 2 + 2 = k by omega, show k - 1 + 2 = k + 1 by omega]

/-- Sum of the mirrored block `c_{k+2} … c_{2k+1}` (positions `k+m+2`, `m < k`). -/
lemma bl_blockB (hk : 2 ≤ k) (t : ℝ) :
    ∑ m ∈ range k, ((blSeq a u k (k + m + 2) : ℤ) : ℝ) * t ^ (k + m + 2)
      = (u : ℝ) * t ^ (k + 2) * ∑ m ∈ range k, ((k : ℝ) - m) * t ^ m + t ^ (k + 3)
        - t ^ (2 * k + 1) - ((a : ℝ) - 3) * t ^ (k + 2) := by
  have h : ∀ m ∈ range k, ((blSeq a u k (k + m + 2) : ℤ) : ℝ) * t ^ (k + m + 2)
      = (u : ℝ) * t ^ (k + 2) * (((k : ℝ) - m) * t ^ m)
        + (if m = 1 then t ^ (k + m + 2) else 0)
        - (if m = k - 1 then t ^ (k + m + 2) else 0)
        - (if m = 0 then ((a : ℝ) - 3) * t ^ (k + m + 2) else 0) := by
    intro m hm
    rw [bl_seq_B a u hk (mem_range.1 hm)]
    push_cast
    split_ifs <;> subst_vars <;> ring_nf
  rw [sum_congr rfl h, sum_sub_distrib, sum_sub_distrib, sum_add_distrib, ← mul_sum,
    sum_ite_eq', sum_ite_eq', sum_ite_eq']
  simp only [mem_range]
  rw [bl_if_pos (by omega), bl_if_pos (by omega), bl_if_pos (by omega)]
  rw [show k + 1 + 2 = k + 3 by omega, show k + (k - 1) + 2 = 2 * k + 1 by omega]

/-- The sum of one full period plus the first digit. -/
lemma bl_S (hk : 2 ≤ k) (t : ℝ) :
    ∑ j ∈ range (2 * k + 3), ((blSeq a u k (j + 1) : ℤ) : ℝ) * t ^ (j + 1)
      = ((a : ℝ) - 2) * t
        + ((u : ℝ) * t ^ 2 * ∑ m ∈ range k, ((m : ℝ) + 1) * t ^ m + t ^ k - t ^ 2
          - ((a : ℝ) - 3) * t ^ (k + 1))
        + ((u : ℝ) * t ^ (k + 2) * ∑ m ∈ range k, ((k : ℝ) - m) * t ^ m + t ^ (k + 3)
          - t ^ (2 * k + 1) - ((a : ℝ) - 3) * t ^ (k + 2))
        + ((a : ℝ) - 3) * t ^ (2 * k + 2) + ((a : ℝ) - 3) * t ^ (2 * k + 3) := by
  set F : ℕ → ℝ := fun j => ((blSeq a u k (j + 1) : ℤ) : ℝ) * t ^ (j + 1) with hF
  have hs : ∑ j ∈ range (2 * k + 3), F j
      = F 0 + ∑ m ∈ range k, F (1 + m) + ∑ m ∈ range k, F (1 + k + m) + F (2 * k + 1)
        + F (2 * k + 2) := by
    rw [show 2 * k + 3 = (1 + k + k) + 1 + 1 by ring, sum_range_succ, sum_range_succ,
      sum_range_add, sum_range_add, sum_range_one]
    rw [show 1 + k + k = 2 * k + 1 by ring]
  have h1 : ∑ m ∈ range k, F (1 + m) = ∑ m ∈ range k, ((blSeq a u k (m + 2) : ℤ) : ℝ) * t ^ (m + 2) := by
    refine sum_congr rfl fun m _ => ?_
    simp only [hF, show 1 + m + 1 = m + 2 by omega]
  have h2 : ∑ m ∈ range k, F (1 + k + m)
      = ∑ m ∈ range k, ((blSeq a u k (k + m + 2) : ℤ) : ℝ) * t ^ (k + m + 2) := by
    refine sum_congr rfl fun m _ => ?_
    simp only [hF, show 1 + k + m + 1 = k + m + 2 by omega]
  have h0 : F 0 = ((a : ℝ) - 2) * t := by simp [hF, bl_seq_one]
  have h3 : F (2 * k + 1) = ((a : ℝ) - 3) * t ^ (2 * k + 2) := by
    simp only [hF]; rw [bl_seq_C1 a u hk]; push_cast; ring
  have h4 : F (2 * k + 2) = ((a : ℝ) - 3) * t ^ (2 * k + 3) := by
    simp only [hF]; rw [show 2 * k + 2 + 1 = 2 * k + 3 by omega, bl_seq_C2 a u hk]; push_cast; ring
  rw [hs, h0, h1, h2, h3, h4, bl_blockA a u hk, bl_blockB a u hk]

/-- Paper Theorem 13 (정리 13), case (iv), step (A) in the variable `t = β⁻¹`:
`(1-t)² (∑_{n ≤ 2k+3} c_n t^n − 1 + t^{p} − c_1 t^{p+1}) = −P*(t) (1−t^k)(1−t^{k+1})`, where
`P*(t) = t⁴ − a t³ + b t² − a t + 1` and `p = 2k+2`. (This is `P_{p+1} − P_1 = P Q` of the paper,
multiplied out and reversed, with `Q = (x^k−1)(x^{k+1}−1)/(x−1)²`.) -/
lemma bl_identity (b : ℤ) (hk : 2 ≤ k) (t : ℝ) :
    (1 - t) ^ 2 * (∑ j ∈ range (2 * k + 3), ((blSeq a (2 * a - b - 2) k (j + 1) : ℤ) : ℝ) * t ^ (j + 1)
        - 1 + t ^ (2 * k + 2) - ((a : ℝ) - 2) * t ^ (2 * k + 3))
      = -(t ^ 4 - a * t ^ 3 + b * t ^ 2 - a * t + 1) * (1 - t ^ k) * (1 - t ^ (k + 1)) := by
  rw [bl_S a _ hk t]
  have hA := bl_sumA t k
  have hB := bl_sumB t k
  push_cast
  linear_combination (((2 * a - b - 2 : ℝ)) * t ^ 2) * hA + (((2 * a - b - 2 : ℝ)) * t ^ (k + 2)) * hB

end identity

/-! ### Orbit periodicity from digit periodicity -/

section orbit

lemma bl_digit_shift (β x : ℝ) (n k : ℕ) :
    digit β (orbit β x n) (k + 1) = digit β x (n + k + 1) := by
  unfold digit
  rw [Nat.add_sub_cancel, show n + k + 1 - 1 = k + n by omega]
  unfold orbit
  rw [Function.iterate_add_apply]

/-- If the digits of `1` are `p`-periodic from index `2` on, the orbit of `1` is `p`-periodic
from index `1` on (`x_{n+p} = x_n` for `n ≥ 1`). -/
lemma bl_orbit_periodic {β : ℝ} (hβ : 1 < β) {p : ℕ}
    (hper : ∀ n, 2 ≤ n → digit β 1 (n + p) = digit β 1 n) {n : ℕ} (hn : 1 ≤ n) :
    orbit β 1 (n + p) = orbit β 1 n := by
  have hx : ∀ m, 1 ≤ m → 0 ≤ orbit β 1 m ∧ orbit β 1 m < 1 := by
    intro m hm
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    rw [orbit_succ]; exact ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  have h1 := hasSum_digits hβ (hx n hn).1 (hx n hn).2
  have h2 := hasSum_digits hβ (hx (n + p) (by omega)).1 (hx (n + p) (by omega)).2
  simp only [bl_digit_shift] at h1 h2
  refine h2.unique ?_
  convert h1 using 2 with j
  rw [show n + p + j + 1 = (n + j + 1) + p by ring, hper _ (by omega)]

end orbit

/-! ### The main theorem -/

section main

variable {a b : ℤ} {k : ℕ}

private lemma bl_cast {a b : ℤ} {k : ℕ} (hu : 1 ≤ 2 * a - b - 2) (hk : 2 ≤ k)
    (hk1 : ((k : ℤ) - 1) * (2 * a - b - 2) < a - 3) (hk0 : a - 3 ≤ (k : ℤ) * (2 * a - b - 2))
    (n : ℕ) : ((blDigit a b k n : ℕ) : ℤ) = blSeq a (2 * a - b - 2) k n :=
  Int.toNat_of_nonneg (bl_seq_nonneg hu hk hk1 hk0 n)

lemma bl_digit_periodic {n : ℕ} (hn : 2 ≤ n) :
    blDigit a b k (n + (2 * k + 2)) = blDigit a b k n := by
  simp only [blDigit, bl_seq_periodic hn]

/-- Paper Theorem 13 (정리 13), case (iv), the digits in the two ranges: `a + 2 ≤ b ≤ 2a - 3`,
`k ≥ 2` with `b_{k-1} < b ≤ b_k` (integer form `(k-1)(2a-b-2) < a-3 ≤ k(2a-b-2)`). The base `β > 1`
only has to be a zero of `x⁴ − a x³ + b x² − a x + 1`. -/
theorem boydLarge_digits {β : ℝ} (hβ : 1 < β)
    (hroot : β ^ 4 - a * β ^ 3 + b * β ^ 2 - a * β + 1 = 0)
    (_hb1 : a + 2 ≤ b) (hb2 : b ≤ 2 * a - 3) (hk : 2 ≤ k)
    (hk1 : ((k : ℤ) - 1) * (2 * a - b - 2) < a - 3) (hk0 : a - 3 ≤ (k : ℤ) * (2 * a - b - 2)) :
    ∀ n, 1 ≤ n → digit β 1 n = blDigit a b k n := by
  have hu : 1 ≤ 2 * a - b - 2 := by omega
  obtain ⟨ha, hua⟩ := bl_basic hu hk hk1
  have hcast := bl_cast hu hk hk1 hk0
  have hβ0 : 0 < β := by linarith
  set t := β⁻¹ with ht
  have ht0 : 0 < t := by positivity
  have ht1 : t < 1 := inv_lt_one_of_one_lt₀ hβ
  have hPt : t ^ 4 - a * t ^ 3 + b * t ^ 2 - a * t + 1 = 0 := by
    have : t ^ 4 - a * t ^ 3 + b * t ^ 2 - a * t + 1
        = (β ^ 4 - a * β ^ 3 + b * β ^ 2 - a * β + 1) / β ^ 4 := by
      rw [ht]; field_simp; ring
    rw [this, hroot, zero_div]
  have hc1 : blDigit a b k 1 = (a - 2).toNat := by simp [blDigit, bl_seq_one]
  have hle : ∀ n, 1 ≤ n → blDigit a b k n ≤ blDigit a b k 1 := by
    intro n hn
    rcases Nat.eq_or_lt_of_le hn with h | h
    · rw [← h]
    · have := (bl_seq_bound hu hk hk1 hk0 (a := a) (show 2 ≤ n by omega)).2
      have h1 := hcast n
      have h2 := hcast 1
      rw [bl_seq_one] at h2
      omega
  have hpos : 0 < blDigit a b k 1 := by
    have h2 := hcast 1
    rw [bl_seq_one] at h2
    omega
  have hper : ∀ n, 2 ≤ n → blDigit a b k (n + (2 * k + 2)) = blDigit a b k n :=
    fun n hn => bl_digit_periodic hn
  have hsum : HasSum (fun j : ℕ => (blDigit a b k (j + 1) : ℝ) * t ^ (j + 1)) 1 := by
    refine bl_hasSum_periodic ht0 ht1 (by omega) hper ?_
    have hcR : ∀ n, ((blDigit a b k n : ℕ) : ℝ) = ((blSeq a (2 * a - b - 2) k n : ℤ) : ℝ) := by
      intro n; rw [← hcast n]; simp
    have hid := bl_identity a b hk t
    rw [hPt] at hid
    have hne : (1 - t) ^ 2 ≠ 0 := pow_ne_zero _ (by linarith)
    have hD : ∑ j ∈ range (2 * k + 3), ((blSeq a (2 * a - b - 2) k (j + 1) : ℤ) : ℝ) * t ^ (j + 1)
        - 1 + t ^ (2 * k + 2) - ((a : ℝ) - 2) * t ^ (2 * k + 3) = 0 := by
      have : (1 - t) ^ 2 * (∑ j ∈ range (2 * k + 3), ((blSeq a (2 * a - b - 2) k (j + 1) : ℤ) : ℝ) * t ^ (j + 1)
        - 1 + t ^ (2 * k + 2) - ((a : ℝ) - 2) * t ^ (2 * k + 3)) = 0 := by rw [hid]; ring
      exact (mul_eq_zero.1 this).resolve_left hne
    simp only [hcR, bl_seq_one]
    rw [show 2 * k + 2 + 1 = 2 * k + 3 from rfl]
    push_cast
    linarith
  have hlex : ∀ n, 2 ≤ n →
      toLex (fun j => blDigit a b k (n + j)) < toLex (fun j => blDigit a b k (1 + j)) := by
    intro n hn
    refine ⟨0, fun j hj => absurd hj (Nat.not_lt_zero _), ?_⟩
    have := (bl_seq_bound hu hk hk1 hk0 (a := a) hn).2
    have h1 := hcast n
    have h2 := hcast 1
    rw [bl_seq_one] at h2
    show blDigit a b k n < blDigit a b k 1
    omega
  exact (parry_criterion hpos hle hβ hsum).2 hlex

/-- Paper Theorem 13 (정리 13), case (iv): the greedy expansion of `1` for a degree-4 Salem number
`β` with `minpoly ℚ β = x⁴ − a x³ + b x² − a x + 1`, `a + 2 ≤ b ≤ 2a − 3`, is
`c = (c_1 : c_2, …, c_{p+1})` with `p = 2k + 2`, where `k ≥ 2` is the index with
`b_{k-1} < b ≤ b_k` (integer form `(k-1)(2a-b-2) < a-3 ≤ k(2a-b-2)`, see `blDigit` for the digits):
(1) `digit β 1 n = c_n` for all `n ≥ 1`; (2) pre-period `1`, period `p`:
`orbit β 1 (n + p) = orbit β 1 n` for `n ≥ 1`; (3) the digit sequence (from index `2` on) has no
smaller period `q < p`. -/
theorem boydLarge {β : ℝ} (hS : IsSalem β) (hP : minpoly ℚ β = quartic a b)
    (hb1 : a + 2 ≤ b) (hb2 : b ≤ 2 * a - 3) (hk : 2 ≤ k)
    (hk1 : ((k : ℤ) - 1) * (2 * a - b - 2) < a - 3) (hk0 : a - 3 ≤ (k : ℤ) * (2 * a - b - 2)) :
    (∀ n, 1 ≤ n → digit β 1 n = blDigit a b k n) ∧
    (∀ n, 1 ≤ n → orbit β 1 (n + (2 * k + 2)) = orbit β 1 n) ∧
    (∀ q, 0 < q → q < 2 * k + 2 → ¬ ∀ n, 2 ≤ n → digit β 1 (n + q) = digit β 1 n) := by
  have hβ := hS.1
  have hroot : β ^ 4 - a * β ^ 3 + b * β ^ 2 - a * β + 1 = 0 := by
    have := salem_root hP
    rwa [aeval_quartic] at this
  have hd := boydLarge_digits hβ hroot hb1 hb2 hk hk1 hk0
  have hu : 1 ≤ 2 * a - b - 2 := by omega
  have hcast := bl_cast hu hk hk1 hk0
  have hper : ∀ n, 2 ≤ n → digit β 1 (n + (2 * k + 2)) = digit β 1 n := by
    intro n hn
    rw [hd _ (by omega), hd _ (by omega)]
    exact bl_digit_periodic hn
  refine ⟨hd, fun n hn => bl_orbit_periodic hβ hper hn, ?_⟩
  intro q hq0 hq1 hq
  set N := 4 * k + 4 - q with hN
  have e1 := hq N (by omega)
  have e2 := hq (N + 1) (by omega)
  rw [hd _ (by omega), hd _ (by omega)] at e1 e2
  rw [show N + q = (2 * k + 2) + (2 * k + 2) by omega, bl_digit_periodic (by omega)] at e1
  rw [show N + 1 + q = (2 * k + 3) + (2 * k + 2) by omega, bl_digit_periodic (by omega)] at e2
  have f1 : blSeq a (2 * a - b - 2) k N = a - 3 := by
    rw [← hcast, ← e1, hcast, bl_seq_C1 _ _ hk]
  have f2 : blSeq a (2 * a - b - 2) k (N + 1) = a - 3 := by
    rw [← hcast, ← e2, hcast, bl_seq_C2 _ _ hk]
  have key := bl_seq_pair hu hk hk1 hk0 (n := N) (by omega) f1 f2
  by_cases hq2 : q ≤ 2 * k
  · rw [hN, show 4 * k + 4 - q - 2 = (2 * k - q) + (2 * k + 2) by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)] at key
    omega
  · rw [hN, Nat.mod_eq_of_lt (by omega)] at key
    omega

/-- Existence of the paper's index `k`: for `1 ≤ u = 2a-b-2 < a-3` (i.e. `a+2 ≤ b ≤ 2a-3`) there is
`k ≥ 2` with `(k-1) u < a-3 ≤ k u`. -/
lemma boydLarge_exists_k (hb1 : a + 2 ≤ b) (hb2 : b ≤ 2 * a - 3) :
    ∃ k : ℕ, 2 ≤ k ∧ ((k : ℤ) - 1) * (2 * a - b - 2) < a - 3 ∧
      a - 3 ≤ (k : ℤ) * (2 * a - b - 2) := by
  have hu : 1 ≤ 2 * a - b - 2 := by omega
  have hex : ∃ m : ℕ, a - 3 ≤ (m : ℤ) * (2 * a - b - 2) :=
    ⟨(a - 3).toNat, by
      have := Int.self_le_toNat (a - 3)
      nlinarith⟩
  classical
  refine ⟨Nat.find hex, ?_, ?_, Nat.find_spec hex⟩
  · by_contra h
    have h1 := Nat.find_spec hex
    have : Nat.find hex = 0 ∨ Nat.find hex = 1 := by omega
    rcases this with h0 | h0 <;> rw [h0] at h1 <;> push_cast at h1 <;> omega
  · have h2 : Nat.find hex ≠ 0 := by
      intro h0
      have h1 := Nat.find_spec hex
      rw [h0] at h1; push_cast at h1; omega
    have := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
    have this := lt_of_not_ge this
    have e : (((Nat.find hex - 1 : ℕ)) : ℤ) = (Nat.find hex : ℤ) - 1 := by omega
    rw [e] at this
    exact this

/-- The paper's condition `b_{k-1} < b ≤ b_k`, `b_k = (2a-2) - (a-3)/k`, in integer form. -/
lemma boydLarge_cond_iff (hk : 2 ≤ k) :
    (((2 * a - 2 : ℚ) - (a - 3) / ((k : ℚ) - 1) < b) ∧ ((b : ℚ) ≤ (2 * a - 2) - (a - 3) / k)) ↔
      (((k : ℤ) - 1) * (2 * a - b - 2) < a - 3 ∧ a - 3 ≤ (k : ℤ) * (2 * a - b - 2)) := by
  have hk1 : (0 : ℚ) < (k : ℚ) - 1 := by
    have : (2 : ℚ) ≤ k := by exact_mod_cast hk
    linarith
  have hk0 : (0 : ℚ) < k := by linarith
  have h1 : ((2 * a - 2 : ℚ) - (a - 3) / ((k : ℚ) - 1) < b) ↔ ((2 * a - 2 - b : ℚ) < (a - 3) / ((k : ℚ) - 1)) := by
    constructor <;> intro h <;> linarith
  have h2 : ((b : ℚ) ≤ (2 * a - 2) - (a - 3) / k) ↔ ((a - 3 : ℚ) / k ≤ 2 * a - 2 - b) := by
    constructor <;> intro h <;> linarith
  rw [h1, h2, lt_div_iff₀ hk1, div_le_iff₀ hk0]
  constructor
  · rintro ⟨h, h'⟩
    refine ⟨?_, ?_⟩
    · have : (((k : ℤ) - 1) * (2 * a - b - 2) : ℚ) < (a - 3 : ℤ) := by push_cast; linarith
      exact_mod_cast this
    · have : ((a - 3 : ℤ) : ℚ) ≤ ((k : ℤ) * (2 * a - b - 2) : ℤ) := by push_cast; linarith
      exact_mod_cast this
  · rintro ⟨h, h'⟩
    have h3 : (((k : ℤ) - 1) * (2 * a - b - 2) : ℤ) < ((a - 3 : ℤ) : ℚ) := by exact_mod_cast h
    have h4 : ((a - 3 : ℤ) : ℚ) ≤ (((k : ℤ) * (2 * a - b - 2) : ℤ) : ℚ) := by exact_mod_cast h'
    push_cast at h3 h4
    constructor <;> linarith

end main

end Salem
