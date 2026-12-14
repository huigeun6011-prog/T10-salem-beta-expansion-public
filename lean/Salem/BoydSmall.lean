import Mathlib
import Salem.Defs
import Salem.Numbers
import Salem.Parry
import Salem.Quartic

/-!
# Boyd's theorem, cases (i), (ii), (iii) (paper section 3.1, Theorem 13 / 정리 13)

Generic part: a digit list `W = [c_1, c_2, …, c_{p+1}]` (as integers) defines the sequence
`bsSeq W : ℕ → ℕ` with `c 1 = c_1` and `c n = c_{2 + (n-2) mod p}` for `n ≥ 2`
(pre-period 1, period `p = W.length - 1`). `bs_generic` combines the Parry criterion with the
polynomial identity (A), the bound (C) and the lexicographic condition (D).
-/

namespace Salem

open Finset Polynomial

/-- The sequence `c_1 : c_2, …, c_{p+1}` (pre-period 1, period `p = W.length - 1`), 1-indexed. -/
def bsSeq (W : List ℤ) (n : ℕ) : ℕ :=
  (if n = 1 then W.getD 0 0 else W.getD (1 + (n - 2) % (W.length - 1)) 0).toNat

lemma bsSeq_one (W : List ℤ) : bsSeq W 1 = (W.getD 0 0).toNat := by simp [bsSeq]

lemma bsSeq_add_two (W : List ℤ) {j : ℕ} (hj : j < W.length - 1) :
    bsSeq W (j + 2) = (W.getD (1 + j) 0).toNat := by
  simp [bsSeq, Nat.mod_eq_of_lt hj]

lemma bsSeq_per (W : List ℤ) {n : ℕ} (hn : 2 ≤ n) :
    bsSeq W (n + (W.length - 1)) = bsSeq W n := by
  have : n + (W.length - 1) ≠ 1 := by omega
  have h2 : n ≠ 1 := by omega
  simp only [bsSeq, this, h2, ite_false]
  congr 3
  rw [show n + (W.length - 1) - 2 = (n - 2) + (W.length - 1) by omega, Nat.add_mod_right]

/-- Reduction of `n ≥ 2` modulo the period. -/
lemma bsSeq_mod (W : List ℤ) {n : ℕ} (hn : 2 ≤ n) :
    bsSeq W n = bsSeq W (2 + (n - 2) % (W.length - 1)) := by
  have h2 : n ≠ 1 := by omega
  simp only [bsSeq, h2, ite_false, show 2 + (n - 2) % (W.length - 1) ≠ 1 by omega]
  congr 3
  simp

/-- Sum of the periodic series from the polynomial identity (A). -/
lemma bs_hasSum {c : ℕ → ℕ} {β : ℝ} {p : ℕ} (hβ : 1 < β) (hp : 0 < p)
    (hper : ∀ n, 2 ≤ n → c (n + p) = c n) (hle : ∀ n, 1 ≤ n → c n ≤ c 1)
    (hid : (1 - (c 1 : ℝ) * β⁻¹) * (1 - (β⁻¹) ^ p)
      = ∑ j ∈ range p, (c (j + 2) : ℝ) * (β⁻¹) ^ (j + 2)) :
    HasSum (fun k : ℕ => (c (k + 1) : ℝ) * (β⁻¹) ^ (k + 1)) 1 := by
  set r : ℝ := β⁻¹ with hr
  have hr0 : 0 < r := by positivity
  have hr1 : r < 1 := inv_lt_one_of_one_lt₀ hβ
  have hbound : ∀ k : ℕ, (c (k + 1) : ℝ) * r ^ (k + 1) ≤ (c 1 : ℝ) * r ^ (k + 1) := fun k => by
    gcongr; exact_mod_cast hle (k + 1) (by omega)
  have hf : Summable (fun k : ℕ => (c (k + 1) : ℝ) * r ^ (k + 1)) := by
    refine Summable.of_nonneg_of_le (fun k => by positivity) hbound ?_
    have := (summable_geometric_of_lt_one hr0.le hr1).mul_left ((c 1 : ℝ) * r)
    refine this.congr fun k => ?_
    simp only [pow_succ]; ring
  have hg : Summable (fun k : ℕ => (c (k + 2) : ℝ) * r ^ (k + 2)) :=
    (summable_nat_add_iff 1).2 hf
  set G := ∑' k : ℕ, (c (k + 2) : ℝ) * r ^ (k + 2) with hG
  have hshift : ∑ i ∈ range p, (c (i + 2) : ℝ) * r ^ (i + 2)
      + ∑' i : ℕ, (c (i + p + 2) : ℝ) * r ^ (i + p + 2) = G := hg.sum_add_tsum_nat_add p
  have hper' : ∀ i : ℕ, (c (i + p + 2) : ℝ) * r ^ (i + p + 2)
      = r ^ p * ((c (i + 2) : ℝ) * r ^ (i + 2)) := by
    intro i
    have := hper (i + 2) (by omega)
    rw [show i + p + 2 = i + 2 + p by ring, this]
    ring
  simp_rw [hper'] at hshift
  rw [tsum_mul_left, ← hG] at hshift
  have hGeq : G * (1 - r ^ p) = ∑ j ∈ range p, (c (j + 2) : ℝ) * r ^ (j + 2) := by
    linear_combination (-1 : ℝ) * hshift
  have hrp : 1 - r ^ p ≠ 0 := by
    have : r ^ p < 1 := pow_lt_one₀ hr0.le hr1 hp.ne'
    linarith
  have hG1 : 1 - (c 1 : ℝ) * r = G := by
    apply mul_right_cancel₀ hrp
    rw [hGeq]; exact hid
  have := hf.hasSum
  rw [hf.tsum_eq_zero_add] at this
  have h0 : (c (0 + 1) : ℝ) * r ^ (0 + 1) = (c 1 : ℝ) * r := by simp
  have h1 : ∑' k : ℕ, (c (k + 1 + 1) : ℝ) * r ^ (k + 1 + 1) = G := rfl
  rw [h0, h1] at this
  convert this using 1
  linarith

lemma bs_cast {x : ℤ} (h : 0 ≤ x) : ((x.toNat : ℕ) : ℝ) = (x : ℝ) := by
  rw [← Int.cast_natCast, Int.toNat_of_nonneg h]

/-- One greedy shift: the digits of `x_n` are the digits of `x` from `n+1` on. -/
lemma digit_orbit_shift (β x : ℝ) (n k : ℕ) :
    digit β (orbit β x n) (k + 1) = digit β x (n + k + 1) := by
  unfold digit
  rw [show n + k + 1 - 1 = k + n by omega, Nat.add_sub_cancel]
  unfold orbit
  rw [Function.iterate_add_apply]

lemma bs_lex_of_lt {f g : ℕ → ℕ} {i : ℕ} (h : ∀ j < i, f j = g j) (h2 : f i < g i) :
    toLex f < toLex g := ⟨i, h, h2⟩

/-- Generic Boyd step: if the digit list `W` satisfies the polynomial identity (A), the bounds
(C) and the lexicographic condition (D), it is the greedy expansion of `1` in base `β`, and the
orbit of `1` is periodic with period `p = W.length - 1` from index `1` on. -/
theorem bs_generic {β : ℝ} {W : List ℤ} (hβ : 1 < β) (hp : 0 < W.length - 1)
    (hnn : ∀ i, 0 ≤ W.getD i 0) (hpos : 0 < W.getD 0 0)
    (hle : ∀ i, W.getD i 0 ≤ W.getD 0 0)
    (hid : (1 - (W.getD 0 0 : ℝ) * β⁻¹) * (1 - (β⁻¹) ^ (W.length - 1))
      = ∑ j ∈ range (W.length - 1), (W.getD (1 + j) 0 : ℝ) * (β⁻¹) ^ (j + 2))
    (hlex : ∀ n, 2 ≤ n → n < 2 + (W.length - 1) →
      toLex (fun k => bsSeq W (n + k)) < toLex (fun k => bsSeq W (1 + k))) :
    (∀ n, 1 ≤ n → digit β 1 n = bsSeq W n) ∧
    (∀ n, 1 ≤ n → orbit β 1 (n + (W.length - 1)) = orbit β 1 n) := by
  have hle' : ∀ n, 1 ≤ n → bsSeq W n ≤ bsSeq W 1 := by
    intro n hn
    rw [bsSeq_one]
    unfold bsSeq
    split_ifs
    · exact le_rfl
    · exact Int.toNat_le_toNat (hle _)
  have hc1 : ((bsSeq W 1 : ℕ) : ℝ) = (W.getD 0 0 : ℝ) := by
    rw [bsSeq_one, bs_cast (hnn 0)]
  have hsum := bs_hasSum (c := bsSeq W) (p := W.length - 1) hβ hp
    (fun n hn => bsSeq_per W hn) hle' (by
      rw [hc1, hid]
      refine sum_congr rfl fun j hj => ?_
      rw [bsSeq_add_two W (mem_range.1 hj), bs_cast (hnn _)])
  have hlex' : ∀ n, 2 ≤ n →
      toLex (fun k => bsSeq W (n + k)) < toLex (fun k => bsSeq W (1 + k)) := by
    intro n hn
    have hpm : (n - 2) % (W.length - 1) < W.length - 1 := Nat.mod_lt _ hp
    have := hlex (2 + (n - 2) % (W.length - 1)) (by omega) (by omega)
    convert this using 3 with k
    rw [bsSeq_mod W (n := n + k) (by omega), bsSeq_mod W (n := 2 + (n - 2) % (W.length - 1) + k) (by omega)]
    have e1 : n + k - 2 = (n - 2) + k := by omega
    have e2 : 2 + (n - 2) % (W.length - 1) + k - 2 = (n - 2) % (W.length - 1) + k := by omega
    rw [e1, e2, Nat.mod_add_mod]
  have hd := (parry_criterion (c := bsSeq W) (by rw [bsSeq_one]; omega) hle' hβ hsum).2 hlex'
  refine ⟨hd, fun n hn => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hs : ∀ m' : ℕ, HasSum (fun k : ℕ => (bsSeq W (m' + 1 + k + 1) : ℝ) * (β⁻¹) ^ (k + 1))
      (orbit β 1 (m' + 1)) := by
    intro m'
    have h := hasSum_digits hβ (orbit_nonneg β 1 (m' + 1) zero_le_one)
      (by rw [orbit_succ]; exact Int.fract_lt_one _)
    have hfun : (fun k : ℕ => (digit β (orbit β 1 (m' + 1)) (k + 1) : ℝ) * (β⁻¹) ^ (k + 1))
        = fun k : ℕ => (bsSeq W (m' + 1 + k + 1) : ℝ) * (β⁻¹) ^ (k + 1) := by
      funext k
      rw [digit_orbit_shift, hd _ (by omega)]
    rw [hfun] at h
    exact h
  have h1 := hs (m + (W.length - 1))
  have hfun : (fun k : ℕ => (bsSeq W (m + (W.length - 1) + 1 + k + 1) : ℝ) * (β⁻¹) ^ (k + 1))
      = fun k : ℕ => (bsSeq W (m + 1 + k + 1) : ℝ) * (β⁻¹) ^ (k + 1) := by
    funext k
    rw [show m + (W.length - 1) + 1 + k + 1 = (m + 1 + k + 1) + (W.length - 1) by omega,
      bsSeq_per W (by omega)]
  rw [hfun] at h1
  rw [show m + 1 + (W.length - 1) = m + (W.length - 1) + 1 by omega]
  exact h1.unique (hs m)

/-- Strict case of (D): if every `c_i` (`i ≥ 2`) is below `c_1`, the lexicographic condition holds. -/
lemma bs_lex_strict {W : List ℤ} (hpos : 0 < W.getD 0 0)
    (h : ∀ i, 1 ≤ i → i ≤ W.length - 1 → W.getD i 0 < W.getD 0 0) :
    ∀ n, 2 ≤ n → n < 2 + (W.length - 1) →
      toLex (fun k => bsSeq W (n + k)) < toLex (fun k => bsSeq W (1 + k)) := by
  intro n hn hn2
  refine bs_lex_of_lt (i := 0) (fun j hj => by omega) ?_
  have e : (n - 2) % (W.length - 1) = n - 2 := Nat.mod_eq_of_lt (by omega)
  have h1 : bsSeq W (n + 0) = (W.getD (n - 1) 0).toNat := by
    simp only [bsSeq, add_zero, show n ≠ 1 by omega, ite_false, e]
    congr 2; omega
  rw [h1, show 1 + 0 = 1 from rfl, bsSeq_one]
  exact (Int.toNat_lt_toNat hpos).2 (h _ (by omega) (by omega))

/-- `P(1/β) = 0` from `P(β) = 0`. -/
lemma bs_P_inv {a b : ℤ} {β : ℝ} (hβ : 1 < β) (hP : minpoly ℚ β = quartic a b) :
    (β⁻¹) ^ 4 - (a : ℝ) * (β⁻¹) ^ 3 + (b : ℝ) * (β⁻¹) ^ 2 - (a : ℝ) * β⁻¹ + 1 = 0 := by
  have h := salem_root hP
  rw [aeval_quartic] at h
  have h0 : β ≠ 0 := by positivity
  field_simp
  linear_combination h

/-! ### Case (ii): `-a ≤ b ≤ 0`, `b ≠ -a+1`, `p = 3` -/

/-- The digit list `[a, -b, a-1, a-1]` of case (ii). -/
def bsW2 (a b : ℤ) : List ℤ := [a, -b, a - 1, a - 1]

lemma bs_noper {β : ℝ} {W : List ℤ} {q : ℕ}
    (hd : ∀ n, 1 ≤ n → digit β 1 n = bsSeq W n)
    (h : ∃ n, 2 ≤ n ∧ bsSeq W (n + q) ≠ bsSeq W n) :
    ¬ ∀ n, 2 ≤ n → digit β 1 (n + q) = digit β 1 n := by
  intro hper
  obtain ⟨n, hn, hne⟩ := h
  apply hne
  rw [← hd _ (by omega), ← hd _ (by omega)]
  exact hper n hn

/-- Paper Theorem 13 (정리 13), case (ii): for `-a ≤ b ≤ 0`, `b ≠ -a+1`, the expansion of `1` is
`(a : -b, a-1, a-1)`, with pre-period 1 and exact period 3. -/
theorem boyd_case_ii {a b : ℤ} {β : ℝ} (hS : IsSalem β) (hP : minpoly ℚ β = quartic a b)
    (h1 : -a ≤ b) (h2 : b ≤ 0) (h3 : b ≠ -a + 1) :
    (∀ n, 1 ≤ n → digit β 1 n = bsSeq (bsW2 a b) n) ∧
    (∀ n, 1 ≤ n → orbit β 1 (n + 3) = orbit β 1 n) ∧
    (∀ q, 0 < q → q < 3 → ¬ ∀ n, 2 ≤ n → digit β 1 (n + q) = digit β 1 n) := by
  obtain ⟨c1, c2, c3, c4, c5⟩ := quartic_conditions hS hP
  have hβ := hS.1
  have hr := bs_P_inv hβ hP
  have ha : 1 ≤ a := by omega
  have key := bs_generic (W := bsW2 a b) hβ (by simp [bsW2])
    (by intro i; rcases i with _ | _ | _ | _ | i <;> simp [bsW2] <;> omega)
    (by simp [bsW2]; omega)
    (by intro i; rcases i with _ | _ | _ | _ | i <;> simp [bsW2] <;> omega)
    (by simp [bsW2, Finset.sum_range_succ]; linear_combination hr)
    (by
      by_cases hb : b = -a
      · subst hb
        intro n hn hn2
        simp [bsW2] at hn2
        interval_cases n
        · refine bs_lex_of_lt (i := 1) (fun j hj => ?_) ?_
          · interval_cases j; simp [bsSeq, bsW2]
          · simp [bsSeq, bsW2]; omega
        all_goals
          refine bs_lex_of_lt (i := 0) (fun j hj => by omega) ?_
          simp [bsSeq, bsW2]; omega
      · exact bs_lex_strict (by simp [bsW2]; omega) (by
          intro i hi1 hi2
          simp [bsW2] at hi2
          rcases i with _ | _ | _ | _ | i <;> simp [bsW2] <;> omega))
  refine ⟨key.1, fun n hn => by simpa [bsW2] using key.2 n hn, ?_⟩
  intro q hq hq3
  interval_cases q
  · exact bs_noper key.1 ⟨2, le_rfl, by simp [bsSeq, bsW2]; omega⟩
  · exact bs_noper key.1 ⟨2, le_rfl, by simp [bsSeq, bsW2]; omega⟩

/-! ### Case (iii): `1 ≤ b ≤ a`, `b ≠ 2`, `p = 4` -/

/-- The digit list `[a-1, a-b, a-b, a-2, a-2]` of case (iii). -/
def bsW3 (a b : ℤ) : List ℤ := [a - 1, a - b, a - b, a - 2, a - 2]

/-- Paper Theorem 13 (정리 13), case (iii): for `1 ≤ b ≤ a`, `b ≠ 2`, the expansion of `1` is
`(a-1 : a-b, a-b, a-2, a-2)`, with pre-period 1 and exact period 4. -/
theorem boyd_case_iii {a b : ℤ} {β : ℝ} (hS : IsSalem β) (hP : minpoly ℚ β = quartic a b)
    (h1 : 1 ≤ b) (h2 : b ≤ a) (h3 : b ≠ 2) :
    (∀ n, 1 ≤ n → digit β 1 n = bsSeq (bsW3 a b) n) ∧
    (∀ n, 1 ≤ n → orbit β 1 (n + 4) = orbit β 1 n) ∧
    (∀ q, 0 < q → q < 4 → ¬ ∀ n, 2 ≤ n → digit β 1 (n + q) = digit β 1 n) := by
  obtain ⟨c1, c2, c3, c4, c5⟩ := quartic_conditions hS hP
  have hβ := hS.1
  have hr := bs_P_inv hβ hP
  have ha : 2 ≤ a := by omega
  have key := bs_generic (W := bsW3 a b) hβ (by simp [bsW3])
    (by intro i; rcases i with _ | _ | _ | _ | _ | i <;> simp [bsW3] <;> omega)
    (by simp [bsW3]; omega)
    (by intro i; rcases i with _ | _ | _ | _ | _ | i <;> simp [bsW3] <;> omega)
    (by simp [bsW3, Finset.sum_range_succ]; linear_combination (β⁻¹ + 1) * hr)
    (by
      by_cases hb : b = 1
      · subst hb
        intro n hn hn2
        simp [bsW3] at hn2
        interval_cases n
        · refine bs_lex_of_lt (i := 2) (fun j hj => ?_) ?_
          · interval_cases j <;> simp [bsSeq, bsW3]
          · simp [bsSeq, bsW3]; omega
        · refine bs_lex_of_lt (i := 1) (fun j hj => ?_) ?_
          · interval_cases j; simp [bsSeq, bsW3]
          · simp [bsSeq, bsW3]; omega
        all_goals
          refine bs_lex_of_lt (i := 0) (fun j hj => by omega) ?_
          simp [bsSeq, bsW3]; omega
      · exact bs_lex_strict (by simp [bsW3]; omega) (by
          intro i hi1 hi2
          simp [bsW3] at hi2
          rcases i with _ | _ | _ | _ | _ | i <;> simp [bsW3] <;> omega))
  refine ⟨key.1, fun n hn => by simpa [bsW3] using key.2 n hn, ?_⟩
  intro q hq hq3
  interval_cases q
  · exact bs_noper key.1 ⟨3, by omega, by simp [bsSeq, bsW3]; omega⟩
  · exact bs_noper key.1 ⟨2, le_rfl, by simp [bsSeq, bsW3]; omega⟩
  · exact bs_noper key.1 ⟨2, le_rfl, by simp [bsSeq, bsW3]; omega⟩

/-! ### Case (i-2): `-2a-1 < b ≤ -a-1`, `p = 5` -/

/-- The digit list `[a+1, -b-a-1, 2a+b, -b-a-1, a, a]` of case (i-2). -/
def bsW12 (a b : ℤ) : List ℤ := [a + 1, -b - a - 1, 2 * a + b, -b - a - 1, a, a]

/-- Paper Theorem 13 (정리 13), case (i), second line: for `-2a-1 < b ≤ -a-1` the expansion of `1` is
`(a+1 : -b-a-1, 2a+b, -b-a-1, a, a)`, with pre-period 1 and exact period 5. -/
theorem boyd_case_i_two {a b : ℤ} {β : ℝ} (hS : IsSalem β) (hP : minpoly ℚ β = quartic a b)
    (h1 : -2 * a - 1 < b) (h2 : b ≤ -a - 1) :
    (∀ n, 1 ≤ n → digit β 1 n = bsSeq (bsW12 a b) n) ∧
    (∀ n, 1 ≤ n → orbit β 1 (n + 5) = orbit β 1 n) ∧
    (∀ q, 0 < q → q < 5 → ¬ ∀ n, 2 ≤ n → digit β 1 (n + q) = digit β 1 n) := by
  obtain ⟨c1, c2, c3, c4, c5⟩ := quartic_conditions hS hP
  have hβ := hS.1
  have hr := bs_P_inv hβ hP
  have ha : 1 ≤ a := by omega
  have key := bs_generic (W := bsW12 a b) hβ (by simp [bsW12])
    (by intro i; rcases i with _ | _ | _ | _ | _ | _ | i <;> simp [bsW12] <;> omega)
    (by simp [bsW12]; omega)
    (by intro i; rcases i with _ | _ | _ | _ | _ | _ | i <;> simp [bsW12] <;> omega)
    (by simp [bsW12, Finset.sum_range_succ]; linear_combination (β⁻¹ ^ 2 - β⁻¹ + 1) * hr)
    (bs_lex_strict (by simp [bsW12]; omega) (by
      intro i hi1 hi2
      simp [bsW12] at hi2
      rcases i with _ | _ | _ | _ | _ | _ | i <;> simp [bsW12] <;> omega))
  refine ⟨key.1, fun n hn => by simpa [bsW12] using key.2 n hn, ?_⟩
  intro q hq hq3
  interval_cases q
  · exact bs_noper key.1 ⟨4, by omega, by simp [bsSeq, bsW12]; omega⟩
  · exact bs_noper key.1 ⟨3, by omega, by simp [bsSeq, bsW12]; omega⟩
  · exact bs_noper key.1 ⟨2, le_rfl, by simp [bsSeq, bsW12]; omega⟩
  · exact bs_noper key.1 ⟨2, le_rfl, by simp [bsSeq, bsW12]; omega⟩

/-! ### Case (i-1): `b = -2a-1`, `p = 9` -/

/-- The digit list `[a+1, a-1, a+1, a-1, 0, a-1, a+1, a-1, a, a]` of case (i-1). -/
def bsW11 (a : ℤ) : List ℤ := [a + 1, a - 1, a + 1, a - 1, 0, a - 1, a + 1, a - 1, a, a]

/-- Paper Theorem 13 (정리 13), case (i), first line: for `b = -2a-1` the expansion of `1` is
`(a+1 : a-1, a+1, a-1, 0, a-1, a+1, a-1, a, a)`, with pre-period 1 and exact period 9. -/
theorem boyd_case_i_one {a b : ℤ} {β : ℝ} (hS : IsSalem β) (hP : minpoly ℚ β = quartic a b)
    (hb : b = -2 * a - 1) :
    (∀ n, 1 ≤ n → digit β 1 n = bsSeq (bsW11 a) n) ∧
    (∀ n, 1 ≤ n → orbit β 1 (n + 9) = orbit β 1 n) ∧
    (∀ q, 0 < q → q < 9 → ¬ ∀ n, 2 ≤ n → digit β 1 (n + q) = digit β 1 n) := by
  obtain ⟨c1, c2, c3, c4, c5⟩ := quartic_conditions hS hP
  have hβ := hS.1
  have hr := bs_P_inv hβ hP
  have ha : 1 ≤ a := by omega
  subst hb
  push_cast at hr
  have key := bs_generic (W := bsW11 a) hβ (by simp [bsW11])
    (by intro i; rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | i <;> simp [bsW11] <;> omega)
    (by simp [bsW11]; omega)
    (by intro i; rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | i <;> simp [bsW11] <;> omega)
    (by
      simp [bsW11, Finset.sum_range_succ]
      linear_combination ((β⁻¹) ^ 2 + 1) * ((β⁻¹) ^ 4 - (β⁻¹) ^ 3 + (β⁻¹) ^ 2 - β⁻¹ + 1) * hr)
    (by
      intro n hn hn2
      simp [bsW11] at hn2
      interval_cases n
      · exact bs_lex_of_lt (i := 0) (fun j hj => by omega) (by simp [bsSeq, bsW11]; omega)
      · refine bs_lex_of_lt (i := 2) (fun j hj => ?_) ?_
        · interval_cases j <;> simp [bsSeq, bsW11]
        · simp [bsSeq, bsW11]; omega
      · exact bs_lex_of_lt (i := 0) (fun j hj => by omega) (by simp [bsSeq, bsW11]; omega)
      · exact bs_lex_of_lt (i := 0) (fun j hj => by omega) (by simp [bsSeq, bsW11]; omega)
      · exact bs_lex_of_lt (i := 0) (fun j hj => by omega) (by simp [bsSeq, bsW11]; omega)
      · refine bs_lex_of_lt (i := 2) (fun j hj => ?_) ?_
        · interval_cases j <;> simp [bsSeq, bsW11]
        · simp [bsSeq, bsW11]; omega
      · exact bs_lex_of_lt (i := 0) (fun j hj => by omega) (by simp [bsSeq, bsW11]; omega)
      · exact bs_lex_of_lt (i := 0) (fun j hj => by omega) (by simp [bsSeq, bsW11]; omega)
      · exact bs_lex_of_lt (i := 0) (fun j hj => by omega) (by simp [bsSeq, bsW11]; omega))
  refine ⟨key.1, fun n hn => by simpa [bsW11] using key.2 n hn, ?_⟩
  intro q hq hq3
  interval_cases q
  · exact bs_noper key.1 ⟨2, le_rfl, by simp [bsSeq, bsW11]; omega⟩
  · exact bs_noper key.1 ⟨3, by omega, by simp [bsSeq, bsW11]; omega⟩
  · exact bs_noper key.1 ⟨3, by omega, by simp [bsSeq, bsW11]; omega⟩
  · exact bs_noper key.1 ⟨5, by omega, by simp [bsSeq, bsW11]; omega⟩
  · exact bs_noper key.1 ⟨2, le_rfl, by simp [bsSeq, bsW11]; omega⟩
  · exact bs_noper key.1 ⟨3, by omega, by simp [bsSeq, bsW11]; omega⟩
  · exact bs_noper key.1 ⟨2, le_rfl, by simp [bsSeq, bsW11]; omega⟩
  · exact bs_noper key.1 ⟨2, le_rfl, by simp [bsSeq, bsW11]; omega⟩

/-- The conclusion of Boyd's theorem for a digit list `W` with period `p`: the expansion of `1` is
`bsSeq W` (pre-period 1), the orbit of `1` is periodic with period `p` from index 1 on, and `p` is
the least period of the digit sequence from index 2 on. -/
def BoydExpansion (β : ℝ) (W : List ℤ) (p : ℕ) : Prop :=
  (∀ n, 1 ≤ n → digit β 1 n = bsSeq W n) ∧
  (∀ n, 1 ≤ n → orbit β 1 (n + p) = orbit β 1 n) ∧
  (∀ q, 0 < q → q < p → ¬ ∀ n, 2 ≤ n → digit β 1 (n + q) = digit β 1 n)

/-- Paper Theorem 13 (정리 13), cases (i), (ii), (iii): for a Salem number `β` with
`minpoly ℚ β = x^4 - a x^3 + b x^2 - a x + 1`, the expansion of `1` is `c = (c_1 : c_2, …, c_{p+1})`
(pre-period 1, period `p`) with `c` and `p` as in the paper for each range of `b`.
Case (iv) is `Salem/BoydLarge.lean`. -/
theorem boyd_cases_i_ii_iii {a b : ℤ} {β : ℝ} (hS : IsSalem β) (hP : minpoly ℚ β = quartic a b) :
    (b = -2 * a - 1 → BoydExpansion β (bsW11 a) 9) ∧
    (-2 * a - 1 < b → b ≤ -a - 1 → BoydExpansion β (bsW12 a b) 5) ∧
    (-a ≤ b → b ≤ 0 → b ≠ -a + 1 → BoydExpansion β (bsW2 a b) 3) ∧
    (1 ≤ b → b ≤ a → b ≠ 2 → BoydExpansion β (bsW3 a b) 4) :=
  ⟨fun hb => boyd_case_i_one hS hP hb, fun h1 h2 => boyd_case_i_two hS hP h1 h2,
   fun h1 h2 h3 => boyd_case_ii hS hP h1 h2 h3, fun h1 h2 h3 => boyd_case_iii hS hP h1 h2 h3⟩

end Salem
