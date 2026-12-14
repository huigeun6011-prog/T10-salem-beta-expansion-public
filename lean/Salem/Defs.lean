import Mathlib

/-!
# Greedy beta-expansion (paper section 2.3, Definition 3)

Indexing: the orbit is `x_0 = x`, `x_{k} = T_β x_{k-1}` (`orbit β x k`), and digits are
1-indexed exactly as in the paper: `d_k = ⌊β x_{k-1}⌋` (`digit β x k`, for `k ≥ 1`; the junk
value `digit β x 0` equals `digit β x 1` because of the truncated subtraction `0 - 1 = 0`).
Digits are natural numbers (`Nat.floor`), which agrees with the integer floor because
`β * x_{k-1} ≥ 0` (`digit_eq_intFloor`).
-/

namespace Salem

open Finset

/-- Paper Definition 3 (greedy beta-transformation): `T_β(x) = β x - ⌊β x⌋`. -/
noncomputable def T (β x : ℝ) : ℝ := Int.fract (β * x)

/-- Paper Definition 3 (orbit): `x_0 = x`, `x_k = T_β(x_{k-1})`. -/
noncomputable def orbit (β x : ℝ) (n : ℕ) : ℝ := (T β)^[n] x

/-- Paper Definition 3 (digits): `d_k = ⌊β x_{k-1}⌋` for `k ≥ 1`. -/
noncomputable def digit (β x : ℝ) (k : ℕ) : ℕ := ⌊β * orbit β x (k - 1)⌋₊

/-- Paper Definition 3 (`Per(β)`): points of `[0,1)` whose greedy expansion is eventually
periodic, i.e. `x_i = x_j` for some `i < j`. -/
def Per (β : ℝ) : Set ℝ := {x | x ∈ Set.Ico (0 : ℝ) 1 ∧ ∃ i j : ℕ, i < j ∧ orbit β x i = orbit β x j}

@[simp] lemma orbit_zero (β x : ℝ) : orbit β x 0 = x := rfl

lemma orbit_succ (β x : ℝ) (n : ℕ) : orbit β x (n + 1) = Int.fract (β * orbit β x n) := by
  simp only [orbit, Function.iterate_succ_apply', T]

lemma orbit_nonneg (β x : ℝ) (n : ℕ) (hx : 0 ≤ x) : 0 ≤ orbit β x n := by
  cases n with
  | zero => simpa using hx
  | succ n => rw [orbit_succ]; exact Int.fract_nonneg _

lemma orbit_lt_one (β x : ℝ) (n : ℕ) (hx : x < 1) : orbit β x n < 1 := by
  cases n with
  | zero => simpa using hx
  | succ n => rw [orbit_succ]; exact Int.fract_lt_one _

/-- The digit equals the integer floor (so the digits are the paper's integers). -/
lemma digit_eq_intFloor {β : ℝ} (hβ : 0 ≤ β) {x : ℝ} (hx : 0 ≤ x) (k : ℕ) :
    ((digit β x k : ℕ) : ℤ) = ⌊β * orbit β x (k - 1)⌋ :=
  Int.natCast_floor_eq_floor (mul_nonneg hβ (orbit_nonneg β x _ hx))

/-- One greedy step: `β x_{k-1} = d_k + x_k` (written with `k+1`, i.e. `β x_k = d_{k+1} + x_{k+1}`). -/
lemma mul_orbit_eq {β : ℝ} (hβ : 0 ≤ β) {x : ℝ} (hx : 0 ≤ x) (k : ℕ) :
    β * orbit β x k = digit β x (k + 1) + orbit β x (k + 1) := by
  have h := mul_nonneg hβ (orbit_nonneg β x k hx)
  rw [orbit_succ, digit, Nat.add_sub_cancel]
  have := Int.floor_add_fract (β * orbit β x k)
  rw [← Int.natCast_floor_eq_floor h] at this
  have h2 : ((⌊β * orbit β x k⌋₊ : ℕ) : ℝ) + Int.fract (β * orbit β x k) = β * orbit β x k := by
    exact_mod_cast this
  linarith

/-- `x_n = β^n x - ∑_{k=1}^n d_k β^{n-k}`. -/
lemma orbit_eq {β : ℝ} (hβ : 0 ≤ β) {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    orbit β x n = β ^ n * x - ∑ k ∈ Icc 1 n, (digit β x k : ℝ) * β ^ (n - k) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have h := mul_orbit_eq hβ hx n
    have hs : ∑ k ∈ Icc 1 n, (digit β x k : ℝ) * β ^ (n + 1 - k)
        = β * ∑ k ∈ Icc 1 n, (digit β x k : ℝ) * β ^ (n - k) := by
      rw [mul_sum]
      refine sum_congr rfl fun k hk => ?_
      have : n + 1 - k = (n - k) + 1 := by have := (mem_Icc.1 hk).2; omega
      rw [this, pow_succ]; ring
    rw [hs]
    simp only [Nat.sub_self, pow_zero, mul_one]
    have : orbit β x (n + 1) = β * orbit β x n - digit β x (n + 1) := by linarith
    rw [this, ih]; ring

/-- Digits are natural numbers below `⌈β⌉` (paper: `d_k ∈ {0,…,⌈β⌉-1}`), for `x ∈ [0,1)`. -/
lemma digit_lt_ceil {β : ℝ} (hβ : 0 < β) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) (k : ℕ) :
    digit β x k < ⌈β⌉₊ := by
  have h0 := orbit_nonneg β x (k - 1) hx0
  have h1 := orbit_lt_one β x (k - 1) hx1
  unfold digit
  rw [Nat.floor_lt (mul_nonneg hβ.le h0)]
  calc β * orbit β x (k - 1) < β * 1 := by gcongr
    _ = β := mul_one β
    _ ≤ ⌈β⌉₊ := Nat.le_ceil β

/-- Paper Definition 3 (expansion formula): `x = ∑_{k≥1} d_k β^{-k}` for `β > 1`, `x ∈ [0,1)`.
The sum is indexed by `k ↦ d_{k+1} β^{-(k+1)}` over `ℕ`. -/
theorem hasSum_digits {β : ℝ} (hβ : 1 < β) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    HasSum (fun k : ℕ => (digit β x (k + 1) : ℝ) * (β⁻¹) ^ (k + 1)) x := by
  have hβ0 : 0 < β := by linarith
  have hnn : ∀ k : ℕ, 0 ≤ (digit β x (k + 1) : ℝ) * (β⁻¹) ^ (k + 1) := fun k => by positivity
  rw [hasSum_iff_tendsto_nat_of_nonneg hnn]
  have hpart : ∀ n : ℕ, ∑ k ∈ range n, (digit β x (k + 1) : ℝ) * (β⁻¹) ^ (k + 1)
      = x - orbit β x n * (β⁻¹) ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, ih]
      have h := mul_orbit_eq hβ0.le hx0 n
      have hinv : β * β⁻¹ = 1 := mul_inv_cancel₀ hβ0.ne'
      have : orbit β x (n + 1) = β * orbit β x n - digit β x (n + 1) := by linarith
      rw [this, pow_succ]
      linear_combination (orbit β x n * (β⁻¹) ^ n) * hinv
  simp_rw [hpart]
  have hlim : Filter.Tendsto (fun n : ℕ => orbit β x n * (β⁻¹) ^ n) Filter.atTop (nhds 0) := by
    have hg : Filter.Tendsto (fun n : ℕ => (β⁻¹) ^ n) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hβ)
    refine squeeze_zero (fun n => ?_) (fun n => ?_) hg
    · exact mul_nonneg (orbit_nonneg β x n hx0) (by positivity)
    · calc orbit β x n * (β⁻¹) ^ n ≤ 1 * (β⁻¹) ^ n := by
            gcongr; exact (orbit_lt_one β x n hx1).le
        _ = _ := one_mul _
  simpa using (tendsto_const_nhds (x := x)).sub hlim

/-- If `x_i = x_j` with `i < j`, the orbit is periodic with period `j - i` from index `i` on. -/
lemma orbit_periodic {β x : ℝ} {i j : ℕ} (hij : i < j) (h : orbit β x i = orbit β x j) :
    ∀ k, i ≤ k → orbit β x (k + (j - i)) = orbit β x k := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => rw [show i + (j - i) = j by omega, h]
  | succ k hk ih =>
    rw [show k + 1 + (j - i) = (k + (j - i)) + 1 by omega, orbit_succ, orbit_succ, ih]

/-- Same hypothesis: the digits are periodic with period `j - i` from the `(i+1)`-st digit on
(`d_{k+(j-i)} = d_k` for `k ≥ i + 1`). -/
lemma digit_periodic {β x : ℝ} {i j : ℕ} (hij : i < j) (h : orbit β x i = orbit β x j) :
    ∀ k, i + 1 ≤ k → digit β x (k + (j - i)) = digit β x k := by
  intro k hk
  unfold digit
  rw [show k + (j - i) - 1 = (k - 1) + (j - i) by omega, orbit_periodic hij h (k - 1) (by omega)]

end Salem

-- #print axioms Salem.orbit_nonneg
-- #print axioms Salem.orbit_lt_one
-- #print axioms Salem.digit_eq_intFloor
-- #print axioms Salem.mul_orbit_eq
-- #print axioms Salem.orbit_eq
-- #print axioms Salem.digit_lt_ceil
-- #print axioms Salem.hasSum_digits
-- #print axioms Salem.orbit_periodic
-- #print axioms Salem.digit_periodic
