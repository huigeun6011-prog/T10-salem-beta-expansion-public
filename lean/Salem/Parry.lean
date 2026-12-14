import Mathlib
import Salem.Defs

/-!
# Parry's criterion (paper section 3.1, Lemma 12)

Indexing. A digit sequence `c = (c_1, c_2, …)` is a function `c : ℕ → ℕ` read from index `1`
(the value `c 0` is junk and never used). The greedy expansion of `1` in base `β` is
`digit β 1 n` for `n ≥ 1` (so `digit β 1 1 = ⌊β⌋`, and the orbit is `orbit β 1 0 = 1`,
`orbit β 1 1 = T β 1 = fract β`, …).

Lexicographic order. The shifted sequence `(c_n, c_{n+1}, …)` is the `ℕ`-indexed function
`k ↦ c (n + k)`. `toLex f < toLex g` is Mathlib's lexicographic order on `Lex (ℕ → ℕ)`: it holds iff
there is a first index `i` with `f i < g i` and `f j = g j` for all `j < i`. So the paper's
`(c_1, c_2, …) >_lex (c_n, c_{n+1}, …)` is `toLex (fun k => c (n + k)) < toLex (fun k => c (1 + k))`.
-/

namespace Salem

open Finset

section tail

variable {c : ℕ → ℕ} {β : ℝ}

/-- The tail value `r_n = ∑_{k ≥ 1} c_{n+k} β^{-k}` (`r_0` is the full sum). -/
noncomputable def tailVal (c : ℕ → ℕ) (β : ℝ) (n : ℕ) : ℝ :=
  ∑' k : ℕ, (c (n + k + 1) : ℝ) * (β⁻¹) ^ (k + 1)

private lemma tail_summable (hβ : 1 < β) (hle : ∀ n, 1 ≤ n → c n ≤ c 1) (n : ℕ) :
    Summable fun k : ℕ => (c (n + k + 1) : ℝ) * (β⁻¹) ^ (k + 1) := by
  have hq0 : 0 ≤ β⁻¹ := by positivity
  have hq1 : β⁻¹ < 1 := inv_lt_one_of_one_lt₀ hβ
  have hg : Summable fun k : ℕ => (c 1 : ℝ) * (β⁻¹) ^ (k + 1) := by
    have := ((summable_geometric_of_lt_one hq0 hq1).mul_left (c 1 * β⁻¹ : ℝ))
    refine this.congr fun k => ?_
    ring
  refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) hg
  gcongr
  exact_mod_cast hle _ (by omega)

private lemma tail_le_B (hβ : 1 < β) (hle : ∀ n, 1 ≤ n → c n ≤ c 1) (n : ℕ) :
    tailVal c β n ≤ ∑' k : ℕ, (c 1 : ℝ) * (β⁻¹) ^ (k + 1) := by
  have hq0 : 0 ≤ β⁻¹ := by positivity
  have hq1 : β⁻¹ < 1 := inv_lt_one_of_one_lt₀ hβ
  have hg : Summable fun k : ℕ => (c 1 : ℝ) * (β⁻¹) ^ (k + 1) := by
    have := ((summable_geometric_of_lt_one hq0 hq1).mul_left (c 1 * β⁻¹ : ℝ))
    refine this.congr fun k => ?_
    ring
  refine Summable.tsum_le_tsum (fun k => ?_) (tail_summable hβ hle n) hg
  gcongr
  exact_mod_cast hle _ (by omega)

lemma tailVal_nonneg (hβ : 0 ≤ β) (n : ℕ) : 0 ≤ tailVal c β n := by
  unfold tailVal
  have : 0 ≤ β⁻¹ := by positivity
  exact tsum_nonneg fun k => by positivity

/-- `r_n = β⁻¹ (c_{n+1} + r_{n+1})`. -/
lemma tailVal_succ (hβ : 1 < β) (hle : ∀ n, 1 ≤ n → c n ≤ c 1) (n : ℕ) :
    tailVal c β n = β⁻¹ * ((c (n + 1) : ℝ) + tailVal c β (n + 1)) := by
  unfold tailVal
  rw [(tail_summable hβ hle n).tsum_eq_zero_add, mul_add, ← tsum_mul_left]
  simp only [add_zero, zero_add, pow_one]
  rw [mul_comm β⁻¹]
  congr 1
  refine tsum_congr fun k => ?_
  rw [show n + (k + 1) + 1 = n + 1 + k + 1 by omega]
  ring

private lemma tail_zero_eq_one (hsum : HasSum (fun k : ℕ => (c (k + 1) : ℝ) * (β⁻¹) ^ (k + 1)) 1) :
    tailVal c β 0 = 1 := by
  unfold tailVal
  simpa using hsum.tsum_eq

/-- Splitting: `r_n = ∑_{i<m} c_{n+i+1} β^{-(i+1)} + β^{-m} r_{n+m}`. -/
private lemma tail_split (hβ : 1 < β) (hle : ∀ n, 1 ≤ n → c n ≤ c 1) (n m : ℕ) :
    tailVal c β n = ∑ i ∈ range m, (c (n + i + 1) : ℝ) * (β⁻¹) ^ (i + 1)
      + (β⁻¹) ^ m * tailVal c β (n + m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [ih, sum_range_succ, tailVal_succ hβ hle (n + m), pow_succ,
      show n + (m + 1) = n + m + 1 by omega, show n + m + 1 = n + m + 1 from rfl]
    ring

/-- The key inequality. If `c >_lex` its shift by `n ≥ 1`, then for some `m ≥ 1`:
`r_n ≤ 1 + β^{-m} (r_{n+m} - 1 - r_m)`. -/
private lemma tail_key (hβ : 1 < β) (hle : ∀ n, 1 ≤ n → c n ≤ c 1)
    (hsum : HasSum (fun k : ℕ => (c (k + 1) : ℝ) * (β⁻¹) ^ (k + 1)) 1)
    (hlex : ∀ n, 2 ≤ n → toLex (fun k => c (n + k)) < toLex (fun k => c (1 + k)))
    (n : ℕ) (hn : 1 ≤ n) :
    ∃ m, 1 ≤ m ∧ tailVal c β n ≤ 1 + (β⁻¹) ^ m * (tailVal c β (n + m) - 1 - tailVal c β m) := by
  obtain ⟨i, hi, hlt⟩ := hlex (n + 1) (by omega)
  refine ⟨i + 1, by omega, ?_⟩
  have h1 := tail_split hβ hle n i
  have h0 := tail_split hβ hle 0 i
  rw [tail_zero_eq_one hsum] at h0
  have hs : ∑ j ∈ range i, (c (n + j + 1) : ℝ) * (β⁻¹) ^ (j + 1)
      = ∑ j ∈ range i, (c (j + 1) : ℝ) * (β⁻¹) ^ (j + 1) := by
    refine sum_congr rfl fun j hj => ?_
    have : c (n + 1 + j) = c (1 + j) := hi j (mem_range.1 hj)
    rw [show n + j + 1 = n + 1 + j by omega, show j + 1 = 1 + j by omega, this]
  have hsn := tailVal_succ hβ hle (n + i)
  have hsi := tailVal_succ hβ hle (0 + i)
  simp only [zero_add] at h0 hsi
  have hlt' : (c (n + i + 1) : ℝ) + 1 ≤ c (i + 1) := by
    have : c (n + 1 + i) < c (1 + i) := hlt
    rw [show n + i + 1 = n + 1 + i by omega, show i + 1 = 1 + i by omega]
    exact_mod_cast this
  have hq : 0 < (β⁻¹) ^ i := by positivity
  have hq1 : 0 ≤ β⁻¹ := by positivity
  have hri := tailVal_nonneg (c := c) (β := β) (by linarith) (i + 1)
  rw [show n + (i + 1) = n + i + 1 by omega]
  calc tailVal c β n = 1 - (β⁻¹) ^ i * tailVal c β i + (β⁻¹) ^ i * tailVal c β (n + i) := by
        rw [h1, hs]; linarith
    _ = 1 + (β⁻¹) ^ i * (β⁻¹ * ((c (n + i + 1) : ℝ) + tailVal c β (n + i + 1))
          - β⁻¹ * ((c (i + 1) : ℝ) + tailVal c β (i + 1))) := by
        rw [← hsn, ← hsi]; ring
    _ ≤ _ := by
        rw [pow_succ]
        have : β⁻¹ * ((c (n + i + 1) : ℝ) + tailVal c β (n + i + 1))
          - β⁻¹ * ((c (i + 1) : ℝ) + tailVal c β (i + 1))
          ≤ β⁻¹ * (tailVal c β (n + i + 1) - 1 - tailVal c β (i + 1)) := by
          rw [← mul_sub]; exact mul_le_mul_of_nonneg_left (by linarith) hq1
        nlinarith [mul_le_mul_of_nonneg_left this hq.le]

private lemma tail_le_one (hβ : 1 < β) (hle : ∀ n, 1 ≤ n → c n ≤ c 1)
    (hsum : HasSum (fun k : ℕ => (c (k + 1) : ℝ) * (β⁻¹) ^ (k + 1)) 1)
    (hlex : ∀ n, 2 ≤ n → toLex (fun k => c (n + k)) < toLex (fun k => c (1 + k)))
    (n : ℕ) (hn : 1 ≤ n) : tailVal c β n ≤ 1 := by
  set B := ∑' k : ℕ, (c 1 : ℝ) * (β⁻¹) ^ (k + 1) with hB
  set K : ℝ := max (B - 1) 0 with hK
  have hK0 : 0 ≤ K := le_max_right _ _
  have hq0 : 0 ≤ β⁻¹ := by positivity
  have hq1 : β⁻¹ < 1 := inv_lt_one_of_one_lt₀ hβ
  have hind : ∀ N : ℕ, ∀ n, 1 ≤ n → tailVal c β n ≤ 1 + K * (β⁻¹) ^ N := by
    intro N
    induction N with
    | zero =>
      intro n hn
      have := tail_le_B hβ hle n
      have h2 : B - 1 ≤ K := le_max_left _ _
      simp only [pow_zero, mul_one]
      linarith
    | succ N ih =>
      intro n hn
      obtain ⟨m, hm, hkey⟩ := tail_key hβ hle hsum hlex n hn
      have h1 := ih (n + m) (by omega)
      have h2 := tailVal_nonneg (c := c) (β := β) (by linarith) m
      have hKN : 0 ≤ K * (β⁻¹) ^ N := by positivity
      have h3 : tailVal c β (n + m) - 1 - tailVal c β m ≤ K * (β⁻¹) ^ N := by linarith
      have h4 : (β⁻¹) ^ m ≤ β⁻¹ := pow_le_of_le_one hq0 hq1.le (by omega)
      calc tailVal c β n ≤ 1 + (β⁻¹) ^ m * (tailVal c β (n + m) - 1 - tailVal c β m) := hkey
        _ ≤ 1 + (β⁻¹) ^ m * (K * (β⁻¹) ^ N) := by
            gcongr
        _ ≤ 1 + β⁻¹ * (K * (β⁻¹) ^ N) := by
            gcongr
        _ = _ := by rw [pow_succ]; ring
  have hlim : Filter.Tendsto (fun N : ℕ => 1 + K * (β⁻¹) ^ N) Filter.atTop (nhds (1 + K * 0)) :=
    tendsto_const_nhds.add
      ((tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).const_mul K)
  have := ge_of_tendsto' hlim fun N => hind N n hn
  simpa using this

private lemma tail_lt_one (hβ : 1 < β) (hle : ∀ n, 1 ≤ n → c n ≤ c 1)
    (hsum : HasSum (fun k : ℕ => (c (k + 1) : ℝ) * (β⁻¹) ^ (k + 1)) 1)
    (hlex : ∀ n, 2 ≤ n → toLex (fun k => c (n + k)) < toLex (fun k => c (1 + k)))
    (n : ℕ) (hn : 1 ≤ n) : tailVal c β n < 1 := by
  refine lt_of_le_of_ne (tail_le_one hβ hle hsum hlex n hn) fun heq => ?_
  obtain ⟨m, hm, hkey⟩ := tail_key hβ hle hsum hlex n hn
  have hq : 0 < (β⁻¹) ^ m := by positivity
  rw [heq] at hkey
  have h1 : 0 ≤ tailVal c β (n + m) - 1 - tailVal c β m := by
    by_contra h
    push Not at h
    nlinarith [mul_neg_of_pos_of_neg hq h]
  have h2 := tail_le_one hβ hle hsum hlex (n + m) (by omega)
  have h3 := tailVal_nonneg (c := c) (β := β) (by linarith) m
  have hm0 : tailVal c β m = 0 := by linarith
  have hprop : ∀ t, tailVal c β (m + t) = 0 := by
    intro t
    induction t with
    | zero => simpa using hm0
    | succ t ih =>
      have := tailVal_succ hβ hle (m + t)
      rw [ih] at this
      have hnn := tailVal_nonneg (c := c) (β := β) (by linarith) (m + t + 1)
      have hc : (0 : ℝ) ≤ c (m + t + 1) := by positivity
      have hq' : 0 < β⁻¹ := by positivity
      have : (c (m + t + 1) : ℝ) + tailVal c β (m + t + 1) = 0 := by
        by_contra hne
        have : 0 < (c (m + t + 1) : ℝ) + tailVal c β (m + t + 1) :=
          lt_of_le_of_ne (by linarith) (Ne.symm hne)
        nlinarith [mul_pos hq' this]
      rw [show m + (t + 1) = m + t + 1 by omega]
      linarith
  have := hprop n
  rw [add_comm] at this
  linarith

private lemma orbit_one_eq_tail (hβ : 1 < β) (hle : ∀ n, 1 ≤ n → c n ≤ c 1)
    (hsum : HasSum (fun k : ℕ => (c (k + 1) : ℝ) * (β⁻¹) ^ (k + 1)) 1)
    (hlex : ∀ n, 2 ≤ n → toLex (fun k => c (n + k)) < toLex (fun k => c (1 + k)))
    (n : ℕ) : orbit β 1 n = tailVal c β n ∧ digit β 1 (n + 1) = c (n + 1) := by
  have hβ0 : 0 < β := by linarith
  have horb : ∀ n, orbit β 1 n = tailVal c β n := by
    intro n
    induction n with
    | zero => simp [tail_zero_eq_one hsum]
    | succ n ih =>
      rw [orbit_succ, ih]
      have h1 : β * tailVal c β n = (c (n + 1) : ℝ) + tailVal c β (n + 1) := by
        rw [tailVal_succ hβ hle n, ← mul_assoc, mul_inv_cancel₀ hβ0.ne', one_mul]
      rw [h1]
      refine (Int.fract_eq_iff.2 ⟨tailVal_nonneg hβ0.le _, tail_lt_one hβ hle hsum hlex _ (by omega),
        c (n + 1), by simp⟩)
  refine ⟨horb n, ?_⟩
  unfold digit
  rw [Nat.add_sub_cancel, horb n]
  have h1 : β * tailVal c β n = (c (n + 1) : ℝ) + tailVal c β (n + 1) := by
    rw [tailVal_succ hβ hle n, ← mul_assoc, mul_inv_cancel₀ hβ0.ne', one_mul]
  rw [h1, Nat.floor_eq_iff (add_nonneg (by positivity) (tailVal_nonneg hβ0.le _))]
  exact ⟨by linarith [tailVal_nonneg (c := c) (β := β) hβ0.le (n + 1)],
    by linarith [tail_lt_one hβ hle hsum hlex (n + 1) (by omega)]⟩

end tail

section monotone

variable {β : ℝ}

/-- Greedy digit sequences are strictly monotone in the lexicographic order: `0 ≤ x < y` gives
`(d_1(x), d_2(x), …) <_lex (d_1(y), d_2(y), …)`. -/
lemma lex_digits_lt (hβ : 1 < β) {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) :
    toLex (fun k => digit β x (k + 1)) < toLex (fun k => digit β y (k + 1)) := by
  have hβ0 : 0 < β := by linarith
  have hy : 0 ≤ y := hx.trans hxy.le
  -- if the first `i` digits agree, the orbits differ by `β^i (x - y)`
  have hdiff : ∀ i : ℕ, (∀ j < i, digit β x (j + 1) = digit β y (j + 1)) →
      orbit β x i - orbit β y i = β ^ i * (x - y) := by
    intro i h
    rw [orbit_eq hβ0.le hx, orbit_eq hβ0.le hy]
    have : ∑ k ∈ Icc 1 i, (digit β x k : ℝ) * β ^ (i - k)
        = ∑ k ∈ Icc 1 i, (digit β y k : ℝ) * β ^ (i - k) := by
      refine sum_congr rfl fun k hk => ?_
      have hk' := mem_Icc.1 hk
      have := h (k - 1) (by omega)
      rw [show k - 1 + 1 = k by omega] at this
      rw [this]
    rw [this]; ring
  have hex : ∃ k, digit β x (k + 1) ≠ digit β y (k + 1) := by
    by_contra hne
    push Not at hne
    obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (1 / (y - x)) hβ
    have h1 := hdiff (N + 1) fun j _ => hne j
    have hxN := orbit_nonneg β x (N + 1) hx
    have hyN := Int.fract_lt_one (β * orbit β y N)
    have hyN' : orbit β y (N + 1) < 1 := by rw [orbit_succ]; exact hyN
    have hxN' : orbit β x (N + 1) < 1 := by rw [orbit_succ]; exact Int.fract_lt_one _
    have hyN0 := orbit_nonneg β y (N + 1) hy
    have hpos : 0 < y - x := by linarith
    have hge : 1 / (y - x) < β ^ (N + 1) := by
      refine hN.trans_le ?_
      exact pow_le_pow_right₀ hβ.le (by omega)
    have : 1 < β ^ (N + 1) * (y - x) := by
      rw [div_lt_iff₀ hpos] at hge; linarith
    nlinarith
  classical
  let i := Nat.find hex
  have hi : digit β x (i + 1) ≠ digit β y (i + 1) := Nat.find_spec hex
  have hlt : ∀ j < i, digit β x (j + 1) = digit β y (j + 1) := fun j hj => by
    have := Nat.find_min hex hj
    push Not at this
    exact this
  have hdi := hdiff i hlt
  have hord : orbit β x i < orbit β y i := by
    have : β ^ i * (x - y) < 0 := mul_neg_of_pos_of_neg (by positivity) (by linarith)
    linarith
  refine ⟨i, hlt, ?_⟩
  have hle : digit β x (i + 1) ≤ digit β y (i + 1) := by
    unfold digit
    simp only [Nat.add_sub_cancel]
    exact Nat.floor_le_floor (by gcongr)
  exact lt_of_le_of_ne hle hi

end monotone

section parry

variable {c : ℕ → ℕ} {β : ℝ}

/-- Paper Lemma 12 (보조정리 12, Parry's criterion). Let `c = (c_1, c_2, …)` be a sequence of natural
numbers (indexed from `1`, `c 0` unused) with `c_1 > 0` and `c_n ≤ c_1`, and let `β > 1` satisfy
`∑_{n ≥ 1} c_n β^{-n} = 1`. Then the greedy `β`-expansion of `1`, `d_n = digit β 1 n`, equals `c`
if and only if `(c_1, c_2, …) >_lex (c_n, c_{n+1}, …)` for every `n ≥ 2`
(`toLex (fun k => c (n + k)) < toLex (fun k => c (1 + k))`).
Both directions are proved. -/
theorem parry_criterion (_hc1 : 0 < c 1) (hle : ∀ n, 1 ≤ n → c n ≤ c 1)
    (hβ : 1 < β) (hsum : HasSum (fun k : ℕ => (c (k + 1) : ℝ) * (β⁻¹) ^ (k + 1)) 1) :
    (∀ n, 1 ≤ n → digit β 1 n = c n) ↔
      ∀ n, 2 ≤ n → toLex (fun k => c (n + k)) < toLex (fun k => c (1 + k)) := by
  constructor
  · intro hd n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    set x := orbit β 1 (m + 1) with hx
    have hx0 : 0 ≤ x := orbit_nonneg β 1 _ zero_le_one
    have hx1 : x < 1 := by rw [hx, orbit_succ]; exact Int.fract_lt_one _
    have key := lex_digits_lt hβ hx0 hx1
    have hdx : ∀ k, digit β x (k + 1) = c (m + 2 + k) := by
      intro k
      rw [← hd (m + 2 + k) (by omega)]
      unfold digit
      simp only [Nat.add_sub_cancel, show m + 2 + k - 1 = k + (m + 1) by omega]
      unfold orbit
      rw [Function.iterate_add_apply]
      rfl
    have hd1 : ∀ k, digit β 1 (k + 1) = c (1 + k) := by
      intro k
      rw [hd (k + 1) (by omega), add_comm]
    have : (fun k => digit β x (k + 1)) = fun k => c (m + 2 + k) := funext hdx
    have h2 : (fun k => digit β (1 : ℝ) (k + 1)) = fun k => c (1 + k) := funext hd1
    rw [this, h2] at key
    exact key
  · intro hlex n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    exact (orbit_one_eq_tail hβ hle hsum hlex m).2

end parry

end Salem
