import Salem.Defs
import Salem.Numbers
import Salem.Transcendental

/-!
# Schmidt's necessity theorem (paper section 2.6, Theorem 10)

If every rational of `[0,1)` has an eventually periodic greedy `β`-expansion, then `β` is a Pisot
or a Salem number.

Plan (as in the paper): (a) `β` is an algebraic integer, from the expansion of `1/2`;
(b) for a conjugate `γ ≠ β` with `|γ| > 1`, the polynomial relation `witnessPoly β x i j` that
`β` satisfies is also satisfied by `γ` (the minimal polynomial divides it; this replaces the field
isomorphism `ψ : ℚ(β) → ℚ(γ)` of the paper), which yields an expansion `x = ∑ d_k γ^{-k}` with the
same digits; (c) for a rational `x` just above `1/β` the digits are `1, 0, …, 0` and comparing the
two expansions forces `γ = β`.
-/

namespace Salem

open Finset Polynomial

/-! ### (a) `β` is an algebraic integer -/

/-- The integer polynomial `X^j - X^i - 2 ∑_{k ≤ j} d_k X^{j-k} + 2 ∑_{k ≤ i} d_k X^{i-k}`
(`2 ×` the polynomial `witnessPoly β (1/2) i j`), monic of degree `j` when `i < j`. -/
noncomputable def intWitness (β x : ℝ) (i j : ℕ) : ℤ[X] :=
  X ^ j + (-(X ^ i) - 2 * ∑ k ∈ Icc 1 j, C (digit β x k : ℤ) * X ^ (j - k)
    + 2 * ∑ k ∈ Icc 1 i, C (digit β x k : ℤ) * X ^ (i - k))

lemma intWitness_monic (β x : ℝ) {i j : ℕ} (hij : i < j) : (intWitness β x i j).Monic := by
  refine (monic_X_pow j).add_of_left ?_
  rw [degree_X_pow, degree_lt_iff_coeff_zero]
  intro m hm
  have h1 : ∑ k ∈ Icc 1 j, (C (digit β x k : ℤ) * X ^ (j - k) : ℤ[X]).coeff m = 0 :=
    sum_eq_zero fun k hk => by
      have := mem_Icc.1 hk
      simp [coeff_X_pow, show m ≠ j - k by omega]
  have h2 : ∑ k ∈ Icc 1 i, (C (digit β x k : ℤ) * X ^ (i - k) : ℤ[X]).coeff m = 0 :=
    sum_eq_zero fun k hk => by
      have := mem_Icc.1 hk
      simp [coeff_X_pow, show m ≠ i - k by omega]
  simp only [coeff_add, coeff_sub, coeff_neg, coeff_ofNat_mul, finsetSum_coeff, h1, h2,
    coeff_X_pow]
  simp [show m ≠ i by omega]

lemma intWitness_aeval {β : ℝ} (hβ : 1 < β) {i j : ℕ}
    (h : orbit β (1 / 2) i = orbit β (1 / 2) j) : aeval β (intWitness β (1 / 2) i j) = 0 := by
  have hβ0 : 0 ≤ β := by linarith
  have hj := orbit_eq hβ0 (by norm_num : (0 : ℝ) ≤ 1 / 2) j
  have hi := orbit_eq hβ0 (by norm_num : (0 : ℝ) ≤ 1 / 2) i
  simp only [intWitness, map_add, map_sub, map_neg, map_mul, map_sum, map_pow, aeval_X,
    map_ofNat, map_natCast]
  rw [h] at hi
  linarith

/-- Step (a) of the proof of Theorem 10: if `1/2 ∈ Per β` then `β` is an algebraic integer. -/
lemma isIntegral_of_half_mem_Per {β : ℝ} (hβ : 1 < β) (h : (1 / 2 : ℝ) ∈ Per β) :
    IsIntegral ℤ β := by
  obtain ⟨-, i, j, hij, hh⟩ := h
  exact ⟨_, intWitness_monic β (1 / 2) hij, by
    rw [← aeval_def]; exact intWitness_aeval hβ hh⟩

/-! ### (b) a conjugate with `|γ| > 1` has the same expansion, with bounded remainders -/

/-- The remainder `y_n = γ^n x - ∑_{k=1}^n d_k γ^{n-k}` of the digits `d` read in the base `γ`. -/
noncomputable def Y (γ q : ℂ) (d : ℕ → ℕ) (n : ℕ) : ℂ :=
  γ ^ n * q - ∑ k ∈ Icc 1 n, (d k : ℂ) * γ ^ (n - k)

lemma Y_succ (γ q : ℂ) (d : ℕ → ℕ) (n : ℕ) :
    Y γ q d (n + 1) = γ * Y γ q d n - d (n + 1) := by
  unfold Y
  rw [Finset.sum_Icc_succ_top (by omega)]
  have hs : ∑ k ∈ Icc 1 n, (d k : ℂ) * γ ^ (n + 1 - k)
      = γ * ∑ k ∈ Icc 1 n, (d k : ℂ) * γ ^ (n - k) := by
    rw [mul_sum]
    refine sum_congr rfl fun k hk => ?_
    have : n + 1 - k = (n - k) + 1 := by have := (mem_Icc.1 hk).2; omega
    rw [this, pow_succ]; ring
  rw [hs]
  simp only [Nat.sub_self, pow_zero, mul_one]
  ring

/-- Step (b) of the proof of Theorem 10: if `γ` is a root of `m_β` with `|γ| > 1` and the rational
`q ∈ [0,1)` has an eventually periodic greedy expansion, then the remainders
`y_n = γ^n q - ∑ d_k γ^{n-k}` of the same digits satisfy `|y_n| ≤ ⌈β⌉ / (|γ| - 1)` for all `n`
(they stay bounded because the digit sequence is eventually periodic). -/
lemma Y_bound {β : ℝ} (hβ : 1 < β) {γ : ℂ} (hγ : 1 < ‖γ‖)
    (hroot : aeval γ (minpoly ℚ β) = 0) {q : ℚ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hper : (q : ℝ) ∈ Per β) (n : ℕ) :
    ‖Y γ q (digit β q) n‖ ≤ (⌈β⌉₊ : ℝ) / (‖γ‖ - 1) := by
  obtain ⟨-, i, j, hij, h⟩ := hper
  have hf := witnessPoly_aeval hβ hq0 h
  obtain ⟨c, hc⟩ := minpoly.dvd ℚ β hf
  have hγf : aeval γ (witnessPoly β q i j) = 0 := by rw [hc, map_mul, hroot, zero_mul]
  set y := Y γ q (digit β q) with hy
  have hij' : y i = y j := by
    simp only [witnessPoly, map_add, map_sub, map_mul, map_sum, map_pow, aeval_C, aeval_X,
      eq_ratCast, map_natCast] at hγf
    simp only [hy, Y]
    linear_combination (-1 : ℂ) * hγf
  have hperiod : ∀ k, i ≤ k → y (k + (j - i)) = y k := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => rw [show i + (j - i) = j by omega, ← hij']
    | succ k hk ih =>
      rw [show k + 1 + (j - i) = (k + (j - i)) + 1 by omega, hy, Y_succ, Y_succ, ← hy, ih,
        show k + (j - i) + 1 = k + 1 + (j - i) by omega, digit_periodic hij h (k + 1) (by omega)]
  set B0 : ℝ := ∑ m ∈ range j, ‖y m‖ with hB0
  have hB0nn : 0 ≤ B0 := sum_nonneg fun _ _ => norm_nonneg _
  have hbd : ∀ n, ‖y n‖ ≤ B0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn : n < j
      · exact single_le_sum (f := fun m => ‖y m‖) (fun _ _ => norm_nonneg _) (mem_range.2 hn)
      · have h1 : n - (j - i) < n := by omega
        have := hperiod (n - (j - i)) (by omega)
        rw [show n - (j - i) + (j - i) = n by omega] at this
        rw [this]; exact ih _ h1
  set g := ‖γ‖ with hg
  have hg0 : 0 < g - 1 := by linarith
  set D : ℝ := (⌈β⌉₊ : ℝ) with hD
  have hD0 : 0 ≤ D := Nat.cast_nonneg _
  set L := D / (g - 1) with hL
  have hL0 : 0 ≤ L := by positivity
  have hLg : L * g = L + D := by rw [hL]; field_simp; ring
  have hdig : ∀ n, (digit β q (n + 1) : ℝ) ≤ D := fun n => by
    rw [hD]
    exact_mod_cast (digit_lt_ceil (β := β) (by linarith) (by exact_mod_cast hq0)
      (by exact_mod_cast hq1) (n + 1)).le
  have hstep : ∀ n, g * ‖y n‖ ≤ ‖y (n + 1)‖ + D := by
    intro n
    have : y (n + 1) = γ * y n - digit β q (n + 1) := Y_succ γ q _ n
    have h2 : γ * y n = y (n + 1) + digit β q (n + 1) := by rw [this]; ring
    calc g * ‖y n‖ = ‖γ * y n‖ := by rw [norm_mul]
      _ = ‖y (n + 1) + (digit β q (n + 1) : ℂ)‖ := by rw [h2]
      _ ≤ ‖y (n + 1)‖ + ‖(digit β q (n + 1) : ℂ)‖ := norm_add_le _ _
      _ ≤ ‖y (n + 1)‖ + D := by
          rw [Complex.norm_natCast]; linarith [hdig n]
  have hiter : ∀ m n, ‖y n‖ ≤ L + B0 / g ^ m := by
    intro m
    induction m with
    | zero => intro n; simpa using (hbd n).trans (by linarith)
    | succ m ih =>
      intro n
      have h1 := hstep n
      have h2 := ih (n + 1)
      have hgpos : 0 < g := by linarith
      have : g * ‖y n‖ ≤ g * (L + B0 / g ^ (m + 1)) := by
        calc g * ‖y n‖ ≤ ‖y (n + 1)‖ + D := h1
          _ ≤ L + B0 / g ^ m + D := by linarith
          _ = g * (L + B0 / g ^ (m + 1)) := by
              rw [mul_add, mul_comm g L, hLg, pow_succ]; field_simp; ring
      exact le_of_mul_le_mul_left this hgpos
  have hlim : Filter.Tendsto (fun m : ℕ => L + B0 / g ^ m) Filter.atTop (nhds L) := by
    have h0 : Filter.Tendsto (fun m : ℕ => (g⁻¹) ^ m) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ (by linarith))
    have := (h0.const_mul B0).const_add L
    simpa [div_eq_mul_inv, inv_pow] using this
  exact ge_of_tendsto' hlim fun m => hiter m n

/-! ### (c) rationals just above `1/β` have the digits `1, 0, …, 0` -/

/-- For `x` with `1 ≤ β x` and `β^{N-1} (β x - 1) < 1` (that is, `1/β ≤ x < 1/β + β^{-N}`), the
first digit is `1` and the digits `d_2 = ⋯ = d_N` are `0`. -/
lemma digits_near_inv {β : ℝ} (hβ : 1 < β) {x : ℝ} {N : ℕ} (hN : 1 ≤ N) (h1 : 1 ≤ β * x)
    (h2 : β ^ (N - 1) * (β * x - 1) < 1) :
    digit β x 1 = 1 ∧ ∀ k, 2 ≤ k → k ≤ N → digit β x k = 0 := by
  have hβ0 : 0 < β := by linarith
  have hx0 : 0 ≤ x := by
    by_contra hx; have hx := not_le.mp hx; nlinarith
  have hpow : 1 ≤ β ^ (N - 1) := one_le_pow₀ hβ.le
  have hlt2 : β * x < 2 := by nlinarith
  have hfl : ⌊β * x⌋ = 1 := Int.floor_eq_iff.2 ⟨by exact_mod_cast h1, by push_cast; linarith⟩
  have ho1 : orbit β x 1 = β * x - 1 := by
    rw [orbit_succ, orbit_zero, Int.fract, hfl]; simp
  have hd1 : digit β x 1 = 1 := by
    unfold digit
    simp only [Nat.sub_self, orbit_zero]
    exact (Nat.floor_eq_iff (by positivity)).2 ⟨by simpa using h1, by push_cast; linarith⟩
  have hclaim : ∀ m, m + 1 ≤ N → orbit β x (m + 1) = β ^ m * (β * x - 1) := by
    intro m
    induction m with
    | zero => intro _; simpa using ho1
    | succ m ih =>
      intro hm
      have e := ih (by omega)
      have hle : β ^ (m + 1) ≤ β ^ (N - 1) := pow_le_pow_right₀ hβ.le (by omega)
      have h0 : 0 ≤ β ^ (m + 1) * (β * x - 1) := mul_nonneg (by positivity) (by linarith)
      have hlt : β ^ (m + 1) * (β * x - 1) < 1 :=
        lt_of_le_of_lt (mul_le_mul_of_nonneg_right hle (by linarith)) h2
      rw [orbit_succ, e, show β * (β ^ m * (β * x - 1)) = β ^ (m + 1) * (β * x - 1) by ring]
      exact Int.fract_eq_self.2 ⟨h0, hlt⟩
  refine ⟨hd1, fun k hk2 hkN => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  unfold digit
  rw [show m + 2 - 1 = m + 1 by omega, hclaim m (by omega)]
  have hle : β ^ (m + 1) ≤ β ^ (N - 1) := pow_le_pow_right₀ hβ.le (by omega)
  have hlt : β ^ (m + 1) * (β * x - 1) < 1 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right hle (by linarith)) h2
  rw [show β * (β ^ m * (β * x - 1)) = β ^ (m + 1) * (β * x - 1) by ring]
  exact Nat.floor_eq_zero.2 hlt

lemma digitSum_near_inv {R : Type*} [CommRing R] (d : ℕ → ℕ) (N : ℕ) (hN : 1 ≤ N) (u : R)
    (h1 : d 1 = 1) (h0 : ∀ k, 2 ≤ k → k ≤ N → d k = 0) :
    ∑ k ∈ Icc 1 N, (d k : R) * u ^ (N - k) = u ^ (N - 1) := by
  rw [sum_eq_single 1]
  · simp [h1]
  · intro k hk hk1
    have := mem_Icc.1 hk
    simp [h0 k (by omega) this.2]
  · intro h; exact absurd (mem_Icc.2 ⟨le_refl _, hN⟩) h

lemma inv_expand {F : Type*} [Field F] (b q o : F) (M : ℕ) (hb : b ≠ 0)
    (E : q * b ^ (M + 1) = o + b ^ M) : q = o * (b⁻¹) ^ (M + 1) + b⁻¹ := by
  have hI : (b⁻¹) ^ (M + 1) * b ^ (M + 1) = 1 := by rw [← mul_pow, inv_mul_cancel₀ hb, one_pow]
  have hJ : (b⁻¹) ^ M * b ^ M = 1 := by rw [← mul_pow, inv_mul_cancel₀ hb, one_pow]
  linear_combination ((b⁻¹) ^ (M + 1)) * E - q * hI + b⁻¹ * hJ

/-- Step (c) of the proof of Theorem 10: every conjugate `γ` of `β` has `|γ| ≤ 1`. -/
lemma conjugate_norm_le_one {β : ℝ} (hβ : 1 < β)
    (h : ∀ q : ℚ, 0 ≤ q → q < 1 → (q : ℝ) ∈ Per β) {γ : ℂ} (hγc : IsConjugate β γ) :
    ‖γ‖ ≤ 1 := by
  by_contra hγ
  have hγ : 1 < ‖γ‖ := not_le.mp hγ
  obtain ⟨hroot, hne⟩ := hγc
  have hβ0 : 0 < β := by linarith
  set g := ‖γ‖ with hg
  set L : ℝ := (⌈β⌉₊ : ℝ) / (g - 1) with hL
  have hbi : β⁻¹ < 1 := inv_lt_one_of_one_lt₀ hβ
  have hbound : ∀ᶠ N : ℕ in Filter.atTop,
      ‖γ⁻¹ - ((β : ℂ))⁻¹‖ ≤ (β⁻¹) ^ N + L * (g⁻¹) ^ N := by
    have hev : ∀ᶠ N : ℕ in Filter.atTop, (β⁻¹) ^ N < 1 - β⁻¹ :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hbi).eventually
        (gt_mem_nhds (by linarith))
    filter_upwards [hev, Filter.eventually_ge_atTop 1] with N hN hN1
    -- a rational just above `1/β`
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (lt_add_of_pos_right β⁻¹ (by positivity : (0 : ℝ) < (β⁻¹) ^ N))
    have hq0 : 0 ≤ q := by
      have : (0 : ℝ) < q := lt_trans (by positivity) hq1
      exact_mod_cast this.le
    have hq1' : q < 1 := by
      have : (q : ℝ) < 1 := by linarith
      exact_mod_cast this
    have hperq := h q hq0 hq1'
    obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
    have hbβ : β * β⁻¹ = 1 := mul_inv_cancel₀ hβ0.ne'
    have h1 : 1 ≤ β * (q : ℝ) := by
      have := mul_le_mul_of_nonneg_left hq1.le hβ0.le
      linarith
    have h2 : β ^ (M + 1 - 1) * (β * (q : ℝ) - 1) < 1 := by
      have e : β * (q : ℝ) - 1 < β * (β⁻¹) ^ (M + 1) := by
        have := mul_lt_mul_of_pos_left hq2 hβ0
        rw [mul_add, hbβ] at this; linarith
      have hp : β ^ (M + 1 - 1) * (β * (β⁻¹) ^ (M + 1)) = 1 := by
        rw [Nat.add_sub_cancel, ← mul_assoc, ← pow_succ, ← mul_pow, hbβ, one_pow]
      calc β ^ (M + 1 - 1) * (β * (q : ℝ) - 1) < β ^ (M + 1 - 1) * (β * (β⁻¹) ^ (M + 1)) :=
            mul_lt_mul_of_pos_left e (by positivity)
        _ = 1 := hp
    obtain ⟨hd1, hd0⟩ := digits_near_inv hβ (by omega) h1 h2
    have hdSβ := digitSum_near_inv (R := ℝ) (digit β (q : ℝ)) (M + 1) (by omega) β hd1 hd0
    have hdSγ := digitSum_near_inv (R := ℂ) (digit β (q : ℝ)) (M + 1) (by omega) γ hd1 hd0
    have hoe := orbit_eq hβ0.le (by exact_mod_cast hq0 : (0 : ℝ) ≤ q) (M + 1)
    rw [hdSβ, Nat.add_sub_cancel] at hoe
    have hYe : Y γ q (digit β (q : ℝ)) (M + 1) = γ ^ (M + 1) * q - γ ^ M := by
      unfold Y; rw [hdSγ, Nat.add_sub_cancel]
    have hYb := Y_bound hβ hγ hroot hq0 hq1' hperq (M + 1)
    set o := orbit β (q : ℝ) (M + 1) with ho
    set y := Y γ q (digit β (q : ℝ)) (M + 1) with hy
    have ho0 : 0 ≤ o := orbit_nonneg β _ _ (by exact_mod_cast hq0)
    have ho1 : o < 1 := orbit_lt_one β _ _ (by exact_mod_cast hq1')
    have hb : (β : ℂ) ≠ 0 := by exact_mod_cast hβ0.ne'
    have hγ0 : γ ≠ 0 := norm_pos_iff.mp (by linarith)
    have E1 : (q : ℂ) * (β : ℂ) ^ (M + 1) = (o : ℂ) + (β : ℂ) ^ M := by
      have : (o : ℂ) = (β : ℂ) ^ (M + 1) * q - (β : ℂ) ^ M := by exact_mod_cast hoe
      rw [this]; ring
    have E2 : (q : ℂ) * γ ^ (M + 1) = y + γ ^ M := by rw [hYe]; ring
    have q1 := inv_expand _ _ _ M hb E1
    have q2 := inv_expand _ _ _ M hγ0 E2
    have e : γ⁻¹ - (β : ℂ)⁻¹ = o * ((β : ℂ)⁻¹) ^ (M + 1) - y * (γ⁻¹) ^ (M + 1) := by
      linear_combination q1 - q2
    rw [e]
    calc ‖(o : ℂ) * ((β : ℂ)⁻¹) ^ (M + 1) - y * (γ⁻¹) ^ (M + 1)‖
        ≤ ‖(o : ℂ) * ((β : ℂ)⁻¹) ^ (M + 1)‖ + ‖y * (γ⁻¹) ^ (M + 1)‖ := norm_sub_le _ _
      _ ≤ (β⁻¹) ^ (M + 1) + L * (g⁻¹) ^ (M + 1) := by
          refine add_le_add ?_ ?_
          · rw [norm_mul, norm_pow, norm_inv]
            simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ho0, abs_of_pos hβ0]
            exact mul_le_of_le_one_left (by positivity) ho1.le
          · rw [norm_mul, norm_pow, norm_inv]
            exact mul_le_mul hYb le_rfl (by positivity) (by positivity)
  have hlim : Filter.Tendsto (fun N : ℕ => (β⁻¹) ^ N + L * (g⁻¹) ^ N) Filter.atTop (nhds 0) := by
    have h1 := tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : 0 ≤ β⁻¹) hbi
    have h2 := tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : 0 ≤ g⁻¹)
      (inv_lt_one_of_one_lt₀ hγ)
    simpa using h1.add (h2.const_mul L)
  have h0 : ‖γ⁻¹ - (β : ℂ)⁻¹‖ ≤ 0 := ge_of_tendsto hlim hbound
  exact hne (inv_injective (sub_eq_zero.mp (norm_le_zero_iff.mp h0)))

/-- Paper Theorem 10 (정리 10, Schmidt): if `β > 1` and every rational of `[0,1)` lies in `Per(β)`, then
`β` is a Pisot number or a Salem number. -/
theorem isPisot_or_isSalem_of_rat_mem_Per {β : ℝ} (hβ : 1 < β)
    (h : ∀ q : ℚ, 0 ≤ q → q < 1 → (q : ℝ) ∈ Per β) : IsPisot β ∨ IsSalem β := by
  have hint : IsIntegral ℤ β := by
    refine isIntegral_of_half_mem_Per hβ ?_
    have := h (1 / 2) (by norm_num) (by norm_num)
    simpa using this
  have hle : ∀ z : ℂ, IsConjugate β z → ‖z‖ ≤ 1 := fun z hz => conjugate_norm_le_one hβ h hz
  by_cases hex : ∃ z : ℂ, IsConjugate β z ∧ ‖z‖ = 1
  · exact Or.inr ⟨hβ, hint, hle, hex⟩
  · refine Or.inl ⟨hβ, hint, fun z hz => lt_of_le_of_ne (hle z hz) fun h1 => hex ⟨z, hz, h1⟩⟩

end Salem
