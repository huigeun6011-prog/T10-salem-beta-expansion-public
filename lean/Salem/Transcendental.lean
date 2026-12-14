import Salem.Defs

/-!
# Transcendental bases (paper section 2.6, Proposition 7)
-/

namespace Salem

open Finset Polynomial

/-- The polynomial `f(t) = x (t^j - t^i) - ∑_{k=1}^j d_k t^{j-k} + ∑_{k=1}^i d_k t^{i-k}` of the
proof of Proposition 7. -/
noncomputable def witnessPoly (β : ℝ) (x : ℚ) (i j : ℕ) : ℚ[X] :=
  C x * (X ^ j - X ^ i) - ∑ k ∈ Icc 1 j, C (digit β x k : ℚ) * X ^ (j - k)
    + ∑ k ∈ Icc 1 i, C (digit β x k : ℚ) * X ^ (i - k)

lemma witnessPoly_aeval {β : ℝ} (hβ : 1 < β) {x : ℚ} (hx0 : 0 ≤ x) {i j : ℕ}
    (h : orbit β x i = orbit β x j) : aeval β (witnessPoly β x i j) = 0 := by
  have h0 : (0 : ℝ) ≤ x := by exact_mod_cast hx0
  have hj := orbit_eq (by linarith : 0 ≤ β) h0 j
  have hi := orbit_eq (by linarith : 0 ≤ β) h0 i
  simp only [witnessPoly, map_add, map_sub, map_mul, map_sum, map_pow, aeval_C, aeval_X,
    eq_ratCast, map_natCast]
  rw [h] at hi
  linarith

lemma witnessPoly_coeff {β : ℝ} {x : ℚ} {i j : ℕ} (hij : i < j) :
    (witnessPoly β x i j).coeff j = x := by
  have hj : 0 < j := by omega
  have h1 : ∑ k ∈ Icc 1 j, (digit β x k : ℚ) * (X ^ (j - k) : ℚ[X]).coeff j = 0 :=
    sum_eq_zero fun k hk => by
      have := mem_Icc.1 hk; simp [coeff_X_pow, show j ≠ j - k by omega]
  have h2 : ∑ k ∈ Icc 1 i, (digit β x k : ℚ) * (X ^ (i - k) : ℚ[X]).coeff j = 0 :=
    sum_eq_zero fun k hk => by
      have := mem_Icc.1 hk; simp [coeff_X_pow, show j ≠ i - k by omega]
  simp only [witnessPoly, coeff_add, coeff_sub, coeff_C_mul, finsetSum_coeff, h1, h2]
  simp [coeff_X_pow, show j ≠ i by omega]

/-- Paper Proposition 7 (transcendental base): if `β > 1` is transcendental over `ℚ`, then no
rational `x ∈ (0,1)` has an eventually periodic greedy `β`-expansion. -/
theorem rat_not_mem_Per_of_transcendental {β : ℝ} (hβ : 1 < β) (hT : Transcendental ℚ β)
    {x : ℚ} (hx0 : 0 < x) (hx1 : x < 1) : (x : ℝ) ∉ Per β := by
  rintro ⟨-, i, j, hij, h⟩
  have hf := witnessPoly_aeval hβ hx0.le h
  have hzero : witnessPoly β x i j = 0 := by
    by_contra hne
    exact hT ⟨_, hne, hf⟩
  have := witnessPoly_coeff (β := β) (x := x) hij
  rw [hzero, coeff_zero] at this
  exact hx0.ne this

end Salem

-- #print axioms Salem.rat_not_mem_Per_of_transcendental
