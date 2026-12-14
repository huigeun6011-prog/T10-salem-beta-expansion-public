import Mathlib
import Salem.SalemNumber
import Salem.Quartic
import Salem.BoydSmall
import Salem.BoydLarge

/-!
# Boyd's theorem, final form (paper section 3.1, Theorem 13 / 정리 13)

Assembles `boyd_cases_i_ii_iii` (BoydSmall), `boydLarge` (BoydLarge) and the setup of section 3.1:
every Salem number of degree 4 has minimal polynomial `x^4 - a x^3 + b x^2 - a x + 1` with
integers `a b`.
-/

namespace Salem

open Polynomial

/-- The minimal polynomial of a Salem number divides its reverse polynomial (roots closed under
inversion, `aeval_inv_minpoly_eq_zero`). -/
lemma minpoly_dvd_reverse {β : ℝ} (hS : IsSalem β) :
    minpoly ℚ β ∣ (minpoly ℚ β).reverse := by
  have hβ := hS.1
  have hint := hS.2.1
  set m := minpoly ℚ β with hm
  have hirr : Irreducible m := minpoly.irreducible hint.tower_top
  have hz : aeval (β : ℂ) m = 0 := by
    rw [← Complex.coe_algebraMap, aeval_algebraMap_apply, minpoly.aeval, map_zero]
  have hz0 : (β : ℂ) ≠ 0 := by exact_mod_cast (by linarith : β ≠ 0)
  have hw : aeval (β : ℂ)⁻¹ m = 0 := aeval_inv_minpoly_eq_zero hS hz
  have hrev : aeval (β : ℂ)⁻¹ m.reverse = 0 := by
    let : Invertible (β : ℂ) := invertibleOfNonzero hz0
    have := (eval₂_reverse_eq_zero_iff (algebraMap ℚ ℂ) (β : ℂ) m).2 (by simpa [aeval_def] using hz)
    simpa [aeval_def] using this
  have h1 : minpoly ℚ (β : ℂ)⁻¹ = m :=
    (minpoly.eq_of_irreducible_of_monic hirr hw (minpoly.monic hint.tower_top)).symm
  have := minpoly.dvd ℚ (β : ℂ)⁻¹ hrev
  rwa [h1] at this

/-- Paper section 3.1, setup: a Salem number `β` with `deg m_β = 4` has
`m_β = x^4 - a x^3 + b x^2 - a x + 1` for some integers `a, b`. -/
theorem salem_minpoly_quartic {β : ℝ} (hS : IsSalem β) (h4 : (minpoly ℚ β).natDegree = 4) :
    ∃ a b : ℤ, minpoly ℚ β = quartic a b := by
  have hint := hS.2.1
  have hmon : (minpoly ℚ β).Monic := minpoly.monic hint.tower_top
  have hirr : Irreducible (minpoly ℚ β) := minpoly.irreducible hint.tower_top
  have hc0 : (minpoly ℚ β).coeff 0 ≠ 0 :=
    minpoly.coeff_zero_ne_zero (A := ℚ) (x := β) hint.tower_top (by linarith [hS.1])
  have hdvd := minpoly_dvd_reverse hS
  obtain ⟨p, hp⟩ := (isIntegral_iff_exists_intPoly hint.tower_top.isAlgebraic).1 hint
  set m := minpoly ℚ β with hm
  have hrevdeg : m.reverse.natDegree = 4 := by
    rw [reverse_natDegree, natTrailingDegree_eq_zero.2 (Or.inr hc0), h4]
  obtain ⟨q, hq⟩ := hdvd
  have hq0 : q ≠ 0 := by
    rintro rfl
    rw [mul_zero, reverse_eq_zero] at hq
    exact hmon.ne_zero hq
  have hqd : q.natDegree = 0 := by
    have := natDegree_mul hmon.ne_zero hq0
    rw [← hq, hrevdeg, h4] at this
    omega
  set c := q.coeff 0 with hc
  have hqC : q = C c := eq_C_of_natDegree_eq_zero hqd
  have hrel : ∀ i, i ≤ 4 → m.coeff (4 - i) = m.coeff i * c := by
    intro i hi
    have := congrArg (fun f => f.coeff i) hq
    simp only [coeff_reverse, h4, hqC, coeff_mul_C] at this
    rwa [revAt_le (by omega)] at this
  have h4c : m.coeff 4 = 1 := by simpa [h4] using hmon.coeff_natDegree
  have r0 := hrel 0 (by omega)
  have r4 := hrel 4 (by omega)
  have r1 := hrel 1 (by omega)
  have r2 := hrel 2 (by omega)
  have r3 := hrel 3 (by omega)
  simp only [Nat.sub_zero, Nat.sub_self, show 4 - 1 = 3 from rfl, show 4 - 2 = 2 from rfl,
    show 4 - 3 = 1 from rfl] at r0 r1 r2 r3 r4
  have hcc : c = m.coeff 0 := by rw [h4c] at r4; linarith
  have hsq : m.coeff 0 * m.coeff 0 = 1 := by rw [hcc] at r0; rw [h4c] at r0; linarith
  have hc1 : c = 1 := by
    rcases mul_self_eq_one_iff.1 hsq with h | h
    · rw [hcc, h]
    · exfalso
      have hcm : c = -1 := by rw [hcc, h]
      -- then `1` is a root of `m`
      have hev : m.eval 1 = 0 := by
        rw [eval_eq_sum_range' (n := 5) (by omega)]
        simp [Finset.sum_range_succ]
        rw [hcm] at r1 r2 r3 r4
        rw [h] at r4
        linarith
      have : aeval (algebraMap ℚ ℂ 1) m = 0 := by
        rw [aeval_algebraMap_apply]
        simp [aeval_def, hev]
      have h1 : m.natDegree = 1 := natDegree_eq_one_of_root_rat hint 1 this
      omega
  rw [hc1] at r1 r3
  have hpc : ∀ i, m.coeff i = (p.coeff i : ℚ) := fun i => by
    rw [← hp, coeff_map]; rfl
  refine ⟨-(p.coeff 3), p.coeff 2, ?_⟩
  ext i
  have hq' : ∀ i, (quartic (-(p.coeff 3)) (p.coeff 2)).coeff i =
      (if i = 4 then 1 else 0) + (if i = 3 then (p.coeff 3 : ℚ) else 0) +
      (if i = 2 then (p.coeff 2 : ℚ) else 0) + (if i = 1 then (p.coeff 3 : ℚ) else 0) +
      (if i = 0 then 1 else 0) := by
    intro i
    simp [quartic, coeff_X_pow, coeff_X, coeff_one, eq_comm]
  rw [hq' i]
  by_cases hi : i ≤ 4
  · have e4 : p.coeff 4 = 1 := by exact_mod_cast (hpc 4).symm.trans h4c
    have e0 : p.coeff 0 = 1 := by
      have : m.coeff 0 = 1 := by rw [r4, h4c, hc1]; norm_num
      exact_mod_cast (hpc 0).symm.trans this
    have e1 : p.coeff 1 = p.coeff 3 := by
      have : m.coeff 1 = m.coeff 3 := by rw [r3]; ring
      exact_mod_cast ((hpc 1).symm.trans this).trans (hpc 3)
    interval_cases i <;> simp [hpc, e0, e1, e4]
  · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
    simp [show i ≠ 4 by omega, show i ≠ 3 by omega, show i ≠ 2 by omega, show i ≠ 1 by omega,
      show i ≠ 0 by omega]

/-- The ranges of `b` in the four cases of Paper Theorem 13 (with the two sub-cases of (i)). -/
def BoydRange (a b : ℤ) : Prop :=
  b = -2 * a - 1 ∨ (-2 * a - 1 < b ∧ b ≤ -a - 1) ∨ (-a ≤ b ∧ b ≤ 0) ∨ (1 ≤ b ∧ b ≤ a) ∨
    (a + 2 ≤ b ∧ b ≤ 2 * a - 3)

/-- Paper Theorem 13 (정리 13): the covering of `b` by the ranges of the four cases. For `a, b`
satisfying the conditions of section 3.1 exactly one range applies. -/
lemma boyd_ranges_exact {a b : ℤ} (c1 : -2 * a - 2 < b) (c2 : b < 2 * a - 2) (c3 : b ≠ a + 1)
    (c4 : b ≠ -a + 1) (c5 : b ≠ 2) :
    (b = -2 * a - 1 ∨ (-2 * a - 1 < b ∧ b ≤ -a - 1) ∨ (-a ≤ b ∧ b ≤ 0) ∨ (1 ≤ b ∧ b ≤ a) ∨
      (a + 2 ≤ b ∧ b ≤ 2 * a - 3)) ∧
    (b = -2 * a - 1 → ¬(-2 * a - 1 < b ∧ b ≤ -a - 1) ∧ ¬(-a ≤ b ∧ b ≤ 0) ∧ ¬(1 ≤ b ∧ b ≤ a) ∧
      ¬(a + 2 ≤ b ∧ b ≤ 2 * a - 3)) ∧
    ((-2 * a - 1 < b ∧ b ≤ -a - 1) → ¬(-a ≤ b ∧ b ≤ 0) ∧ ¬(1 ≤ b ∧ b ≤ a) ∧
      ¬(a + 2 ≤ b ∧ b ≤ 2 * a - 3)) ∧
    ((-a ≤ b ∧ b ≤ 0) → ¬(1 ≤ b ∧ b ≤ a) ∧ ¬(a + 2 ≤ b ∧ b ≤ 2 * a - 3)) ∧
    ((1 ≤ b ∧ b ≤ a) → ¬(a + 2 ≤ b ∧ b ≤ 2 * a - 3)) := by
  omega

/-- The conclusion of Boyd's theorem for an arbitrary digit sequence `c : ℕ → ℕ` (1-indexed) and
period `p`; `BoydExpansion β W p` is the case `c = bsSeq W`. -/
def BoydExpansionFn (β : ℝ) (c : ℕ → ℕ) (p : ℕ) : Prop :=
  (∀ n, 1 ≤ n → digit β 1 n = c n) ∧
  (∀ n, 1 ≤ n → orbit β 1 (n + p) = orbit β 1 n) ∧
  (∀ q, 0 < q → q < p → ¬ ∀ n, 2 ≤ n → digit β 1 (n + q) = digit β 1 n)

lemma BoydExpansion.fn {β : ℝ} {W : List ℤ} {p : ℕ} (h : BoydExpansion β W p) :
    BoydExpansionFn β (bsSeq W) p := h

/-- Paper Theorem 13 (정리 13), full statement (section 3.1). Let `β` be a Salem number with
`deg m_β = 4`. Then `m_β = x^4 - a x^3 + b x^2 - a x + 1` with integers `a, b` satisfying the
conditions of section 3.1, exactly one of the ranges of `b` in (i)-(iv) applies, and in that case
`c_1 = ⌊β⌋` and the expansion of `1` is `(c_1 : c_2, …, c_{p+1})` with `c`, `p` as in the paper
(pre-period 1, period `p`, least period `p`). In case (iv), `k ≥ 2` is the index with
`b_{k-1} < b ≤ b_k`, `b_k = (2a-2) - (a-3)/k`, and the digits are `blDigit a b k`. -/
theorem boyd_theorem {β : ℝ} (hS : IsSalem β) (h4 : (minpoly ℚ β).natDegree = 4) :
    ∃ a b : ℤ, minpoly ℚ β = quartic a b ∧
      (-2 * a - 2 < b ∧ b < 2 * a - 2 ∧ b ≠ a + 1 ∧ b ≠ -a + 1 ∧ b ≠ 2) ∧
      (b = -2 * a - 1 ∨ (-2 * a - 1 < b ∧ b ≤ -a - 1) ∨ (-a ≤ b ∧ b ≤ 0) ∨ (1 ≤ b ∧ b ≤ a) ∨
        (a + 2 ≤ b ∧ b ≤ 2 * a - 3)) ∧
      (b = -2 * a - 1 → ⌊β⌋ = a + 1 ∧ BoydExpansion β (bsW11 a) 9) ∧
      ((-2 * a - 1 < b ∧ b ≤ -a - 1) → ⌊β⌋ = a + 1 ∧ BoydExpansion β (bsW12 a b) 5) ∧
      ((-a ≤ b ∧ b ≤ 0) → ⌊β⌋ = a ∧ BoydExpansion β (bsW2 a b) 3) ∧
      ((1 ≤ b ∧ b ≤ a) → ⌊β⌋ = a - 1 ∧ BoydExpansion β (bsW3 a b) 4) ∧
      ((a + 2 ≤ b ∧ b ≤ 2 * a - 3) → ⌊β⌋ = a - 2 ∧ ∃ k : ℕ, 2 ≤ k ∧
        ((2 * a - 2 : ℚ) - (a - 3) / ((k : ℚ) - 1) < b ∧ (b : ℚ) ≤ (2 * a - 2) - (a - 3) / k) ∧
        BoydExpansionFn β (blDigit a b k) (2 * k + 2)) := by
  obtain ⟨a, b, hP⟩ := salem_minpoly_quartic hS h4
  obtain ⟨c1, c2, c3, c4, c5⟩ := quartic_conditions hS hP
  obtain ⟨f1, f2, f3, f4⟩ := floor_salem_quartic hS hP
  obtain ⟨d1, d2, d3, d4⟩ := boyd_cases_i_ii_iii hS hP
  refine ⟨a, b, hP, ⟨c1, c2, c3, c4, c5⟩, (boyd_ranges_exact c1 c2 c3 c4 c5).1, ?_, ?_, ?_, ?_, ?_⟩
  · intro h; exact ⟨f1 (by omega) (by omega), d1 h⟩
  · rintro ⟨h1, h2⟩; exact ⟨f1 (by omega) h2, d2 h1 h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨f2 h1 h2, d3 h1 h2 c4⟩
  · rintro ⟨h1, h2⟩; exact ⟨f3 h1 h2, d4 h1 h2 c5⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨k, hk, hk1, hk0⟩ := boydLarge_exists_k h1 h2
    exact ⟨f4 h1 h2, k, hk, (boydLarge_cond_iff hk).2 ⟨hk1, hk0⟩, boydLarge hS hP h1 h2 hk hk1 hk0⟩

/-- Paper Theorem 13 (정리 13), consequences: for a degree-4 Salem number the orbit of `1` is
periodic from index `1` on with a period `p > 0` that is the least period of the digits (from
index `2`), and `p ∈ {3, 5, 9}` or `p` is even with `p ≥ 4`. -/
theorem boyd_period {β : ℝ} (hS : IsSalem β) (h4 : (minpoly ℚ β).natDegree = 4) :
    ∃ p : ℕ, 0 < p ∧ (∀ n, 1 ≤ n → orbit β 1 (n + p) = orbit β 1 n) ∧
      (∀ q, 0 < q → q < p → ¬ ∀ n, 2 ≤ n → digit β 1 (n + q) = digit β 1 n) ∧
      (p = 3 ∨ p = 5 ∨ p = 9 ∨ (Even p ∧ 4 ≤ p)) := by
  obtain ⟨a, b, -, -, hr, h1, h2, h3, h4', h5⟩ := boyd_theorem hS h4
  have key : ∀ {c : ℕ → ℕ} {p : ℕ}, BoydExpansionFn β c p → 0 < p → (p = 3 ∨ p = 5 ∨ p = 9 ∨ (Even p ∧ 4 ≤ p)) →
      ∃ p : ℕ, 0 < p ∧ (∀ n, 1 ≤ n → orbit β 1 (n + p) = orbit β 1 n) ∧
      (∀ q, 0 < q → q < p → ¬ ∀ n, 2 ≤ n → digit β 1 (n + q) = digit β 1 n) ∧
      (p = 3 ∨ p = 5 ∨ p = 9 ∨ (Even p ∧ 4 ≤ p)) :=
    fun h hp hq => ⟨_, hp, h.2.1, h.2.2, hq⟩
  rcases hr with h | h | h | h | h
  · exact key (h1 h).2.fn (by norm_num) (by simp)
  · exact key (h2 h).2.fn (by norm_num) (by simp)
  · exact key (h3 h).2.fn (by norm_num) (by simp)
  · exact key (h4' h).2.fn (by norm_num) (Or.inr (Or.inr (Or.inr ⟨⟨2, rfl⟩, le_rfl⟩)))
  · obtain ⟨-, k, hk, -, hB⟩ := h5 h
    exact key hB (by omega) (Or.inr (Or.inr (Or.inr ⟨⟨k + 1, by ring⟩, by omega⟩)))

/-- Paper Theorem 13 (정리 13), consequence (pre-period 1): for a degree-4 Salem number `β` the orbit
of `1` is eventually periodic with pre-period exactly `1`: `x_{1+p} = x_1` for some `p > 0`
(so `x_i = x_j` for some `i < j`), while `x_0 = 1` never recurs. -/
theorem boyd_preperiod_one {β : ℝ} (hS : IsSalem β) (h4 : (minpoly ℚ β).natDegree = 4) :
    (∃ p : ℕ, 0 < p ∧ orbit β 1 (1 + p) = orbit β 1 1) ∧
    (∃ i j : ℕ, i < j ∧ orbit β 1 i = orbit β 1 j) ∧ (∀ j, 0 < j → orbit β 1 j ≠ orbit β 1 0) := by
  obtain ⟨p, hp, hper, -⟩ := boyd_period hS h4
  refine ⟨⟨p, hp, by simpa [add_comm] using hper 1 le_rfl⟩, ⟨1, 1 + p, by omega, ?_⟩, ?_⟩
  · simpa [add_comm] using (hper 1 le_rfl).symm
  · intro j hj h
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    rw [orbit_succ, orbit_zero] at h
    exact absurd h (Int.fract_lt_one _).ne

end Salem
