import Mathlib
import Salem.Numbers

/-!
# Salem numbers of degree 4 (paper section 3.1, setup paragraph and Lemma 11)

For integers `a b` let `P = X^4 - a X^3 + b X^2 - a X + 1` (`quartic a b`, over `ℚ`; `quarticZ a b`
over `ℤ`). With `A(t) = t^2 - a t + (b - 2)` one has `P(x) = x^2 A(x + x⁻¹)`; the zeros of `A` are
`ρ = β + β⁻¹ > 2` and `σ = γ + γ̄ ∈ (-2, 2)`.
-/

namespace Salem

open Polynomial

/-- Paper section 3.1, setup: `P(x) = x^4 - a x^3 + b x^2 - a x + 1` over `ℤ`. -/
noncomputable def quarticZ (a b : ℤ) : ℤ[X] :=
  X ^ 4 - C a * X ^ 3 + C b * X ^ 2 - C a * X + 1

/-- Paper section 3.1, setup: `P(x) = x^4 - a x^3 + b x^2 - a x + 1` over `ℚ`. -/
noncomputable def quartic (a b : ℤ) : ℚ[X] :=
  X ^ 4 - C (a : ℚ) * X ^ 3 + C (b : ℚ) * X ^ 2 - C (a : ℚ) * X + 1

lemma quarticZ_map (a b : ℤ) : (quarticZ a b).map (Int.castRingHom ℚ) = quartic a b := by
  simp [quarticZ, quartic]

lemma quarticZ_monic (a b : ℤ) : (quarticZ a b).Monic := by
  unfold quarticZ; monicity!

lemma quartic_monic (a b : ℤ) : (quartic a b).Monic := by
  unfold quartic; monicity!

lemma quartic_natDegree (a b : ℤ) : (quartic a b).natDegree = 4 := by
  unfold quartic; compute_degree!

lemma aeval_quartic {L : Type*} [Field L] [Algebra ℚ L] (a b : ℤ) (x : L) :
    aeval x (quartic a b) = x ^ 4 - (a : L) * x ^ 3 + (b : L) * x ^ 2 - (a : L) * x + 1 := by
  simp [quartic]

/-- `P = (X^2 - ρ X + 1)(X^2 - σ X + 1)` whenever `ρ + σ = a` and `ρ σ = b - 2`. -/
lemma quartic_eq_mul {R : Type*} [CommRing R] (a b ρ σ x : R) (hs : a = ρ + σ)
    (hp : b - 2 = ρ * σ) :
    x ^ 4 - a * x ^ 3 + b * x ^ 2 - a * x + 1 = (x ^ 2 - ρ * x + 1) * (x ^ 2 - σ * x + 1) := by
  linear_combination (-x ^ 3 - x) * hs + x ^ 2 * hp

/-- A rational zero `p` of `A` splits `P` over `ℚ`. -/
lemma quartic_factor (a b : ℤ) (p : ℚ) (hp : p ^ 2 - a * p + (b - 2) = 0) :
    quartic a b = (X ^ 2 - C p * X + 1) * (X ^ 2 - C ((a : ℚ) - p) * X + 1) := by
  have hb : (b : ℚ) = 2 + p * (a - p) := by linarith
  unfold quartic
  rw [hb]
  simp only [C_add, C_mul, C_sub, map_ofNat]
  ring

/-- If `P` is irreducible over `ℚ`, `A` has no rational zero. -/
lemma not_root_of_irreducible {a b : ℤ} (h : Irreducible (quartic a b)) (p : ℚ) :
    p ^ 2 - a * p + (b - 2) ≠ 0 := by
  intro hp
  rw [quartic_factor a b p hp] at h
  have h1 : (X ^ 2 - C p * X + 1 : ℚ[X]).natDegree = 2 := by compute_degree!
  have h2 : (X ^ 2 - C ((a : ℚ) - p) * X + 1 : ℚ[X]).natDegree = 2 := by compute_degree!
  rcases h.isUnit_or_isUnit rfl with hu | hu
  · have := natDegree_eq_zero_of_isUnit hu; omega
  · have := natDegree_eq_zero_of_isUnit hu; omega

lemma irrational_of_irreducible {a b : ℤ} (h : Irreducible (quartic a b)) (x : ℝ)
    (hx : x ^ 2 - a * x + (b - 2) = 0) : Irrational x := by
  rintro ⟨q, rfl⟩
  exact not_root_of_irreducible h q (by exact_mod_cast hx)

/-- If `4 < σ²`, the quadratic `x² - σ x + 1` has a real root of absolute value `> 1`. -/
lemma exists_big_root {σ : ℝ} (h : 4 < σ ^ 2) : ∃ w : ℝ, 1 < |w| ∧ w ^ 2 - σ * w + 1 = 0 := by
  have hs := Real.sq_sqrt (show 0 ≤ σ ^ 2 - 4 by linarith)
  have hs0 := Real.sqrt_nonneg (σ ^ 2 - 4)
  set s := √(σ ^ 2 - 4)
  by_cases h2 : 2 < σ
  · refine ⟨(σ + s) / 2, ?_, by linear_combination (1 / 4) * hs⟩
    exact lt_of_lt_of_le (by linarith) (le_abs_self _)
  · have h3 : σ < -2 := by
      by_contra h3; push Not at h2 h3; nlinarith
    refine ⟨(σ - s) / 2, ?_, by linear_combination (1 / 4) * hs⟩
    exact lt_abs.2 (Or.inr (by linarith))

section forward

variable {a b : ℤ} {β : ℝ}

lemma salem_irreducible (hS : IsSalem β) (hP : minpoly ℚ β = quartic a b) :
    Irreducible (quartic a b) := by
  rw [← hP]; exact minpoly.irreducible hS.2.1.tower_top

lemma salem_root (hP : minpoly ℚ β = quartic a b) : aeval β (quartic a b) = 0 := by
  rw [← hP]; exact minpoly.aeval ℚ β

/-- `ρ = β + β⁻¹` is a zero of `A`. -/
lemma rho_root (hβ : 1 < β) (h : aeval β (quartic a b) = 0) :
    (β + β⁻¹) ^ 2 - a * (β + β⁻¹) + (b - 2) = 0 := by
  rw [aeval_quartic] at h
  have h0 : β ≠ 0 := by positivity
  have h2 : (β + β⁻¹) ^ 2 - a * (β + β⁻¹) + (b - 2)
      = (β ^ 4 - a * β ^ 3 + b * β ^ 2 - a * β + 1) / β ^ 2 := by
    field_simp; ring
  rw [h2, h, zero_div]

/-- Core of the forward direction: for a Salem number `β` with minimal polynomial `P`, the second
zero `σ = a - (β + β⁻¹)` of `A` lies in `(-2, 2)`. -/
lemma salem_sigma_bounds (hS : IsSalem β) (hP : minpoly ℚ β = quartic a b) :
    -2 < (a : ℝ) - (β + β⁻¹) ∧ (a : ℝ) - (β + β⁻¹) < 2 := by
  have hirr := salem_irreducible hS hP
  have hroot := salem_root hP
  obtain ⟨hβ, -, hconj, -⟩ := hS
  have hA := rho_root hβ hroot
  have hβ0 : β ≠ 0 := by positivity
  set ρ := β + β⁻¹ with hρ
  set σ := (a : ℝ) - ρ with hσ
  have hA2 : σ ^ 2 - a * σ + (b - 2) = 0 := by rw [hσ]; linear_combination hA
  have hρirr : Irrational ρ := irrational_of_irreducible hirr ρ hA
  have hσirr : Irrational σ := irrational_of_irreducible hirr σ hA2
  have hne : ρ ≠ σ := fun h => hρirr ⟨(a : ℚ) / 2, by push_cast; linarith⟩
  have hs2 : σ ^ 2 < 4 := by
    by_contra hge
    push Not at hge
    have h4 : 4 < σ ^ 2 := by
      refine lt_of_le_of_ne hge fun h => ?_
      have : (σ - 2) * (σ + 2) = 0 := by linear_combination -h
      rcases mul_eq_zero.1 this with h | h
      · exact hσirr ⟨2, by push_cast; linarith⟩
      · exact hσirr ⟨-2, by push_cast; linarith⟩
    obtain ⟨w, hw1, hw⟩ := exists_big_root h4
    have hwne : w ≠ β := by
      rintro rfl
      apply hne
      have : σ * w = w ^ 2 + 1 := by linarith
      have hi : w * w⁻¹ = 1 := mul_inv_cancel₀ hβ0
      rw [hρ]
      linear_combination (σ - w) * hi - w⁻¹ * this
    have hP0 : w ^ 4 - a * w ^ 3 + b * w ^ 2 - a * w + 1 = 0 := by
      rw [quartic_eq_mul (a : ℝ) b ρ σ w (by rw [hσ]; ring) (by rw [hσ]; linear_combination hA), hw,
        mul_zero]
    have hz : aeval (w : ℂ) (minpoly ℚ β) = 0 := by
      rw [hP, aeval_quartic]
      exact_mod_cast hP0
    have := hconj (w : ℂ) ⟨hz, fun h => hwne (by exact_mod_cast h)⟩
    rw [Complex.norm_real, Real.norm_eq_abs] at this
    linarith
  constructor <;> nlinarith

/-- Paper section 3.1, setup (⇒ direction): a Salem number of degree 4 with minimal polynomial
`P` forces `-2a-2 < b < 2a-2`, `b ≠ a+1`, `b ≠ -a+1`, `b ≠ 2`. -/
lemma quartic_conditions (hS : IsSalem β) (hP : minpoly ℚ β = quartic a b) :
    -2 * a - 2 < b ∧ b < 2 * a - 2 ∧ b ≠ a + 1 ∧ b ≠ -a + 1 ∧ b ≠ 2 := by
  have hirr := salem_irreducible hS hP
  have hroot := salem_root hP
  obtain ⟨h1, h2⟩ := salem_sigma_bounds hS hP
  have hβ := hS.1
  have hA := rho_root hβ hroot
  have hβ0 : β ≠ 0 := by positivity
  have hρ : 2 < β + β⁻¹ := by
    have : 0 < (β - 1) ^ 2 := by nlinarith
    have hi : β * β⁻¹ = 1 := mul_inv_cancel₀ hβ0
    nlinarith [inv_pos.2 (show 0 < β by linarith)]
  set ρ := β + β⁻¹
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have : (-2 * a - 2 : ℝ) < b := by nlinarith
    exact_mod_cast this
  · have : (b : ℝ) < 2 * a - 2 := by nlinarith
    exact_mod_cast this
  · intro h
    exact not_root_of_irreducible hirr 1 (by rw [h]; push_cast; ring)
  · intro h
    exact not_root_of_irreducible hirr (-1) (by rw [h]; push_cast; ring)
  · intro h
    exact not_root_of_irreducible hirr 0 (by rw [h]; push_cast; ring)

/-- If `P(k) < 0 < P(k+1)` for an integer `k ≥ 0`, then `⌊β⌋ = k`. -/
lemma floor_eq_of_sign (hS : IsSalem β) (hP : minpoly ℚ β = quartic a b) (k : ℤ) (hk : 0 ≤ k)
    (h1 : k ^ 4 - a * k ^ 3 + b * k ^ 2 - a * k + 1 < 0)
    (h2 : 0 < (k + 1) ^ 4 - a * (k + 1) ^ 3 + b * (k + 1) ^ 2 - a * (k + 1) + 1) :
    ⌊β⌋ = k := by
  have hroot := salem_root hP
  obtain ⟨hs1, hs2⟩ := salem_sigma_bounds hS hP
  have hβ := hS.1
  have hA := rho_root hβ hroot
  have hβ0 : β ≠ 0 := by positivity
  have hi : β * β⁻¹ = 1 := mul_inv_cancel₀ hβ0
  have hi1 : β⁻¹ < 1 := inv_lt_one_of_one_lt₀ hβ
  have hq : ∀ x : ℝ, x ^ 2 - (β + β⁻¹) * x + 1 = (x - β) * (x - β⁻¹) := fun x => by
    linear_combination (-1) * hi
  have hfac : ∀ x : ℝ, x ^ 4 - a * x ^ 3 + b * x ^ 2 - a * x + 1
      = (x - β) * (x - β⁻¹) * (x ^ 2 - (a - (β + β⁻¹)) * x + 1) := by
    intro x
    rw [quartic_eq_mul (a : ℝ) b (β + β⁻¹) (a - (β + β⁻¹)) x (by ring) (by linear_combination hA), hq]
  have hpos : ∀ x : ℝ, 0 < x ^ 2 - (a - (β + β⁻¹)) * x + 1 := fun x => by
    nlinarith [sq_nonneg (x - (a - (β + β⁻¹)) / 2)]
  have hk' : (0 : ℝ) ≤ k := by exact_mod_cast hk
  have h1' : (k : ℝ) ^ 4 - a * k ^ 3 + b * k ^ 2 - a * k + 1 < 0 := by exact_mod_cast h1
  have h2' : 0 < ((k : ℝ) + 1) ^ 4 - a * (k + 1) ^ 3 + b * (k + 1) ^ 2 - a * (k + 1) + 1 := by
    exact_mod_cast h2
  rw [Int.floor_eq_iff]
  constructor
  · by_contra hlt
    push Not at hlt
    have hp : 0 < ((k : ℝ) - β) * (k - β⁻¹) := mul_pos (by linarith) (by linarith)
    have := mul_pos hp (hpos k)
    linarith [hfac k]
  · by_contra hge
    push Not at hge
    have hp : ((k : ℝ) + 1 - β) * (k + 1 - β⁻¹) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
    have := mul_nonpos_of_nonpos_of_nonneg hp (hpos ((k : ℝ) + 1)).le
    linarith [hfac ((k : ℝ) + 1)]

/-- Paper Lemma 11 (보조정리 11, Boyd): for a Salem number `β` of degree 4 with minimal polynomial
`P = x^4 - a x^3 + b x^2 - a x + 1`,
`⌊β⌋ = a+1` if `-2a-1 ≤ b ≤ -a-1`; `a` if `-a ≤ b ≤ 0`; `a-1` if `1 ≤ b ≤ a`;
`a-2` if `a+2 ≤ b ≤ 2a-3`. (The side conditions `b ≠ -a+1`, `b ≠ 2` of the paper's Theorem 13 are
consequences of the hypotheses, see `quartic_conditions`.) -/
theorem floor_salem_quartic (hS : IsSalem β) (hP : minpoly ℚ β = quartic a b) :
    (-2 * a - 1 ≤ b → b ≤ -a - 1 → ⌊β⌋ = a + 1) ∧
    (-a ≤ b → b ≤ 0 → ⌊β⌋ = a) ∧
    (1 ≤ b → b ≤ a → ⌊β⌋ = a - 1) ∧
    (a + 2 ≤ b → b ≤ 2 * a - 3 → ⌊β⌋ = a - 2) := by
  obtain ⟨c1, c2, c3, c4, c5⟩ := quartic_conditions hS hP
  have ha : 1 ≤ a := by omega
  refine ⟨fun hb1 hb2 => ?_, fun hb1 hb2 => ?_, fun hb1 hb2 => ?_, fun hb1 hb2 => ?_⟩
  · refine floor_eq_of_sign hS hP (a + 1) (by omega) ?_ ?_
    · nlinarith [mul_nonneg (sq_nonneg (a + 1)) (show 0 ≤ -(a + 1 + b) by omega)]
    · nlinarith [mul_nonneg (sq_nonneg (a + 1 + 1)) (show 0 ≤ 2 * (a + 1 + 1) + b - 3 by omega)]
  · refine floor_eq_of_sign hS hP a (by omega) ?_ ?_
    · by_cases ha1 : a = 1
      · subst ha1
        have : b = -1 := by omega
        subst this; norm_num
      · have ha2 : 2 ≤ a := by omega
        nlinarith [mul_nonneg (sq_nonneg a) (show 0 ≤ -b by omega), mul_self_nonneg a]
    · nlinarith [mul_nonneg (sq_nonneg (a + 1)) (show 0 ≤ a + b by omega)]
  · refine floor_eq_of_sign hS hP (a - 1) (by omega) ?_ ?_
    · by_cases ha2 : a = 2
      · subst ha2
        have : b = 1 := by omega
        subst this; norm_num
      · have ha3 : 3 ≤ a := by omega
        nlinarith [mul_nonneg (sq_nonneg (a - 1)) (show 0 ≤ a - b by omega)]
    · nlinarith [mul_nonneg (sq_nonneg a) (show 0 ≤ b - 1 by omega)]
  · refine floor_eq_of_sign hS hP (a - 2) (by omega) ?_ ?_
    · nlinarith [mul_nonneg (sq_nonneg (a - 2)) (show 0 ≤ 2 * a - 3 - b by omega)]
    · nlinarith [mul_nonneg (sq_nonneg (a - 1)) (show 0 ≤ b - a - 2 by omega), sq_nonneg (a - 1)]

end forward

section backward

variable {a b : ℤ}

/-- Under the five conditions on `(a, b)`, `A(t) = t^2 - a t + (b - 2)` has no rational zero. -/
lemma no_rat_root (c1 : -2 * a - 2 < b) (c2 : b < 2 * a - 2) (c3 : b ≠ a + 1) (c4 : b ≠ -a + 1)
    (c5 : b ≠ 2) (q : ℚ) : q ^ 2 - a * q + (b - 2) ≠ 0 := by
  intro h
  have hint : IsIntegral ℤ q := by
    refine ⟨X ^ 2 - Polynomial.C a * X + Polynomial.C (b - 2), by monicity!, ?_⟩
    simp only [eval₂_add, eval₂_sub, eval₂_mul, eval₂_pow, eval₂_X, eval₂_C]
    simpa using h
  obtain ⟨k, hk⟩ := IsIntegrallyClosed.isIntegral_iff.1 hint
  rw [eq_intCast] at hk
  have hkz : k ^ 2 - a * k + (b - 2) = 0 := by
    have : (k : ℚ) ^ 2 - a * k + (b - 2) = 0 := by rw [hk]; exact h
    exact_mod_cast this
  have hb : b = a * k - k ^ 2 + 2 := by linarith
  have e1 : (k - 2) * (a - k - 2) < 0 := by nlinarith
  have e2 : 0 < (k + 2) * (a - k + 2) := by nlinarith
  rcases mul_neg_iff.1 e1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have h3 : 0 < a - k + 2 := by
      by_contra h3; push Not at h3; nlinarith
    obtain ⟨s, hs⟩ : ∃ s, s = a - k := ⟨_, rfl⟩
    have hs1 : -1 ≤ s := by omega
    have hs2 : s ≤ 1 := by omega
    have ha : a = k + s := by omega
    subst ha
    interval_cases s
    · exact c4 (by nlinarith)
    · exact c5 (by nlinarith)
    · exact c3 (by nlinarith)
  · have h3 : 0 < k + 2 := by
      by_contra h3; push Not at h3; nlinarith
    have hs1 : -1 ≤ k := by omega
    have hs2 : k ≤ 1 := by omega
    interval_cases k
    · exact c4 (by nlinarith)
    · exact c5 (by nlinarith)
    · exact c3 (by nlinarith)

/-- The zeros of `A` as real numbers: `ρ > 2`, `-2 < σ < 2`, `ρ + σ = a`, `ρ σ = b - 2`. -/
lemma exists_rho_sigma (c1 : -2 * a - 2 < b) (c2 : b < 2 * a - 2) :
    ∃ ρ σ : ℝ, 2 < ρ ∧ -2 < σ ∧ σ < 2 ∧ (a : ℝ) = ρ + σ ∧ (b : ℝ) - 2 = ρ * σ := by
  have ha : (0 : ℝ) < a := by
    have : 0 < a := by omega
    exact_mod_cast this
  have hb1 : (-2 * a - 2 : ℝ) < b := by exact_mod_cast c1
  have hb2 : (b : ℝ) < 2 * a - 2 := by exact_mod_cast c2
  set D : ℝ := (a : ℝ) ^ 2 - 4 * b + 8 with hD
  have hD1 : ((a : ℝ) - 4) ^ 2 < D := by rw [hD]; nlinarith
  have hD2 : D < ((a : ℝ) + 4) ^ 2 := by rw [hD]; nlinarith
  have hD0 : 0 ≤ D := by nlinarith [sq_nonneg ((a : ℝ) - 4)]
  have hs := Real.sq_sqrt hD0
  have hlow : |(a : ℝ) - 4| < √D := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg _) hD1
  have hup : √D < (a : ℝ) + 4 := (Real.sqrt_lt' (by linarith)).2 hD2
  obtain ⟨hl1, hl2⟩ := abs_lt.1 hlow
  refine ⟨((a : ℝ) + √D) / 2, ((a : ℝ) - √D) / 2, by linarith, by linarith, by linarith,
    by ring, ?_⟩
  nlinarith

/-- For `ρ > 2` there is a real `β > 1` with `β + β⁻¹ = ρ`. -/
lemma exists_beta {ρ : ℝ} (hρ : 2 < ρ) : ∃ β : ℝ, 1 < β ∧ β + β⁻¹ = ρ := by
  have h0 : 0 < ρ ^ 2 - 4 := by nlinarith
  have hs := Real.sq_sqrt h0.le
  have hpos := Real.sqrt_pos.2 h0
  refine ⟨(ρ + √(ρ ^ 2 - 4)) / 2, by linarith, ?_⟩
  set β := (ρ + √(ρ ^ 2 - 4)) / 2 with hβ
  have hmul : β * (ρ - β) = 1 := by rw [hβ]; nlinarith
  have : ρ - β = β⁻¹ := eq_inv_of_mul_eq_one_right hmul
  linarith

/-- A complex zero of `z^2 - σ z + 1` with `|σ| < 2` has modulus `1`. -/
lemma norm_eq_one_of_root {σ : ℝ} (h1 : -2 < σ) (h2 : σ < 2) {z : ℂ} (hz : z ^ 2 - σ * z + 1 = 0) :
    ‖z‖ = 1 := by
  have hre := congrArg Complex.re hz
  have him := congrArg Complex.im hz
  simp [pow_two] at hre him
  rw [Complex.norm_def, Complex.normSq_apply]
  rw [Real.sqrt_eq_one]
  by_cases hy : z.im = 0
  · exfalso
    rw [hy] at hre
    nlinarith [sq_nonneg (z.re - σ / 2)]
  · have hx : z.re = σ / 2 := by
      have : z.im * (2 * z.re - σ) = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · exact absurd h hy
      · linarith
    rw [hx] at hre ⊢
    nlinarith

lemma aeval_quad (m : ℚ[X]) (hm : m.Monic) (h2 : m.natDegree = 2) (x : ℝ) :
    aeval x m = x ^ 2 + (m.coeff 1 : ℝ) * x + (m.coeff 0 : ℝ) := by
  rw [aeval_eq_sum_range, h2]
  have : m.coeff 2 = 1 := by have := hm.coeff_natDegree; rwa [h2] at this
  simp [Finset.sum_range_succ, this, Algebra.smul_def]
  ring

/-- A quadratic rational factor of `P` having `β` as a zero would make `ρ = β + β⁻¹` rational. -/
lemma not_quadratic_factor {ρ σ β : ℝ} (hs : (a : ℝ) = ρ + σ) (hp : (b : ℝ) - 2 = ρ * σ)
    (hσ1 : -2 < σ) (hσ2 : σ < 2) (hβ : 1 < β) (hβρ : β + β⁻¹ = ρ) (hρirr : Irrational ρ)
    (m : ℚ[X]) (hm : m.Monic) (h2 : m.natDegree = 2) (hmβ : aeval β m = 0)
    (hdvd : m ∣ quartic a b) : False := by
  obtain ⟨n, hn⟩ := hdvd
  have hq := aeval_quad m hm h2
  set c1 : ℝ := (m.coeff 1 : ℝ) with hc1
  set c0 : ℝ := (m.coeff 0 : ℝ) with hc0
  rw [hq] at hmβ
  have hβ0 : β ≠ 0 := (by linarith : (0 : ℝ) < β).ne'
  have hi : β * β⁻¹ = 1 := mul_inv_cancel₀ hβ0
  have hβ'm : aeval (-c1 - β) m = 0 := by rw [hq]; linear_combination hmβ
  have hPβ' : aeval (-c1 - β) (quartic a b) = 0 := by rw [hn, map_mul, hβ'm, zero_mul]
  rw [aeval_quartic, quartic_eq_mul (a : ℝ) b ρ σ _ hs hp] at hPβ'
  have hpos : 0 < (-c1 - β) ^ 2 - σ * (-c1 - β) + 1 := by
    nlinarith [sq_nonneg ((-c1 - β) - σ / 2)]
  have hβ'q : (-c1 - β) ^ 2 - ρ * (-c1 - β) + 1 = 0 := by
    rcases mul_eq_zero.1 hPβ' with h | h
    · exact h
    · exact absurd h hpos.ne'
  have hβq : β ^ 2 - ρ * β + 1 = 0 := by rw [← hβρ]; linear_combination (-1) * hi
  have hprod : (β - (-c1 - β)) * (β + (-c1 - β) - ρ) = 0 := by
    linear_combination hβq - hβ'q
  rcases mul_eq_zero.1 hprod with h | h
  · apply hρirr
    have hβe : β = -c1 / 2 := by linarith
    refine ⟨-(m.coeff 1) / 2 + (-(m.coeff 1) / 2)⁻¹, ?_⟩
    push_cast
    rw [← hβρ, hβe]
  · apply hρirr
    refine ⟨-(m.coeff 1), ?_⟩
    push_cast
    linarith

/-- Paper section 3.1, setup (⇐ direction): under the five conditions, the largest real zero `β`
of `P` is a Salem number whose minimal polynomial over `ℚ` is `P` (in particular `P` is
irreducible). -/
theorem salem_of_conditions (c1 : -2 * a - 2 < b) (c2 : b < 2 * a - 2) (c3 : b ≠ a + 1)
    (c4 : b ≠ -a + 1) (c5 : b ≠ 2) : ∃ β : ℝ, IsSalem β ∧ minpoly ℚ β = quartic a b := by
  obtain ⟨ρ, σ, hρ2, hσ1, hσ2, hs, hp⟩ := exists_rho_sigma c1 c2
  obtain ⟨β, hβ1, hβρ⟩ := exists_beta hρ2
  have hβ0 : β ≠ 0 := (by linarith : (0 : ℝ) < β).ne'
  have hi : β * β⁻¹ = 1 := mul_inv_cancel₀ hβ0
  have hrootA : ρ ^ 2 - a * ρ + (b - 2) = 0 := by linear_combination hp - ρ * hs
  have hρirr : Irrational ρ := by
    rintro ⟨q, rfl⟩
    exact no_rat_root c1 c2 c3 c4 c5 q (by exact_mod_cast hrootA)
  have hroot : aeval β (quartic a b) = 0 := by
    rw [aeval_quartic, quartic_eq_mul (a : ℝ) b ρ σ β hs hp]
    have : β ^ 2 - ρ * β + 1 = 0 := by rw [← hβρ]; linear_combination (-1) * hi
    rw [this, zero_mul]
  have hint : IsIntegral ℚ β := ⟨quartic a b, quartic_monic a b, by rwa [← aeval_def]⟩
  have hdvd : minpoly ℚ β ∣ quartic a b := minpoly.dvd ℚ β hroot
  have hdeg : (minpoly ℚ β).natDegree ≤ 4 :=
    (natDegree_le_of_dvd hdvd (quartic_monic a b).ne_zero).trans (quartic_natDegree a b).le
  -- `2 ∣ [ℚ(β) : ℚ]` because `ℚ(ρ) ⊆ ℚ(β)` and `ρ` has degree 2
  have hdiv : 2 ∣ (minpoly ℚ β).natDegree := by
    set Aq : ℚ[X] := X ^ 2 - C (a : ℚ) * X + C ((b : ℚ) - 2) with hAq
    have hAmonic : Aq.Monic := by rw [hAq]; monicity!
    have hAdeg : Aq.natDegree = 2 := by rw [hAq]; compute_degree!
    have hAirr : Irreducible Aq := by
      refine irreducible_of_degree_le_three_of_not_isRoot (by rw [hAdeg]; simp) fun x hx => ?_
      refine no_rat_root c1 c2 c3 c4 c5 x ?_
      simpa [hAq, IsRoot] using hx
    have hAρ : aeval ρ Aq = 0 := by
      rw [hAq]; simp; linarith
    have hAmin : Aq = minpoly ℚ ρ := minpoly.eq_of_irreducible_of_monic hAirr hAρ hAmonic
    have hintρ : IsIntegral ℚ ρ := ⟨Aq, hAmonic, by rwa [← aeval_def]⟩
    have hle : IntermediateField.adjoin ℚ {ρ} ≤ IntermediateField.adjoin ℚ {β} := by
      rw [IntermediateField.adjoin_simple_le_iff, ← hβρ]
      exact add_mem (IntermediateField.mem_adjoin_simple_self ℚ β)
        (inv_mem (IntermediateField.mem_adjoin_simple_self ℚ β))
    have := IntermediateField.finrank_dvd_of_le_right hle
    rwa [IntermediateField.adjoin.finrank hintρ, IntermediateField.adjoin.finrank hint,
      ← hAmin, hAdeg] at this
  have hdpos : 0 < (minpoly ℚ β).natDegree := minpoly.natDegree_pos hint
  have hd2 : (minpoly ℚ β).natDegree ≠ 2 := fun h2 =>
    not_quadratic_factor hs hp hσ1 hσ2 hβ1 hβρ hρirr (minpoly ℚ β) (minpoly.monic hint) h2
      (minpoly.aeval ℚ β) hdvd
  have hd4 : (minpoly ℚ β).natDegree = 4 := by omega
  have hmeq : quartic a b = minpoly ℚ β :=
    eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint) (quartic_monic a b) hdvd
      (by rw [quartic_natDegree]; omega)
  have hPc : ∀ z : ℂ, aeval z (minpoly ℚ β) = 0 ↔
      (z ^ 2 - (ρ : ℂ) * z + 1) * (z ^ 2 - (σ : ℂ) * z + 1) = 0 := by
    intro z
    rw [← hmeq, aeval_quartic,
      quartic_eq_mul ((a : ℤ) : ℂ) (b : ℂ) ρ σ z (by exact_mod_cast hs) (by exact_mod_cast hp)]
  refine ⟨β, ⟨hβ1, ?_, ?_, ?_⟩, hmeq.symm⟩
  · exact (isIntegral_iff_exists_intPoly hint.isAlgebraic).2 ⟨quarticZ a b, by rw [quarticZ_map, hmeq]⟩
  · rintro z ⟨hz, hne⟩
    rcases mul_eq_zero.1 ((hPc z).1 hz) with h | h
    · have hβc : (β : ℂ) * (β : ℂ)⁻¹ = 1 := mul_inv_cancel₀ (by exact_mod_cast hβ0)
      have hρc : (ρ : ℂ) = (β : ℂ) + (β : ℂ)⁻¹ := by rw [← hβρ]; push_cast; rfl
      have h' : (z - β) * (z - (β : ℂ)⁻¹) = 0 := by
        rw [hρc] at h; linear_combination h + hβc
      rcases mul_eq_zero.1 h' with h1 | h1
      · exact absurd (sub_eq_zero.1 h1) hne
      · rw [sub_eq_zero.1 h1, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
        exact inv_le_one_of_one_le₀ hβ1.le
    · exact (norm_eq_one_of_root hσ1 hσ2 h).le
  · have ht : 0 < 4 - σ ^ 2 := by nlinarith
    have hts := Real.sq_sqrt ht.le
    have htp := Real.sqrt_pos.2 ht
    set t := √(4 - σ ^ 2)
    set z0 : ℂ := ⟨σ / 2, t / 2⟩ with hz0
    have hz0r : z0 ^ 2 - (σ : ℂ) * z0 + 1 = 0 := by
      apply Complex.ext <;> simp [hz0, pow_two] <;> nlinarith
    refine ⟨z0, ⟨(hPc z0).2 (by rw [hz0r, mul_zero]), fun h => ?_⟩,
      norm_eq_one_of_root hσ1 hσ2 hz0r⟩
    have := congrArg Complex.im h
    simp [hz0] at this
    linarith

/-- Paper section 3.1, setup: `P = x^4 - a x^3 + b x^2 - a x + 1` is the minimal polynomial over
`ℚ` of a Salem number (necessarily of degree 4) if and only if `-2a-2 < b < 2a-2`, `b ≠ a+1`,
`b ≠ -a+1` (`b ≠ ±a+1` in the paper), `b ≠ 2`. -/
theorem quartic_salem_iff (a b : ℤ) :
    (∃ β : ℝ, IsSalem β ∧ minpoly ℚ β = quartic a b) ↔
      (-2 * a - 2 < b ∧ b < 2 * a - 2 ∧ b ≠ a + 1 ∧ b ≠ -a + 1 ∧ b ≠ 2) := by
  constructor
  · rintro ⟨β, hS, hP⟩
    exact quartic_conditions hS hP
  · rintro ⟨c1, c2, c3, c4, c5⟩
    exact salem_of_conditions c1 c2 c3 c4 c5

end backward

end Salem
