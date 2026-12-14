import Salem.Defs
import Salem.Numbers

/-!
# Pisot bases (paper section 2.6, Lemma 8 and Theorem 9)

`K = ℚ(β)` is `IntermediateField.adjoin ℚ {β} : IntermediateField ℚ ℝ`, viewed as a type.
Embeddings `σ_i : ℚ(β) → ℂ` are all ring homomorphisms `K →+* ℂ` (there are `d` of them, one per
root of `m_β`; each sends `β` to a root of `m_β`).
-/

namespace Salem

open Finset Polynomial IntermediateField

/-- `ℚ(β) ⊂ ℝ` as a subfield of the reals. -/
noncomputable abbrev QB (β : ℝ) : IntermediateField ℚ ℝ := IntermediateField.adjoin ℚ {β}

section lemma5

variable {β : ℝ}

/-- For an algebraic integer `β`, `ℚ(β)` is a number field. -/
lemma numberField_adjoin (hβ : IsIntegral ℤ β) : NumberField (QB β) := by
  have : FiniteDimensional ℚ (QB β) :=
    IntermediateField.adjoin.finiteDimensional (hβ.tower_top)
  exact ⟨⟩

/-- Paper Lemma 8 (보조정리 8, finiteness): if `β` is an algebraic integer, then for every `H` the set
`{z ∈ ℤ[β] : |σ(z)| ≤ H for every embedding σ : ℚ(β) → ℂ}` is finite. Here `ℤ[β]` is
`Algebra.adjoin ℤ {β}` inside `ℚ(β)`. This is derived from Mathlib's
`NumberField.Embeddings.finite_of_norm_le`, which allows every algebraic integer of `ℚ(β)`. -/
theorem finite_adjoin_norm_le (hβ : IsIntegral ℤ β) (H : ℝ) :
    {z : QB β | z ∈ Algebra.adjoin ℤ {IntermediateField.AdjoinSimple.gen ℚ β} ∧
      ∀ σ : QB β →+* ℂ, ‖σ z‖ ≤ H}.Finite := by
  have := numberField_adjoin hβ
  have hg : IsIntegral ℤ (IntermediateField.AdjoinSimple.gen ℚ β) := by
    rw [← isIntegral_algebraMap_iff (A := QB β) (B := ℝ)]
    simpa using hβ
  refine (NumberField.Embeddings.finite_of_norm_le (QB β) ℂ H).subset ?_
  rintro z ⟨hz, h⟩
  exact ⟨adjoin_le_integralClosure hg hz, h⟩

end lemma5

section thm6

variable {β : ℝ}

lemma beta_mem_QB (β : ℝ) : β ∈ QB β := IntermediateField.mem_adjoin_simple_self ℚ β

/-- The partial sum `∑_{k=1}^n d_k β^{n-k}` lies in `ℚ(β)`. -/
lemma digitSum_mem (β x : ℝ) (n : ℕ) :
    ∑ k ∈ Icc 1 n, (digit β x k : ℝ) * β ^ (n - k) ∈ QB β :=
  sum_mem fun _ _ => mul_mem (_root_.natCast_mem _ _) (pow_mem (beta_mem_QB β) _)

/-- All `x_n` lie in `ℚ(β)` when `x` does. -/
lemma orbit_mem_QB (hβ : 0 ≤ β) {x : ℝ} (hx0 : 0 ≤ x) (hx : x ∈ QB β) (n : ℕ) :
    orbit β x n ∈ QB β := by
  rw [orbit_eq hβ hx0]
  exact sub_mem (mul_mem (pow_mem (beta_mem_QB β) n) hx) (digitSum_mem β x n)

/-- (⊂) of Theorem 9: a point with a repeating orbit lies in `ℚ(β)`. -/
lemma mem_QB_of_mem_Per (hβ : 1 < β) {x : ℝ} (hx : x ∈ Per β) : x ∈ QB β := by
  obtain ⟨⟨hx0, hx1⟩, i, j, hij, h⟩ := hx
  have hβ0 : 0 ≤ β := by linarith
  have hi := orbit_eq hβ0 hx0 i
  have hj := orbit_eq hβ0 hx0 j
  have hne : β ^ j - β ^ i ≠ 0 :=
    sub_ne_zero.2 (pow_right_strictMono₀ hβ hij).ne'
  have hx' : x = (∑ k ∈ Icc 1 j, (digit β x k : ℝ) * β ^ (j - k)
      - ∑ k ∈ Icc 1 i, (digit β x k : ℝ) * β ^ (i - k)) / (β ^ j - β ^ i) := by
    field_simp
    linarith
  rw [hx']
  exact div_mem (sub_mem (digitSum_mem β x j) (digitSum_mem β x i))
    (sub_mem (pow_mem (beta_mem_QB β) j) (pow_mem (beta_mem_QB β) i))

/-- A ring homomorphism `ℚ(β) → ℂ` that fixes `β` is the inclusion `ℚ(β) ⊂ ℝ ⊂ ℂ`. -/
lemma embedding_eq_of_gen {β : ℝ} (φ : QB β →+* ℂ)
    (h : φ (IntermediateField.AdjoinSimple.gen ℚ β) = (β : ℂ)) (a : QB β) :
    φ a = ((a : ℝ) : ℂ) := by
  have key : φ.toRatAlgHom =
      (IsScalarTower.toAlgHom ℚ ℝ ℂ).comp (QB β).val := by
    apply IntermediateField.adjoin_algHom_ext
    intro y hy
    obtain rfl : y = β := hy
    exact h
  exact congrArg (fun f : QB β →ₐ[ℚ] ℂ => f a) key

/-- Every embedding sends `β` to a root of `m_β`. -/
lemma embedding_gen_root {β : ℝ} (φ : QB β →+* ℂ) :
    aeval (φ (IntermediateField.AdjoinSimple.gen ℚ β)) (minpoly ℚ β) = 0 := by
  have := Polynomial.aeval_algHom_apply φ.toRatAlgHom (IntermediateField.AdjoinSimple.gen ℚ β)
    (minpoly ℚ β)
  simp only [RingHom.toRatAlgHom_apply] at this
  rw [this, IntermediateField.aeval_gen_minpoly, map_zero]

/-- (⊃) of Theorem 9. -/
theorem mem_Per_of_isPisot (hP : IsPisot β) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1)
    (hxK : x ∈ QB β) : x ∈ Per β := by
  obtain ⟨hβ1, hint, hconj⟩ := hP
  have hβ0 : 0 ≤ β := by linarith
  have hNF := numberField_adjoin hint
  have hgint : IsIntegral ℤ (IntermediateField.AdjoinSimple.gen ℚ β) := by
    rw [← isIntegral_algebraMap_iff (A := QB β) (B := ℝ)]
    simpa using hint
  set g : QB β := IntermediateField.AdjoinSimple.gen ℚ β with hg
  let o : ℕ → QB β := fun n => ⟨orbit β x n, orbit_mem_QB hβ0 hx0 hxK n⟩
  obtain ⟨y, hy0, hyint⟩ : ∃ y : ℤ, y ≠ 0 ∧ IsIntegral ℤ (y • (o 0)) := by
    have : IsAlgebraic ℤ (o 0) :=
      (IsFractionRing.isAlgebraic_iff ℤ ℚ (QB β)).mpr (.of_finite ℚ _)
    exact this.exists_integral_multiple
  let z : ℕ → QB β := fun n => (y : QB β) * o n
  have hrec : ∀ n, z (n + 1) = g * z n - (y : QB β) * (digit β x (n + 1) : QB β) := by
    intro n
    apply Subtype.ext
    have h := mul_orbit_eq hβ0 hx0 n
    simp only [z, o, hg]
    push_cast
    have : orbit β x (n + 1) = β * orbit β x n - digit β x (n + 1) := by linarith
    rw [this]
    simp
    ring
  have hzint : ∀ n, IsIntegral ℤ (z n) := by
    intro n
    induction n with
    | zero => simpa [z, zsmul_eq_mul] using hyint
    | succ n ih =>
      rw [hrec]
      refine (hgint.mul ih).sub (IsIntegral.mul ?_ ?_)
      · simpa using isIntegral_algebraMap (R := ℤ) (A := QB β) (x := y)
      · simpa using isIntegral_algebraMap (R := ℤ) (A := QB β) (x := (digit β x (n + 1) : ℤ))
  have hbound : ∀ φ : QB β →+* ℂ, ∃ C : ℝ, ∀ n, ‖φ (z n)‖ ≤ C := by
    intro φ
    by_cases hφ : φ g = (β : ℂ)
    · refine ⟨|(y : ℝ)|, fun n => ?_⟩
      rw [embedding_eq_of_gen φ hφ]
      have hz : ((z n : QB β) : ℝ) = y * orbit β x n := by simp [z, o]
      rw [hz, Complex.norm_real, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (orbit_nonneg β x n hx0)]
      calc |(y : ℝ)| * orbit β x n ≤ |(y : ℝ)| * 1 := by
            gcongr; exact (orbit_lt_one β x n hx1).le
        _ = _ := mul_one _
    · have hr : ‖φ g‖ < 1 := hconj _ ⟨embedding_gen_root φ, hφ⟩
      have hr0 : 0 ≤ ‖φ g‖ := norm_nonneg _
      set D : ℝ := (⌈β⌉₊ : ℝ) with hD
      refine ⟨max ‖φ (z 0)‖ (|(y : ℝ)| * D / (1 - ‖φ g‖)), fun n => ?_⟩
      induction n with
      | zero => exact le_max_left _ _
      | succ n ih =>
        have hdig : (digit β x (n + 1) : ℝ) ≤ D := by
          rw [hD]
          exact_mod_cast (digit_lt_ceil (β := β) (by linarith) hx0 hx1 (n + 1)).le
        have hstep : ‖φ (z (n + 1))‖ ≤ ‖φ g‖ * ‖φ (z n)‖ + |(y : ℝ)| * D := by
          rw [hrec]
          simp only [map_sub, map_mul, map_natCast, map_intCast]
          refine (norm_sub_le _ _).trans (add_le_add (norm_mul _ _).le ?_)
          rw [norm_mul, Complex.norm_intCast, Complex.norm_natCast]
          gcongr
        have hM : |(y : ℝ)| * D ≤ (1 - ‖φ g‖) * max ‖φ (z 0)‖ (|(y : ℝ)| * D / (1 - ‖φ g‖)) := by
          have := le_max_right ‖φ (z 0)‖ (|(y : ℝ)| * D / (1 - ‖φ g‖))
          rw [div_le_iff₀ (by linarith)] at this
          linarith
        have := mul_le_mul_of_nonneg_left ih hr0
        nlinarith
  choose C hC using hbound
  obtain ⟨B, hB⟩ := (Set.finite_range C).bddAbove
  have hfin := NumberField.Embeddings.finite_of_norm_le (QB β) ℂ B
  obtain ⟨i, j, hij, h⟩ := Set.Finite.exists_lt_map_eq_of_forall_mem (f := z)
    (t := {a : QB β | IsIntegral ℤ a ∧ ∀ φ : QB β →+* ℂ, ‖φ a‖ ≤ B})
    (fun n => ⟨hzint n, fun φ => (hC φ n).trans (hB ⟨φ, rfl⟩)⟩) hfin
  refine ⟨⟨hx0, hx1⟩, i, j, hij, ?_⟩
  have hy : (y : QB β) ≠ 0 := by exact_mod_cast hy0
  have h2 : o i = o j := mul_left_cancel₀ hy h
  exact congrArg Subtype.val h2

/-- Paper Theorem 9 (정리 9, Pisot): if `β` is a Pisot number, then
`Per(β) = ℚ(β) ∩ [0,1)`. -/
theorem Per_eq_of_isPisot (hP : IsPisot β) :
    Per β = {x : ℝ | x ∈ Set.Ico (0 : ℝ) 1 ∧ x ∈ IntermediateField.adjoin ℚ {β}} := by
  ext x
  constructor
  · intro hx
    exact ⟨hx.1, mem_QB_of_mem_Per hP.1 hx⟩
  · rintro ⟨⟨hx0, hx1⟩, hxK⟩
    exact mem_Per_of_isPisot hP hx0 hx1 hxK

/-- Paper Theorem 9 (정리 9), special case (stated in the paper after Theorem 9): for a Pisot number
`β`, every rational in `[0,1)` lies in `Per(β)`. -/
theorem rat_mem_Per_of_isPisot (hP : IsPisot β) {q : ℚ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    (q : ℝ) ∈ Per β := by
  rw [Per_eq_of_isPisot hP]
  exact ⟨⟨by exact_mod_cast hq0, by exact_mod_cast hq1⟩, by simp⟩

end thm6

end Salem
