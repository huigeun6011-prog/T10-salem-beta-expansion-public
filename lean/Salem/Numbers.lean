import Mathlib

/-!
# Pisot and Salem numbers (paper sections 2.4 and 2.5, Definitions 4 and 5)

Encoding (Definition 4): `m_β = minpoly ℚ β` is the minimal polynomial over `ℚ`. The conjugates of
`β` are the complex roots `z` of `m_β` with `z ≠ β`; `β` is an algebraic integer iff
`IsIntegral ℤ β` (equivalently `m_β ∈ ℤ[x]`, see `isIntegral_iff_exists_intPoly`).
Because `m_β` is separable (characteristic zero), "the roots other than `β`" are exactly the
`β_2, …, β_d` of the paper, each once.
-/

namespace Salem

open Polynomial

/-- Paper Definition 4 (정의 4): `z : ℂ` is a conjugate of `β`, a complex root of `m_β` other than
`β` itself (`β_2, …, β_d`). -/
def IsConjugate (β : ℝ) (z : ℂ) : Prop :=
  aeval z (minpoly ℚ β) = 0 ∧ z ≠ (β : ℂ)

/-- Paper Definition 5 (정의 5, Pisot number): `β > 1` is an algebraic integer all of whose conjugates
have `|β_i| < 1`. (An integer `b ≥ 2` has no conjugates, see `isPisot_natCast`.) -/
def IsPisot (β : ℝ) : Prop :=
  1 < β ∧ IsIntegral ℤ β ∧ ∀ z : ℂ, IsConjugate β z → ‖z‖ < 1

/-- Paper Definition 5 (정의 5, Salem number): `β > 1` is an algebraic integer all of whose conjugates
have `|β_i| ≤ 1`, and at least one has `|β_i| = 1`. -/
def IsSalem (β : ℝ) : Prop :=
  1 < β ∧ IsIntegral ℤ β ∧ (∀ z : ℂ, IsConjugate β z → ‖z‖ ≤ 1) ∧
    ∃ z : ℂ, IsConjugate β z ∧ ‖z‖ = 1

/-- Paper Definition 4 (정의 4): an algebraic number `β` is an algebraic integer iff `m_β ∈ ℤ[x]`, i.e.
`m_β` is the image of an integer polynomial. -/
lemma isIntegral_iff_exists_intPoly {β : ℝ} (hβ : IsAlgebraic ℚ β) :
    IsIntegral ℤ β ↔ ∃ p : ℤ[X], p.map (Int.castRingHom ℚ) = minpoly ℚ β := by
  constructor
  · intro h
    exact ⟨minpoly ℤ β, (minpoly.isIntegrallyClosed_eq_field_fractions' ℚ h).symm⟩
  · rintro ⟨p, hp⟩
    have hm : (minpoly ℚ β).Monic := minpoly.monic hβ.isIntegral
    have hpm : p.Monic := by
      rw [← hp] at hm
      exact monic_of_injective (RingHom.injective_int (Int.castRingHom ℚ)) hm
    refine ⟨p, hpm, ?_⟩
    have := minpoly.aeval ℚ β
    rw [← hp, aeval_def, eval₂_eq_eval_map, map_map] at this
    rw [eval₂_eq_eval_map]
    convert this using 2
    ext; simp

/-- Integers `b ≥ 2` are Pisot numbers (paper, after Definition 5): `m_b = x - b` has no root
other than `b`, so the condition on conjugates is empty. -/
lemma isPisot_natCast (b : ℕ) (hb : 2 ≤ b) : IsPisot (b : ℝ) := by
  refine ⟨by exact_mod_cast hb, by simpa using isIntegral_algebraMap (R := ℤ) (A := ℝ) (x := (b : ℤ)), ?_⟩
  rintro z ⟨hz, hne⟩
  exfalso
  have hm : minpoly ℚ (b : ℝ) = X - C (b : ℚ) := by
    simpa using minpoly.eq_X_sub_C (A := ℚ) (B := ℝ) (b : ℚ)
  rw [hm] at hz
  apply hne
  simp at hz
  simpa using sub_eq_zero.mp hz

end Salem
