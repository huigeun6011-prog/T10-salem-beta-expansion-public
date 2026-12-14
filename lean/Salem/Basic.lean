import Mathlib

/-- Smoke test: the pigeonhole step behind paper Theorem 1. -/
theorem pigeonhole_remainders (n : ℕ) (r : ℕ → Fin n) : ∃ i j, i < j ∧ r i = r j := by
  obtain ⟨x, y, hne, h⟩ := Finite.exists_ne_map_eq_of_infinite r
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact ⟨x, y, hlt, h⟩
  · exact ⟨y, x, hgt, h.symm⟩
