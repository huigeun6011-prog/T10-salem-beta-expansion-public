import Mathlib
import Salem.Numbers

/-!
# Salem numbers have even degree ≥ 4 (paper section 2.5, Proposition 6) and power sums of roots

Also the small complex-number facts of paper section 2.4 (remarks after Definition 4).
-/

namespace Salem

open Polynomial

section conj

/-- Paper Definition 4 remarks (정의 4, section 2.4): for `f ∈ ℝ[x]`, `f(z) = 0 → f(z̄) = 0`. -/
lemma aeval_conj_eq_zero (f : ℝ[X]) {z : ℂ} (h : aeval z f = 0) : aeval (starRingEnd ℂ z) f = 0 := by
  have := Polynomial.aeval_algHom_apply Complex.conjAe z f
  simpa [h] using this

/-- Paper Definition 4 remarks (정의 4, section 2.4), for a rational polynomial (this is the form used for
`m_β`): `f ∈ ℚ[x]`, `f(z) = 0 → f(z̄) = 0`. -/
lemma aeval_conj_eq_zero_rat (f : ℚ[X]) {z : ℂ} (h : aeval z f = 0) :
    aeval (starRingEnd ℂ z) f = 0 := by
  have := Polynomial.aeval_algHom_apply (Complex.conjAe.restrictScalars ℚ) z f
  simpa [h] using this

/-- Paper Definition 4 remarks (정의 4, section 2.4): `|z| = 1 ↔ z̄ = 1/z`. Needs `z ≠ 0`, which the paper
leaves implicit (for `z = 0` we have `z̄ = 0 = 1/0` but `|z| = 0`). -/
lemma norm_eq_one_iff_conj_eq_inv {z : ℂ} (hz : z ≠ 0) : ‖z‖ = 1 ↔ starRingEnd ℂ z = z⁻¹ := by
  rw [← mul_eq_one_iff_eq_inv₀ hz, Complex.conj_mul']
  norm_cast
  constructor
  · intro h; simp [h]
  · intro h
    have h0 : 0 ≤ ‖z‖ := norm_nonneg z
    nlinarith

end conj

section reciprocal

variable {β : ℝ}

/-- `m_β(0) ≠ 0`, so no root of `m_β` is `0`. -/
lemma root_ne_zero (hβ : 1 < β) (hint : IsIntegral ℤ β) {α : ℂ} (h : aeval α (minpoly ℚ β) = 0) :
    α ≠ 0 := by
  rintro rfl
  have hc := minpoly.coeff_zero_ne_zero (A := ℚ) (x := β)
    (hint.tower_top) (by linarith)
  have h0 : algebraMap ℚ ℂ ((minpoly ℚ β).coeff 0) = 0 := by
    rw [coeff_zero_eq_aeval_zero']; exact h
  exact hc ((map_eq_zero _).1 h0)

/-- Core of Paper Proposition 6 (명제 6), the reciprocal-root argument: for a Salem number the roots of `m_β` in `ℂ`
are closed under `α ↦ 1/α`. -/
lemma aeval_inv_minpoly_eq_zero {β : ℝ} (hS : IsSalem β) {α : ℂ} (h : aeval α (minpoly ℚ β) = 0) :
    aeval α⁻¹ (minpoly ℚ β) = 0 := by
  obtain ⟨hβ, hint, -, z, ⟨hz, -⟩, hz1⟩ := hS
  set m := minpoly ℚ β with hm
  have hirr : Irreducible m := minpoly.irreducible hint.tower_top
  have hz0 : z ≠ 0 := by rintro rfl; simp at hz1
  have hw : aeval z⁻¹ m = 0 := by
    rw [← (norm_eq_one_iff_conj_eq_inv hz0).1 hz1]; exact aeval_conj_eq_zero_rat m hz
  -- `z⁻¹` is a root of `m` and of the reverse polynomial
  have hrev : aeval z⁻¹ m.reverse = 0 := by
    let : Invertible z := invertibleOfNonzero hz0
    have := (eval₂_reverse_eq_zero_iff (algebraMap ℚ ℂ) z m).2 (by simpa [aeval_def] using hz)
    simpa [aeval_def] using this
  have hdvd : m ∣ m.reverse := by
    have h1 : minpoly ℚ z⁻¹ = m := (minpoly.eq_of_irreducible_of_monic hirr hw (minpoly.monic hint.tower_top)).symm
    have := minpoly.dvd ℚ z⁻¹ hrev
    rwa [h1] at this
  have hα0 : α ≠ 0 := root_ne_zero hβ hint h
  have hα : aeval α m.reverse = 0 := by
    obtain ⟨q, hq⟩ := hdvd
    rw [hq, map_mul, h, zero_mul]
  let : Invertible α⁻¹ := invertibleOfNonzero (inv_ne_zero hα0)
  have := (eval₂_reverse_eq_zero_iff (algebraMap ℚ ℂ) α⁻¹ m).1 (by simpa [aeval_def] using hα)
  simpa [aeval_def] using this

/-- The set of complex roots of `m_β`. -/
noncomputable abbrev rootSet' (β : ℝ) : Finset ℂ := ((minpoly ℚ β).aroots ℂ).toFinset

lemma mem_rootSet' {β : ℝ} (hint : IsIntegral ℤ β) {α : ℂ} :
    α ∈ rootSet' β ↔ aeval α (minpoly ℚ β) = 0 := by
  rw [rootSet', Multiset.mem_toFinset, mem_aroots]
  exact and_iff_right (minpoly.ne_zero hint.tower_top)

/-- `m_β` has `d = deg m_β` distinct complex roots (it is separable and `ℂ` is algebraically closed). -/
lemma card_rootSet' {β : ℝ} (hint : IsIntegral ℤ β) : (rootSet' β).card = (minpoly ℚ β).natDegree := by
  have hsep : (minpoly ℚ β).Separable := (minpoly.irreducible hint.tower_top).separable
  rw [rootSet', Multiset.toFinset_card_of_nodup (nodup_roots hsep.map),
    ← (IsAlgClosed.splits ((minpoly ℚ β).map (algebraMap ℚ ℂ))).natDegree_eq_card_roots, natDegree_map]

/-- If a rational number is a root of the irreducible `m_β`, then `deg m_β = 1`. -/
lemma natDegree_eq_one_of_root_rat {β : ℝ} (hint : IsIntegral ℤ β) (q : ℚ)
    (h : aeval (algebraMap ℚ ℂ q) (minpoly ℚ β) = 0) : (minpoly ℚ β).natDegree = 1 := by
  have := minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hint.tower_top) h
    (minpoly.monic hint.tower_top)
  rw [this, minpoly.eq_X_sub_C]; exact natDegree_X_sub_C _

/-- A Salem number has a conjugate, so `deg m_β ≥ 2` (the roots `β` and `z ≠ β` are distinct). -/
lemma two_le_natDegree {β : ℝ} (hS : IsSalem β) : 2 ≤ (minpoly ℚ β).natDegree := by
  obtain ⟨hβ, hint, -, z, ⟨hz, hzβ⟩, -⟩ := hS
  rw [← card_rootSet' hint]
  have h1 : (β : ℂ) ∈ rootSet' β := (mem_rootSet' hint).2 (by
    rw [← Complex.coe_algebraMap, aeval_algebraMap_apply, minpoly.aeval, map_zero])
  have h2 : z ∈ rootSet' β := (mem_rootSet' hint).2 hz
  exact Finset.one_lt_card.2 ⟨z, h2, β, h1, hzβ⟩

/-- Paper Proposition 6 (명제 6), degree is even: for a Salem number `β`, `deg m_β` is even. -/
theorem even_natDegree_minpoly {β : ℝ} (hS : IsSalem β) : Even (minpoly ℚ β).natDegree := by
  have hint := hS.2.1
  have h2 := two_le_natDegree hS
  rw [← card_rootSet' hint, ← ZMod.natCast_eq_zero_iff_even]
  have : ∑ _α ∈ rootSet' β, (1 : ZMod 2) = 0 := by
    refine Finset.sum_involution (fun α _ => α⁻¹) (fun _ _ => by decide) ?_ ?_ (fun _ _ => inv_inv _)
    · intro α hα _ hne
      have hα' := (mem_rootSet' hint).1 hα
      have hα0 : α ≠ 0 := root_ne_zero hS.1 hint hα'
      have hsq : α * α = 1 := by
        have : α⁻¹ = α := hne
        field_simp at this
        linear_combination -this
      rcases mul_self_eq_one_iff.1 hsq with h | h
      · subst h
        have := natDegree_eq_one_of_root_rat hint 1 (by simpa using hα')
        omega
      · subst h
        have := natDegree_eq_one_of_root_rat hint (-1) (by simpa using hα')
        omega
    · intro α hα
      exact (mem_rootSet' hint).2 (aeval_inv_minpoly_eq_zero hS ((mem_rootSet' hint).1 hα))
  simpa using this

/-- Paper Proposition 6 (명제 6), degree at least 4: for a Salem number `β`, `deg m_β ≥ 4`. -/
theorem four_le_natDegree_minpoly {β : ℝ} (hS : IsSalem β) : 4 ≤ (minpoly ℚ β).natDegree := by
  obtain ⟨k, hk⟩ := even_natDegree_minpoly hS
  have h2 := two_le_natDegree hS
  by_contra hlt
  have hd : (minpoly ℚ β).natDegree = 2 := by omega
  have hS' := hS
  obtain ⟨hβ, hint, -, z, ⟨hz, hzβ⟩, hz1⟩ := hS'
  obtain ⟨x, y, hxy, hxy'⟩ := Finset.card_eq_two.1 ((card_rootSet' hint).trans hd)
  have h1 : (β : ℂ) ∈ rootSet' β := (mem_rootSet' hint).2 (by
    rw [← Complex.coe_algebraMap, aeval_algebraMap_apply, minpoly.aeval, map_zero])
  have h1' : (β : ℂ)⁻¹ ∈ rootSet' β := (mem_rootSet' hint).2
    (aeval_inv_minpoly_eq_zero hS ((mem_rootSet' hint).1 h1))
  have h2' : z ∈ rootSet' β := (mem_rootSet' hint).2 hz
  have hne : (β : ℂ)⁻¹ ≠ β := by
    intro h
    have h' : β⁻¹ = β := by exact_mod_cast h
    have := inv_lt_one_of_one_lt₀ hβ
    linarith
  have hzeq : z = (β : ℂ)⁻¹ := by
    rw [hxy'] at h1 h1' h2'
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h1' h2'
    rcases h1 with h1 | h1 <;> rcases h1' with h1' | h1' <;> rcases h2' with h2' | h2' <;>
      first
        | exact absurd (h1'.trans h1.symm) hne
        | exact absurd (h2'.trans h1.symm) hzβ
        | exact h2'.trans h1'.symm
  rw [hzeq, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)] at hz1
  have : β⁻¹ < 1 := inv_lt_one_of_one_lt₀ hβ
  linarith

end reciprocal

section powersum

open IntermediateField

variable {β : ℝ}

/-- Paper section 2.5, after Definition 5 (정의 5): for an algebraic integer `β` of degree `d` with roots
`β_1, …, β_d` of `m_β` (the multiset `(minpoly ℚ β).aroots ℂ`, each root counted once because `m_β` is
separable), the power sum `∑_{i=1}^d β_i^n` is an integer for every `n ≥ 0`. -/
theorem sum_pow_aroots_int (hint : IsIntegral ℤ β) (n : ℕ) :
    ∃ k : ℤ, (((minpoly ℚ β).aroots ℂ).map (· ^ n)).sum = (k : ℂ) := by
  have hQ : IsIntegral ℚ β := hint.tower_top
  have : FiniteDimensional ℚ ℚ⟮β⟯ := adjoin.finiteDimensional hQ
  let pb := adjoin.powerBasis hQ
  have hgint : IsIntegral ℤ (AdjoinSimple.gen ℚ β) := by
    rw [← isIntegral_algebraMap_iff (A := ℚ⟮β⟯) (B := ℝ)]
    simpa using hint
  -- the sum as a trace
  have hsum : (((minpoly ℚ β).aroots ℂ).map (· ^ n)).sum
      = ∑ σ : ℚ⟮β⟯ →ₐ[ℚ] ℂ, σ (AdjoinSimple.gen ℚ β ^ n) := by
    simp only [map_pow]
    have hgen : pb.gen = AdjoinSimple.gen ℚ β := adjoin.powerBasis_gen hQ
    have hs : (minpoly ℚ pb.gen).aroots ℂ = (minpoly ℚ β).aroots ℂ := by
      rw [hgen, minpoly_gen]
    have hnd : ((minpoly ℚ pb.gen).aroots ℂ).Nodup := by
      rw [hs, aroots_def]; exact nodup_roots (minpoly.irreducible hQ).separable.map
    calc (((minpoly ℚ β).aroots ℂ).map (· ^ n)).sum
        = (((minpoly ℚ pb.gen).aroots ℂ).map (· ^ n)).sum := by rw [hs]
      _ = ∑ y ∈ ((minpoly ℚ pb.gen).aroots ℂ).toFinset, y ^ n := by
          rw [Finset.sum_eq_multiset_sum, Multiset.toFinset_val, hnd.dedup]
      _ = ∑ y : {y : ℂ // y ∈ (minpoly ℚ pb.gen).aroots ℂ}, y.1 ^ n :=
          Finset.sum_subtype _ (fun x => Multiset.mem_toFinset) (fun y => y ^ n)
      _ = ∑ σ : ℚ⟮β⟯ →ₐ[ℚ] ℂ, (pb.liftEquiv' σ).1 ^ n :=
          (Equiv.sum_comp pb.liftEquiv' (fun y => y.1 ^ n)).symm
      _ = _ := by simp [PowerBasis.liftEquiv'_apply_coe, hgen]
  have htr : algebraMap ℚ ℂ (Algebra.trace ℚ ℚ⟮β⟯ (AdjoinSimple.gen ℚ β ^ n))
      = ∑ σ : ℚ⟮β⟯ →ₐ[ℚ] ℂ, σ (AdjoinSimple.gen ℚ β ^ n) := trace_eq_sum_embeddings ℂ
  have hI : IsIntegral ℤ (algebraMap ℚ ℂ (Algebra.trace ℚ ℚ⟮β⟯ (AdjoinSimple.gen ℚ β ^ n))) := by
    rw [htr]
    exact IsIntegral.sum _ fun σ _ => (hgint.pow n).map (σ.restrictScalars ℤ)
  rw [isIntegral_algebraMap_iff (A := ℚ) (B := ℂ),
    IsIntegrallyClosed.isIntegral_iff] at hI
  obtain ⟨k, hk⟩ := hI
  refine ⟨k, ?_⟩
  rw [hsum, ← htr, ← hk]; simp

/-- Paper section 2.5, after Definition 5 (정의 5): for a Pisot number `β` there are integers `m n` with
`|β^n - m n| → 0`, i.e. the distance from `β^n` to the nearest integer tends to `0`
(`m n = ∑_i β_i^n`, and `∑_{i ≥ 2} β_i^n → 0`). -/
theorem exists_int_seq_tendsto_zero (hP : IsPisot β) :
    ∃ m : ℕ → ℤ, Filter.Tendsto (fun n : ℕ => |β ^ n - (m n : ℝ)|) Filter.atTop (nhds 0) := by
  obtain ⟨hβ, hint, hconj⟩ := hP
  choose m hm using sum_pow_aroots_int hint
  refine ⟨m, ?_⟩
  have hnd : ((minpoly ℚ β).aroots ℂ).Nodup := by
    rw [aroots_def]; exact nodup_roots (minpoly.irreducible hint.tower_top).separable.map
  have hβS : (β : ℂ) ∈ rootSet' β := (mem_rootSet' hint).2 (by
    rw [← Complex.coe_algebraMap, aeval_algebraMap_apply, minpoly.aeval, map_zero])
  have key : ∀ n : ℕ, ((β ^ n - (m n : ℝ) : ℝ) : ℂ) = -∑ y ∈ (rootSet' β).erase (β : ℂ), y ^ n := by
    intro n
    have h1 : ((m n : ℤ) : ℂ) = ∑ y ∈ rootSet' β, y ^ n := by
      rw [← hm n, rootSet', Finset.sum_eq_multiset_sum, Multiset.toFinset_val, hnd.dedup]
    push_cast
    rw [h1, ← Finset.add_sum_erase _ _ hβS]
    ring
  have hlim : Filter.Tendsto (fun n : ℕ => ∑ y ∈ (rootSet' β).erase (β : ℂ), y ^ n) Filter.atTop
      (nhds 0) := by
    rw [show (0 : ℂ) = ∑ _y ∈ (rootSet' β).erase (β : ℂ), (0 : ℂ) by simp]
    refine tendsto_finsetSum (Finset.erase (rootSet' β) (β : ℂ)) fun y hy => ?_
    obtain ⟨hne, hyS⟩ := Finset.mem_erase.1 hy
    exact tendsto_pow_atTop_nhds_zero_of_norm_lt_one (hconj y ⟨(mem_rootSet' hint).1 hyS, hne⟩)
  have := (hlim.neg.norm)
  simp only [neg_zero, norm_zero] at this
  refine this.congr fun n => ?_
  rw [← key n, Complex.norm_real, Real.norm_eq_abs]

end powersum

end Salem
