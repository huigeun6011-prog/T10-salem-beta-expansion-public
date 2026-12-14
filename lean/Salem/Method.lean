import Salem.Pisot

/-!
# Method and embedding bounds (paper sections 5 and 2.7, expert tracks)

* Section 5 (방법): for an algebraic integer `β` of degree `d` and `x_0 = 1/p`, every orbit point
  is `x_k = (1/p)(c_0 + c_1 β + ⋯ + c_{d-1} β^{d-1})` with integer `c_j`, the vector `c` is unique,
  so `x_i = x_j` iff the integer states agree.
* Section 2.7 (왜 살렘 수에서만 어려운가): for an embedding `σ : ℚ(β) → ℂ` the conjugate orbit
  satisfies `σ(x_{k+1}) = σ(β) σ(x_k) - d_{k+1}` and the two growth bounds of the expert track.
  (The lattice assertion is background. Lemma 8, `Salem.finite_adjoin_norm_le`, proves bounded-set finiteness.)

Here `d = (minpoly ℚ β).natDegree`, and "algebraic integer" is `IsIntegral ℤ β`.
-/

namespace Salem

open Finset Polynomial IntermediateField Filter

/-! ### Section 5 -/

section method

variable {β : ℝ}

/-- Every integer polynomial in `β` is an integer combination of `1, β, …, β^{d-1}`,
`d = deg m_β` (reduction modulo the monic minimal polynomial; `β^d ∈ span_ℤ(1,…,β^{d-1})`). -/
lemma exists_int_repr (hint : IsIntegral ℤ β) (f : ℤ[X]) :
    ∃ c : Fin (minpoly ℚ β).natDegree → ℤ, aeval β f = ∑ j, (c j : ℝ) * β ^ (j : ℕ) := by
  have hq := minpoly.monic hint
  have hdeg : (minpoly ℤ β).natDegree = (minpoly ℚ β).natDegree := by
    rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hint, hq.natDegree_map]
  have hlt : (f %ₘ minpoly ℤ β).natDegree < (minpoly ℚ β).natDegree := by
    rw [← hdeg]
    exact natDegree_modByMonic_lt f hq (minpoly.ne_one ℤ β)
  refine ⟨fun j => (f %ₘ minpoly ℤ β).coeff j, ?_⟩
  rw [← aeval_modByMonic_eq_self_of_root (minpoly.aeval ℤ β), aeval_eq_sum_range' hlt,
    ← Fin.sum_univ_eq_sum_range (fun i => (f %ₘ minpoly ℤ β).coeff i • β ^ i)]
  simp [zsmul_eq_mul]

/-- `p x_k = f(β)` for an integer polynomial `f` (the first claim of the paper, `x_k ∈ (1/p) ℤ[β]`). -/
lemma exists_poly_orbit (hβ : 1 < β) {p : ℕ} (hp : 0 < p) (k : ℕ) :
    ∃ f : ℤ[X], (p : ℝ) * orbit β (1 / p) k = aeval β f := by
  have hβ0 : 0 ≤ β := by linarith
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp
  induction k with
  | zero => exact ⟨1, by simp [hp0.ne']⟩
  | succ k ih =>
    obtain ⟨f, hf⟩ := ih
    refine ⟨X * f - C ((p : ℤ) * (digit β (1 / p) (k + 1) : ℤ)), ?_⟩
    have h := mul_orbit_eq hβ0 (x := 1 / (p : ℝ)) (by positivity) k
    have : orbit β (1 / p) (k + 1) = β * orbit β (1 / p) k - digit β (1 / p) (k + 1) := by linarith
    rw [this]
    rw [map_sub, map_mul, aeval_X, aeval_C, ← hf]
    simp only [eq_intCast]
    push_cast
    ring

/-- Paper section 5 (방법), existence: with `x_0 = 1/p`, every orbit point is
`x_k = (1/p)(c_0 + c_1 β + ⋯ + c_{d-1} β^{d-1})` with `c_j ∈ ℤ`, `d = deg m_β`. -/
theorem orbit_eq_sum_int (hβ : 1 < β) (hint : IsIntegral ℤ β) {p : ℕ} (hp : 0 < p) (k : ℕ) :
    ∃ c : Fin (minpoly ℚ β).natDegree → ℤ,
      orbit β (1 / p) k = (1 / (p : ℝ)) * ∑ j, (c j : ℝ) * β ^ (j : ℕ) := by
  obtain ⟨f, hf⟩ := exists_poly_orbit hβ hp k
  obtain ⟨c, hc⟩ := exists_int_repr hint f
  refine ⟨c, ?_⟩
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  rw [← hc, ← hf]
  field_simp

/-- Paper section 5 (방법), uniqueness: the integer vector is determined by the value
(`1, β, …, β^{d-1}` are linearly independent over `ℚ`). -/
theorem int_repr_unique {c c' : Fin (minpoly ℚ β).natDegree → ℤ}
    (h : ∑ j, (c j : ℝ) * β ^ (j : ℕ) = ∑ j, (c' j : ℝ) * β ^ (j : ℕ)) : c = c' := by
  have hli := Fintype.linearIndependent_iff.1 (linearIndependent_pow (K := ℚ) β)
  have := hli (fun j => ((c j : ℚ) - (c' j : ℚ))) (by
    simp only [Rat.smul_def]
    push_cast
    simp only [sub_mul, Finset.sum_sub_distrib]
    linarith)
  funext j
  have := this j
  exact_mod_cast sub_eq_zero.1 this

/-- Paper section 5 (방법), `x_i = x_j` iff the integer states agree: for any integer
representation `c_k` of the orbit points of `1/p`, `x_i = x_j ⟺ c_i = c_j`. -/
theorem orbit_eq_iff_state_eq {p : ℕ} (hp : 0 < p) (c : ℕ → Fin (minpoly ℚ β).natDegree → ℤ)
    (hc : ∀ k, orbit β (1 / p) k = (1 / (p : ℝ)) * ∑ j, (c k j : ℝ) * β ^ (j : ℕ)) (i j : ℕ) :
    orbit β (1 / p) i = orbit β (1 / p) j ↔ c i = c j := by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  constructor
  · intro h
    rw [hc i, hc j] at h
    exact int_repr_unique (mul_left_cancel₀ (by positivity) h)
  · intro h
    rw [hc i, hc j, h]

/-- Paper section 5 (방법), final claim: the integer states `c_k` exist, and the orbit of `1/p`
repeats (`x_i = x_j`, `i < j`) iff the integer state repeats (`c_i = c_j`, `i < j`). -/
theorem exists_state_repeats_iff (hβ : 1 < β) (hint : IsIntegral ℤ β) {p : ℕ} (hp : 0 < p) :
    ∃ c : ℕ → Fin (minpoly ℚ β).natDegree → ℤ,
      (∀ k, orbit β (1 / p) k = (1 / (p : ℝ)) * ∑ j, (c k j : ℝ) * β ^ (j : ℕ)) ∧
      ((∃ i j : ℕ, i < j ∧ orbit β (1 / p) i = orbit β (1 / p) j) ↔ ∃ i j : ℕ, i < j ∧ c i = c j) := by
  choose c hc using orbit_eq_sum_int hβ hint hp
  exact ⟨c, hc, by simp only [orbit_eq_iff_state_eq hp c hc]⟩

/-- Paper section 5 (방법), in terms of `Per(β)` (for `p ≥ 2`, so that `1/p ∈ [0,1)`):
`1/p ∈ Per(β)` iff the integer state repeats. -/
theorem one_div_mem_Per_iff_state_repeats (hβ : 1 < β) (hint : IsIntegral ℤ β) {p : ℕ}
    (hp : 2 ≤ p) :
    ∃ c : ℕ → Fin (minpoly ℚ β).natDegree → ℤ,
      (∀ k, orbit β (1 / p) k = (1 / (p : ℝ)) * ∑ j, (c k j : ℝ) * β ^ (j : ℕ)) ∧
      ((1 / (p : ℝ)) ∈ Per β ↔ ∃ i j : ℕ, i < j ∧ c i = c j) := by
  obtain ⟨c, hc, h⟩ := exists_state_repeats_iff hβ hint (p := p) (by omega)
  refine ⟨c, hc, ?_⟩
  rw [← h]
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp
  have hp0 : (0 : ℝ) < p := by linarith
  refine ⟨fun hx => hx.2, fun hx => ⟨⟨by positivity, ?_⟩, hx⟩⟩
  rw [div_lt_one hp0]
  exact hp1

end method

/-! ### Section 2.7: embeddings -/

section embeddings

variable {β : ℝ}

/-- The orbit point `x_n` as an element of `ℚ(β)` (`x ∈ ℚ(β)`, `x ≥ 0`). -/
noncomputable def orbitQB (hβ : 0 ≤ β) (x : QB β) (hx : 0 ≤ (x : ℝ)) (n : ℕ) : QB β :=
  ⟨orbit β x n, orbit_mem_QB hβ hx x.2 n⟩

/-- Paper section 2.7 (왜 살렘 수에서만 어려운가), expert track, recursion: for every embedding
`σ : ℚ(β) → ℂ`, `σ(x_{k+1}) = σ(β) σ(x_k) - d_{k+1}`, and the digit satisfies
`d_{k+1} ≤ D = ⌈β⌉ - 1`. -/
theorem embedding_orbit_step (hβ : 1 < β) (σ : QB β →+* ℂ) (x : QB β) (hx0 : 0 ≤ (x : ℝ))
    (hx1 : (x : ℝ) < 1) (k : ℕ) :
    σ (orbitQB (by linarith) x hx0 (k + 1)) =
        σ (IntermediateField.AdjoinSimple.gen ℚ β) * σ (orbitQB (by linarith) x hx0 k)
          - (digit β x (k + 1) : ℂ) ∧
      digit β x (k + 1) ≤ ⌈β⌉₊ - 1 := by
  have hβ0 : 0 ≤ β := by linarith
  refine ⟨?_, ?_⟩
  · have key : orbitQB hβ0 x hx0 (k + 1) =
        IntermediateField.AdjoinSimple.gen ℚ β * orbitQB hβ0 x hx0 k - (digit β x (k + 1) : QB β) := by
      apply Subtype.ext
      have h := mul_orbit_eq hβ0 hx0 k
      simp only [orbitQB]
      push_cast
      simp
      linarith
    rw [key]
    simp
  · have := digit_lt_ceil (β := β) (by linarith) hx0 hx1 (k + 1)
    omega

/-- Real sequences with `a_{k+1} ≤ r a_k + D`, `0 ≤ r < 1`, are eventually `≤ D/(1-r) + ε`. -/
lemma seq_eventually_le {a : ℕ → ℝ} {r D : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (h : ∀ k, a (k + 1) ≤ r * a k + D) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, a k ≤ D / (1 - r) + ε := by
  set M := D / (1 - r) with hM
  have hMr : M = r * M + D := by rw [hM]; field_simp; ring
  have hind : ∀ k, a k - M ≤ r ^ k * (a 0 - M) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have : a (k + 1) - M ≤ r * (a k - M) := by linarith [h k]
      calc a (k + 1) - M ≤ r * (a k - M) := this
        _ ≤ r * (r ^ k * (a 0 - M)) := mul_le_mul_of_nonneg_left ih hr0
        _ = r ^ (k + 1) * (a 0 - M) := by ring
  have hlim : Tendsto (fun k : ℕ => r ^ k * |a 0 - M|) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).mul_const |a 0 - M|
  filter_upwards [hlim.eventually (gt_mem_nhds hε)] with k hk
  have : r ^ k * (a 0 - M) ≤ r ^ k * |a 0 - M| :=
    mul_le_mul_of_nonneg_left (le_abs_self _) (pow_nonneg hr0 k)
  linarith [hind k]

/-- Paper section 2.7 (왜 살렘 수에서만 어려운가), expert track, bullet `|β_i| < 1`:
if `‖σ β‖ < 1` then `‖σ(x_k)‖ ≤ D/(1 - ‖σ β‖) + ε` for all large `k`, for every `ε > 0`
(`D = ⌈β⌉ - 1`); this is `limsup_k ‖σ(x_k)‖ ≤ D/(1 - ‖σ β‖)`, see `embedding_limsup_le`. -/
theorem embedding_eventually_le (hβ : 1 < β) (σ : QB β →+* ℂ) (x : QB β) (hx0 : 0 ≤ (x : ℝ))
    (hx1 : (x : ℝ) < 1) (hσ : ‖σ (IntermediateField.AdjoinSimple.gen ℚ β)‖ < 1) {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ k in atTop, ‖σ (orbitQB (by linarith) x hx0 k)‖ ≤
      ((⌈β⌉₊ - 1 : ℕ) : ℝ) / (1 - ‖σ (IntermediateField.AdjoinSimple.gen ℚ β)‖) + ε := by
  refine seq_eventually_le (norm_nonneg _) hσ (fun k => ?_) hε
  obtain ⟨hstep, hd⟩ := embedding_orbit_step hβ σ x hx0 hx1 k
  rw [hstep]
  refine (norm_sub_le _ _).trans (add_le_add (norm_mul _ _).le ?_)
  rw [Complex.norm_natCast]
  exact_mod_cast hd

/-- Paper section 2.7 (왜 살렘 수에서만 어려운가), expert track, bullet `|β_i| < 1`, `limsup` form:
`limsup_k ‖σ(x_k)‖ ≤ D/(1 - ‖σ β‖)`. -/
theorem embedding_limsup_le (hβ : 1 < β) (σ : QB β →+* ℂ) (x : QB β) (hx0 : 0 ≤ (x : ℝ))
    (hx1 : (x : ℝ) < 1) (hσ : ‖σ (IntermediateField.AdjoinSimple.gen ℚ β)‖ < 1) :
    limsup (fun k => ‖σ (orbitQB (by linarith) x hx0 k)‖) atTop ≤
      ((⌈β⌉₊ - 1 : ℕ) : ℝ) / (1 - ‖σ (IntermediateField.AdjoinSimple.gen ℚ β)‖) := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  exact limsup_le_of_le (isCoboundedUnder_le_of_le atTop fun _ => norm_nonneg _)
    (embedding_eventually_le hβ σ x hx0 hx1 hσ hε)

/-- Paper section 2.7 (왜 살렘 수에서만 어려운가), expert track, bullet `|β_i| = 1`:
if `‖σ β‖ = 1` then `‖σ(x_k)‖ ≤ ‖σ(x_0)‖ + k D`, `D = ⌈β⌉ - 1`. -/
theorem embedding_norm_le_of_norm_eq_one (hβ : 1 < β) (σ : QB β →+* ℂ) (x : QB β)
    (hx0 : 0 ≤ (x : ℝ)) (hx1 : (x : ℝ) < 1)
    (hσ : ‖σ (IntermediateField.AdjoinSimple.gen ℚ β)‖ = 1) (k : ℕ) :
    ‖σ (orbitQB (by linarith) x hx0 k)‖ ≤
      ‖σ (orbitQB (by linarith) x hx0 0)‖ + k * ((⌈β⌉₊ - 1 : ℕ) : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨hstep, hd⟩ := embedding_orbit_step hβ σ x hx0 hx1 k
    have hd' : ‖(digit β x (k + 1) : ℂ)‖ ≤ ((⌈β⌉₊ - 1 : ℕ) : ℝ) := by
      rw [Complex.norm_natCast]; exact_mod_cast hd
    have : ‖σ (orbitQB (by linarith) x hx0 (k + 1))‖ ≤
        ‖σ (orbitQB (by linarith) x hx0 k)‖ + ((⌈β⌉₊ - 1 : ℕ) : ℝ) := by
      rw [hstep]
      refine (norm_sub_le _ _).trans (add_le_add ?_ hd')
      rw [norm_mul, hσ, one_mul]
    push_cast
    linarith

end embeddings

end Salem

-- #print axioms Salem.orbit_eq_sum_int
-- #print axioms Salem.int_repr_unique
-- #print axioms Salem.exists_state_repeats_iff
-- #print axioms Salem.one_div_mem_Per_iff_state_repeats
-- #print axioms Salem.embedding_orbit_step
-- #print axioms Salem.embedding_limsup_le
-- #print axioms Salem.embedding_norm_le_of_norm_eq_one
