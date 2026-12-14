# Lean formalization of the paper's expert track

Build: `cd lean && lake build` (Lean v4.36.0, Mathlib v4.36.0; see plan `docs/plans/0002-lean-formalization.md`).
On a new machine: install `elan`, then `cd lean && lake update` (fetches the Mathlib cache).

Every declaration that matches a paper item has a docstring `Paper <label>` with the label from `web/index.html`.

| Paper item (label) | Lean declaration | File |
|---|---|---|
| Definition 3 (정의 3): `T_β`, orbit, digits, `Per(β)` | `Salem.T`, `Salem.orbit`, `Salem.digit`, `Salem.Per` | `Salem/Defs.lean` |
| Definition 3: expansion formula `x = ∑ d_k β^{-k}` | `Salem.hasSum_digits` | `Salem/Defs.lean` |
| Definition 3: `x_n = β^n x − ∑ d_k β^{n-k}` | `Salem.orbit_eq` | `Salem/Defs.lean` |
| Theorem 1 (정리 1): digits eventually periodic, integer base | `Salem.digits_eventually_periodic`, `Salem.hasSum_dig` | `Salem/Integer.lean` |
| Integer base is the special case `β = b` | `Salem.orbit_integer_base`, `Salem.digit_integer_base` | `Salem/Integer.lean` |
| Theorem 2 (정리 2): Euler, period `= ord_n(b) ∣ φ(n)` | `Salem.least_period_eq_orderOf`, `Salem.exists_period` | `Salem/Integer.lean` |
| Proposition 7 (명제 7): transcendental base | `Salem.rat_not_mem_Per_of_transcendental` | `Salem/Transcendental.lean` |
| Definition 4 (정의 4): conjugates, algebraic integer | `Salem.IsConjugate`, `Salem.isIntegral_iff_exists_intPoly` | `Salem/Numbers.lean` |
| Definition 5 (정의 5): Pisot, Salem number | `Salem.IsPisot`, `Salem.IsSalem`, `Salem.isPisot_natCast` | `Salem/Numbers.lean` |
| Lemma 8 (보조정리 8): finiteness in ℤ[β] | `Salem.finite_adjoin_norm_le` (from Mathlib `NumberField.Embeddings.finite_of_norm_le`) | `Salem/Pisot.lean` |
| Theorem 9 (정리 9): Pisot ⇒ `Per β = ℚ(β) ∩ [0,1)` | `Salem.Per_eq_of_isPisot`, `Salem.rat_mem_Per_of_isPisot` | `Salem/Pisot.lean` |
| Theorem 10 (정리 10): Schmidt necessity | `Salem.isPisot_or_isSalem_of_rat_mem_Per` | `Salem/Schmidt.lean` |
| Proposition 6 (명제 6): Salem degree even and ≥ 4 | `Salem.even_natDegree_minpoly`, `Salem.four_le_natDegree_minpoly` | `Salem/SalemNumber.lean` |
| Section 2.5 after Definition 5: power sums are integers; Pisot `‖β^n‖ → 0` | `Salem.sum_pow_aroots_int`, `Salem.exists_int_seq_tendsto_zero` | `Salem/SalemNumber.lean` |
| Section 2.4 remarks (conjugate roots, `|z|=1 ↔ z̄=1/z` for `z ≠ 0`) | `Salem.aeval_conj_eq_zero`, `Salem.aeval_conj_eq_zero_rat`, `Salem.norm_eq_one_iff_conj_eq_inv` | `Salem/SalemNumber.lean` |
| Lemma 12 (보조정리 12): Parry's criterion (both directions) | `Salem.parry_criterion` | `Salem/Parry.lean` |
| Section 3.1 setup: `x⁴−ax³+bx²−ax+1` is the minimal polynomial of a Salem number iff the (a,b) inequalities hold | `Salem.quartic_salem_iff`, `Salem.quartic_conditions`, `Salem.salem_of_conditions` | `Salem/Quartic.lean` |
| Lemma 11 (보조정리 11): `⌊β⌋` by the range of `b` | `Salem.floor_salem_quartic` | `Salem/Quartic.lean` |
| Theorem 13 (정리 13), cases (i)-(iii) | `Salem.boyd_cases_i_ii_iii` (`boyd_case_i_one`, `boyd_case_i_two`, `boyd_case_ii`, `boyd_case_iii`, shape `Salem.BoydExpansion`) | `Salem/BoydSmall.lean` |
| Theorem 13 (정리 13), case (iv), general `k ≥ 2` | `Salem.boydLarge` (digits `Salem.blDigit`), `Salem.boydLarge_exists_k`, `Salem.boydLarge_cond_iff` | `Salem/BoydLarge.lean` |
| Section 5 (방법): integer state `(c_0..c_{d-1})` exists, unique, repeats iff orbit repeats | `Salem.orbit_eq_sum_int`, `Salem.int_repr_unique`, `Salem.orbit_eq_iff_state_eq`, `Salem.exists_state_repeats_iff`, `Salem.one_div_mem_Per_iff_state_repeats` | `Salem/Method.lean` |
| Section 2.7 (왜 살렘 수에서만 어려운가): embedding recursion and bounds | `Salem.embedding_orbit_step`, `Salem.embedding_limsup_le`, `Salem.embedding_norm_le_of_norm_eq_one` | `Salem/Method.lean` |
| Section 3.1 setup (every degree-4 Salem number has minimal polynomial `x⁴−ax³+bx²−ax+1`) | `Salem.salem_minpoly_quartic` | `Salem/Boyd.lean` |
| Theorem 13 (정리 13), full statement: ranges of `b` cover all admissible `b` exactly once, expansion of 1 in each case | `Salem.boyd_theorem` | `Salem/Boyd.lean` |
| Theorem 13, consequences: period in {3,5,9} or even ≥ 4; pre-period exactly 1 | `Salem.boyd_period`, `Salem.boyd_preperiod_one` | `Salem/Boyd.lean` |

Citation-only statements (Schmidt's conjecture, Boyd 1996, Hichri), the hypothesis (`가설 1`, a computational claim), and the example `1 = 0.11 = 0.1011` for the golden ratio are paper-only.

Status: all waves done (every theorem, proposition, lemma and definition of the expert track has a proved Lean counterpart) (axioms: `propext`, `Classical.choice`, `Quot.sound` only). Later waves are listed in the plan.

The table and the Lean comments use the current paper section numbers.

Statement check (2026-12-13): every row above was compared by hand with the paper's expert-track statement (hypotheses, quantifiers, ranges, index conventions) by the Orchestrator, a Claude reviewer and a Codex reviewer. Known harmless differences: Lean's integer-base lemmas accept any natural `b` and `n > 0` where the paper assumes `b >= 2`; Lean's `Per` and orbit definitions are stated for all real `beta` (the paper assumes `beta > 1`); the paper's Lemma 8 uses `sigma_1..sigma_d` for the `d` embeddings while Lean quantifies over all ring homomorphisms (the same set); Lean states the `k` of case (iv) as an existence (`∃ k`) while the paper also shows it is unique (immediate from `(k-1)u < a-3 ≤ ku`); `Salem.parry_criterion` takes a given root `β > 1` while the paper also proves that such a root is unique; `Salem.finite_adjoin_norm_le` is stated for real `β` (all uses in the paper are real).

The general earliest-revisit convention and its least-index argument in section 2.3 are paper-only. Lean's `Per` states existence of a repeat, and Boyd's results give the exact pre-period and period for `x_0 = 1`. Section 2.7 treats the lattice assertion as background. Lemma 8 (`finite_adjoin_norm_le`) proves the finiteness consequence used for periodicity.

Numbering note (2026-12-13): the paper's labels were renumbered into one shared sequence in order of appearance (old to new: Definition 1 to 4, Definition 2 to 5, Proposition 3 to 6, Proposition 4 to 7, Lemma 5 to 8, Theorem 6 to 9, Theorem 7 to 10, Lemma 8 to 11, Lemma 9 to 12, Theorem 8 to 13; Theorems 1, 2 and Definition 3 unchanged). Lean docstrings and this table use the new numbers. Older files in `docs/plans/` and `docs/history/` keep the old numbers.
