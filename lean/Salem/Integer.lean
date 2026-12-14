import Salem.Defs

/-!
# Integer bases (paper section 2.2, Theorems 1 and 2)

Setting: integers `b ≥ 2`, `n ≥ 1`, `a < n`; `rem b n a k = r_k` with `r_0 = a`,
`r_{k+1} = (b r_k) mod n`, and `dig b n a k = d_k` (1-indexed) with `d_{k+1} = ⌊b r_k / n⌋`.
-/

namespace Salem

open Finset

/-- Remainders `r_k` of the long division of `a/n` in base `b`: `r_0 = a`, `r_{k+1} = b r_k mod n`. -/
def rem (b n a : ℕ) : ℕ → ℕ
  | 0 => a
  | k + 1 => (b * rem b n a k) % n

/-- Digits `d_k` (1-indexed): `d_{k+1} = ⌊b r_k / n⌋` (`dig b n a 0` is a junk value). -/
def dig (b n a : ℕ) (k : ℕ) : ℕ := (b * rem b n a (k - 1)) / n

@[simp] lemma rem_zero (b n a : ℕ) : rem b n a 0 = a := rfl
lemma rem_succ (b n a k : ℕ) : rem b n a (k + 1) = (b * rem b n a k) % n := rfl
lemma dig_succ (b n a k : ℕ) : dig b n a (k + 1) = (b * rem b n a k) / n := rfl

/-- `0 ≤ r_k < n`. -/
lemma rem_lt {b n a : ℕ} (hn : 0 < n) (ha : a < n) (k : ℕ) : rem b n a k < n := by
  cases k with
  | zero => exact ha
  | succ k => exact Nat.mod_lt _ hn

/-- Periodicity propagates: if `r_i = r_j` (`i < j`) then `r_{k+(j-i)} = r_k` for `k ≥ i`. -/
lemma rem_periodic {b n a i j : ℕ} (hij : i < j) (h : rem b n a i = rem b n a j) :
    ∀ k, i ≤ k → rem b n a (k + (j - i)) = rem b n a k := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => rw [show i + (j - i) = j by omega, h]
  | succ k hk ih =>
    rw [show k + 1 + (j - i) = (k + (j - i)) + 1 by omega, rem_succ, rem_succ, ih]

/-- Paper Theorem 1 (eventual periodicity of the digits, integer base): there are `i < j ≤ n`
with `r_i = r_j`, and then `d_{k+1+(j-i)} = d_{k+1}` for all `k ≥ i`.
(An earlier draft of the paper wrote `d_{k+(j-i)} = d_k` for `k ≥ i`; the paper now states the version here,
i.e. for `k ≥ i + 1`, since `d_{k+1}` depends on `r_k`.) Also `0 ≤ r_k < n` (`rem_lt`) and the
digits sum to `a/n` (`hasSum_dig`). -/
theorem digits_eventually_periodic {b n a : ℕ} (hn : 0 < n) (ha : a < n) :
    ∃ i j : ℕ, i < j ∧ j ≤ n ∧ rem b n a i = rem b n a j ∧
      ∀ k, i ≤ k → dig b n a (k + 1 + (j - i)) = dig b n a (k + 1) := by
  obtain ⟨x, y, hne, h⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun m : Fin (n + 1) => (⟨rem b n a m, rem_lt hn ha m⟩ : Fin n)) (by simp)
  have h' : rem b n a x = rem b n a y := congrArg Fin.val h
  have key : ∀ i j : ℕ, i < j → j ≤ n → rem b n a i = rem b n a j → ∃ i j : ℕ, i < j ∧ j ≤ n ∧
      rem b n a i = rem b n a j ∧
      ∀ k, i ≤ k → dig b n a (k + 1 + (j - i)) = dig b n a (k + 1) := by
    intro i j hij hj h
    refine ⟨i, j, hij, hj, h, fun k hk => ?_⟩
    rw [show k + 1 + (j - i) = (k + (j - i)) + 1 by omega, dig_succ, dig_succ,
      rem_periodic hij h k hk]
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · exact key x y hlt (by have := y.2; omega) h'
  · exact key y x hgt (by have := x.2; omega) h'.symm

/-- Paper Definition 3 for an integer base: with `β = b` and `x = a/n`, `x_k = r_k / n`
and `d_k` agrees with the long-division digit. -/
theorem orbit_integer_base {b n a : ℕ} (hn : 0 < n) (k : ℕ) :
    orbit (b : ℝ) ((a : ℝ) / n) k = (rem b n a k : ℝ) / n := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [orbit_succ, ih, rem_succ]
    have : (b : ℝ) * ((rem b n a k : ℝ) / n) = ((b * rem b n a k : ℕ) : ℝ) / n := by
      push_cast; ring
    rw [this, Int.fract_div_natCast_eq_div_natCast_mod]

/-- Same, for digits (`1 ≤ k` is not needed: both sides use the junk value `k - 1`). -/
theorem digit_integer_base {b n a : ℕ} (hn : 0 < n) (k : ℕ) :
    digit (b : ℝ) ((a : ℝ) / n) k = dig b n a k := by
  unfold digit dig
  rw [orbit_integer_base hn]
  have : (b : ℝ) * ((rem b n a (k - 1) : ℝ) / n) = ((b * rem b n a (k - 1) : ℕ) : ℝ) / n := by
    push_cast; ring
  rw [this, Nat.floor_div_natCast, Nat.floor_natCast]

/-- Paper Theorem 1 / section 2.2: `a/n = ∑_{k≥1} d_k b^{-k}` for `b ≥ 2`, `a < n`. -/
theorem hasSum_dig {b n a : ℕ} (hb : 2 ≤ b) (hn : 0 < n) (ha : a < n) :
    HasSum (fun k : ℕ => (dig b n a (k + 1) : ℝ) * ((b : ℝ)⁻¹) ^ (k + 1)) ((a : ℝ) / n) := by
  have hb' : (1 : ℝ) < b := by exact_mod_cast hb
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have := hasSum_digits hb' (x := (a : ℝ) / n) (by positivity)
    ((div_lt_one hn').2 (by exact_mod_cast ha))
  simpa [digit_integer_base hn] using this

/-- Key congruence: `r_k ≡ a b^k (mod n)` in `ZMod n`. -/
lemma rem_cast_zmod (b n a k : ℕ) : (rem b n a k : ZMod n) = a * (b : ZMod n) ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [rem_succ, ZMod.natCast_mod, Nat.cast_mul, ih, pow_succ]; ring

/-- `r_k = r_0` iff `ord_n(b)` divides `k` (under the coprimality hypotheses of Theorem 2). -/
lemma rem_eq_start_iff {b n a : ℕ} (hn : 0 < n) (ha : a < n) (hcop : Nat.Coprime a n) (k : ℕ) :
    rem b n a k = a ↔ (b : ZMod n) ^ k = 1 := by
  have : NeZero n := ⟨hn.ne'⟩
  have hu : IsUnit (a : ZMod n) := (ZMod.isUnit_iff_coprime a n).2 hcop
  have h1 : rem b n a k = a ↔ (rem b n a k : ZMod n) = a := by
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (rem_lt hn ha k), Nat.mod_eq_of_lt ha]
  rw [h1, rem_cast_zmod]
  constructor
  · intro h
    exact hu.mul_right_inj.1 (by rw [mul_one]; exact h)
  · intro h; rw [h, mul_one]

/-- Paper Theorem 2 (Euler): if `gcd(a,n) = gcd(b,n) = 1` (with `0 < n`, `a < n`, as in the
setting; `n = 1` is harmless: then `a = 0`, `ord = 1 = φ(1)`) then there is `P ≥ 1` with
`r_P = r_0`; the least such `P` is `ord_n(b) = orderOf (b : ZMod n)`, and it divides `φ(n)`. -/
theorem least_period_eq_orderOf {b n a : ℕ} (hn : 0 < n) (ha : a < n)
    (hca : Nat.Coprime a n) (hcb : Nat.Coprime b n) :
    IsLeast {P : ℕ | 1 ≤ P ∧ rem b n a P = rem b n a 0} (orderOf (b : ZMod n)) ∧
      orderOf (b : ZMod n) ∣ Nat.totient n := by
  have : NeZero n := ⟨hn.ne'⟩
  have hpow : (b : ZMod n) ^ Nat.totient n = 1 := by
    have := (Nat.ModEq.pow_totient hcb)
    have := (ZMod.natCast_eq_natCast_iff _ _ _).2 this
    simpa using this
  have hdvd : orderOf (b : ZMod n) ∣ Nat.totient n := orderOf_dvd_of_pow_eq_one hpow
  have hpos : 0 < orderOf (b : ZMod n) := Nat.pos_of_dvd_of_pos hdvd (Nat.totient_pos.2 hn)
  refine ⟨⟨⟨hpos, ?_⟩, ?_⟩, hdvd⟩
  · simp only [rem_zero]
    rw [rem_eq_start_iff hn ha hca, pow_orderOf_eq_one]
  · rintro Q ⟨hQ, hQ'⟩
    simp only [rem_zero] at hQ'
    rw [rem_eq_start_iff hn ha hca] at hQ'
    exact Nat.le_of_dvd hQ ((orderOf_dvd_iff_pow_eq_one).2 hQ')

/-- Paper Theorem 2, existence part: some `P ≥ 1` has `r_P = r_0`. -/
theorem exists_period {b n a : ℕ} (hn : 0 < n) (ha : a < n)
    (hca : Nat.Coprime a n) (hcb : Nat.Coprime b n) :
    ∃ P : ℕ, 1 ≤ P ∧ rem b n a P = rem b n a 0 :=
  ⟨_, (least_period_eq_orderOf hn ha hca hcb).1.1⟩

end Salem

-- #print axioms Salem.digits_eventually_periodic
-- #print axioms Salem.orbit_integer_base
-- #print axioms Salem.digit_integer_base
-- #print axioms Salem.hasSum_dig
-- #print axioms Salem.least_period_eq_orderOf
-- #print axioms Salem.exists_period
-- #print axioms Salem.rem_lt
