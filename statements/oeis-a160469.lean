import Mathlib

/-!
# OEIS A160469

Source: https://oeis.org/A160469
Credit: @Qwer2077

The conjecture is A160469(n) = A002430(n) * A089170(n-1) for n ≥ 1.

The left column is defined by Michael Somos's polynomial recurrence and coefficient rule
in https://oeis.org/A160468. At index n = 1 the coefficient is that of the constant
polynomial 1. At index n = m + 1, the relevant row is extracted from the polynomial
indexed by 2m and normalized by the largest power of 2 dividing (2m)!.

The two sequences on the right use the Bernoulli-number formulas in
https://oeis.org/A002430 and https://oeis.org/A089170. The quotient of their signed
numerators and the left column normalization are expressed in ℚ.
-/

namespace OMA.S_oeis_a160469

/-- The polynomials in the coefficient rule for A160468. -/
noncomputable def rowPolynomial : ℕ → Polynomial ℚ
  | 0 => 1
  | 1 => 1
  | m + 2 => Polynomial.X * ∑ k : Fin (m + 2),
      have _hk := k.isLt
      Polynomial.C ((m + 1).choose k.val : ℚ) * rowPolynomial k.val * rowPolynomial (m + 1 - k.val)
termination_by m => m
decreasing_by all_goals omega

/-- A160469, with its offset of 1. -/
noncomputable def leftColumn (n : ℕ) : ℚ :=
  let m := n - 1
  (rowPolynomial (2 * m)).coeff m / (2 : ℚ) ^ padicValNat 2 (2 * m).factorial

/-- A002430, the numerator of the tangent series coefficient of degree 2n-1. -/
def tangentNumerator (n : ℕ) : ℚ :=
  (((-1 : ℚ) ^ (n - 1) * 2 ^ (2 * n) * (2 ^ (2 * n) - 1) * bernoulli (2 * n)) /
    ((2 * n).factorial : ℚ)).num

/-- A089170, with its offset of 0. -/
def numeratorRatio (m : ℕ) : ℚ :=
  let n := m + 1
  let b : ℚ := (4 ^ n - 1) * bernoulli (2 * n)
  ((b / (n : ℚ)).num : ℚ) / ((b / ((2 * n).factorial : ℚ)).num : ℚ)

theorem main : ∀ n : ℕ, 1 ≤ n → leftColumn n = tangentNumerator n * numeratorRatio (n - 1) := by
  sorry

end OMA.S_oeis_a160469
