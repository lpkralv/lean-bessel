/-
Copyright (c) 2026 Louis P. Slothouber. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic), Codex (OpenAI)
-/
import Bessel.J0
import Mathlib.Analysis.SpecialFunctions.Bessel

/-!
# The order-zero Bessel function in Mathlib

At every real argument, the real power series `besselJ0` agrees with Mathlib's
`Complex.besselJ 0`.
-/

namespace Bessel

/-- The real power series for `J₀` agrees with Mathlib's complex Bessel function
of the first kind of order zero at every real argument. -/
theorem besselJ0_eq_complex_besselJ (x : ℝ) :
    (besselJ0 x : ℂ) = Complex.besselJ 0 x := by
  rw [besselJ0, besselJ0Aux, Complex.ofReal_tsum, Complex.besselJ_def]
  simp only [Complex.cpow_zero, zero_add, one_mul]
  rw [Complex.regularizedHGFun, Complex.regularizedHGFunSeries,
    ← FormalMultilinearSeries.ofScalarsSum, FormalMultilinearSeries.ofScalars_sum_eq]
  apply tsum_congr
  intro k
  simp only [c, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_neg,
    Complex.ofReal_one, Complex.ofReal_natCast, Complex.ofReal_ofNat, smul_eq_mul,
    Complex.regularizedHGFunCoeff, Multiset.map_zero, Multiset.prod_zero, Multiset.map_singleton,
    Multiset.prod_singleton, add_comm (1 : ℂ), Complex.Gamma_nat_eq_factorial]
  rw [neg_pow (((x : ℂ) / 2) ^ 2), div_pow, div_pow]
  norm_num
  simp only [div_eq_mul_inv, mul_inv_rev, sq]
  ring

/-- The real part of Mathlib's order-zero Bessel function on the real axis is `besselJ0`. -/
theorem besselJ0_eq_complex_besselJ_re (x : ℝ) :
    besselJ0 x = (Complex.besselJ 0 x).re := by
  simpa only [Complex.ofReal_re] using congrArg Complex.re (besselJ0_eq_complex_besselJ x)

end Bessel
