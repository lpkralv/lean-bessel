/-
Copyright (c) 2026 Louis P. Slothouber. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic), Codex (OpenAI)
-/
import Mathlib.Tactic.FunProp
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Bessel.J0

/-!
# The Poisson integral for J₀

For real z, J₀(z) = (1/π) ∫₀^π cos(z sin θ) dθ. The Wallis formula used here is
∫₀^π sin(θ)²ᵏ dθ = π·(2k)!/(4ᵏ(k!)²).
-/

namespace Bessel

open scoped Nat Real
open Finset

/-! ## The Wallis product identity -/

/-- The Wallis product equals `(2k)! / (4^k (k!)²)`. -/
private theorem prod_wallis_ratio (k : ℕ) :
    ∏ i ∈ range k, (2 * (i : ℝ) + 1) / (2 * i + 2)
      = ((2 * k).factorial : ℝ) / (4 ^ k * ((k.factorial : ℝ)) ^ 2) := by
  induction k with
  | zero => simp
  | succ n ih =>
    rw [prod_range_succ, ih]
    have hfac : (0 : ℝ) < (n.factorial : ℝ) := by positivity
    have h2 : (2 * (n + 1)).factorial = (2 * n + 2) * ((2 * n + 1) * (2 * n).factorial) := by
      have : 2 * (n + 1) = (2 * n + 1) + 1 := by ring
      rw [this, Nat.factorial_succ, Nat.factorial_succ]
    have hfsucc : ((n + 1).factorial : ℝ) = ((n : ℝ) + 1) * (n.factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    rw [h2, hfsucc]
    push_cast
    rw [pow_succ]
    field_simp
    ring

/-- `∫₀^π sin(θ)^(2k) dθ = π · (2k)! / (4^k (k!)²)`. -/
theorem wallis_even (k : ℕ) :
    ∫ θ in (0:ℝ)..Real.pi, (Real.sin θ) ^ (2 * k)
      = Real.pi * ((2 * k).factorial : ℝ) / (4 ^ k * ((k.factorial : ℝ)) ^ 2) := by
  rw [integral_sin_pow_even, prod_wallis_ratio]
  ring

/-! ## The Poisson integral representation

We swap the integral and the cosine power series. The integrand family, as bundled continuous
maps, is `poissonTerm z n : θ ↦ (-1)^n · (z · sin θ)^(2n) / (2n)!`. Its restriction to the compact
`uIcc 0 π` has sup-norm bounded by `|z|^(2n)/(2n)!`, which is summable; that is the hypothesis of
`intervalIntegral.tsum_intervalIntegral_eq_of_summable_norm`. -/

open MeasureTheory intervalIntegral

/-- The `n`-th term of the cosine series of `cos (z · sin θ)`, as a continuous map in `θ`. -/
noncomputable def poissonTerm (z : ℝ) (n : ℕ) : C(ℝ, ℝ) :=
  ⟨fun θ => (-1 : ℝ) ^ n * (z * Real.sin θ) ^ (2 * n) / ((2 * n).factorial : ℝ),
    by fun_prop⟩

/-- Pointwise the term family sums to `cos (z · sin θ)` (this is `Real.cos_eq_tsum`). -/
private theorem poissonTerm_tsum (z θ : ℝ) :
    ∑' n : ℕ, poissonTerm z n θ = Real.cos (z * Real.sin θ) := by
  rw [Real.cos_eq_tsum]
  rfl

/-- The compact `[0, π]` (as a `Compacts ℝ`), the domain on which sup-norms are taken. -/
noncomputable def IccPi : TopologicalSpace.Compacts ℝ :=
  ⟨Set.uIcc (0:ℝ) Real.pi, isCompact_uIcc⟩

/-- Sup-norm bound on the compact `[0, π]`: each restricted term has norm `≤ |z|^(2n)/(2n)!`. -/
private theorem poissonTerm_norm_le (z : ℝ) (n : ℕ) :
    ‖(poissonTerm z n).restrict IccPi‖ ≤ |z| ^ (2 * n) / ((2 * n).factorial : ℝ) := by
  rw [ContinuousMap.norm_le _ (by positivity)]
  rintro ⟨θ, hθ⟩
  rw [ContinuousMap.restrict_apply]
  change ‖(-1 : ℝ) ^ n * (z * Real.sin θ) ^ (2 * n) / ((2 * n).factorial : ℝ)‖ ≤ _
  rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  rw [abs_of_nonneg (by positivity : (0:ℝ) ≤ ((2 * n).factorial : ℝ))]
  -- |z sin θ|^(2n)/(2n)! ≤ |z|^(2n)/(2n)!, since |z sin θ| ≤ |z| (as |sin θ| ≤ 1).
  have hzsin : |z * Real.sin θ| ≤ |z| := by
    rw [abs_mul]
    calc |z| * |Real.sin θ| ≤ |z| * 1 :=
          mul_le_mul_of_nonneg_left (Real.abs_sin_le_one θ) (abs_nonneg z)
      _ = |z| := mul_one _
  gcongr

/-- Summability of the sup-norm bounds (along the even-power factorial weights). -/
private theorem poissonTerm_summable_norm (z : ℝ) :
    Summable (fun n : ℕ => ‖(poissonTerm z n).restrict IccPi‖) := by
  apply Summable.of_nonneg_of_le (fun n => norm_nonneg _) (poissonTerm_norm_le z)
  -- Σ |z|^(2n)/(2n)! converges: it is the even subseries of the (summable) exp series, and a
  -- nonnegative series dominated by Σ |z|^m/m! via the injection n ↦ 2n.
  have hcos : Summable (fun n : ℕ => (-1 : ℝ) ^ n * (|z|) ^ (2 * n) / ((2 * n).factorial : ℝ)) :=
    (Real.hasSum_cos (|z|)).summable
  -- |·| of the cos-series term is exactly |z|^(2n)/(2n)! (the sign is ±1).
  have habs : ∀ n : ℕ, |(-1 : ℝ) ^ n * (|z|) ^ (2 * n) / ((2 * n).factorial : ℝ)|
      = |z| ^ (2 * n) / ((2 * n).factorial : ℝ) := by
    intro n
    rw [abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_pow, abs_abs,
      abs_of_nonneg (by positivity : (0:ℝ) ≤ ((2 * n).factorial : ℝ))]
  have hbound : Summable (fun n : ℕ => |z| ^ (2 * n) / ((2 * n).factorial : ℝ)) := by
    have := hcos.abs
    simpa only [habs] using this
  exact hbound

/-- The integral of the `n`-th cosine series term is `π · c n · (z²)^n`. -/
private theorem integral_poissonTerm (z : ℝ) (n : ℕ) :
    (∫ θ in (0:ℝ)..Real.pi, poissonTerm z n θ) = Real.pi * c n * (z ^ 2) ^ n := by
  have hconst :
      (fun θ => (poissonTerm z n) θ)
        = (fun θ => ((-1 : ℝ) ^ n * z ^ (2 * n) / ((2 * n).factorial : ℝ))
            * (Real.sin θ) ^ (2 * n)) := by
    funext θ
    change (-1 : ℝ) ^ n * (z * Real.sin θ) ^ (2 * n) / ((2 * n).factorial : ℝ) = _
    rw [mul_pow]; ring
  rw [hconst, intervalIntegral.integral_const_mul, wallis_even]
  -- now: ((-1)^n z^(2n)/(2n)!) * (π (2n)!/(4^n (n!)²)) = π · c n · (z²)^n
  have hfac : (0 : ℝ) < ((2 * n).factorial : ℝ) := by positivity
  rw [c, ← pow_mul]
  field_simp

/-- For every real `z`, `J₀(z) = (1/π) ∫₀^π cos(z · sin θ) dθ`. -/
theorem besselJ0_poisson (z : ℝ) :
    besselJ0 z = (1 / Real.pi) * ∫ θ in (0:ℝ)..Real.pi, Real.cos (z * Real.sin θ) := by
  -- Rewrite the integrand as the tsum of the continuous-map family.
  have hintegrand : (∫ θ in (0:ℝ)..Real.pi, Real.cos (z * Real.sin θ))
      = ∫ θ in (0:ℝ)..Real.pi, ∑' n : ℕ, poissonTerm z n θ := by
    apply intervalIntegral.integral_congr
    intro θ _
    simp only
    rw [poissonTerm_tsum]
  rw [hintegrand]
  -- Swap ∫ and ∑' via dominated convergence (summable sup-norms).
  rw [← intervalIntegral.tsum_intervalIntegral_eq_of_summable_norm (poissonTerm_summable_norm z)]
  -- ∑' n, ∫ poissonTerm z n = ∑' n, π · c n · (z²)^n
  rw [tsum_congr (integral_poissonTerm z)]
  -- = π · ∑' n, c n (z²)^n = π · besselJ0Aux (z²) = π · J₀ z
  rw [show (fun n : ℕ => Real.pi * c n * (z ^ 2) ^ n)
        = (fun n : ℕ => Real.pi * (c n * (z ^ 2) ^ n)) from by funext n; ring]
  rw [(besselJ0Aux_summable (z ^ 2)).tsum_mul_left]
  rw [besselJ0, besselJ0Aux]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp

end Bessel
