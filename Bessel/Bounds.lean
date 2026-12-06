/-
Copyright (c) 2026 Louis P. Slothouber. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic), Codex (OpenAI)
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Bessel.Poisson

/-!
# Continuity and the unit bound for J₀

J₀ is continuous and |J₀(z)| ≤ 1 for every real z. This module also gives a closed form for
the weighted integral ∫₀^T sinh(t)·sin(z cosh t) dt. The unweighted integral converges
for z > 0 by `Bessel.tendsto_mehlerSonine` in `Bessel.MehlerSonine`.
-/

namespace Bessel

open scoped Nat Real Topology
open MeasureTheory intervalIntegral

/-! ## Continuity -/

/-- `J₀` is continuous on the real line. -/
theorem continuous_besselJ0 : Continuous besselJ0 := by
  rw [continuous_iff_continuousAt]
  intro x
  exact (hasDerivAt_besselJ0 x).continuousAt

/-! ## The unit bound `|J₀ z| ≤ 1` -/

/-- `|J₀ z| ≤ 1` for every real `z`. -/
theorem abs_besselJ0_le_one (z : ℝ) : |besselJ0 z| ≤ 1 := by
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  -- Bound the integral by π in norm.
  have hbound : ‖∫ θ in (0:ℝ)..Real.pi, Real.cos (z * Real.sin θ)‖ ≤ 1 * |Real.pi - 0| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro θ _
    rw [Real.norm_eq_abs]
    exact Real.abs_cos_le_one _
  rw [Real.norm_eq_abs] at hbound
  rw [show |Real.pi - 0| = Real.pi from by rw [sub_zero, abs_of_pos hpi], one_mul] at hbound
  -- Transfer through the (1/π) prefactor.
  rw [besselJ0_poisson, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 1 / Real.pi)]
  rw [div_mul_eq_mul_div, one_mul, div_le_one hpi]
  exact hbound

/-! ## Substitution and integration by parts -/

/-- Under `s = cosh t`, the integral of `sinh t · sin(z cosh t)` on `0..T`
becomes the integral of `sin(z s)` on `1..cosh T`. -/
theorem mehlerSonine_substitution (z T : ℝ) :
    (∫ t in (0:ℝ)..T, Real.sinh t * Real.sin (z * Real.cosh t))
      = ∫ s in (1:ℝ)..Real.cosh T, Real.sin (z * s) := by
  have hderiv : ∀ t ∈ Set.uIcc (0:ℝ) T, HasDerivAt Real.cosh (Real.sinh t) t :=
    fun t _ => Real.hasDerivAt_cosh t
  have hcont : ContinuousOn Real.sinh (Set.uIcc (0:ℝ) T) :=
    Real.continuous_sinh.continuousOn
  have hg : Continuous (fun s : ℝ => Real.sin (z * s)) := by fun_prop
  have h := intervalIntegral.integral_deriv_smul_comp hderiv hcont hg
  simp only [smul_eq_mul, Function.comp, Real.cosh_zero] at h
  exact h

/-- For `z ≠ 0`, `∫ₐ^b sin(z·s) ds = (cos(z a) - cos(z b))/z`. -/
private theorem integral_sin_linear (z a b : ℝ) (hz : z ≠ 0) :
    (∫ s in a..b, Real.sin (z * s)) = (Real.cos (z * a) - Real.cos (z * b)) / z := by
  rw [intervalIntegral.integral_comp_mul_left (fun s => Real.sin s) hz, integral_sin, smul_eq_mul]
  field_simp

/-- For `z ≠ 0`, the integral of `sinh t · sin(z cosh t)` on `0..T`
equals `(cos z - cos(z cosh T)) / z`. -/
theorem integral_sinh_sin_cosh_eq (z T : ℝ) (hz : z ≠ 0) :
    (∫ t in (0:ℝ)..T, Real.sinh t * Real.sin (z * Real.cosh t))
      = (Real.cos z - Real.cos (z * Real.cosh T)) / z := by
  rw [mehlerSonine_substitution, integral_sin_linear z 1 (Real.cosh T) hz, mul_one]

/-! ### Integration by parts

For `z ≠ 0` and `t > 0`, set `v(t) = -1/(z sinh t)` and `u(t) = cos(z cosh t)`.
Then `v(t)·u'(t) = sin(z cosh t)`. On `[1, T]`, integration by parts gives the
boundary term `[vu]₁^T` minus the integral of `v'·u`.
See `Bessel.mehlerSonine_ibp` and `Bessel.tendsto_mehlerSonine` in `Bessel.MehlerSonine`. -/

/-- Derivative of the IBP boundary factor `v(t) = -1/(z·sinh t)`:
    `v'(t) = cosh t / (z · sinh² t)`, valid wherever `z ≠ 0` and `sinh t ≠ 0` (i.e. `t ≠ 0`). -/
theorem hasDerivAt_ibp_boundary (z t : ℝ) (hz : z ≠ 0) (ht : Real.sinh t ≠ 0) :
    HasDerivAt (fun s => -1 / (z * Real.sinh s)) (Real.cosh t / (z * Real.sinh t ^ 2)) t := by
  have h : HasDerivAt (fun s => z * Real.sinh s) (z * Real.cosh t) t :=
    (Real.hasDerivAt_sinh t).const_mul z
  have hinv := h.inv (mul_ne_zero hz ht)
  have hfun : (fun s => -1 / (z * Real.sinh s)) = (fun s => -(z * Real.sinh s)⁻¹) := by
    funext s; field_simp
  rw [hfun]
  convert hinv.neg using 1
  field_simp

end Bessel
