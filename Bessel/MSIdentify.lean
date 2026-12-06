/-
Copyright (c) 2026 Louis P. Slothouber. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic), Codex (OpenAI)
-/
import Mathlib.Analysis.Complex.CauchyIntegral
import Bessel.MehlerSonine
import Bessel.Poisson

/-!
# The sine Mehler–Sonine formula for J₀

For z > 0, the interval integrals ∫₀^T sin(z cosh t) dt tend to (π/2)·J₀(z) as T → ∞.
This is the real part of the rectangle contour identity for exp(i z sin w), with the top
edge tending to zero. See [DLMF 10.9.9](https://dlmf.nist.gov/10.9.E9).
-/

namespace Bessel

open scoped Nat Real Topology
open MeasureTheory intervalIntegral Filter Complex

/-! ## The entire integrand `f w = exp (I·z·sin w)` -/

/-- The contour integrand, `f w = exp (I·z·sin w)`. -/
noncomputable def msF (z : ℝ) (w : ℂ) : ℂ := Complex.exp (Complex.I * z * Complex.sin w)

/-- `msF z` is entire (differentiable everywhere on ℂ). -/
private theorem differentiable_msF (z : ℝ) : Differentiable ℂ (msF z) := by
  unfold msF
  fun_prop

/-! ## Edge integrand evaluations -/

/-- **Bottom edge** (`w = θ`, real): `f θ = exp (I·z·sin θ)`, whose real part is `cos(z sin θ)`. -/
theorem msF_bottom (z θ : ℝ) :
    msF z (θ + (0 : ℝ) * Complex.I) = Complex.exp (Complex.I * z * Real.sin θ) := by
  simp [msF, Complex.ofReal_sin]

/-- Real part of the bottom integrand: `Re (exp (I·z·sin θ)) = cos (z·sin θ)`. -/
private theorem re_msF_bottom (z θ : ℝ) :
    (Complex.exp (Complex.I * z * Real.sin θ)).re = Real.cos (z * Real.sin θ) := by
  have : Complex.I * (z : ℂ) * (Real.sin θ : ℂ) = (↑(z * Real.sin θ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [this, Complex.exp_ofReal_mul_I_re]

/-- **Right edge** (`w = π/2 + s·I`): `sin w = cosh s` (real), so `f = exp (I·z·cosh s)`. -/
theorem msF_right (z s : ℝ) :
    msF z ((Real.pi / 2 : ℝ) + (s : ℝ) * Complex.I)
      = Complex.exp (Complex.I * z * Real.cosh s) := by
  unfold msF
  congr 1
  rw [Complex.sin_add]
  rw [show ((Real.pi / 2 : ℝ) : ℂ) = ((Real.pi : ℝ) : ℂ) / 2 by push_cast; ring]
  rw [Complex.sin_mul_I, Complex.cos_mul_I]
  -- sin(π/2)=1, cos(π/2)=0
  rw [show ((Real.pi : ℝ) : ℂ) / 2 = ((Real.pi / 2 : ℝ) : ℂ) by push_cast; ring]
  rw [← Complex.ofReal_sin, ← Complex.ofReal_cos]
  rw [Real.sin_pi_div_two, Real.cos_pi_div_two]
  push_cast
  ring

/-- **Left edge** (`w = s·I`): `sin w = I·sinh s`, so `I·z·sin w = −z·sinh s` (real),
    and `f = exp (−z·sinh s)`, a positive real. -/
theorem msF_left (z s : ℝ) :
    msF z ((0 : ℝ) + (s : ℝ) * Complex.I)
      = (↑(Real.exp (-(z * Real.sinh s))) : ℂ) := by
  unfold msF
  rw [Complex.ofReal_zero, zero_add, Complex.sin_mul_I]
  rw [show Complex.I * (z : ℂ) * (Complex.sinh s * Complex.I)
        = ((z : ℂ) * Complex.sinh s) * (Complex.I * Complex.I) by ring]
  rw [Complex.I_mul_I]
  rw [← Complex.ofReal_sinh]
  rw [show ((z : ℂ) * (Real.sinh s : ℂ)) * (-1) = (↑(-(z * Real.sinh s)) : ℂ) by push_cast; ring]
  rw [Complex.ofReal_exp]

/-! ## The rectangle identity at finite `T` -/

/-- Raw Cauchy–Goursat identity on the rectangle `[0,π/2]×[0,T]` for `msF z`. -/
theorem msF_rect (z T : ℝ) :
    (((∫ x in (0:ℝ)..(Real.pi/2), msF z (↑x + ↑(0:ℝ) * Complex.I))
        - ∫ x in (0:ℝ)..(Real.pi/2), msF z (↑x + ↑T * Complex.I))
      + Complex.I • ∫ y in (0:ℝ)..T, msF z (↑(Real.pi/2) + ↑y * Complex.I))
      - Complex.I • ∫ y in (0:ℝ)..T, msF z (↑(0:ℝ) + ↑y * Complex.I) = 0 := by
  have h := Complex.integral_boundary_rect_eq_zero_of_differentiableOn (msF z)
    (0 : ℂ) (↑(Real.pi/2) + ↑T * Complex.I)
    ((differentiable_msF z).differentiableOn)
  simpa using h

/-! ## Real parts of the edge integrals -/

/-- Generic: real part of an interval integral of a continuous ℂ-valued function. -/
theorem re_intervalIntegral {a b : ℝ} {g : ℝ → ℂ} (hg : Continuous g) :
    (∫ x in a..b, g x).re = ∫ x in a..b, (g x).re := by
  exact (intervalIntegral.intervalIntegral_re (hg.intervalIntegrable a b)).symm

/-- Generic: imaginary part of an interval integral of a continuous ℂ-valued function. -/
theorem im_intervalIntegral {a b : ℝ} {g : ℝ → ℂ} (hg : Continuous g) :
    (∫ x in a..b, g x).im = ∫ x in a..b, (g x).im := by
  exact (intervalIntegral.intervalIntegral_im (hg.intervalIntegrable a b)).symm

/-- Bottom edge real part: `Re (∫₀^{π/2} f(x)) = ∫₀^{π/2} cos(z sin θ) dθ`. -/
private theorem re_bottom (z : ℝ) :
    (∫ x in (0:ℝ)..(Real.pi/2), msF z (↑x + ↑(0:ℝ) * Complex.I)).re
      = ∫ θ in (0:ℝ)..(Real.pi/2), Real.cos (z * Real.sin θ) := by
  rw [re_intervalIntegral (by unfold msF; fun_prop)]
  apply intervalIntegral.integral_congr
  intro θ _
  change (msF z (↑θ + ↑(0:ℝ) * Complex.I)).re = _
  rw [msF_bottom, re_msF_bottom]

/-- Right edge: `Re (I • ∫₀^T f(π/2 + s·I)) = − ∫₀^T sin(z cosh s) ds`. -/
private theorem re_right (z T : ℝ) :
    (Complex.I • ∫ y in (0:ℝ)..T, msF z (↑(Real.pi/2) + ↑y * Complex.I)).re
      = - ∫ s in (0:ℝ)..T, Real.sin (z * Real.cosh s) := by
  rw [smul_eq_mul, Complex.I_mul_re]
  rw [im_intervalIntegral (by unfold msF; fun_prop)]
  rw [show (∫ s in (0:ℝ)..T, (msF z (↑(Real.pi/2) + ↑s * Complex.I)).im)
        = ∫ s in (0:ℝ)..T, Real.sin (z * Real.cosh s) from by
        apply intervalIntegral.integral_congr
        intro s _
        change (msF z (↑(Real.pi/2) + ↑s * Complex.I)).im = _
        rw [msF_right,
          show Complex.I * (z : ℂ) * (Real.cosh s : ℂ)
            = (↑(z * Real.cosh s) : ℂ) * Complex.I from by push_cast; ring,
          Complex.exp_ofReal_mul_I_im]]

/-- Left edge: `Re (I • ∫₀^T f(s·I)) = 0` (the integrand is real, so `I•` is purely imaginary). -/
private theorem re_left (z T : ℝ) :
    (Complex.I • ∫ y in (0:ℝ)..T, msF z (↑(0:ℝ) + ↑y * Complex.I)).re = 0 := by
  rw [smul_eq_mul, Complex.I_mul_re]
  rw [im_intervalIntegral (by unfold msF; fun_prop)]
  rw [show (∫ s in (0:ℝ)..T, (msF z (↑(0:ℝ) + ↑s * Complex.I)).im) = ∫ _s in (0:ℝ)..T, (0:ℝ) from by
        apply intervalIntegral.integral_congr
        intro s _
        change (msF z (↑(0:ℝ) + ↑s * Complex.I)).im = _
        rw [msF_left, Complex.ofReal_im]]
  simp

/-! ## The finite-`T` real-part identity -/

/-- The real part of the top-edge integral, `Re (∫₀^{π/2} f(θ + T·I))`. -/
noncomputable def msTopRe (z T : ℝ) : ℝ :=
  (∫ x in (0:ℝ)..(Real.pi/2), msF z (↑x + ↑T * Complex.I)).re

/-- **Finite-`T` real-part contour identity.** For all `z T`,
    `∫₀^{π/2} cos(z sin θ) dθ − ∫₀^T sin(z cosh s) ds = Re(top(T))`. -/
private theorem msF_realPart_identity (z T : ℝ) :
    (∫ θ in (0:ℝ)..(Real.pi/2), Real.cos (z * Real.sin θ))
      - ∫ s in (0:ℝ)..T, Real.sin (z * Real.cosh s)
      = msTopRe z T := by
  have h := congrArg Complex.re (msF_rect z T)
  simp only [Complex.sub_re, Complex.add_re, Complex.zero_re] at h
  rw [re_bottom, re_right, re_left] at h
  -- h : ((∫ cos) - topRe) + (- ∫ sin) - 0 = 0
  unfold msTopRe
  linarith [h]

/-! ## Top edge → 0 -/

/-- Norm of the top-edge integrand: `‖f(θ + T·I)‖ = exp(−z·cos θ·sinh T)`. -/
theorem norm_msF_top (z θ T : ℝ) :
    ‖msF z (↑θ + ↑T * Complex.I)‖ = Real.exp (-(z * Real.cos θ * Real.sinh T)) := by
  unfold msF
  rw [Complex.norm_exp]
  congr 1
  -- (I * z * sin (θ + T I)).re = - z cos θ sinh T
  rw [Complex.sin_add]
  rw [show (↑T : ℂ) * Complex.I = (T : ℂ) * Complex.I from rfl]
  rw [show Complex.sin ((T : ℂ) * Complex.I) = Complex.sinh (T : ℂ) * Complex.I from
        Complex.sin_mul_I _,
     show Complex.cos ((T : ℂ) * Complex.I) = Complex.cosh (T : ℂ) from Complex.cos_mul_I _]
  rw [← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sinh, ← Complex.ofReal_cosh]
  simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.add_re, Complex.add_im]
  ring

/-- Closed form for the dominating integral: for `k > 0`,
    `∫₀^{π/2} exp(−k(π/2−θ)) dθ = (1 − exp(−kπ/2))/k`. -/
theorem integral_exp_chord (k : ℝ) (hk : k ≠ 0) :
    (∫ θ in (0:ℝ)..(Real.pi/2), Real.exp (-(k * (Real.pi/2 - θ))))
      = (1 - Real.exp (-(k * (Real.pi/2)))) / k := by
  have hderiv : ∀ θ ∈ Set.uIcc (0:ℝ) (Real.pi/2),
      HasDerivAt (fun θ => (1/k) * Real.exp (-(k * (Real.pi/2 - θ))))
        (Real.exp (-(k * (Real.pi/2 - θ)))) θ := by
    intro θ _
    have h1 : HasDerivAt (fun θ : ℝ => -(k * (Real.pi/2 - θ))) k θ := by
      have : HasDerivAt (fun θ : ℝ => -(k * (Real.pi/2 - θ))) (-(k * (0 - 1))) θ := by
        apply HasDerivAt.neg
        apply HasDerivAt.const_mul
        exact (hasDerivAt_const θ (Real.pi/2)).sub (hasDerivAt_id θ)
      simpa using this
    have hscale : (1 / k) * (Real.exp (-(k * (Real.pi/2 - θ))) * k) =
        Real.exp (-(k * (Real.pi/2 - θ))) := by field_simp
    rw [← hscale]
    exact h1.exp.const_mul (1/k)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv]
  · simp only [sub_self, neg_zero, Real.exp_zero, mul_zero, mul_one]
    rw [show (Real.pi/2 - 0 : ℝ) = Real.pi/2 by ring]
    field_simp
  · apply Continuous.intervalIntegrable
    fun_prop

/-- Pointwise chord bound: for `z > 0`, `0 < sinh T`, and `θ ∈ [0, π/2]`,
    `exp(−z cos θ sinh T) ≤ exp(−(z·(2/π)·sinh T)·(π/2 − θ))`. -/
theorem exp_top_le_exp_chord {z T θ : ℝ} (hz : 0 < z) (hsT : 0 < Real.sinh T)
    (hθ : θ ∈ Set.Icc (0 : ℝ) (Real.pi / 2)) :
    Real.exp (-(z * Real.cos θ * Real.sinh T))
      ≤ Real.exp (-((z * (2/Real.pi) * Real.sinh T) * (Real.pi/2 - θ))) := by
  apply Real.exp_le_exp.mpr
  -- need: -(z cos θ sinh T) ≤ -(z (2/π) sinh T (π/2 - θ))
  -- i.e. z (2/π) sinh T (π/2-θ) ≤ z cos θ sinh T, i.e. (2/π)(π/2-θ) ≤ cos θ.
  have hθ0 : 0 ≤ θ := hθ.1
  have hθ1 : θ ≤ Real.pi/2 := hθ.2
  have hchord : 2/Real.pi * (Real.pi/2 - θ) ≤ Real.sin (Real.pi/2 - θ) :=
    Real.mul_le_sin (by linarith) (by linarith)
  rw [Real.sin_pi_div_two_sub] at hchord
  have hzsT : 0 < z * Real.sinh T := mul_pos hz hsT
  nlinarith [hchord, hzsT, mul_pos hz hsT]

/-- **Top-edge bound.** For `z > 0` and `0 < sinh T`,
    `|Re(top(T))| ≤ π / (2·(z·sinh T))`. -/
private theorem msTopRe_abs_le {z T : ℝ} (hz : 0 < z) (hsT : 0 < Real.sinh T) :
    |msTopRe z T| ≤ Real.pi / (2 * (z * Real.sinh T)) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hpihalf : (0:ℝ) ≤ Real.pi/2 := by linarith
  -- Step 1: |Re ∫| ≤ ‖∫‖ ≤ ∫ ‖f‖ = ∫ exp(-z cos θ sinh T)
  have h1 : |msTopRe z T|
      ≤ ∫ θ in (0:ℝ)..(Real.pi/2), Real.exp (-(z * Real.cos θ * Real.sinh T)) := by
    unfold msTopRe
    calc |(∫ x in (0:ℝ)..(Real.pi/2), msF z (↑x + ↑T * Complex.I)).re|
        ≤ ‖∫ x in (0:ℝ)..(Real.pi/2), msF z (↑x + ↑T * Complex.I)‖ :=
          Complex.abs_re_le_norm _
      _ ≤ ∫ θ in (0:ℝ)..(Real.pi/2), ‖msF z (↑θ + ↑T * Complex.I)‖ :=
          intervalIntegral.norm_integral_le_integral_norm hpihalf
      _ = ∫ θ in (0:ℝ)..(Real.pi/2), Real.exp (-(z * Real.cos θ * Real.sinh T)) := by
          apply intervalIntegral.integral_congr
          intro θ _
          exact norm_msF_top z θ T
  -- Step 2: comparison with the chord-exponential
  set k := z * (2/Real.pi) * Real.sinh T with hk
  have hkpos : 0 < k := by
    rw [hk]; positivity
  have h2 : (∫ θ in (0:ℝ)..(Real.pi/2), Real.exp (-(z * Real.cos θ * Real.sinh T)))
      ≤ ∫ θ in (0:ℝ)..(Real.pi/2), Real.exp (-(k * (Real.pi/2 - θ))) := by
    apply intervalIntegral.integral_mono_on hpihalf
      (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop)
    intro θ hθ
    have := exp_top_le_exp_chord hz hsT hθ
    -- rewrite k * (π/2 - θ) = (z (2/π) sinh T) * (π/2 - θ)
    rw [hk]
    exact this
  -- Step 3: closed form and final bound
  have h3 : (∫ θ in (0:ℝ)..(Real.pi/2), Real.exp (-(k * (Real.pi/2 - θ))))
      = (1 - Real.exp (-(k * (Real.pi/2)))) / k := integral_exp_chord k (ne_of_gt hkpos)
  have h4 : (1 - Real.exp (-(k * (Real.pi/2)))) / k ≤ 1 / k := by
    have hexp : 0 ≤ Real.exp (-(k * (Real.pi/2))) := (Real.exp_pos _).le
    gcongr
    linarith [hexp]
  -- 1/k = π / (2 z sinh T)
  have h5 : 1 / k = Real.pi / (2 * (z * Real.sinh T)) := by
    rw [hk]; field_simp
  calc |msTopRe z T| ≤ _ := h1
    _ ≤ _ := h2
    _ = (1 - Real.exp (-(k * (Real.pi/2)))) / k := h3
    _ ≤ 1 / k := h4
    _ = Real.pi / (2 * (z * Real.sinh T)) := h5

/-- **Top edge vanishes.** For `z > 0`, `Re(top(T)) → 0` as `T → ∞`. -/
private theorem tendsto_msTopRe_zero {z : ℝ} (hz : 0 < z) :
    Tendsto (fun T => msTopRe z T) atTop (𝓝 0) := by
  -- bound: |msTopRe z T| ≤ π/(2 (z sinh T)) → 0
  have hbound : Tendsto (fun T => Real.pi / (2 * (z * Real.sinh T))) atTop (𝓝 0) := by
    have hden : Tendsto (fun T => 2 * (z * Real.sinh T)) atTop atTop := by
      apply Filter.Tendsto.const_mul_atTop (by norm_num : (0:ℝ) < 2)
      exact tendsto_z_mul_sinh_atTop hz
    simpa using hden.const_div_atTop Real.pi
  apply squeeze_zero_norm' _ hbound
  filter_upwards [eventually_gt_atTop (0:ℝ)] with T hT
  have hsT : 0 < Real.sinh T := Real.sinh_pos_iff.mpr hT
  rw [Real.norm_eq_abs]
  exact msTopRe_abs_le hz hsT

/-! ## Poisson halving: `∫₀^{π/2} cos(z sin θ) = (π/2)·J₀ z` -/

/-- The upper half equals the lower half: `∫_{π/2}^π cos(z sin θ) = ∫_0^{π/2} cos(z sin θ)`,
    by the substitution `θ ↦ π − θ` (using `sin (π − θ) = sin θ`). -/
private theorem cos_zsin_upper_eq_lower (z : ℝ) :
    (∫ θ in (Real.pi/2)..Real.pi, Real.cos (z * Real.sin θ))
      = ∫ θ in (0:ℝ)..(Real.pi/2), Real.cos (z * Real.sin θ) := by
  have key : (∫ x in (0:ℝ)..(Real.pi/2), Real.cos (z * Real.sin (Real.pi - x)))
      = ∫ x in (Real.pi - Real.pi/2)..(Real.pi - 0), Real.cos (z * Real.sin x) :=
    intervalIntegral.integral_comp_sub_left (a := 0) (b := Real.pi/2)
      (fun θ => Real.cos (z * Real.sin θ)) Real.pi
  rw [show Real.pi - Real.pi/2 = Real.pi/2 by ring, show Real.pi - (0:ℝ) = Real.pi by ring] at key
  rw [← key]
  apply intervalIntegral.integral_congr
  intro x _
  simp only [Real.sin_pi_sub]

/-- **Halving identity**: `∫₀^π cos(z sin θ) = 2 · ∫₀^{π/2} cos(z sin θ)`. -/
private theorem cos_zsin_halving (z : ℝ) :
    (∫ θ in (0:ℝ)..Real.pi, Real.cos (z * Real.sin θ))
      = 2 * ∫ θ in (0:ℝ)..(Real.pi/2), Real.cos (z * Real.sin θ) := by
  have hcont : Continuous (fun θ => Real.cos (z * Real.sin θ)) := by fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable 0 (Real.pi/2)) (hcont.intervalIntegrable (Real.pi/2) Real.pi)]
  rw [cos_zsin_upper_eq_lower]
  ring

/-- `∫₀^{π/2} cos(z sin θ) dθ = (π/2) · J₀ z`. From `besselJ0_poisson` and the halving identity. -/
private theorem integral_cos_zsin_half (z : ℝ) :
    (∫ θ in (0:ℝ)..(Real.pi/2), Real.cos (z * Real.sin θ)) = Real.pi / 2 * besselJ0 z := by
  have hp := besselJ0_poisson z
  rw [cos_zsin_halving] at hp
  -- hp : J₀ z = (1/π) * (2 * ∫₀^{π/2})
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp at hp ⊢
  linarith [hp]

/-! ## The sine Mehler–Sonine limit -/

/-- For `z > 0`, `∫₀^T sin(z cosh t) dt → (π/2)·J₀ z` as `T → ∞`. -/
theorem besselJ0_mehlerSonine (z : ℝ) (hz : 0 < z) :
    Filter.Tendsto (fun T => ∫ t in (0:ℝ)..T, Real.sin (z * Real.cosh t))
      Filter.atTop (𝓝 (Real.pi / 2 * besselJ0 z)) := by
  -- ∫₀^T sin(z cosh s) = (π/2) J₀ z − msTopRe z T   (from the finite-T identity + halving)
  have hrewrite : ∀ T : ℝ,
      (∫ t in (0:ℝ)..T, Real.sin (z * Real.cosh t))
        = Real.pi / 2 * besselJ0 z - msTopRe z T := by
    intro T
    have h := msF_realPart_identity z T
    rw [integral_cos_zsin_half] at h
    linarith [h]
  -- (π/2) J₀ z − msTopRe z T → (π/2) J₀ z − 0
  have hlim : Tendsto (fun T => Real.pi / 2 * besselJ0 z - msTopRe z T) atTop
      (𝓝 (Real.pi / 2 * besselJ0 z - 0)) :=
    tendsto_const_nhds.sub (tendsto_msTopRe_zero hz)
  rw [sub_zero] at hlim
  exact hlim.congr (fun T => (hrewrite T).symm)

/-- For `z > 0`, `mehlerSonineLimit z = (π/2)·J₀ z`. -/
theorem mehlerSonineLimit_eq (z : ℝ) (hz : 0 < z) :
    mehlerSonineLimit z = Real.pi / 2 * besselJ0 z :=
  tendsto_nhds_unique (tendsto_mehlerSonine z hz) (besselJ0_mehlerSonine z hz)

end Bessel
