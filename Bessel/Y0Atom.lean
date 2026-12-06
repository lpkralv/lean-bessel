/-
Copyright (c) 2026 Louis P. Slothouber. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic), Codex (OpenAI)
-/
import Bessel.MSIdentify
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# The limit of the cosine Mehler–Sonine integral

For z > 0, the interval integrals ∫₀^T cos(z cosh t) dt tend to
∫₀^∞ exp(−z sinh s) ds − ∫₀^(π/2) sin(z sin θ) dθ as T → ∞.
The two terms are the left and bottom edge contributions to the imaginary part
of the rectangle contour identity for exp(i z sin w).

The classical limit is −(π/2)·Y₀(z). See [DLMF 10.9.9](https://dlmf.nist.gov/10.9.E9).
-/

namespace Bessel

open scoped Nat Real Topology
open MeasureTheory intervalIntegral Filter Complex

/-! ## Integrability of `exp(−z·sinh s)` on `Ioi 0`

Bound: `sinh s ≥ s` for `s ≥ 0` (`Real.self_le_sinh_iff`), so `exp(−z·sinh s) ≤ exp(−z·s)`,
and `exp(−z·s)` is integrable on `Ioi 0` (`MeasureTheory.exp_neg_integrableOn_Ioi`). -/

/-- `exp(−z·sinh s)` is integrable on `(0, ∞)` for `z > 0`. -/
theorem integrableOn_exp_neg_sinh (z : ℝ) (hz : 0 < z) :
    MeasureTheory.IntegrableOn (fun s => Real.exp (-(z * Real.sinh s))) (Set.Ioi (0:ℝ)) := by
  -- dominating integrable function: exp(-z * s) on Ioi 0
  have hdom : MeasureTheory.IntegrableOn (fun s => Real.exp (-z * s)) (Set.Ioi (0:ℝ)) :=
    integrableOn_exp_mul_Ioi (by linarith : -z < 0) 0
  -- measurability of our integrand
  have hmeas : MeasureTheory.AEStronglyMeasurable
      (fun s => Real.exp (-(z * Real.sinh s)))
      (MeasureTheory.volume.restrict (Set.Ioi (0:ℝ))) := by
    apply Continuous.aestronglyMeasurable
    fun_prop
  -- pointwise bound on Ioi 0: ‖exp(-z sinh s)‖ ≤ exp(-z s)
  refine MeasureTheory.Integrable.mono' hdom hmeas ?_
  rw [MeasureTheory.ae_restrict_iff' measurableSet_Ioi]
  filter_upwards with s hs
  have hs0 : (0:ℝ) ≤ s := le_of_lt hs
  have hsinh : s ≤ Real.sinh s := (Real.self_le_sinh_iff).mpr hs0
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  apply Real.exp_le_exp.mpr
  -- -(z sinh s) ≤ -z s  ⟺  z s ≤ z sinh s
  nlinarith [mul_le_mul_of_nonneg_left hsinh hz.le]

/-! ## Convergence of the truncated left-edge integral -/

/-- For `z > 0`, `∫₀^T exp(−z·sinh s) ds` converges to the integral on `(0, ∞)`. -/
private theorem tendsto_exp_neg_sinh_integral (z : ℝ) (hz : 0 < z) :
    Tendsto (fun T => ∫ s in (0:ℝ)..T, Real.exp (-(z * Real.sinh s)))
      atTop (𝓝 (∫ s in Set.Ioi (0:ℝ), Real.exp (-(z * Real.sinh s)))) :=
  MeasureTheory.intervalIntegral_tendsto_integral_Ioi 0
    (integrableOn_exp_neg_sinh z hz) tendsto_id

/-! ## Imaginary parts of the edge integrals -/

/-- Imaginary part of the bottom integrand: `Im (exp (I·z·sin θ)) = sin (z·sin θ)`. -/
private theorem im_msF_bottom (z θ : ℝ) :
    (Complex.exp (Complex.I * z * Real.sin θ)).im = Real.sin (z * Real.sin θ) := by
  have : Complex.I * (z : ℂ) * (Real.sin θ : ℂ) = (↑(z * Real.sin θ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [this, Complex.exp_ofReal_mul_I_im]

/-- Bottom edge imaginary part: `Im (∫₀^{π/2} f(x)) = ∫₀^{π/2} sin(z sin θ) dθ`. -/
private theorem im_bottom (z : ℝ) :
    (∫ x in (0:ℝ)..(Real.pi/2), msF z (↑x + ↑(0:ℝ) * Complex.I)).im
      = ∫ θ in (0:ℝ)..(Real.pi/2), Real.sin (z * Real.sin θ) := by
  rw [im_intervalIntegral (by unfold msF; fun_prop)]
  apply intervalIntegral.integral_congr
  intro θ _
  change (msF z (↑θ + ↑(0:ℝ) * Complex.I)).im = _
  rw [msF_bottom, im_msF_bottom]

/-- Right edge imaginary part: `Im (I • ∫₀^T f(π/2 + s·I)) = + ∫₀^T cos(z cosh s) ds`. -/
private theorem im_right (z T : ℝ) :
    (Complex.I • ∫ y in (0:ℝ)..T, msF z (↑(Real.pi/2) + ↑y * Complex.I)).im
      = ∫ s in (0:ℝ)..T, Real.cos (z * Real.cosh s) := by
  rw [smul_eq_mul, Complex.I_mul_im]
  rw [re_intervalIntegral (by unfold msF; fun_prop)]
  apply intervalIntegral.integral_congr
  intro s _
  change (msF z (↑(Real.pi/2) + ↑s * Complex.I)).re = _
  rw [msF_right,
    show Complex.I * (z : ℂ) * (Real.cosh s : ℂ)
      = (↑(z * Real.cosh s) : ℂ) * Complex.I from by push_cast; ring,
    Complex.exp_ofReal_mul_I_re]

/-- Left edge imaginary part: `Im (I • ∫₀^T f(s·I)) = ∫₀^T exp(−z sinh s) ds`
    (the integrand is the real `exp(−z sinh s)`, so `Im(I·w) = Re w` is itself). -/
private theorem im_left (z T : ℝ) :
    (Complex.I • ∫ y in (0:ℝ)..T, msF z (↑(0:ℝ) + ↑y * Complex.I)).im
      = ∫ s in (0:ℝ)..T, Real.exp (-(z * Real.sinh s)) := by
  rw [smul_eq_mul, Complex.I_mul_im]
  rw [re_intervalIntegral (by unfold msF; fun_prop)]
  apply intervalIntegral.integral_congr
  intro s _
  change (msF z (↑(0:ℝ) + ↑s * Complex.I)).re = _
  rw [msF_left, Complex.ofReal_re]

/-! ## The finite-`T` imaginary-part identity -/

/-- The imaginary part of the top-edge integral, `Im (∫₀^{π/2} f(θ + T·I))`. -/
noncomputable def msTopIm (z T : ℝ) : ℝ :=
  (∫ x in (0:ℝ)..(Real.pi/2), msF z (↑x + ↑T * Complex.I)).im

/-- **Finite-`T` imaginary-part contour identity.** For all `z T`,
    `∫₀^T cos(z cosh s) ds = ∫₀^T exp(−z sinh s) ds − ∫₀^{π/2} sin(z sin θ) dθ + msTopIm z T`. -/
private theorem msF_imagPart_identity (z T : ℝ) :
    (∫ s in (0:ℝ)..T, Real.cos (z * Real.cosh s))
      = (∫ s in (0:ℝ)..T, Real.exp (-(z * Real.sinh s)))
          - (∫ θ in (0:ℝ)..(Real.pi/2), Real.sin (z * Real.sin θ))
          + msTopIm z T := by
  have h := congrArg Complex.im (msF_rect z T)
  simp only [Complex.sub_im, Complex.add_im, Complex.zero_im] at h
  rw [im_bottom, im_right, im_left] at h
  -- h : ((∫ sin(z sinθ)) - msTopIm) + (∫ cos) - (∫ exp) = 0
  unfold msTopIm
  linarith [h]

/-! ## The imaginary part of the top edge tends to zero

Identical bound machinery to `tendsto_msTopRe_zero`, but using `Complex.abs_im_le_norm`. -/

/-- **Top-edge bound (imaginary part).** For `z > 0` and `0 < sinh T`,
    `|msTopIm z T| ≤ π / (2·(z·sinh T))`. -/
private theorem msTopIm_abs_le {z T : ℝ} (hz : 0 < z) (hsT : 0 < Real.sinh T) :
    |msTopIm z T| ≤ Real.pi / (2 * (z * Real.sinh T)) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hpihalf : (0:ℝ) ≤ Real.pi/2 := by linarith
  -- Step 1: |Im ∫| ≤ ‖∫‖ ≤ ∫ ‖f‖ = ∫ exp(-z cos θ sinh T)
  have h1 : |msTopIm z T|
      ≤ ∫ θ in (0:ℝ)..(Real.pi/2), Real.exp (-(z * Real.cos θ * Real.sinh T)) := by
    unfold msTopIm
    calc |(∫ x in (0:ℝ)..(Real.pi/2), msF z (↑x + ↑T * Complex.I)).im|
        ≤ ‖∫ x in (0:ℝ)..(Real.pi/2), msF z (↑x + ↑T * Complex.I)‖ :=
          Complex.abs_im_le_norm _
      _ ≤ ∫ θ in (0:ℝ)..(Real.pi/2), ‖msF z (↑θ + ↑T * Complex.I)‖ :=
          intervalIntegral.norm_integral_le_integral_norm hpihalf
      _ = ∫ θ in (0:ℝ)..(Real.pi/2), Real.exp (-(z * Real.cos θ * Real.sinh T)) := by
          apply intervalIntegral.integral_congr
          intro θ _
          exact norm_msF_top z θ T
  -- Step 2: comparison with the chord-exponential (same as Re version)
  set k := z * (2/Real.pi) * Real.sinh T with hk
  have hkpos : 0 < k := by rw [hk]; positivity
  have h2 : (∫ θ in (0:ℝ)..(Real.pi/2), Real.exp (-(z * Real.cos θ * Real.sinh T)))
      ≤ ∫ θ in (0:ℝ)..(Real.pi/2), Real.exp (-(k * (Real.pi/2 - θ))) := by
    apply intervalIntegral.integral_mono_on hpihalf
      (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop)
    intro θ hθ
    have := exp_top_le_exp_chord hz hsT hθ
    rw [hk]
    exact this
  -- Step 3: closed form and final bound
  have h3 : (∫ θ in (0:ℝ)..(Real.pi/2), Real.exp (-(k * (Real.pi/2 - θ))))
      = (1 - Real.exp (-(k * (Real.pi/2)))) / k := integral_exp_chord k (ne_of_gt hkpos)
  have h4 : (1 - Real.exp (-(k * (Real.pi/2)))) / k ≤ 1 / k := by
    have hexp : 0 ≤ Real.exp (-(k * (Real.pi/2))) := (Real.exp_pos _).le
    gcongr
    linarith [hexp]
  have h5 : 1 / k = Real.pi / (2 * (z * Real.sinh T)) := by rw [hk]; field_simp
  calc |msTopIm z T| ≤ _ := h1
    _ ≤ _ := h2
    _ = (1 - Real.exp (-(k * (Real.pi/2)))) / k := h3
    _ ≤ 1 / k := h4
    _ = Real.pi / (2 * (z * Real.sinh T)) := h5

/-- **Top edge vanishes (imaginary part).** For `z > 0`, `Im(top(T)) → 0` as `T → ∞`. -/
private theorem tendsto_msTopIm_zero {z : ℝ} (hz : 0 < z) :
    Tendsto (fun T => msTopIm z T) atTop (𝓝 0) := by
  have hbound : Tendsto (fun T => Real.pi / (2 * (z * Real.sinh T))) atTop (𝓝 0) := by
    have hden : Tendsto (fun T => 2 * (z * Real.sinh T)) atTop atTop := by
      apply Filter.Tendsto.const_mul_atTop (by norm_num : (0:ℝ) < 2)
      exact tendsto_z_mul_sinh_atTop hz
    simpa using hden.const_div_atTop Real.pi
  apply squeeze_zero_norm' _ hbound
  filter_upwards [eventually_gt_atTop (0:ℝ)] with T hT
  have hsT : 0 < Real.sinh T := Real.sinh_pos_iff.mpr hT
  rw [Real.norm_eq_abs]
  exact msTopIm_abs_le hz hsT

/-! ## The cosine Mehler–Sonine limit -/

/-- The explicit limit of `∫₀^T cos(z cosh t) dt` for `z > 0`.

The classical limit is `−(π/2)·Y₀(z)`. See [DLMF 10.9.9](https://dlmf.nist.gov/10.9.E9). -/
noncomputable def mehlerSonineCosLimit (z : ℝ) : ℝ :=
  (∫ s in Set.Ioi (0:ℝ), Real.exp (-(z * Real.sinh s)))
    - ∫ θ in (0:ℝ)..(Real.pi/2), Real.sin (z * Real.sin θ)

/-- For `z > 0`, `∫₀^T cos(z cosh t) dt → mehlerSonineCosLimit z` as `T → ∞`. -/
theorem tendsto_mehlerSonineCos (z : ℝ) (hz : 0 < z) :
    Filter.Tendsto (fun T => ∫ t in (0:ℝ)..T, Real.cos (z * Real.cosh t))
      Filter.atTop (𝓝 (mehlerSonineCosLimit z)) := by
  -- rewrite the truncated cos integral via the finite-T identity
  have hrewrite : ∀ T : ℝ,
      (∫ t in (0:ℝ)..T, Real.cos (z * Real.cosh t))
        = ((∫ s in (0:ℝ)..T, Real.exp (-(z * Real.sinh s)))
            - ∫ θ in (0:ℝ)..(Real.pi/2), Real.sin (z * Real.sin θ))
          + msTopIm z T := by
    intro T
    have h := msF_imagPart_identity z T
    linarith [h]
  -- the three pieces converge:  ∫₀^T exp → Ioi-integral, the constant stays, msTopIm → 0
  have hlim : Tendsto
      (fun T => ((∫ s in (0:ℝ)..T, Real.exp (-(z * Real.sinh s)))
            - ∫ θ in (0:ℝ)..(Real.pi/2), Real.sin (z * Real.sin θ))
          + msTopIm z T) atTop
      (𝓝 (((∫ s in Set.Ioi (0:ℝ), Real.exp (-(z * Real.sinh s)))
            - ∫ θ in (0:ℝ)..(Real.pi/2), Real.sin (z * Real.sin θ)) + 0)) :=
    (((tendsto_exp_neg_sinh_integral z hz).sub_const _)).add (tendsto_msTopIm_zero hz)
  rw [add_zero] at hlim
  -- fold the limit into mehlerSonineCosLimit and transport along hrewrite
  have : mehlerSonineCosLimit z
      = (∫ s in Set.Ioi (0:ℝ), Real.exp (-(z * Real.sinh s)))
          - ∫ θ in (0:ℝ)..(Real.pi/2), Real.sin (z * Real.sin θ) := rfl
  rw [this]
  exact hlim.congr (fun T => (hrewrite T).symm)

end Bessel
