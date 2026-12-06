/-
Copyright (c) 2026 Louis P. Slothouber. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic), Codex (OpenAI)
-/
import Bessel.Y0K0
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

/-!
# The order-zero differential equations for Y₀ and K₀

For z > 0, the integral definitions satisfy z·Y₀″(z) + Y₀′(z) + z·Y₀(z) = 0
and z·K₀″(z) + K₀′(z) − z·K₀(z) = 0. The first and second derivatives are given
by differentiating the integrals. The two integrals defining Y₀ satisfy the same
inhomogeneous equation, so the inhomogeneous terms cancel in their difference.
-/

namespace Bessel

open scoped Nat Real Topology
open MeasureTheory intervalIntegral Filter

/-! ## Part 0: the elementary sup-bound `x·e^{−a x} ≤ 1/a` -/

/-- For `a > 0` and `x ≥ 0`, `x·e^{−a x} ≤ 1/a`. -/
theorem mul_exp_neg_le (a x : ℝ) (ha : 0 < a) (hx : 0 ≤ x) :
    x * Real.exp (-(a * x)) ≤ 1 / a := by
  have hax : a * x ≤ Real.exp (a * x) := calc
    a * x ≤ 2 * (a * x) := by linarith [mul_nonneg ha.le hx]
    _ ≤ Real.exp (a * x) := Real.two_mul_le_exp
  have hpos : 0 < Real.exp (-(a * x)) := Real.exp_pos _
  have hrw : Real.exp (a * x) * Real.exp (-(a * x)) = 1 := by
    rw [← Real.exp_add]; simp
  rw [le_div_iff₀ ha]
  -- want: x * exp(-(a x)) * a ≤ 1
  nlinarith [mul_le_mul_of_nonneg_right hax hpos.le, hrw]

/-! ## Part K.1: integrability of `coshⁿ t · e^{−z cosh t}` on `Ioi 0`

We dominate the polynomial-in-`cosh` weight by a constant (via `mul_exp_neg_le`) times the
already-integrable `e^{−(z/2)·cosh t} ≤ e^{−(z/2)·sinh t}`. -/

/-- For `c > 0`, `exp (-(c * cosh t))` is integrable on `(0, ∞)`. -/
private theorem integrableOn_exp_neg_cosh' (c : ℝ) (hc : 0 < c) :
    MeasureTheory.IntegrableOn (fun t => Real.exp (-(c * Real.cosh t))) (Set.Ioi (0:ℝ)) := by
  have h := integrableOn_exp_neg_cosh c hc
  refine h.congr_fun ?_ measurableSet_Ioi
  intro t _; simp only [neg_mul]

/-- For `z > 0`, `cosh t · e^{−z cosh t}` is integrable on `(0, ∞)`. -/
private theorem integrableOn_cosh_exp_neg_cosh (z : ℝ) (hz : 0 < z) :
    MeasureTheory.IntegrableOn
      (fun t => Real.cosh t * Real.exp (-z * Real.cosh t)) (Set.Ioi (0:ℝ)) := by
  have hz2 : 0 < z / 2 := by linarith
  have hdom : MeasureTheory.IntegrableOn
      (fun t => (2 / z) * Real.exp (-((z / 2) * Real.cosh t))) (Set.Ioi (0:ℝ)) :=
    (integrableOn_exp_neg_cosh' (z / 2) hz2).const_mul _
  have hmeas : MeasureTheory.AEStronglyMeasurable
      (fun t => Real.cosh t * Real.exp (-z * Real.cosh t))
      (MeasureTheory.volume.restrict (Set.Ioi (0:ℝ))) := by
    apply Continuous.aestronglyMeasurable; fun_prop
  refine MeasureTheory.Integrable.mono' hdom hmeas ?_
  rw [MeasureTheory.ae_restrict_iff' measurableSet_Ioi]
  filter_upwards with t _
  rw [Real.norm_eq_abs]
  have hcpos : 0 < Real.cosh t := Real.cosh_pos t
  have hcnn : 0 ≤ Real.cosh t := hcpos.le
  have hep : 0 < Real.exp (-z * Real.cosh t) := Real.exp_pos _
  rw [abs_of_pos (mul_pos hcpos hep)]
  -- cosh·e^{-z cosh} = (cosh·e^{-(z/2)cosh})·e^{-(z/2)cosh} ≤ (2/z)·e^{-(z/2)cosh}
  have hexp2 : Real.exp (-((z/2) * Real.cosh t)) * Real.exp (-((z/2) * Real.cosh t))
      = Real.exp (-z * Real.cosh t) := by
    rw [← Real.exp_add]; congr 1; ring
  have hsplit : Real.cosh t * Real.exp (-z * Real.cosh t)
      = (Real.cosh t * Real.exp (-((z/2) * Real.cosh t))) * Real.exp (-((z/2) * Real.cosh t)) := by
    rw [mul_assoc, hexp2]
  rw [hsplit]
  have hbound : Real.cosh t * Real.exp (-((z/2) * Real.cosh t)) ≤ 2 / z := by
    have := mul_exp_neg_le (z/2) (Real.cosh t) hz2 hcnn
    have h2z : (1 : ℝ) / (z/2) = 2 / z := by field_simp
    rw [h2z] at this; exact this
  have hep2 : 0 < Real.exp (-((z/2) * Real.cosh t)) := Real.exp_pos _
  calc (Real.cosh t * Real.exp (-((z/2) * Real.cosh t))) * Real.exp (-((z/2) * Real.cosh t))
      ≤ (2/z) * Real.exp (-((z/2) * Real.cosh t)) := by
        apply mul_le_mul_of_nonneg_right hbound hep2.le

/-- For `z > 0`, `cosh²t · e^{−z cosh t}` is integrable on `(0, ∞)`. -/
private theorem integrableOn_cosh_sq_exp_neg_cosh (z : ℝ) (hz : 0 < z) :
    MeasureTheory.IntegrableOn
      (fun t => Real.cosh t ^ 2 * Real.exp (-z * Real.cosh t)) (Set.Ioi (0:ℝ)) := by
  have hz2 : 0 < z / 2 := by linarith
  have hz4 : 0 < z / 4 := by linarith
  have hdom : MeasureTheory.IntegrableOn
      (fun t => ((4 / z) ^ 2) * Real.exp (-((z / 2) * Real.cosh t))) (Set.Ioi (0:ℝ)) :=
    (integrableOn_exp_neg_cosh' (z / 2) hz2).const_mul _
  have hmeas : MeasureTheory.AEStronglyMeasurable
      (fun t => Real.cosh t ^ 2 * Real.exp (-z * Real.cosh t))
      (MeasureTheory.volume.restrict (Set.Ioi (0:ℝ))) := by
    apply Continuous.aestronglyMeasurable; fun_prop
  refine MeasureTheory.Integrable.mono' hdom hmeas ?_
  rw [MeasureTheory.ae_restrict_iff' measurableSet_Ioi]
  filter_upwards with t _
  rw [Real.norm_eq_abs]
  have hcpos : 0 < Real.cosh t := Real.cosh_pos t
  have hcnn : 0 ≤ Real.cosh t := hcpos.le
  have hep : 0 < Real.exp (-z * Real.cosh t) := Real.exp_pos _
  rw [abs_of_pos (mul_pos (by positivity) hep)]
  -- cosh²·e^{-z cosh} = (cosh·e^{-(z/4)cosh})·(cosh·e^{-(z/4)cosh})·e^{-(z/2)cosh}
  have hexp4 : Real.exp (-((z/4) * Real.cosh t)) * Real.exp (-((z/4) * Real.cosh t))
      * Real.exp (-((z/2) * Real.cosh t)) = Real.exp (-z * Real.cosh t) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hsplit : Real.cosh t ^ 2 * Real.exp (-z * Real.cosh t)
      = ((Real.cosh t * Real.exp (-((z/4) * Real.cosh t)))
          * (Real.cosh t * Real.exp (-((z/4) * Real.cosh t))))
        * Real.exp (-((z/2) * Real.cosh t)) := by
    rw [← hexp4, pow_two]; ring
  rw [hsplit]
  have hbound : Real.cosh t * Real.exp (-((z/4) * Real.cosh t)) ≤ 4 / z := by
    have := mul_exp_neg_le (z/4) (Real.cosh t) hz4 hcnn
    have h4z : (1 : ℝ) / (z/4) = 4 / z := by field_simp
    rw [h4z] at this; exact this
  have hbnn : 0 ≤ Real.cosh t * Real.exp (-((z/4) * Real.cosh t)) :=
    mul_nonneg hcnn (Real.exp_pos _).le
  have hep2 : 0 < Real.exp (-((z/2) * Real.cosh t)) := Real.exp_pos _
  have h4znn : (0:ℝ) ≤ 4 / z := by positivity
  calc ((Real.cosh t * Real.exp (-((z/4) * Real.cosh t)))
          * (Real.cosh t * Real.exp (-((z/4) * Real.cosh t))))
        * Real.exp (-((z/2) * Real.cosh t))
      ≤ ((4/z) * (4/z)) * Real.exp (-((z/2) * Real.cosh t)) := by
        apply mul_le_mul_of_nonneg_right _ hep2.le
        exact mul_le_mul hbound hbound hbnn h4znn
    _ = ((4/z) ^ 2) * Real.exp (-((z/2) * Real.cosh t)) := by ring

/-! ## Part K.2: the derivative functions and differentiation under the integral -/

/-- First derivative of `K₀`: `K₀'(z) = −∫₀^∞ cosh t·e^{−z cosh t} dt`. -/
noncomputable def besselK0' (z : ℝ) : ℝ :=
  -∫ t in Set.Ioi (0:ℝ), Real.cosh t * Real.exp (-z * Real.cosh t)

/-- Second derivative of `K₀`: `K₀''(z) = ∫₀^∞ cosh²t·e^{−z cosh t} dt`. -/
noncomputable def besselK0'' (z : ℝ) : ℝ :=
  ∫ t in Set.Ioi (0:ℝ), Real.cosh t ^ 2 * Real.exp (-z * Real.cosh t)

/-- **Lower bound on a half-radius ball.** For `z ∈ ball z₀ (z₀/2)` we have `z₀/2 < z`. -/
private theorem ball_lower {z₀ z : ℝ} (hz : z ∈ Metric.ball z₀ (z₀ / 2)) : z₀ / 2 < z := by
  rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff] at hz
  linarith [hz.1, hz.2]

/-- For `z > 0`, `besselK0' z` is the derivative of `besselK0` at `z`. -/
theorem hasDerivAt_besselK0 (z : ℝ) (hz : 0 < z) :
    HasDerivAt besselK0 (besselK0' z) z := by
  -- F z t = exp(-z cosh t); F' z t = -cosh t · exp(-z cosh t); μ = volume.restrict (Ioi 0)
  have hsnhds : Metric.ball z (z/2) ∈ 𝓝 z := Metric.ball_mem_nhds z (by linarith)
  have hF_meas : ∀ᶠ x in 𝓝 z,
      MeasureTheory.AEStronglyMeasurable (fun t => Real.exp (-x * Real.cosh t))
        (MeasureTheory.volume.restrict (Set.Ioi (0:ℝ))) := by
    filter_upwards with x
    apply Continuous.aestronglyMeasurable; fun_prop
  have hF_int : MeasureTheory.Integrable (fun t => Real.exp (-z * Real.cosh t))
      (MeasureTheory.volume.restrict (Set.Ioi (0:ℝ))) :=
    integrableOn_exp_neg_cosh z hz
  have hF'_meas : MeasureTheory.AEStronglyMeasurable
      (fun t => -(Real.cosh t * Real.exp (-z * Real.cosh t)))
      (MeasureTheory.volume.restrict (Set.Ioi (0:ℝ))) := by
    apply Continuous.aestronglyMeasurable; fun_prop
  have hbound_int : MeasureTheory.Integrable
      (fun t => Real.cosh t * Real.exp (-(z/2) * Real.cosh t))
      (MeasureTheory.volume.restrict (Set.Ioi (0:ℝ))) :=
    integrableOn_cosh_exp_neg_cosh (z/2) (by linarith)
  have h_bound : ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioi (0:ℝ))),
      ∀ x ∈ Metric.ball z (z/2),
      ‖-(Real.cosh t * Real.exp (-x * Real.cosh t))‖
        ≤ Real.cosh t * Real.exp (-(z/2) * Real.cosh t) := by
    rw [MeasureTheory.ae_restrict_iff' measurableSet_Ioi]
    filter_upwards with t _
    intro x hx
    have hxlow : z/2 < x := ball_lower hx
    have hcnn : 0 ≤ Real.cosh t := (Real.cosh_pos t).le
    rw [norm_neg, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hcnn (Real.exp_pos _).le)]
    apply mul_le_mul_of_nonneg_left _ hcnn
    apply Real.exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_right hxlow.le hcnn]
  have h_diff : ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioi (0:ℝ))),
      ∀ x ∈ Metric.ball z (z/2),
      HasDerivAt (fun y => Real.exp (-y * Real.cosh t))
        (-(Real.cosh t * Real.exp (-x * Real.cosh t))) x := by
    filter_upwards with t
    intro x _
    have h1 : HasDerivAt (fun y : ℝ => -y * Real.cosh t) (-Real.cosh t) x := by
      have : HasDerivAt (fun y : ℝ => -y * Real.cosh t) (-1 * Real.cosh t) x := by
        apply HasDerivAt.mul_const
        exact (hasDerivAt_id x).neg
      simpa using this
    convert h1.exp using 1
    ring
  have hmain := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    hsnhds hF_meas hF_int hF'_meas h_bound hbound_int h_diff
  -- hmain.2 : HasDerivAt (fun w => ∫ t, exp(-w cosh t) ∂μ) (∫ t, -(cosh t·exp(-z cosh t)) ∂μ) z
  have heqK0' : (∫ t, -(Real.cosh t * Real.exp (-z * Real.cosh t))
      ∂(MeasureTheory.volume.restrict (Set.Ioi (0:ℝ)))) = besselK0' z := by
    rw [MeasureTheory.integral_neg]; rfl
  rw [heqK0'] at hmain
  exact hmain.2

/-- For `z > 0`, `besselK0'' z` is the derivative of `besselK0'` at `z`. -/
theorem hasDerivAt_besselK0' (z : ℝ) (hz : 0 < z) :
    HasDerivAt besselK0' (besselK0'' z) z := by
  have hsnhds : Metric.ball z (z/2) ∈ 𝓝 z := Metric.ball_mem_nhds z (by linarith)
  have hF_meas : ∀ᶠ x in 𝓝 z,
      MeasureTheory.AEStronglyMeasurable
        (fun t => -(Real.cosh t * Real.exp (-x * Real.cosh t)))
        (MeasureTheory.volume.restrict (Set.Ioi (0:ℝ))) := by
    filter_upwards with x
    apply Continuous.aestronglyMeasurable; fun_prop
  have hF_int : MeasureTheory.Integrable
      (fun t => -(Real.cosh t * Real.exp (-z * Real.cosh t)))
      (MeasureTheory.volume.restrict (Set.Ioi (0:ℝ))) :=
    (integrableOn_cosh_exp_neg_cosh z hz).neg
  have hF'_meas : MeasureTheory.AEStronglyMeasurable
      (fun t => Real.cosh t ^ 2 * Real.exp (-z * Real.cosh t))
      (MeasureTheory.volume.restrict (Set.Ioi (0:ℝ))) := by
    apply Continuous.aestronglyMeasurable; fun_prop
  have hbound_int : MeasureTheory.Integrable
      (fun t => Real.cosh t ^ 2 * Real.exp (-(z/2) * Real.cosh t))
      (MeasureTheory.volume.restrict (Set.Ioi (0:ℝ))) :=
    integrableOn_cosh_sq_exp_neg_cosh (z/2) (by linarith)
  have h_bound : ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioi (0:ℝ))),
      ∀ x ∈ Metric.ball z (z/2),
      ‖Real.cosh t ^ 2 * Real.exp (-x * Real.cosh t)‖
        ≤ Real.cosh t ^ 2 * Real.exp (-(z/2) * Real.cosh t) := by
    rw [MeasureTheory.ae_restrict_iff' measurableSet_Ioi]
    filter_upwards with t _
    intro x hx
    have hxlow : z/2 < x := ball_lower hx
    have hcsqnn : 0 ≤ Real.cosh t ^ 2 := by positivity
    have hcnn : 0 ≤ Real.cosh t := (Real.cosh_pos t).le
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hcsqnn (Real.exp_pos _).le)]
    apply mul_le_mul_of_nonneg_left _ hcsqnn
    apply Real.exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_right hxlow.le hcnn]
  have h_diff : ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioi (0:ℝ))),
      ∀ x ∈ Metric.ball z (z/2),
      HasDerivAt (fun y => -(Real.cosh t * Real.exp (-y * Real.cosh t)))
        (Real.cosh t ^ 2 * Real.exp (-x * Real.cosh t)) x := by
    filter_upwards with t
    intro x _
    have h1 : HasDerivAt (fun y : ℝ => -y * Real.cosh t) (-Real.cosh t) x := by
      have : HasDerivAt (fun y : ℝ => -y * Real.cosh t) (-1 * Real.cosh t) x := by
        apply HasDerivAt.mul_const
        exact (hasDerivAt_id x).neg
      simpa using this
    convert (h1.exp.const_mul (Real.cosh t)).neg using 1
    ring
  have hmain := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    hsnhds hF_meas hF_int hF'_meas h_bound hbound_int h_diff
  -- hmain.2 : HasDerivAt (fun w => ∫ -(cosh·exp(-w cosh)) ∂μ) (∫ cosh²·exp(-z cosh) ∂μ) z
  have hlhs : (fun w => ∫ t, -(Real.cosh t * Real.exp (-w * Real.cosh t))
      ∂(MeasureTheory.volume.restrict (Set.Ioi (0:ℝ)))) = besselK0' := by
    funext w; rw [MeasureTheory.integral_neg]; rfl
  rw [hlhs] at hmain
  exact hmain.2

/-! ## Part K.3: the exact-derivative FTC-to-infinity, giving the ODE

`g t = −sinh t·e^{−z cosh t}` has `g'(t) = (z·sinh²t − cosh t)·e^{−z cosh t}`, `g 0 = 0`,
`g → 0` at `atTop`. By FTC-to-infinity, `∫₀^∞ g' = 0 − 0 = 0`. Combining the three derivative
integrals by linearity and `cosh² − 1 = sinh²` shows the combination is exactly `∫₀^∞ g'`. -/

/-- The antiderivative `g t = −sinh t·e^{−z cosh t}` and its exact derivative
    `g'(t) = (z·sinh²t − cosh t)·e^{−z cosh t}`. -/
private theorem hasDerivAt_K0_anti (z t : ℝ) :
    HasDerivAt (fun t => -(Real.sinh t * Real.exp (-z * Real.cosh t)))
      ((z * Real.sinh t ^ 2 - Real.cosh t) * Real.exp (-z * Real.cosh t)) t := by
  -- d/dt[exp(-z cosh t)] = exp(-z cosh t)·(-z sinh t)
  have hinner : HasDerivAt (fun t : ℝ => -z * Real.cosh t) (-z * Real.sinh t) t := by
    have := (Real.hasDerivAt_cosh t).const_mul (-z)
    simpa using this
  convert ((Real.hasDerivAt_sinh t).mul hinner.exp).neg using 1
  ring

/-- `cosh t · e^{−z cosh t} → 0` as `t → ∞` for `z > 0`. -/
private theorem tendsto_cosh_exp_neg_cosh_zero {z : ℝ} (hz : 0 < z) :
    Tendsto (fun t => Real.cosh t * Real.exp (-z * Real.cosh t)) atTop (𝓝 0) := by
  -- u t = z cosh t → ∞; (z cosh t)·exp(-(z cosh t)) → 0; divide by z.
  have hcomp : Tendsto (fun t => (z * Real.cosh t) * Real.exp (-(z * Real.cosh t)))
      atTop (𝓝 0) :=
    ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp (tendsto_z_mul_cosh_atTop hz)).congr
      (fun t => by simp [Function.comp_apply, pow_one])
  have hz' : z ≠ 0 := ne_of_gt hz
  have heq : (fun t => Real.cosh t * Real.exp (-z * Real.cosh t))
      = fun t => z⁻¹ * ((z * Real.cosh t) * Real.exp (-(z * Real.cosh t))) := by
    funext t
    rw [neg_mul, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hz', one_mul]
  rw [heq]
  simpa using hcomp.const_mul z⁻¹

/-- For `z > 0`, `−sinh t·e^{−z cosh t} → 0` as `t → ∞`. -/
private theorem tendsto_K0_anti_zero {z : ℝ} (hz : 0 < z) :
    Tendsto (fun t => -(Real.sinh t * Real.exp (-z * Real.cosh t))) atTop (𝓝 0) := by
  apply squeeze_zero_norm' _ (tendsto_cosh_exp_neg_cosh_zero hz)
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  rw [norm_neg, Real.norm_eq_abs]
  have hsnn : 0 ≤ Real.sinh t := Real.sinh_nonneg_iff.mpr ht
  have hsc : Real.sinh t ≤ Real.cosh t := (Real.sinh_lt_cosh t).le
  have hep : 0 < Real.exp (-z * Real.cosh t) := Real.exp_pos _
  rw [abs_of_nonneg (mul_nonneg hsnn hep.le)]
  exact mul_le_mul_of_nonneg_right hsc hep.le

/-- For `z > 0`, `(z·sinh²t − cosh t)·e^{−z cosh t}` is integrable on `(0, ∞)`. -/
private theorem integrableOn_K0_ode_integrand (z : ℝ) (hz : 0 < z) :
    MeasureTheory.IntegrableOn
      (fun t => (z * Real.sinh t ^ 2 - Real.cosh t) * Real.exp (-z * Real.cosh t))
      (Set.Ioi (0:ℝ)) := by
  -- rewrite via sinh² = cosh² - 1
  have hrw : (fun t => (z * Real.sinh t ^ 2 - Real.cosh t) * Real.exp (-z * Real.cosh t))
      = fun t => (z * (Real.cosh t ^ 2 * Real.exp (-z * Real.cosh t))
          - Real.cosh t * Real.exp (-z * Real.cosh t))
        - z * Real.exp (-z * Real.cosh t) := by
    funext t
    have hsq : Real.sinh t ^ 2 = Real.cosh t ^ 2 - 1 := by
      have := Real.cosh_sq t; linarith
    rw [hsq]; ring
  rw [hrw]
  have h1 := (integrableOn_cosh_sq_exp_neg_cosh z hz).const_mul z
  have h2 := integrableOn_cosh_exp_neg_cosh z hz
  have h3 := (integrableOn_exp_neg_cosh z hz).const_mul z
  exact (h1.sub h2).sub h3

/-- **The combined ODE integral vanishes:**
    `∫₀^∞ (z·sinh²t − cosh t)·e^{−z cosh t} dt = 0` for `z > 0`. -/
private theorem K0_ode_integral_zero (z : ℝ) (hz : 0 < z) :
    (∫ t in Set.Ioi (0:ℝ),
        (z * Real.sinh t ^ 2 - Real.cosh t) * Real.exp (-z * Real.cosh t)) = 0 := by
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto'
    (f := fun t => -(Real.sinh t * Real.exp (-z * Real.cosh t)))
    (f' := fun t => (z * Real.sinh t ^ 2 - Real.cosh t) * Real.exp (-z * Real.cosh t))
    (a := 0) (m := 0)
    (fun x _ => hasDerivAt_K0_anti z x)
    (integrableOn_K0_ode_integrand z hz)
    (tendsto_K0_anti_zero hz)
  -- hftc : ∫ = 0 - g 0; g 0 = -(sinh 0 · exp(...)) = 0
  rw [hftc]
  simp [Real.sinh_zero]

/-- **The modified Bessel ODE for `K₀` (order zero):**
    `z·K₀''(z) + K₀'(z) − z·K₀(z) = 0` for `z > 0`. -/
theorem besselK0_ode (z : ℝ) (hz : 0 < z) :
    z * besselK0'' z + besselK0' z - z * besselK0 z = 0 := by
  -- combine the three integrals into the single ODE integrand
  have h1 := (integrableOn_cosh_sq_exp_neg_cosh z hz)
  have h2 := integrableOn_cosh_exp_neg_cosh z hz
  have h3 := integrableOn_exp_neg_cosh z hz
  -- integrability of the three summand-shaped integrands
  have g1 : MeasureTheory.IntegrableOn
      (fun t => z * (Real.cosh t ^ 2 * Real.exp (-z * Real.cosh t))) (Set.Ioi (0:ℝ)) :=
    h1.const_mul z
  have g2 : MeasureTheory.IntegrableOn
      (fun t => -(Real.cosh t * Real.exp (-z * Real.cosh t))) (Set.Ioi (0:ℝ)) := h2.neg
  have g3 : MeasureTheory.IntegrableOn
      (fun t => -(z * Real.exp (-z * Real.cosh t))) (Set.Ioi (0:ℝ)) := (h3.const_mul z).neg
  -- the ODE integrand equals the pointwise sum f1 + f2 + f3
  have hsum : (fun t => (z * Real.sinh t ^ 2 - Real.cosh t) * Real.exp (-z * Real.cosh t))
      = fun t => (z * (Real.cosh t ^ 2 * Real.exp (-z * Real.cosh t))
          + -(Real.cosh t * Real.exp (-z * Real.cosh t)))
        + -(z * Real.exp (-z * Real.cosh t)) := by
    funext t
    have hsq : Real.sinh t ^ 2 = Real.cosh t ^ 2 - 1 := by
      have := Real.cosh_sq t; linarith
    rw [hsq]; ring
  -- the RHS ODE integral, expanded by linearity into the three pieces
  have hRHS : (∫ t in Set.Ioi (0:ℝ),
        (z * Real.sinh t ^ 2 - Real.cosh t) * Real.exp (-z * Real.cosh t))
      = (∫ t in Set.Ioi (0:ℝ), z * (Real.cosh t ^ 2 * Real.exp (-z * Real.cosh t)))
        + (∫ t in Set.Ioi (0:ℝ), -(Real.cosh t * Real.exp (-z * Real.cosh t)))
        + (∫ t in Set.Ioi (0:ℝ), -(z * Real.exp (-z * Real.cosh t))) := by
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi
          (fun t _ => congrFun hsum t)]
    -- rewrite the beta-reduced integrand into the explicit function-sum application
    rw [show (fun t => z * (Real.cosh t ^ 2 * Real.exp (-z * Real.cosh t))
              + -(Real.cosh t * Real.exp (-z * Real.cosh t))
              + -(z * Real.exp (-z * Real.cosh t)))
          = (((fun t => z * (Real.cosh t ^ 2 * Real.exp (-z * Real.cosh t)))
              + (fun t => -(Real.cosh t * Real.exp (-z * Real.cosh t))))
              + (fun t => -(z * Real.exp (-z * Real.cosh t)))) from rfl]
    rw [MeasureTheory.integral_add' (g1.add g2) g3, MeasureTheory.integral_add' g1 g2]
  have hcomb : z * besselK0'' z + besselK0' z - z * besselK0 z
      = ∫ t in Set.Ioi (0:ℝ),
          (z * Real.sinh t ^ 2 - Real.cosh t) * Real.exp (-z * Real.cosh t) := by
    rw [hRHS, besselK0'', besselK0', besselK0,
        MeasureTheory.integral_neg, MeasureTheory.integral_neg,
        MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
    ring
  rw [hcomb]
  exact K0_ode_integral_zero z hz

/-! # Part Y: `Y₀` solves the Bessel ODE of order 0

`besselY0 = −(2/π)·(A − B)`, `A z = ∫₀^∞ e^{−z sinh s} ds`, `B z = ∫₀^{π/2} sin(z sin θ) dθ`.
We prove `z·A'' + A' + z·A = 1` and `z·B'' + B' + z·B = 1`, so `G = A − B` satisfies the Bessel
equation `z·G'' + G' + z·G = 0`, hence so does `besselY0 = −(2/π)·G`. -/

/-! ## Part Y.A.1: integrability of `sinhⁿ s · e^{−z sinh s}` on `Ioi 0` -/

/-- `sinh s · e^{−z sinh s}` is integrable on `Ioi 0` for `z > 0` (sinh ≥ 0 on `Ioi 0`). -/
theorem integrableOn_sinh_exp_neg_sinh (z : ℝ) (hz : 0 < z) :
    MeasureTheory.IntegrableOn
      (fun s => Real.sinh s * Real.exp (-(z * Real.sinh s))) (Set.Ioi (0:ℝ)) := by
  have hz2 : 0 < z / 2 := by linarith
  have hdom : MeasureTheory.IntegrableOn
      (fun s => (2 / z) * Real.exp (-((z / 2) * Real.sinh s))) (Set.Ioi (0:ℝ)) :=
    (integrableOn_exp_neg_sinh (z / 2) hz2).const_mul _
  have hmeas : MeasureTheory.AEStronglyMeasurable
      (fun s => Real.sinh s * Real.exp (-(z * Real.sinh s)))
      (MeasureTheory.volume.restrict (Set.Ioi (0:ℝ))) := by
    apply Continuous.aestronglyMeasurable; fun_prop
  refine MeasureTheory.Integrable.mono' hdom hmeas ?_
  rw [MeasureTheory.ae_restrict_iff' measurableSet_Ioi]
  filter_upwards with s hs
  have hsnn : 0 ≤ Real.sinh s := Real.sinh_nonneg_iff.mpr hs.le
  have hep : 0 < Real.exp (-(z * Real.sinh s)) := Real.exp_pos _
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hsnn hep.le)]
  have hexp2 : Real.exp (-((z/2) * Real.sinh s)) * Real.exp (-((z/2) * Real.sinh s))
      = Real.exp (-(z * Real.sinh s)) := by
    rw [← Real.exp_add]; congr 1; ring
  have hsplit : Real.sinh s * Real.exp (-(z * Real.sinh s))
      = (Real.sinh s * Real.exp (-((z/2) * Real.sinh s))) * Real.exp (-((z/2) * Real.sinh s)) := by
    rw [mul_assoc, hexp2]
  rw [hsplit]
  have hbound : Real.sinh s * Real.exp (-((z/2) * Real.sinh s)) ≤ 2 / z := by
    have := mul_exp_neg_le (z/2) (Real.sinh s) hz2 hsnn
    have h2z : (1 : ℝ) / (z/2) = 2 / z := by field_simp
    rw [h2z] at this; exact this
  have hep2 : 0 < Real.exp (-((z/2) * Real.sinh s)) := Real.exp_pos _
  exact mul_le_mul_of_nonneg_right hbound hep2.le

/-- `sinh²s · e^{−z sinh s}` is integrable on `Ioi 0` for `z > 0`. -/
private theorem integrableOn_sinh_sq_exp_neg_sinh (z : ℝ) (hz : 0 < z) :
    MeasureTheory.IntegrableOn
      (fun s => Real.sinh s ^ 2 * Real.exp (-(z * Real.sinh s))) (Set.Ioi (0:ℝ)) := by
  have hz2 : 0 < z / 2 := by linarith
  have hz4 : 0 < z / 4 := by linarith
  have hdom : MeasureTheory.IntegrableOn
      (fun s => ((4 / z) ^ 2) * Real.exp (-((z / 2) * Real.sinh s))) (Set.Ioi (0:ℝ)) :=
    (integrableOn_exp_neg_sinh (z / 2) hz2).const_mul _
  have hmeas : MeasureTheory.AEStronglyMeasurable
      (fun s => Real.sinh s ^ 2 * Real.exp (-(z * Real.sinh s)))
      (MeasureTheory.volume.restrict (Set.Ioi (0:ℝ))) := by
    apply Continuous.aestronglyMeasurable; fun_prop
  refine MeasureTheory.Integrable.mono' hdom hmeas ?_
  rw [MeasureTheory.ae_restrict_iff' measurableSet_Ioi]
  filter_upwards with s hs
  have hsnn : 0 ≤ Real.sinh s := Real.sinh_nonneg_iff.mpr hs.le
  have hssqnn : 0 ≤ Real.sinh s ^ 2 := by positivity
  have hep : 0 < Real.exp (-(z * Real.sinh s)) := Real.exp_pos _
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hssqnn hep.le)]
  have hexp4 : Real.exp (-((z/4) * Real.sinh s)) * Real.exp (-((z/4) * Real.sinh s))
      * Real.exp (-((z/2) * Real.sinh s)) = Real.exp (-(z * Real.sinh s)) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hsplit : Real.sinh s ^ 2 * Real.exp (-(z * Real.sinh s))
      = ((Real.sinh s * Real.exp (-((z/4) * Real.sinh s)))
          * (Real.sinh s * Real.exp (-((z/4) * Real.sinh s))))
        * Real.exp (-((z/2) * Real.sinh s)) := by
    rw [← hexp4, pow_two]; ring
  rw [hsplit]
  have hbound : Real.sinh s * Real.exp (-((z/4) * Real.sinh s)) ≤ 4 / z := by
    have := mul_exp_neg_le (z/4) (Real.sinh s) hz4 hsnn
    have h4z : (1 : ℝ) / (z/4) = 4 / z := by field_simp
    rw [h4z] at this; exact this
  have hbnn : 0 ≤ Real.sinh s * Real.exp (-((z/4) * Real.sinh s)) :=
    mul_nonneg hsnn (Real.exp_pos _).le
  have hep2 : 0 < Real.exp (-((z/2) * Real.sinh s)) := Real.exp_pos _
  have h4znn : (0:ℝ) ≤ 4 / z := by positivity
  calc ((Real.sinh s * Real.exp (-((z/4) * Real.sinh s)))
          * (Real.sinh s * Real.exp (-((z/4) * Real.sinh s))))
        * Real.exp (-((z/2) * Real.sinh s))
      ≤ ((4/z) * (4/z)) * Real.exp (-((z/2) * Real.sinh s)) := by
        apply mul_le_mul_of_nonneg_right _ hep2.le
        exact mul_le_mul hbound hbound hbnn h4znn
    _ = ((4/z) ^ 2) * Real.exp (-((z/2) * Real.sinh s)) := by ring

/-! ## Part Y.A.2: the A-part `A z = ∫₀^∞ e^{−z sinh s} ds`, derivatives, and `z·A''+A'+z·A = 1` -/

/-- The A-part function `A z = ∫₀^∞ e^{−z sinh s} ds`. -/
noncomputable def besselA (z : ℝ) : ℝ := ∫ s in Set.Ioi (0:ℝ), Real.exp (-(z * Real.sinh s))

/-- `A'(z) = −∫₀^∞ sinh s·e^{−z sinh s} ds`. -/
noncomputable def besselA' (z : ℝ) : ℝ :=
  -∫ s in Set.Ioi (0:ℝ), Real.sinh s * Real.exp (-(z * Real.sinh s))

/-- `A''(z) = ∫₀^∞ sinh²s·e^{−z sinh s} ds`. -/
noncomputable def besselA'' (z : ℝ) : ℝ :=
  ∫ s in Set.Ioi (0:ℝ), Real.sinh s ^ 2 * Real.exp (-(z * Real.sinh s))

/-- **`HasDerivAt besselA (besselA' z) z`** for `z > 0`. -/
private theorem hasDerivAt_besselA (z : ℝ) (hz : 0 < z) :
    HasDerivAt besselA (besselA' z) z := by
  have hsnhds : Metric.ball z (z/2) ∈ 𝓝 z := Metric.ball_mem_nhds z (by linarith)
  have hF_meas : ∀ᶠ x in 𝓝 z,
      MeasureTheory.AEStronglyMeasurable (fun s => Real.exp (-(x * Real.sinh s)))
        (MeasureTheory.volume.restrict (Set.Ioi (0:ℝ))) := by
    filter_upwards with x; apply Continuous.aestronglyMeasurable; fun_prop
  have hF_int : MeasureTheory.Integrable (fun s => Real.exp (-(z * Real.sinh s)))
      (MeasureTheory.volume.restrict (Set.Ioi (0:ℝ))) :=
    integrableOn_exp_neg_sinh z hz
  have hF'_meas : MeasureTheory.AEStronglyMeasurable
      (fun s => -(Real.sinh s * Real.exp (-(z * Real.sinh s))))
      (MeasureTheory.volume.restrict (Set.Ioi (0:ℝ))) := by
    apply Continuous.aestronglyMeasurable; fun_prop
  have hbound_int : MeasureTheory.Integrable
      (fun s => Real.sinh s * Real.exp (-((z/2) * Real.sinh s)))
      (MeasureTheory.volume.restrict (Set.Ioi (0:ℝ))) :=
    integrableOn_sinh_exp_neg_sinh (z/2) (by linarith)
  have h_bound : ∀ᵐ s ∂(MeasureTheory.volume.restrict (Set.Ioi (0:ℝ))),
      ∀ x ∈ Metric.ball z (z/2),
      ‖-(Real.sinh s * Real.exp (-(x * Real.sinh s)))‖
        ≤ Real.sinh s * Real.exp (-((z/2) * Real.sinh s)) := by
    rw [MeasureTheory.ae_restrict_iff' measurableSet_Ioi]
    filter_upwards with s hs
    intro x hx
    have hxlow : z/2 < x := ball_lower hx
    have hsnn : 0 ≤ Real.sinh s := Real.sinh_nonneg_iff.mpr hs.le
    rw [norm_neg, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hsnn (Real.exp_pos _).le)]
    apply mul_le_mul_of_nonneg_left _ hsnn
    apply Real.exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_right hxlow.le hsnn]
  have h_diff : ∀ᵐ s ∂(MeasureTheory.volume.restrict (Set.Ioi (0:ℝ))),
      ∀ x ∈ Metric.ball z (z/2),
      HasDerivAt (fun y => Real.exp (-(y * Real.sinh s)))
        (-(Real.sinh s * Real.exp (-(x * Real.sinh s)))) x := by
    filter_upwards with s
    intro x _
    have h1 : HasDerivAt (fun y : ℝ => -(y * Real.sinh s)) (-Real.sinh s) x := by
      have : HasDerivAt (fun y : ℝ => -(y * Real.sinh s)) (-(1 * Real.sinh s)) x := by
        apply HasDerivAt.neg; apply HasDerivAt.mul_const; exact hasDerivAt_id x
      simpa using this
    convert h1.exp using 1
    ring
  have hmain := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    hsnhds hF_meas hF_int hF'_meas h_bound hbound_int h_diff
  have heqA' : (∫ s, -(Real.sinh s * Real.exp (-(z * Real.sinh s)))
      ∂(MeasureTheory.volume.restrict (Set.Ioi (0:ℝ)))) = besselA' z := by
    rw [MeasureTheory.integral_neg]; rfl
  rw [heqA'] at hmain
  exact hmain.2

/-- **`HasDerivAt besselA' (besselA'' z) z`** for `z > 0`. -/
private theorem hasDerivAt_besselA' (z : ℝ) (hz : 0 < z) :
    HasDerivAt besselA' (besselA'' z) z := by
  have hsnhds : Metric.ball z (z/2) ∈ 𝓝 z := Metric.ball_mem_nhds z (by linarith)
  have hF_meas : ∀ᶠ x in 𝓝 z,
      MeasureTheory.AEStronglyMeasurable
        (fun s => -(Real.sinh s * Real.exp (-(x * Real.sinh s))))
        (MeasureTheory.volume.restrict (Set.Ioi (0:ℝ))) := by
    filter_upwards with x; apply Continuous.aestronglyMeasurable; fun_prop
  have hF_int : MeasureTheory.Integrable
      (fun s => -(Real.sinh s * Real.exp (-(z * Real.sinh s))))
      (MeasureTheory.volume.restrict (Set.Ioi (0:ℝ))) :=
    (integrableOn_sinh_exp_neg_sinh z hz).neg
  have hF'_meas : MeasureTheory.AEStronglyMeasurable
      (fun s => Real.sinh s ^ 2 * Real.exp (-(z * Real.sinh s)))
      (MeasureTheory.volume.restrict (Set.Ioi (0:ℝ))) := by
    apply Continuous.aestronglyMeasurable; fun_prop
  have hbound_int : MeasureTheory.Integrable
      (fun s => Real.sinh s ^ 2 * Real.exp (-((z/2) * Real.sinh s)))
      (MeasureTheory.volume.restrict (Set.Ioi (0:ℝ))) :=
    integrableOn_sinh_sq_exp_neg_sinh (z/2) (by linarith)
  have h_bound : ∀ᵐ s ∂(MeasureTheory.volume.restrict (Set.Ioi (0:ℝ))),
      ∀ x ∈ Metric.ball z (z/2),
      ‖Real.sinh s ^ 2 * Real.exp (-(x * Real.sinh s))‖
        ≤ Real.sinh s ^ 2 * Real.exp (-((z/2) * Real.sinh s)) := by
    rw [MeasureTheory.ae_restrict_iff' measurableSet_Ioi]
    filter_upwards with s hs
    intro x hx
    have hxlow : z/2 < x := ball_lower hx
    have hsnn : 0 ≤ Real.sinh s := Real.sinh_nonneg_iff.mpr hs.le
    have hssqnn : 0 ≤ Real.sinh s ^ 2 := by positivity
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hssqnn (Real.exp_pos _).le)]
    apply mul_le_mul_of_nonneg_left _ hssqnn
    apply Real.exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_right hxlow.le hsnn]
  have h_diff : ∀ᵐ s ∂(MeasureTheory.volume.restrict (Set.Ioi (0:ℝ))),
      ∀ x ∈ Metric.ball z (z/2),
      HasDerivAt (fun y => -(Real.sinh s * Real.exp (-(y * Real.sinh s))))
        (Real.sinh s ^ 2 * Real.exp (-(x * Real.sinh s))) x := by
    filter_upwards with s
    intro x _
    have h1 : HasDerivAt (fun y : ℝ => -(y * Real.sinh s)) (-Real.sinh s) x := by
      have : HasDerivAt (fun y : ℝ => -(y * Real.sinh s)) (-(1 * Real.sinh s)) x := by
        apply HasDerivAt.neg; apply HasDerivAt.mul_const; exact hasDerivAt_id x
      simpa using this
    convert (h1.exp.const_mul (Real.sinh s)).neg using 1
    ring
  have hmain := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    hsnhds hF_meas hF_int hF'_meas h_bound hbound_int h_diff
  have hlhs : (fun w => ∫ s, -(Real.sinh s * Real.exp (-(w * Real.sinh s)))
      ∂(MeasureTheory.volume.restrict (Set.Ioi (0:ℝ)))) = besselA' := by
    funext w; rw [MeasureTheory.integral_neg]; rfl
  rw [hlhs] at hmain
  exact hmain.2

/-! ## Part Y.A.3: the A-part FTC-to-infinity, giving `z·A'' + A' + z·A = 1` -/

/-- Antiderivative `h s = −cosh s·e^{−z sinh s}`, with
    `h'(s) = (z·cosh²s − sinh s)·e^{−z sinh s}`. -/
private theorem hasDerivAt_A_anti (z s : ℝ) :
    HasDerivAt (fun s => -(Real.cosh s * Real.exp (-(z * Real.sinh s))))
      ((z * Real.cosh s ^ 2 - Real.sinh s) * Real.exp (-(z * Real.sinh s))) s := by
  have hinner : HasDerivAt (fun s : ℝ => -(z * Real.sinh s)) (-(z * Real.cosh s)) s :=
    ((Real.hasDerivAt_sinh s).const_mul z).neg
  convert ((Real.hasDerivAt_cosh s).mul hinner.exp).neg using 1
  ring

/-- For `z > 0`, `cosh s · e^{−z sinh s} → 0` as `s → ∞`. -/
private theorem tendsto_cosh_exp_neg_sinh_zero {z : ℝ} (hz : 0 < z) :
    Tendsto (fun s => Real.cosh s * Real.exp (-(z * Real.sinh s))) atTop (𝓝 0) := by
  -- exp(-(z sinh s)) → 0
  have he : Tendsto (fun s => Real.exp (-(z * Real.sinh s))) atTop (𝓝 0) := by
    rw [Real.tendsto_exp_comp_nhds_zero]
    exact tendsto_neg_atTop_atBot.comp (tendsto_z_mul_sinh_atTop hz)
  -- sinh s · exp(-(z sinh s)) → 0  (same u·exp(-u) trick as cosh)
  have hse : Tendsto (fun s => Real.sinh s * Real.exp (-(z * Real.sinh s))) atTop (𝓝 0) := by
    have hcomp : Tendsto (fun s => (z * Real.sinh s) * Real.exp (-(z * Real.sinh s)))
        atTop (𝓝 0) :=
      ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp (tendsto_z_mul_sinh_atTop hz)).congr
        (fun s => by simp [Function.comp_apply, pow_one])
    have hz' : z ≠ 0 := ne_of_gt hz
    have heq : (fun s => Real.sinh s * Real.exp (-(z * Real.sinh s)))
        = fun s => z⁻¹ * ((z * Real.sinh s) * Real.exp (-(z * Real.sinh s))) := by
      funext s; rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hz', one_mul]
    rw [heq]; simpa using hcomp.const_mul z⁻¹
  -- cosh s ≤ 1 + sinh s, so |cosh·exp| ≤ exp + sinh·exp → 0
  have hg : Tendsto (fun s => Real.exp (-(z * Real.sinh s))
      + Real.sinh s * Real.exp (-(z * Real.sinh s))) atTop (𝓝 0) := by
    simpa using he.add hse
  apply squeeze_zero_norm' _ hg
  filter_upwards [eventually_ge_atTop (0:ℝ)] with s hs
  have hsnn : 0 ≤ Real.sinh s := Real.sinh_nonneg_iff.mpr hs
  have hcle : Real.cosh s ≤ 1 + Real.sinh s := by
    have := Real.cosh_sub_sinh s
    have hexp : Real.exp (-s) ≤ 1 := by
      rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by linarith)
    linarith
  have hep : 0 < Real.exp (-(z * Real.sinh s)) := Real.exp_pos _
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.cosh_pos s).le hep.le)]
  calc Real.cosh s * Real.exp (-(z * Real.sinh s))
      ≤ (1 + Real.sinh s) * Real.exp (-(z * Real.sinh s)) :=
        mul_le_mul_of_nonneg_right hcle hep.le
    _ = Real.exp (-(z * Real.sinh s)) + Real.sinh s * Real.exp (-(z * Real.sinh s)) := by ring

/-- `h s = −cosh s·e^{−z sinh s} → 0` as `s → ∞` for `z > 0`. -/
private theorem tendsto_A_anti_zero {z : ℝ} (hz : 0 < z) :
    Tendsto (fun s => -(Real.cosh s * Real.exp (-(z * Real.sinh s)))) atTop (𝓝 0) := by
  simpa using (tendsto_cosh_exp_neg_sinh_zero hz).neg

/-- For `z > 0`, `(z·cosh²s − sinh s)·e^{−z sinh s}` is integrable on `(0, ∞)`. -/
private theorem integrableOn_A_ode_integrand (z : ℝ) (hz : 0 < z) :
    MeasureTheory.IntegrableOn
      (fun s => (z * Real.cosh s ^ 2 - Real.sinh s) * Real.exp (-(z * Real.sinh s)))
      (Set.Ioi (0:ℝ)) := by
  have hrw : (fun s => (z * Real.cosh s ^ 2 - Real.sinh s) * Real.exp (-(z * Real.sinh s)))
      = fun s => (z * (Real.sinh s ^ 2 * Real.exp (-(z * Real.sinh s)))
          + z * Real.exp (-(z * Real.sinh s)))
        - Real.sinh s * Real.exp (-(z * Real.sinh s)) := by
    funext s
    have hsq : Real.cosh s ^ 2 = Real.sinh s ^ 2 + 1 := Real.cosh_sq s
    rw [hsq]; ring
  rw [hrw]
  have h1 := (integrableOn_sinh_sq_exp_neg_sinh z hz).const_mul z
  have h2 := (integrableOn_exp_neg_sinh z hz).const_mul z
  have h3 := integrableOn_sinh_exp_neg_sinh z hz
  exact (h1.add h2).sub h3

/-- **The A-part ODE integral equals 1:**
    `∫₀^∞ (z·cosh²s − sinh s)·e^{−z sinh s} ds = 1` for `z > 0`. -/
private theorem A_ode_integral_one (z : ℝ) (hz : 0 < z) :
    (∫ s in Set.Ioi (0:ℝ),
        (z * Real.cosh s ^ 2 - Real.sinh s) * Real.exp (-(z * Real.sinh s))) = 1 := by
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto'
    (f := fun s => -(Real.cosh s * Real.exp (-(z * Real.sinh s))))
    (f' := fun s => (z * Real.cosh s ^ 2 - Real.sinh s) * Real.exp (-(z * Real.sinh s)))
    (a := 0) (m := 0)
    (fun x _ => hasDerivAt_A_anti z x)
    (integrableOn_A_ode_integrand z hz)
    (tendsto_A_anti_zero hz)
  -- hftc : ∫ = 0 - h 0; h 0 = -(cosh 0·exp(0)) = -1
  rw [hftc]
  simp [Real.cosh_zero, Real.sinh_zero]

/-- **The A-part ODE:** `z·A''(z) + A'(z) + z·A(z) = 1` for `z > 0`. -/
private theorem besselA_ode (z : ℝ) (hz : 0 < z) :
    z * besselA'' z + besselA' z + z * besselA z = 1 := by
  have h1 := integrableOn_sinh_sq_exp_neg_sinh z hz
  have h2 := integrableOn_exp_neg_sinh z hz
  have h3 := integrableOn_sinh_exp_neg_sinh z hz
  have g1 : MeasureTheory.IntegrableOn
      (fun s => z * (Real.sinh s ^ 2 * Real.exp (-(z * Real.sinh s)))) (Set.Ioi (0:ℝ)) :=
    h1.const_mul z
  have g2 : MeasureTheory.IntegrableOn
      (fun s => z * Real.exp (-(z * Real.sinh s))) (Set.Ioi (0:ℝ)) := h2.const_mul z
  have g3 : MeasureTheory.IntegrableOn
      (fun s => -(Real.sinh s * Real.exp (-(z * Real.sinh s)))) (Set.Ioi (0:ℝ)) := h3.neg
  have hsum : (fun s => (z * Real.cosh s ^ 2 - Real.sinh s) * Real.exp (-(z * Real.sinh s)))
      = fun s => z * (Real.sinh s ^ 2 * Real.exp (-(z * Real.sinh s)))
          + z * Real.exp (-(z * Real.sinh s))
          + -(Real.sinh s * Real.exp (-(z * Real.sinh s))) := by
    funext s
    have hsq : Real.cosh s ^ 2 = Real.sinh s ^ 2 + 1 := Real.cosh_sq s
    rw [hsq]; ring
  have hRHS : (∫ s in Set.Ioi (0:ℝ),
        (z * Real.cosh s ^ 2 - Real.sinh s) * Real.exp (-(z * Real.sinh s)))
      = (∫ s in Set.Ioi (0:ℝ), z * (Real.sinh s ^ 2 * Real.exp (-(z * Real.sinh s))))
        + (∫ s in Set.Ioi (0:ℝ), z * Real.exp (-(z * Real.sinh s)))
        + (∫ s in Set.Ioi (0:ℝ), -(Real.sinh s * Real.exp (-(z * Real.sinh s)))) := by
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi (fun s _ => congrFun hsum s)]
    rw [show (fun s => z * (Real.sinh s ^ 2 * Real.exp (-(z * Real.sinh s)))
              + z * Real.exp (-(z * Real.sinh s))
              + -(Real.sinh s * Real.exp (-(z * Real.sinh s))))
          = (((fun s => z * (Real.sinh s ^ 2 * Real.exp (-(z * Real.sinh s))))
              + (fun s => z * Real.exp (-(z * Real.sinh s))))
              + (fun s => -(Real.sinh s * Real.exp (-(z * Real.sinh s))))) from rfl]
    rw [MeasureTheory.integral_add' (g1.add g2) g3, MeasureTheory.integral_add' g1 g2]
  have hcomb : z * besselA'' z + besselA' z + z * besselA z
      = ∫ s in Set.Ioi (0:ℝ),
          (z * Real.cosh s ^ 2 - Real.sinh s) * Real.exp (-(z * Real.sinh s)) := by
    rw [hRHS, besselA'', besselA', besselA,
        MeasureTheory.integral_neg,
        MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
    ring
  rw [hcomb]
  exact A_ode_integral_one z hz

/-! ## Part Y.B: the B-part `B z = ∫₀^{π/2} sin(z sin θ) dθ`, derivatives, and `z·B''+B'+z·B = 1`

Differentiation under a compact-interval integral (constant bound `1`), via
`intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le`. The exact derivative for the
FTC-2 step is `d/dθ[−cos θ·cos(z sin θ)] = sin θ·cos(z sin θ) + z·cos²θ·sin(z sin θ)`. -/

/-- The B-part `B z = ∫₀^{π/2} sin(z sin θ) dθ`. -/
noncomputable def besselB (z : ℝ) : ℝ := ∫ θ in (0:ℝ)..(Real.pi/2), Real.sin (z * Real.sin θ)

/-- `B'(z) = ∫₀^{π/2} sin θ·cos(z sin θ) dθ`. -/
noncomputable def besselB' (z : ℝ) : ℝ :=
  ∫ θ in (0:ℝ)..(Real.pi/2), Real.sin θ * Real.cos (z * Real.sin θ)

/-- `B''(z) = −∫₀^{π/2} sin²θ·sin(z sin θ) dθ`. -/
noncomputable def besselB'' (z : ℝ) : ℝ :=
  -∫ θ in (0:ℝ)..(Real.pi/2), Real.sin θ ^ 2 * Real.sin (z * Real.sin θ)

/-- For every real `z`, `besselB' z` is the derivative of `besselB` at `z`. -/
private theorem hasDerivAt_besselB (z : ℝ) : HasDerivAt besselB (besselB' z) z := by
  have hsnhds : Set.univ ∈ 𝓝 z := Filter.univ_mem
  have hF_meas : ∀ᶠ x in 𝓝 z, MeasureTheory.AEStronglyMeasurable
      (fun θ => Real.sin (x * Real.sin θ))
      (MeasureTheory.volume.restrict (Set.uIoc (0:ℝ) (Real.pi/2))) := by
    filter_upwards with x; apply Continuous.aestronglyMeasurable; fun_prop
  have hF_int : IntervalIntegrable (fun θ => Real.sin (z * Real.sin θ))
      MeasureTheory.volume 0 (Real.pi/2) := by
    apply Continuous.intervalIntegrable; fun_prop
  have hF'_meas : MeasureTheory.AEStronglyMeasurable
      (fun θ => Real.sin θ * Real.cos (z * Real.sin θ))
      (MeasureTheory.volume.restrict (Set.uIoc (0:ℝ) (Real.pi/2))) := by
    apply Continuous.aestronglyMeasurable; fun_prop
  have h_bound : ∀ᵐ θ ∂MeasureTheory.volume, θ ∈ Set.uIoc (0:ℝ) (Real.pi/2) →
      ∀ x ∈ Set.univ, ‖Real.sin θ * Real.cos (x * Real.sin θ)‖ ≤ 1 := by
    filter_upwards with θ _ x _
    rw [Real.norm_eq_abs, abs_mul]
    have h1 : |Real.sin θ| ≤ 1 := Real.abs_sin_le_one θ
    have h2 : |Real.cos (x * Real.sin θ)| ≤ 1 := Real.abs_cos_le_one _
    nlinarith [abs_nonneg (Real.sin θ), abs_nonneg (Real.cos (x * Real.sin θ))]
  have hbound_int : IntervalIntegrable (fun _ : ℝ => (1:ℝ)) MeasureTheory.volume 0 (Real.pi/2) :=
    _root_.intervalIntegrable_const
  have h_diff : ∀ᵐ θ ∂MeasureTheory.volume, θ ∈ Set.uIoc (0:ℝ) (Real.pi/2) →
      ∀ x ∈ Set.univ, HasDerivAt (fun y => Real.sin (y * Real.sin θ))
        (Real.sin θ * Real.cos (x * Real.sin θ)) x := by
    filter_upwards with θ _ x _
    have h1 : HasDerivAt (fun y : ℝ => y * Real.sin θ) (Real.sin θ) x := by
      simpa using (hasDerivAt_id x).mul_const (Real.sin θ)
    convert h1.sin using 1
    ring
  have hmain := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (a := 0) (b := Real.pi/2) hsnhds hF_meas hF_int hF'_meas h_bound hbound_int h_diff
  exact hmain.2

/-- **`HasDerivAt besselB' (besselB'' z) z`** for all `z`. -/
private theorem hasDerivAt_besselB' (z : ℝ) : HasDerivAt besselB' (besselB'' z) z := by
  have hsnhds : Set.univ ∈ 𝓝 z := Filter.univ_mem
  have hF_meas : ∀ᶠ x in 𝓝 z, MeasureTheory.AEStronglyMeasurable
      (fun θ => Real.sin θ * Real.cos (x * Real.sin θ))
      (MeasureTheory.volume.restrict (Set.uIoc (0:ℝ) (Real.pi/2))) := by
    filter_upwards with x; apply Continuous.aestronglyMeasurable; fun_prop
  have hF_int : IntervalIntegrable (fun θ => Real.sin θ * Real.cos (z * Real.sin θ))
      MeasureTheory.volume 0 (Real.pi/2) := by
    apply Continuous.intervalIntegrable; fun_prop
  have hF'_meas : MeasureTheory.AEStronglyMeasurable
      (fun θ => -(Real.sin θ ^ 2 * Real.sin (z * Real.sin θ)))
      (MeasureTheory.volume.restrict (Set.uIoc (0:ℝ) (Real.pi/2))) := by
    apply Continuous.aestronglyMeasurable; fun_prop
  have h_bound : ∀ᵐ θ ∂MeasureTheory.volume, θ ∈ Set.uIoc (0:ℝ) (Real.pi/2) →
      ∀ x ∈ Set.univ, ‖-(Real.sin θ ^ 2 * Real.sin (x * Real.sin θ))‖ ≤ 1 := by
    filter_upwards with θ _ x _
    rw [norm_neg, Real.norm_eq_abs, abs_mul]
    have h1 : |Real.sin θ ^ 2| ≤ 1 := by
      rw [abs_pow]; have := Real.abs_sin_le_one θ; nlinarith [abs_nonneg (Real.sin θ)]
    have h2 : |Real.sin (x * Real.sin θ)| ≤ 1 := Real.abs_sin_le_one _
    nlinarith [abs_nonneg (Real.sin θ ^ 2), abs_nonneg (Real.sin (x * Real.sin θ))]
  have hbound_int : IntervalIntegrable (fun _ : ℝ => (1:ℝ)) MeasureTheory.volume 0 (Real.pi/2) :=
    _root_.intervalIntegrable_const
  have h_diff : ∀ᵐ θ ∂MeasureTheory.volume, θ ∈ Set.uIoc (0:ℝ) (Real.pi/2) →
      ∀ x ∈ Set.univ, HasDerivAt (fun y => Real.sin θ * Real.cos (y * Real.sin θ))
        (-(Real.sin θ ^ 2 * Real.sin (x * Real.sin θ))) x := by
    filter_upwards with θ _ x _
    have h1 : HasDerivAt (fun y : ℝ => y * Real.sin θ) (Real.sin θ) x := by
      simpa using (hasDerivAt_id x).mul_const (Real.sin θ)
    convert h1.cos.const_mul (Real.sin θ) using 1
    ring
  have hmain := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (a := 0) (b := Real.pi/2) hsnhds hF_meas hF_int hF'_meas h_bound hbound_int h_diff
  -- hmain.2 derivative is ∫ -(sin²·sin) = besselB''
  have heq : (∫ θ in (0:ℝ)..(Real.pi/2), -(Real.sin θ ^ 2 * Real.sin (z * Real.sin θ)))
      = besselB'' z := by
    rw [besselB'', intervalIntegral.integral_neg]
  rw [heq] at hmain
  exact hmain.2

/-! ## Part Y.B.3: the B-part FTC-2 on `[0, π/2]`, giving `z·B'' + B' + z·B = 1` -/

/-- Antiderivative `p θ = −cos θ·cos(z sin θ)`, with
    `p'(θ) = sin θ·cos(z sin θ) + z·cos²θ·sin(z sin θ)`. -/
private theorem hasDerivAt_B_anti (z θ : ℝ) :
    HasDerivAt (fun θ => -(Real.cos θ * Real.cos (z * Real.sin θ)))
      (Real.sin θ * Real.cos (z * Real.sin θ)
        + z * Real.cos θ ^ 2 * Real.sin (z * Real.sin θ)) θ := by
  have hcosθ : HasDerivAt Real.cos (-Real.sin θ) θ := Real.hasDerivAt_cos θ
  have hinner : HasDerivAt (fun θ : ℝ => z * Real.sin θ) (z * Real.cos θ) θ := by
    simpa using (Real.hasDerivAt_sin θ).const_mul z
  convert (hcosθ.mul hinner.cos).neg using 1
  ring

/-- **The B-part ODE integral equals 1:**
    `∫₀^{π/2} (sin θ·cos(z sin θ) + z·cos²θ·sin(z sin θ)) dθ = 1` for all `z`. -/
private theorem B_ode_integral_one (z : ℝ) :
    (∫ θ in (0:ℝ)..(Real.pi/2),
        (Real.sin θ * Real.cos (z * Real.sin θ)
          + z * Real.cos θ ^ 2 * Real.sin (z * Real.sin θ))) = 1 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun θ _ => hasDerivAt_B_anti z θ)
        (by apply Continuous.intervalIntegrable; fun_prop)]
  rw [Real.sin_pi_div_two, Real.cos_pi_div_two, Real.sin_zero, Real.cos_zero]
  simp

/-- **The B-part ODE:** `z·B''(z) + B'(z) + z·B(z) = 1` for all `z`. -/
private theorem besselB_ode (z : ℝ) :
    z * besselB'' z + besselB' z + z * besselB z = 1 := by
  have hcomb : z * besselB'' z + besselB' z + z * besselB z
      = ∫ θ in (0:ℝ)..(Real.pi/2),
          (Real.sin θ * Real.cos (z * Real.sin θ)
            + z * Real.cos θ ^ 2 * Real.sin (z * Real.sin θ)) := by
    rw [besselB'', besselB', besselB]
    have e1 : z * (-∫ θ in (0:ℝ)..(Real.pi/2), Real.sin θ ^ 2 * Real.sin (z * Real.sin θ))
        = ∫ θ in (0:ℝ)..(Real.pi/2), -(z * (Real.sin θ ^ 2 * Real.sin (z * Real.sin θ))) := by
      rw [mul_neg, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_neg]
    have e2 : z * (∫ θ in (0:ℝ)..(Real.pi/2), Real.sin (z * Real.sin θ))
        = ∫ θ in (0:ℝ)..(Real.pi/2), z * Real.sin (z * Real.sin θ) := by
      rw [← intervalIntegral.integral_const_mul]
    rw [e1, e2]
    rw [← intervalIntegral.integral_add
          (by apply Continuous.intervalIntegrable; fun_prop)
          (by apply Continuous.intervalIntegrable; fun_prop),
        ← intervalIntegral.integral_add
          (by apply Continuous.intervalIntegrable; fun_prop)
          (by apply Continuous.intervalIntegrable; fun_prop)]
    apply intervalIntegral.integral_congr
    intro θ _
    have hsin2 : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := by
      have := Real.sin_sq_add_cos_sq θ; linarith
    simp only
    rw [hsin2]; ring
  rw [hcomb]
  exact B_ode_integral_one z

/-! ## The homogeneous equation for Y₀ -/

/-- `mehlerSonineCosLimit z = besselA z − besselB z` (definitional). -/
theorem mehlerSonineCosLimit_eq (z : ℝ) :
    mehlerSonineCosLimit z = besselA z - besselB z := rfl

/-- First derivative of `Y₀`: `Y₀'(z) = −(2/π)·(A'(z) − B'(z))`. -/
noncomputable def besselY0' (z : ℝ) : ℝ := -(2 / Real.pi) * (besselA' z - besselB' z)

/-- Second derivative of `Y₀`: `Y₀''(z) = −(2/π)·(A''(z) − B''(z))`. -/
noncomputable def besselY0'' (z : ℝ) : ℝ := -(2 / Real.pi) * (besselA'' z - besselB'' z)

/-- **`HasDerivAt besselY0 (besselY0' z) z`** for `z > 0`. -/
theorem hasDerivAt_besselY0 (z : ℝ) (hz : 0 < z) :
    HasDerivAt besselY0 (besselY0' z) z := by
  have hAB : HasDerivAt (fun w => besselA w - besselB w)
      (besselA' z - besselB' z) z :=
    (hasDerivAt_besselA z hz).sub (hasDerivAt_besselB z)
  have hY : HasDerivAt (fun w => -(2 / Real.pi) * (besselA w - besselB w))
      (-(2 / Real.pi) * (besselA' z - besselB' z)) z :=
    hAB.const_mul _
  -- besselY0 w = -(2/π)·mehlerSonineCosLimit w = -(2/π)·(A w - B w)
  exact hY

/-- **`HasDerivAt besselY0' (besselY0'' z) z`** for `z > 0`. -/
theorem hasDerivAt_besselY0' (z : ℝ) (hz : 0 < z) :
    HasDerivAt besselY0' (besselY0'' z) z := by
  have hAB : HasDerivAt (fun w => besselA' w - besselB' w)
      (besselA'' z - besselB'' z) z :=
    (hasDerivAt_besselA' z hz).sub (hasDerivAt_besselB' z)
  exact hAB.const_mul _

/-- For `z > 0`, `Y₀` satisfies `z·Y₀″(z) + Y₀′(z) + z·Y₀(z) = 0`. -/
theorem besselY0_ode (z : ℝ) (hz : 0 < z) :
    z * besselY0'' z + besselY0' z + z * besselY0 z = 0 := by
  have hA := besselA_ode z hz
  have hB := besselB_ode z
  rw [besselY0'', besselY0', besselY0, mehlerSonineCosLimit_eq]
  -- z·Y0'' + Y0' + z·Y0 = -(2/π)·[(zA''+A'+zA) - (zB''+B'+zB)] = -(2/π)·(1-1) = 0
  linear_combination (-(2 / Real.pi)) * hA + (2 / Real.pi) * hB

end Bessel
