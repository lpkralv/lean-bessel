/-
Copyright (c) 2026 Louis P. Slothouber. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic), Codex (OpenAI)
-/
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Bessel.Bounds

/-!
# Convergence of the sine Mehler–Sonine integral

For z > 0, ∫₀^T sin(z cosh t) dt tends to `mehlerSonineLimit z` as T → ∞. The limit
consists of the integral on [0, 1], the boundary term at 1, and an absolutely integrable
tail. `Bessel.besselJ0_mehlerSonine` in `Bessel.MSIdentify` identifies it with (π/2)·J₀(z).
-/

namespace Bessel

open scoped Nat Real Topology
open MeasureTheory intervalIntegral Filter

/-! ## Foundations: `sinh` positivity and growth -/

/-- `Real.sinh t` tends to `+∞` as `t → ∞`. -/
theorem tendsto_sinh_atTop : Tendsto Real.sinh atTop atTop := by
  apply tendsto_atTop_mono' atTop _ tendsto_id
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  exact (Real.self_lt_sinh_iff.mpr ht).le

/-! ## Integration-by-parts ingredients on `[1, T]`

We use the antiderivative pair `u t = -1/(z·sinh t)` and `w t = cos(z·cosh t)`. Then
`u t · w' t = sin(z·cosh t)` (the integrand), because `w' t = -sin(z cosh t)·(z sinh t)` cancels
the `z sinh t` in the denominator of `u`. The IBP identity then produces a boundary term plus the
tail integrand `u' t · w t = cosh t/(z sinh² t) · cos(z cosh t)`. -/

/-- The derivative of `cos(z·cosh t)` is `-sin(z·cosh t)·(z·sinh t)`. -/
private theorem hasDerivAt_ibp_cos (z t : ℝ) :
    HasDerivAt (fun s => Real.cos (z * Real.cosh s))
      (-Real.sin (z * Real.cosh t) * (z * Real.sinh t)) t :=
  ((Real.hasDerivAt_cosh t).const_mul z).cos

/-- `sinh t ≠ 0` for every `t` in the interval `[1, T]` (with `1 ≤ T`), since `t ≥ 1 > 0`. -/
private theorem sinh_ne_zero_uIcc {T : ℝ} (hT : 1 ≤ T) {t : ℝ} (ht : t ∈ Set.uIcc (1 : ℝ) T) :
    Real.sinh t ≠ 0 := by
  rw [Set.uIcc_of_le hT] at ht
  exact ne_of_gt (Real.sinh_pos_iff.mpr (by linarith [ht.1]))

/-- For `z ≠ 0` and `T ≥ 1`, the integral of `sin(z cosh t)` on `[1, T]` equals the
boundary term `[-cos(z cosh t)/(z sinh t)]₁^T` minus the integral of
`cos(z cosh t)·cosh t/(z sinh² t)` on that interval. -/
theorem mehlerSonine_ibp (z T : ℝ) (hz : z ≠ 0) (hT : 1 ≤ T) :
    (∫ t in (1:ℝ)..T, Real.sin (z * Real.cosh t))
      = (-1 / (z * Real.sinh T)) * Real.cos (z * Real.cosh T)
        - (-1 / (z * Real.sinh 1)) * Real.cos (z * Real.cosh 1)
        - ∫ t in (1:ℝ)..T,
            (Real.cosh t / (z * Real.sinh t ^ 2)) * Real.cos (z * Real.cosh t) := by
  -- u t = -1/(z sinh t),  w t = cos(z cosh t)
  have hu : ∀ t ∈ Set.uIcc (1 : ℝ) T,
      HasDerivAt (fun s => -1 / (z * Real.sinh s))
        (Real.cosh t / (z * Real.sinh t ^ 2)) t :=
    fun t ht => hasDerivAt_ibp_boundary z t hz (sinh_ne_zero_uIcc hT ht)
  have hw : ∀ t ∈ Set.uIcc (1 : ℝ) T,
      HasDerivAt (fun s => Real.cos (z * Real.cosh s))
        (-Real.sin (z * Real.cosh t) * (z * Real.sinh t)) t :=
    fun t _ => hasDerivAt_ibp_cos z t
  -- integrand of u' is continuous on [1,T] (denominators non-vanishing): IntervalIntegrable
  have hcont_u' : ContinuousOn (fun t => Real.cosh t / (z * Real.sinh t ^ 2))
      (Set.uIcc (1 : ℝ) T) := by
    apply ContinuousOn.div Real.continuous_cosh.continuousOn
      ((continuous_const.mul (Real.continuous_sinh.pow 2)).continuousOn)
    intro t ht
    exact mul_ne_zero hz (pow_ne_zero 2 (sinh_ne_zero_uIcc hT ht))
  have hu' : IntervalIntegrable (fun t => Real.cosh t / (z * Real.sinh t ^ 2)) volume 1 T :=
    hcont_u'.intervalIntegrable
  have hw' : IntervalIntegrable
      (fun t => -Real.sin (z * Real.cosh t) * (z * Real.sinh t)) volume 1 T := by
    apply Continuous.intervalIntegrable
    fun_prop
  have key := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hw hu' hw'
  -- key : ∫ u·w' = u T·w T - u 1·w 1 - ∫ u'·w
  -- The LHS integrand sin(z cosh t) equals u t · w' t on [1,T].
  have hint_eq : (∫ t in (1:ℝ)..T, Real.sin (z * Real.cosh t))
      = ∫ t in (1:ℝ)..T,
          (-1 / (z * Real.sinh t)) * (-Real.sin (z * Real.cosh t) * (z * Real.sinh t)) := by
    apply intervalIntegral.integral_congr
    intro t ht
    have hst : Real.sinh t ≠ 0 := sinh_ne_zero_uIcc hT ht
    field_simp
  rw [hint_eq, key]

/-! ## The boundary term tends to zero -/

/-- `z·sinh T → +∞` as `T → ∞`, for `z > 0`. -/
theorem tendsto_z_mul_sinh_atTop {z : ℝ} (hz : 0 < z) :
    Tendsto (fun T => z * Real.sinh T) atTop atTop :=
  (Filter.tendsto_const_mul_atTop_of_pos hz).mpr tendsto_sinh_atTop

/-- For `z > 0`, `(-1/(z sinh T))·cos(z cosh T) → 0` as `T → ∞`. -/
private theorem tendsto_boundary_zero {z : ℝ} (hz : 0 < z) :
    Tendsto (fun T => (-1 / (z * Real.sinh T)) * Real.cos (z * Real.cosh T)) atTop (𝓝 0) := by
  have hinv : Tendsto (fun T => (z * Real.sinh T)⁻¹) atTop (𝓝 0) :=
    (tendsto_z_mul_sinh_atTop hz).inv_tendsto_atTop
  apply squeeze_zero_norm' _ hinv
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  have hsT : 0 < z * Real.sinh T := mul_pos hz (Real.sinh_pos_iff.mpr hT)
  rw [Real.norm_eq_abs, abs_mul]
  calc |(-1 / (z * Real.sinh T))| * |Real.cos (z * Real.cosh T)|
      ≤ |(-1 / (z * Real.sinh T))| * 1 := by
        apply mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg _)
    _ = (z * Real.sinh T)⁻¹ := by
        rw [mul_one, abs_div, abs_neg, abs_one, abs_of_pos hsT, one_div]

/-! ## Integrability of the remainder

The dominating function `g' t = cosh t/(z sinh² t)` has the explicit antiderivative
`g t = -1/(z sinh t)` (this is `hasDerivAt_ibp_boundary`), with `g → 0` at `∞`. So `g'` is
integrable on `Ioi 1` by `integrableOn_Ioi_deriv_of_nonneg'`, and the cos-weighted integrand is
dominated by it (`|cos| ≤ 1`), hence integrable by `Integrable.mono'`. -/

/-- For `z > 0`, `-1/(z sinh T) → 0` as `T → ∞`. -/
private theorem tendsto_ibp_boundary_zero {z : ℝ} (hz : 0 < z) :
    Tendsto (fun T => -1 / (z * Real.sinh T)) atTop (𝓝 0) := by
  have hinv : Tendsto (fun T => (z * Real.sinh T)⁻¹) atTop (𝓝 0) :=
    (tendsto_z_mul_sinh_atTop hz).inv_tendsto_atTop
  have : Tendsto (fun T => -((z * Real.sinh T)⁻¹)) atTop (𝓝 0) := by
    simpa using hinv.neg
  refine this.congr (fun T => ?_)
  rw [neg_div, one_div]

/-- For `z > 0`, `cosh t/(z sinh² t)` is integrable on `(1, ∞)`. -/
private theorem integrableOn_dominating {z : ℝ} (hz : 0 < z) :
    IntegrableOn (fun t => Real.cosh t / (z * Real.sinh t ^ 2)) (Set.Ioi 1) volume := by
  have hderiv : ∀ x ∈ Set.Ici (1 : ℝ),
      HasDerivAt (fun s => -1 / (z * Real.sinh s)) (Real.cosh x / (z * Real.sinh x ^ 2)) x := by
    intro x hx
    have hx1 : (1 : ℝ) ≤ x := hx
    exact hasDerivAt_ibp_boundary z x (ne_of_gt hz)
      (ne_of_gt (Real.sinh_pos_iff.mpr (by linarith)))
  have hnonneg : ∀ x ∈ Set.Ioi (1 : ℝ), 0 ≤ Real.cosh x / (z * Real.sinh x ^ 2) := by
    intro x hx
    have hx1 : (1 : ℝ) < x := hx
    have hsx : 0 < Real.sinh x := Real.sinh_pos_iff.mpr (by linarith)
    positivity
  exact MeasureTheory.integrableOn_Ioi_deriv_of_nonneg' hderiv hnonneg
    (tendsto_ibp_boundary_zero hz)

/-- **The tail integrand is integrable on `Ioi 1`** (`z > 0`):
    the IBP `u'·w` term `(cosh t/(z sinh² t))·cos(z cosh t)`, dominated by `cosh t/(z sinh²)`. -/
private theorem integrableOn_tail {z : ℝ} (hz : 0 < z) :
    IntegrableOn
      (fun t => (Real.cosh t / (z * Real.sinh t ^ 2)) * Real.cos (z * Real.cosh t))
      (Set.Ioi 1) volume := by
  apply Integrable.mono' (integrableOn_dominating hz)
  · -- AEStronglyMeasurable from continuity on Ioi 1 (measurable set)
    apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioi
    apply ContinuousOn.mul
      (ContinuousOn.div Real.continuous_cosh.continuousOn
        ((continuous_const.mul (Real.continuous_sinh.pow 2)).continuousOn) ?_)
      (Real.continuous_cos.comp (continuous_const.mul Real.continuous_cosh)).continuousOn
    intro x hx
    have hx1 : (1 : ℝ) < x := hx
    exact mul_ne_zero (ne_of_gt hz)
      (pow_ne_zero 2 (ne_of_gt (Real.sinh_pos_iff.mpr (by linarith))))
  · -- pointwise norm bound
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with x hx
    have hx1 : (1 : ℝ) < x := hx
    have hsx : 0 < Real.sinh x := Real.sinh_pos_iff.mpr (by linarith)
    rw [Real.norm_eq_abs, abs_mul]
    have hge : 0 ≤ Real.cosh x / (z * Real.sinh x ^ 2) := by positivity
    calc |Real.cosh x / (z * Real.sinh x ^ 2)| * |Real.cos (z * Real.cosh x)|
        ≤ |Real.cosh x / (z * Real.sinh x ^ 2)| * 1 := by
          apply mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg _)
      _ = Real.cosh x / (z * Real.sinh x ^ 2) := by rw [mul_one, abs_of_nonneg hge]

/-! ## Convergence of the remainder integral -/

/-- The integral of the integration-by-parts remainder on `(1, ∞)`. -/
noncomputable def mehlerSonineTail (z : ℝ) : ℝ :=
  ∫ t in Set.Ioi (1 : ℝ), (Real.cosh t / (z * Real.sinh t ^ 2)) * Real.cos (z * Real.cosh t)

/-- **Tail interval integrals converge** (`z > 0`):
    `∫₁^T (cosh t/(z sinh² t))·cos(z cosh t) → mehlerSonineTail z`. -/
private theorem tendsto_tail (z : ℝ) (hz : 0 < z) :
    Tendsto (fun T => ∫ t in (1 : ℝ)..T,
        (Real.cosh t / (z * Real.sinh t ^ 2)) * Real.cos (z * Real.cosh t))
      atTop (𝓝 (mehlerSonineTail z)) :=
  MeasureTheory.intervalIntegral_tendsto_integral_Ioi 1 (integrableOn_tail hz) tendsto_id

/-! ## The sine integral limit -/

/-- The explicit limit of the truncated Mehler–Sonine integral `∫₀^T sin(z cosh t) dt`:
    `(∫₀^1 sin(z cosh t)) + cos(z cosh 1)/(z sinh 1) - mehlerSonineTail z`. -/
noncomputable def mehlerSonineLimit (z : ℝ) : ℝ :=
  (∫ t in (0 : ℝ)..1, Real.sin (z * Real.cosh t))
    + Real.cos (z * Real.cosh 1) / (z * Real.sinh 1) - mehlerSonineTail z

/-- For `z > 0`, `∫₁^T sin(z cosh t) dt → cos(z cosh 1)/(z sinh 1) - mehlerSonineTail z`
as `T → ∞`. -/
private theorem tendsto_tailIntegral (z : ℝ) (hz : 0 < z) :
    Tendsto (fun T => ∫ t in (1 : ℝ)..T, Real.sin (z * Real.cosh t)) atTop
      (𝓝 (Real.cos (z * Real.cosh 1) / (z * Real.sinh 1) - mehlerSonineTail z)) := by
  -- Limit of the RHS of the IBP identity, as a function of T.
  have hcomb :
      Tendsto (fun T =>
          (-1 / (z * Real.sinh T)) * Real.cos (z * Real.cosh T)
            - (-1 / (z * Real.sinh 1)) * Real.cos (z * Real.cosh 1)
            - ∫ t in (1 : ℝ)..T,
                (Real.cosh t / (z * Real.sinh t ^ 2)) * Real.cos (z * Real.cosh t))
        atTop
        (𝓝 (0 - (-1 / (z * Real.sinh 1)) * Real.cos (z * Real.cosh 1) - mehlerSonineTail z)) := by
    exact ((tendsto_boundary_zero hz).sub_const _).sub (tendsto_tail z hz)
  -- The limit value simplifies to the stated one.
  have hval : (0 : ℝ) - (-1 / (z * Real.sinh 1)) * Real.cos (z * Real.cosh 1) - mehlerSonineTail z
      = Real.cos (z * Real.cosh 1) / (z * Real.sinh 1) - mehlerSonineTail z := by
    ring
  rw [hval] at hcomb
  -- Match the two functions eventually (for T ≥ 1) via the IBP identity.
  refine hcomb.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
  exact (mehlerSonine_ibp z T (ne_of_gt hz) hT).symm

/-- **Convergence of the truncated Mehler–Sonine integral (explicit limit).**
    For `z > 0`, `∫₀^T sin(z cosh t) dt → mehlerSonineLimit z` as `T → ∞`. -/
theorem tendsto_mehlerSonine (z : ℝ) (hz : 0 < z) :
    Tendsto (fun T => ∫ t in (0 : ℝ)..T, Real.sin (z * Real.cosh t)) atTop
      (𝓝 (mehlerSonineLimit z)) := by
  -- Split ∫₀^T = ∫₀^1 + ∫₁^T (for all T; the integrand is continuous hence interval-integrable).
  have hcont : Continuous (fun t => Real.sin (z * Real.cosh t)) := by fun_prop
  have hsplit : ∀ T : ℝ,
      (∫ t in (0 : ℝ)..T, Real.sin (z * Real.cosh t))
        = (∫ t in (0 : ℝ)..1, Real.sin (z * Real.cosh t))
          + ∫ t in (1 : ℝ)..T, Real.sin (z * Real.cosh t) := by
    intro T
    rw [intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)]
  -- The limit of the (constant + tail) is const + (limit of tail).
  have h := (tendsto_tailIntegral z hz).const_add
    (∫ t in (0 : ℝ)..1, Real.sin (z * Real.cosh t))
  rw [show mehlerSonineLimit z
        = (∫ t in (0 : ℝ)..1, Real.sin (z * Real.cosh t))
          + (Real.cos (z * Real.cosh 1) / (z * Real.sinh 1) - mehlerSonineTail z) from by
        rw [mehlerSonineLimit]; ring]
  exact h.congr (fun T => (hsplit T).symm)

/-- For `z > 0`, the truncated sine Mehler–Sonine integral converges as `T → ∞`. -/
theorem mehlerSonine_exists_lim (z : ℝ) (hz : 0 < z) :
    ∃ L : ℝ, Tendsto (fun T => ∫ t in (0 : ℝ)..T, Real.sin (z * Real.cosh t)) atTop (𝓝 L) :=
  ⟨mehlerSonineLimit z, tendsto_mehlerSonine z hz⟩

end Bessel
