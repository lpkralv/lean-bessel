/-
Copyright (c) 2026 Louis P. Slothouber. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic), Codex (OpenAI)
-/
import Bessel.Y0Atom

/-!
# The order-zero Bessel functions Y₀ and K₀

For z > 0, Y₀(z) is −(2/π) times the explicit cosine Mehler–Sonine limit in
`Bessel.Y0Atom`. K₀(z) is positive and is given by the absolutely convergent integral
∫₀^∞ exp(−z cosh t) dt. See [DLMF 10.9.9](https://dlmf.nist.gov/10.9.E9) and
[DLMF 10.32.9 with ν = 0](https://dlmf.nist.gov/10.32.E9).

The second contour identity gives ∫₀^T cos(z sinh t) dt → K₀(z) as T → ∞.
See [DLMF 10.32.6](https://dlmf.nist.gov/10.32.E6).
-/

namespace Bessel

open scoped Nat Real Topology
open MeasureTheory intervalIntegral Filter Complex

/-! ## Definitions -/

/-- The order-zero Bessel function of the second kind on `z > 0`, defined by
scaling the explicit cosine Mehler–Sonine limit by `−2/π`. -/
noncomputable def besselY0 (z : ℝ) : ℝ := -(2 / Real.pi) * mehlerSonineCosLimit z

/-- The order-zero modified Bessel function on `z > 0`, defined by
`∫₀^∞ exp(−z cosh t) dt`. See [DLMF 10.32.9 with ν = 0](https://dlmf.nist.gov/10.32.E9). -/
noncomputable def besselK0 (z : ℝ) : ℝ := ∫ t in Set.Ioi (0:ℝ), Real.exp (-z * Real.cosh t)

/-! ## Integrability of `exp(−z·cosh t)` on `Ioi 0`

Domination: `sinh t < cosh t` (`Real.sinh_lt_cosh`), so `exp(−z cosh t) ≤ exp(−z sinh t)`, and
`exp(−z sinh t)` is integrable on `Ioi 0` (`integrableOn_exp_neg_sinh`). -/

/-- `exp(−z·cosh t)` is integrable on `(0, ∞)` for `z > 0`. -/
theorem integrableOn_exp_neg_cosh (z : ℝ) (hz : 0 < z) :
    MeasureTheory.IntegrableOn (fun t => Real.exp (-z * Real.cosh t)) (Set.Ioi (0:ℝ)) := by
  have hdom : MeasureTheory.IntegrableOn (fun s => Real.exp (-(z * Real.sinh s))) (Set.Ioi (0:ℝ)) :=
    integrableOn_exp_neg_sinh z hz
  have hmeas : MeasureTheory.AEStronglyMeasurable
      (fun t => Real.exp (-z * Real.cosh t))
      (MeasureTheory.volume.restrict (Set.Ioi (0:ℝ))) := by
    apply Continuous.aestronglyMeasurable
    fun_prop
  refine MeasureTheory.Integrable.mono' hdom hmeas ?_
  rw [MeasureTheory.ae_restrict_iff' measurableSet_Ioi]
  filter_upwards with t _
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  apply Real.exp_le_exp.mpr
  -- -z cosh t ≤ -(z sinh t)  ⟺  z sinh t ≤ z cosh t
  have hsc : Real.sinh t < Real.cosh t := Real.sinh_lt_cosh t
  nlinarith [mul_le_mul_of_nonneg_left hsc.le hz.le]

/-! ## The Mehler–Sonine formula for Y₀ -/

/-- **`Y₀` Mehler–Sonine restatement.** For `z > 0`,
    `∫₀^T cos(z cosh t) dt → −(π/2)·Y₀(z)` as `T → ∞`. -/
theorem besselY0_mehlerSonine (z : ℝ) (hz : 0 < z) :
    Tendsto (fun T => ∫ t in (0:ℝ)..T, Real.cos (z * Real.cosh t))
      atTop (𝓝 (-(Real.pi/2) * besselY0 z)) := by
  have h : -(Real.pi/2) * besselY0 z = mehlerSonineCosLimit z := by
    unfold besselY0
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp
  rw [h]
  exact tendsto_mehlerSonineCos z hz

/-! ## Positivity of `K₀` -/

/-- For `z > 0`, `0 < K₀(z)`. -/
theorem besselK0_pos (z : ℝ) (hz : 0 < z) : 0 < besselK0 z := by
  unfold besselK0
  have hint : MeasureTheory.IntegrableOn (fun t => Real.exp (-z * Real.cosh t)) (Set.Ioi (0:ℝ)) :=
    integrableOn_exp_neg_cosh z hz
  have hnonneg : 0 ≤ᵐ[MeasureTheory.volume.restrict (Set.Ioi (0:ℝ))]
      (fun t => Real.exp (-z * Real.cosh t)) := by
    filter_upwards with t
    exact (Real.exp_pos _).le
  rw [MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae hnonneg hint]
  -- support f ∩ Ioi 0 = Ioi 0 (f everywhere positive); measure of Ioi 0 is ∞ > 0
  have hsupp : (Function.support (fun t => Real.exp (-z * Real.cosh t)) ∩ Set.Ioi (0:ℝ))
      = Set.Ioi (0:ℝ) := by
    apply Set.inter_eq_self_of_subset_right
    intro t _
    exact (Real.exp_ne_zero _)
  rw [hsupp]
  rw [Real.volume_Ioi]
  exact ENNReal.zero_lt_top

/-! ## The second contour `∫₀^∞ cos(z sinh t) dt = K₀(z)`

The integrand of the transposed rectangle. -/

/-- The second-contour integrand, `g w = exp(I·z·sinh w)`. -/
noncomputable def k0F (z : ℝ) (w : ℂ) : ℂ := Complex.exp (Complex.I * z * Complex.sinh w)

/-- `k0F z` is entire (differentiable everywhere on ℂ). -/
private theorem differentiable_k0F (z : ℝ) : Differentiable ℂ (k0F z) := by
  unfold k0F
  fun_prop

/-! ## Edge integrand evaluations -/

/-- **Bottom edge** (`w = t`, real): `g t = exp(I·z·sinh t)`, real part `cos(z sinh t)`. -/
private theorem k0F_bottom (z t : ℝ) :
    k0F z (↑t + (0 : ℝ) * Complex.I) = Complex.exp (Complex.I * z * Real.sinh t) := by
  simp [k0F, Complex.ofReal_sinh]

/-- Real part of the bottom integrand: `Re (exp (I·z·sinh t)) = cos (z·sinh t)`. -/
private theorem re_k0F_bottom (z t : ℝ) :
    (Complex.exp (Complex.I * z * Real.sinh t)).re = Real.cos (z * Real.sinh t) := by
  have : Complex.I * (z : ℂ) * (Real.sinh t : ℂ) = (↑(z * Real.sinh t) : ℂ) * Complex.I := by
    push_cast; ring
  rw [this, Complex.exp_ofReal_mul_I_re]

/-- **Top edge** (`w = t + (π/2)·I`): `sinh(t + iπ/2) = i·cosh t`, so
    `I·z·sinh w = −z·cosh t` (real), and `g = exp(−z·cosh t)`. -/
private theorem k0F_top (z t : ℝ) :
    k0F z (↑t + ↑(Real.pi/2) * Complex.I)
      = (↑(Real.exp (-(z * Real.cosh t))) : ℂ) := by
  unfold k0F
  rw [Complex.sinh_add]
  rw [show ((Real.pi / 2 : ℝ) : ℂ) * Complex.I = ((Real.pi / 2 : ℝ) : ℂ) * Complex.I from rfl]
  rw [Complex.sinh_mul_I, Complex.cosh_mul_I]
  -- sinh(t + iπ/2) = sinh t * cos(π/2) + cosh t * (sin(π/2) * I) = cosh t * I
  rw [show ((Real.pi / 2 : ℝ) : ℂ) = ((Real.pi / 2 : ℝ) : ℂ) from rfl]
  rw [← Complex.ofReal_sin, ← Complex.ofReal_cos]
  rw [Real.sin_pi_div_two, Real.cos_pi_div_two]
  rw [← Complex.ofReal_sinh, ← Complex.ofReal_cosh]
  rw [show Complex.I * (z : ℂ)
        * ((Real.sinh t : ℂ) * ((0 : ℝ) : ℂ) + (Real.cosh t : ℂ) * (((1 : ℝ) : ℂ) * Complex.I))
        = ((z : ℂ) * (Real.cosh t : ℂ)) * (Complex.I * Complex.I) by push_cast; ring]
  rw [Complex.I_mul_I]
  rw [show ((z : ℂ) * (Real.cosh t : ℂ)) * (-1) = (↑(-(z * Real.cosh t)) : ℂ) by push_cast; ring]
  rw [Complex.ofReal_exp]

/-- **Left edge** (`w = s·I`, `s` real): `sinh(is) = i·sin s`, so `I·z·sinh w = −z·sin s` (real),
    and `g = exp(−z·sin s)`, a positive real. -/
private theorem k0F_left (z s : ℝ) :
    k0F z ((0 : ℝ) + ↑s * Complex.I)
      = (↑(Real.exp (-(z * Real.sin s))) : ℂ) := by
  unfold k0F
  rw [Complex.ofReal_zero, zero_add, Complex.sinh_mul_I]
  rw [show Complex.I * (z : ℂ) * (Complex.sin s * Complex.I)
        = ((z : ℂ) * Complex.sin s) * (Complex.I * Complex.I) by ring]
  rw [Complex.I_mul_I]
  rw [← Complex.ofReal_sin]
  rw [show ((z : ℂ) * (Real.sin s : ℂ)) * (-1) = (↑(-(z * Real.sin s)) : ℂ) by push_cast; ring]
  rw [Complex.ofReal_exp]

/-- **Right edge** (`w = T + s·I`): `sinh(T + is) = sinh T cos s + i cosh T sin s`,
    so `‖g‖ = exp(−z cosh T sin s)`. -/
private theorem norm_k0F_right (z T s : ℝ) :
    ‖k0F z (↑T + ↑s * Complex.I)‖ = Real.exp (-(z * Real.cosh T * Real.sin s)) := by
  unfold k0F
  rw [Complex.norm_exp]
  congr 1
  -- (I * z * sinh (T + s I)).re = - z cosh T sin s
  rw [Complex.sinh_add]
  rw [show (↑s : ℂ) * Complex.I = (s : ℂ) * Complex.I from rfl]
  rw [Complex.sinh_mul_I, Complex.cosh_mul_I]
  rw [← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sinh, ← Complex.ofReal_cosh]
  simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.add_re, Complex.add_im]
  ring

/-! ## The rectangle identity at finite `T` -/

/-- Raw Cauchy–Goursat identity on the transposed rectangle `[0,T]×[0,π/2]` for `k0F z`. -/
private theorem k0F_rect (z T : ℝ) :
    (((∫ x in (0:ℝ)..T, k0F z (↑x + ↑(0:ℝ) * Complex.I))
        - ∫ x in (0:ℝ)..T, k0F z (↑x + ↑(Real.pi/2) * Complex.I))
      + Complex.I • ∫ y in (0:ℝ)..(Real.pi/2), k0F z (↑T + ↑y * Complex.I))
      - Complex.I • ∫ y in (0:ℝ)..(Real.pi/2), k0F z (↑(0:ℝ) + ↑y * Complex.I) = 0 := by
  have h := Complex.integral_boundary_rect_eq_zero_of_differentiableOn (k0F z)
    (0 : ℂ) (↑T + ↑(Real.pi/2) * Complex.I)
    ((differentiable_k0F z).differentiableOn)
  simpa using h

/-! ## Real parts of the edge integrals -/

/-- Bottom edge real part: `Re (∫₀^T g(x)) = ∫₀^T cos(z sinh t) dt`. -/
private theorem k0_re_bottom (z T : ℝ) :
    (∫ x in (0:ℝ)..T, k0F z (↑x + ↑(0:ℝ) * Complex.I)).re
      = ∫ t in (0:ℝ)..T, Real.cos (z * Real.sinh t) := by
  rw [re_intervalIntegral (by unfold k0F; fun_prop)]
  apply intervalIntegral.integral_congr
  intro t _
  change (k0F z (↑t + ↑(0:ℝ) * Complex.I)).re = _
  rw [k0F_bottom, re_k0F_bottom]

/-- Top edge real part: `Re (∫₀^T g(x + (π/2)I)) = ∫₀^T exp(−z cosh t) dt`. -/
private theorem k0_re_top (z T : ℝ) :
    (∫ x in (0:ℝ)..T, k0F z (↑x + ↑(Real.pi/2) * Complex.I)).re
      = ∫ t in (0:ℝ)..T, Real.exp (-(z * Real.cosh t)) := by
  rw [re_intervalIntegral (by unfold k0F; fun_prop)]
  apply intervalIntegral.integral_congr
  intro t _
  change (k0F z (↑t + ↑(Real.pi/2) * Complex.I)).re = _
  rw [k0F_top, Complex.ofReal_re]

/-- Left edge: `Re (I • ∫₀^{π/2} g(s·I)) = 0` (integrand is real, so `I•` is purely imaginary). -/
private theorem k0_re_left (z : ℝ) :
    (Complex.I • ∫ y in (0:ℝ)..(Real.pi/2), k0F z (↑(0:ℝ) + ↑y * Complex.I)).re = 0 := by
  rw [smul_eq_mul, Complex.I_mul_re]
  rw [im_intervalIntegral (by unfold k0F; fun_prop)]
  rw [show (∫ s in (0:ℝ)..(Real.pi/2), (k0F z (↑(0:ℝ) + ↑s * Complex.I)).im)
        = ∫ _s in (0:ℝ)..(Real.pi/2), (0:ℝ) from by
        apply intervalIntegral.integral_congr
        intro s _
        change (k0F z (↑(0:ℝ) + ↑s * Complex.I)).im = _
        rw [k0F_left, Complex.ofReal_im]]
  simp

/-! ## The finite-`T` real-part identity -/

/-- The real part of the right-edge contribution, `Re (I • ∫₀^{π/2} g(T + s·I))`. -/
noncomputable def k0RightRe (z T : ℝ) : ℝ :=
  (Complex.I • ∫ y in (0:ℝ)..(Real.pi/2), k0F z (↑T + ↑y * Complex.I)).re

/-- **Finite-`T` real-part contour identity.** For all `z T`,
    `∫₀^T cos(z sinh t) dt = ∫₀^T exp(−z cosh t) dt − k0RightRe z T`. -/
private theorem k0F_realPart_identity (z T : ℝ) :
    (∫ t in (0:ℝ)..T, Real.cos (z * Real.sinh t))
      = (∫ t in (0:ℝ)..T, Real.exp (-(z * Real.cosh t)))
          - k0RightRe z T := by
  have h := congrArg Complex.re (k0F_rect z T)
  simp only [Complex.sub_re, Complex.add_re, Complex.zero_re] at h
  rw [k0_re_bottom, k0_re_top, k0_re_left] at h
  -- h : ((∫ cos) - (∫ exp)) + k0RightRe - 0 = 0
  unfold k0RightRe
  linarith [h]

/-! ## Right edge → 0

`Re(I•right) = −Im(right)`, and `|Im(right)| ≤ ‖right‖ ≤ ∫₀^{π/2} exp(−z cosh T sin s) ds`.
Chord bound `sin s ≥ (2/π)s` (`Real.mul_le_sin`) gives the geometric decay `→ 0`. -/

/-- `cosh T → +∞` as `T → ∞`, by the squeeze `sinh T ≤ cosh T` and `tendsto_sinh_atTop`. -/
private theorem tendsto_cosh_atTop : Tendsto Real.cosh atTop atTop := by
  apply tendsto_atTop_mono' atTop _ tendsto_sinh_atTop
  filter_upwards with t
  exact (Real.sinh_lt_cosh t).le

/-- `z·cosh T → +∞` as `T → ∞`, for `z > 0`. -/
theorem tendsto_z_mul_cosh_atTop {z : ℝ} (hz : 0 < z) :
    Tendsto (fun T => z * Real.cosh T) atTop atTop :=
  (Filter.tendsto_const_mul_atTop_of_pos hz).mpr tendsto_cosh_atTop

/-- Pointwise chord bound on the right edge: for `z > 0`, `0 < cosh T`, and `s ∈ [0, π/2]`,
    `exp(−z cosh T sin s) ≤ exp(−(z·cosh T·(2/π))·s)`. -/
private theorem exp_right_le_exp_chord {z T s : ℝ} (hz : 0 < z) (hcT : 0 < Real.cosh T)
    (hs : s ∈ Set.Icc (0 : ℝ) (Real.pi / 2)) :
    Real.exp (-(z * Real.cosh T * Real.sin s))
      ≤ Real.exp (-((z * Real.cosh T * (2/Real.pi)) * s)) := by
  apply Real.exp_le_exp.mpr
  -- need: -(z cosh T sin s) ≤ -(z cosh T (2/π) s)  ⟺  z cosh T (2/π) s ≤ z cosh T sin s
  -- i.e. (2/π) s ≤ sin s
  have hs0 : 0 ≤ s := hs.1
  have hs1 : s ≤ Real.pi/2 := hs.2
  have hchord : 2/Real.pi * s ≤ Real.sin s := Real.mul_le_sin hs0 (by linarith)
  have hzcT : 0 < z * Real.cosh T := mul_pos hz hcT
  nlinarith [hchord, hzcT]

/-- Closed form for the right-edge dominating integral: for `k > 0`,
    `∫₀^{π/2} exp(−k·s) ds = (1 − exp(−kπ/2))/k`. -/
private theorem integral_exp_neg_lin (k : ℝ) (hk : k ≠ 0) :
    (∫ s in (0:ℝ)..(Real.pi/2), Real.exp (-(k * s)))
      = (1 - Real.exp (-(k * (Real.pi/2)))) / k := by
  have hderiv : ∀ s ∈ Set.uIcc (0:ℝ) (Real.pi/2),
      HasDerivAt (fun s => (-1/k) * Real.exp (-(k * s)))
        (Real.exp (-(k * s))) s := by
    intro s _
    have h1 : HasDerivAt (fun s : ℝ => -(k * s)) (-k) s := by
      have : HasDerivAt (fun s : ℝ => -(k * s)) (-(k * 1)) s := by
        apply HasDerivAt.neg
        apply HasDerivAt.const_mul
        exact hasDerivAt_id s
      simpa using this
    have hscale : (-1 / k) * (Real.exp (-(k * s)) * -k) = Real.exp (-(k * s)) := by
      field_simp
    rw [← hscale]
    exact h1.exp.const_mul (-1/k)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv]
  · simp only [mul_zero, neg_zero, Real.exp_zero, mul_one]
    field_simp
    ring
  · apply Continuous.intervalIntegrable
    fun_prop

/-- **Right-edge bound.** For `z > 0` and `0 < cosh T`,
    `|k0RightRe z T| ≤ π / (2·(z·cosh T))`. -/
private theorem k0RightRe_abs_le {z T : ℝ} (hz : 0 < z) (hcT : 0 < Real.cosh T) :
    |k0RightRe z T| ≤ Real.pi / (2 * (z * Real.cosh T)) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hpihalf : (0:ℝ) ≤ Real.pi/2 := by linarith
  -- Step 1: |Re(I•right)| = |Im right| ≤ ‖right‖ ≤ ∫₀^{π/2} exp(−z cosh T sin s) ds
  have h1 : |k0RightRe z T|
      ≤ ∫ s in (0:ℝ)..(Real.pi/2), Real.exp (-(z * Real.cosh T * Real.sin s)) := by
    unfold k0RightRe
    rw [smul_eq_mul, Complex.I_mul_re]
    calc |(-(∫ y in (0:ℝ)..(Real.pi/2), k0F z (↑T + ↑y * Complex.I)).im)|
        = |(∫ y in (0:ℝ)..(Real.pi/2), k0F z (↑T + ↑y * Complex.I)).im| := by rw [abs_neg]
      _ ≤ ‖∫ y in (0:ℝ)..(Real.pi/2), k0F z (↑T + ↑y * Complex.I)‖ :=
          Complex.abs_im_le_norm _
      _ ≤ ∫ s in (0:ℝ)..(Real.pi/2), ‖k0F z (↑T + ↑s * Complex.I)‖ :=
          intervalIntegral.norm_integral_le_integral_norm hpihalf
      _ = ∫ s in (0:ℝ)..(Real.pi/2), Real.exp (-(z * Real.cosh T * Real.sin s)) := by
          apply intervalIntegral.integral_congr
          intro s _
          exact norm_k0F_right z T s
  -- Step 2: chord comparison
  set k := z * Real.cosh T * (2/Real.pi) with hk
  have hkpos : 0 < k := by rw [hk]; positivity
  have h2 : (∫ s in (0:ℝ)..(Real.pi/2), Real.exp (-(z * Real.cosh T * Real.sin s)))
      ≤ ∫ s in (0:ℝ)..(Real.pi/2), Real.exp (-(k * s)) := by
    apply intervalIntegral.integral_mono_on hpihalf
      (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop)
    intro s hs
    have := exp_right_le_exp_chord hz hcT hs
    rw [hk]
    exact this
  -- Step 3: closed form and final bound
  have h3 : (∫ s in (0:ℝ)..(Real.pi/2), Real.exp (-(k * s)))
      = (1 - Real.exp (-(k * (Real.pi/2)))) / k := integral_exp_neg_lin k (ne_of_gt hkpos)
  have h4 : (1 - Real.exp (-(k * (Real.pi/2)))) / k ≤ 1 / k := by
    have hexp : 0 ≤ Real.exp (-(k * (Real.pi/2))) := (Real.exp_pos _).le
    gcongr
    linarith [hexp]
  have h5 : 1 / k = Real.pi / (2 * (z * Real.cosh T)) := by rw [hk]; field_simp
  calc |k0RightRe z T| ≤ _ := h1
    _ ≤ _ := h2
    _ = (1 - Real.exp (-(k * (Real.pi/2)))) / k := h3
    _ ≤ 1 / k := h4
    _ = Real.pi / (2 * (z * Real.cosh T)) := h5

/-- **Right edge vanishes.** For `z > 0`, `k0RightRe z T → 0` as `T → ∞`. -/
private theorem tendsto_k0RightRe_zero {z : ℝ} (hz : 0 < z) :
    Tendsto (fun T => k0RightRe z T) atTop (𝓝 0) := by
  have hbound : Tendsto (fun T => Real.pi / (2 * (z * Real.cosh T))) atTop (𝓝 0) := by
    have hden : Tendsto (fun T => 2 * (z * Real.cosh T)) atTop atTop := by
      apply Filter.Tendsto.const_mul_atTop (by norm_num : (0:ℝ) < 2)
      exact tendsto_z_mul_cosh_atTop hz
    simpa using hden.const_div_atTop Real.pi
  apply squeeze_zero_norm' _ hbound
  filter_upwards with T
  have hcT : 0 < Real.cosh T := Real.cosh_pos T
  rw [Real.norm_eq_abs]
  exact k0RightRe_abs_le hz hcT

/-! ## Convergence of the truncated `K₀` integral -/

/-- For `z > 0`, `∫₀^T exp(−z·cosh t) dt` converges to `K₀ z`. -/
private theorem tendsto_exp_neg_cosh_integral (z : ℝ) (hz : 0 < z) :
    Tendsto (fun T => ∫ t in (0:ℝ)..T, Real.exp (-(z * Real.cosh t)))
      atTop (𝓝 (besselK0 z)) := by
  have hint : MeasureTheory.IntegrableOn
      (fun t => Real.exp (-(z * Real.cosh t))) (Set.Ioi (0:ℝ)) := by
    have hbase := integrableOn_exp_neg_cosh z hz
    refine hbase.congr_fun ?_ measurableSet_Ioi
    intro t _
    simp only [neg_mul]
  have hlim := MeasureTheory.intervalIntegral_tendsto_integral_Ioi 0 hint tendsto_id
  have heq : besselK0 z = ∫ t in Set.Ioi (0:ℝ), Real.exp (-(z * Real.cosh t)) := by
    unfold besselK0
    apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioi
    intro t _
    simp only [neg_mul]
  rw [heq]
  exact hlim

/-! ## The second contour identity -/

/-- For `z > 0`, `∫₀^T cos(z sinh t) dt → K₀(z)` as `T → ∞`.
See [DLMF 10.32.6](https://dlmf.nist.gov/10.32.E6). -/
theorem cos_sinh_eq_besselK0 (z : ℝ) (hz : 0 < z) :
    Filter.Tendsto (fun T => ∫ t in (0:ℝ)..T, Real.cos (z * Real.sinh t))
      Filter.atTop (𝓝 (besselK0 z)) := by
  -- ∫₀^T cos(z sinh t) = ∫₀^T exp(−z cosh t) − k0RightRe z T
  have hrewrite : ∀ T : ℝ,
      (∫ t in (0:ℝ)..T, Real.cos (z * Real.sinh t))
        = (∫ t in (0:ℝ)..T, Real.exp (-(z * Real.cosh t))) - k0RightRe z T :=
    fun T => k0F_realPart_identity z T
  have hlim : Tendsto
      (fun T => (∫ t in (0:ℝ)..T, Real.exp (-(z * Real.cosh t))) - k0RightRe z T) atTop
      (𝓝 (besselK0 z - 0)) :=
    (tendsto_exp_neg_cosh_integral z hz).sub (tendsto_k0RightRe_zero hz)
  rw [sub_zero] at hlim
  exact hlim.congr (fun T => (hrewrite T).symm)

end Bessel
