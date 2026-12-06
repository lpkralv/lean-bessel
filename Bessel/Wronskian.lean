/-
Copyright (c) 2026 Louis P. Slothouber. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic), Codex (OpenAI)
-/
import Bessel.ODEAnchors
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# The Wronskian of J₀ and Y₀

For z > 0, J₀(z)·Y₀′(z) − J₀′(z)·Y₀(z) = 2/(πz). The ODEs make the scaled
Wronskian z·W(z) constant, and its right-hand limit at zero is 2/π.

The ODE and Wronskian leave an additive multiple of J₀ undetermined. The condition
Y₀(z) − (2/π)·log(z/2) → 2γ/π as z → 0⁺ would fix that multiple and remains
unformalized. It follows classically from [DLMF 10.8.2](https://dlmf.nist.gov/10.8.E2).
-/

namespace Bessel

open scoped Nat Real Topology
open MeasureTheory intervalIntegral Filter Set

/-! ## Constancy of the scaled Wronskian -/

/-- The scaled Wronskian `Wt z = z·(J₀ z·Y₀' z − J₀' z·Y₀ z)`. -/
noncomputable def scaledWronskian (z : ℝ) : ℝ :=
  z * (besselJ0 z * besselY0' z - besselJ0Deriv z * besselY0 z)

/-- For `z > 0`, the derivative of the scaled Wronskian at `z` is zero. -/
private theorem hasDerivAt_scaledWronskian (z : ℝ) (hz : 0 < z) :
    HasDerivAt scaledWronskian 0 z := by
  -- the inner Wronskian W z = J₀ z·Y₀' z − J₀' z·Y₀ z and its derivative
  have hJ0 := hasDerivAt_besselJ0 z
  have hJ0' := hasDerivAt_besselJ0Deriv z
  have hY0 := hasDerivAt_besselY0 z hz
  have hY0' := hasDerivAt_besselY0' z hz
  -- W' = (J₀'·Y₀' + J₀·Y₀'') − (J₀''·Y₀ + J₀'·Y₀')
  have hW : HasDerivAt (fun w => besselJ0 w * besselY0' w - besselJ0Deriv w * besselY0 w)
      ((besselJ0Deriv z * besselY0' z + besselJ0 z * besselY0'' z)
        - ((2 * besselJ0Aux' (z ^ 2) + 4 * z ^ 2 * besselJ0Aux'' (z ^ 2)) * besselY0 z
            + besselJ0Deriv z * besselY0' z)) z := by
    have h1 : HasDerivAt (fun w => besselJ0 w * besselY0' w)
        (besselJ0Deriv z * besselY0' z + besselJ0 z * besselY0'' z) z := hJ0.mul hY0'
    have h2 : HasDerivAt (fun w => besselJ0Deriv w * besselY0 w)
        ((2 * besselJ0Aux' (z ^ 2) + 4 * z ^ 2 * besselJ0Aux'' (z ^ 2)) * besselY0 z
          + besselJ0Deriv z * besselY0' z) z := hJ0'.mul hY0
    exact h1.sub h2
  -- Wt = (·) * W, product rule: Wt' = W + z·W' ; show it equals 0
  have hWt : HasDerivAt scaledWronskian
      (1 * (besselJ0 z * besselY0' z - besselJ0Deriv z * besselY0 z)
        + z * ((besselJ0Deriv z * besselY0' z + besselJ0 z * besselY0'' z)
            - ((2 * besselJ0Aux' (z ^ 2) + 4 * z ^ 2 * besselJ0Aux'' (z ^ 2)) * besselY0 z
                + besselJ0Deriv z * besselY0' z))) z := (hasDerivAt_id z).mul hW
  -- now show that derivative value is 0 using the two ODEs
  have hYode := besselY0_ode z hz
  have hJode := besselJ0_ode z
  -- besselJ0_ode is via `deriv besselJ0Deriv`; rewrite it with the explicit value
  rw [(hasDerivAt_besselJ0Deriv z).deriv] at hJode
  -- hJode : z*(2 f' + 4z² f'') + (2z f') + z·J₀ = 0  (with besselJ0Deriv = 2z f')
  -- hYode : z·Y₀'' + Y₀' + z·Y₀ = 0
  have hval : (1 * (besselJ0 z * besselY0' z - besselJ0Deriv z * besselY0 z)
        + z * ((besselJ0Deriv z * besselY0' z + besselJ0 z * besselY0'' z)
            - ((2 * besselJ0Aux' (z ^ 2) + 4 * z ^ 2 * besselJ0Aux'' (z ^ 2)) * besselY0 z
                + besselJ0Deriv z * besselY0' z))) = 0 := by
    -- Wt' = J₀·(z·Y₀'' + Y₀') − Y₀·(z·J₀'' + J₀') = J₀·(−z·Y₀) − Y₀·(−z·J₀) = 0
    linear_combination besselJ0 z * hYode - besselY0 z * hJode
  rw [hval] at hWt
  exact hWt

/-- The scaled Wronskian takes the same value at any two positive arguments. -/
private theorem scaledWronskian_const {z₁ z₂ : ℝ} (h₁ : 0 < z₁) (h₂ : 0 < z₂) :
    scaledWronskian z₁ = scaledWronskian z₂ := by
  -- WLOG z₁ ≤ z₂; the two-sided statement follows by symmetry.
  wlog hle : z₁ ≤ z₂ generalizing z₁ z₂
  · exact (this h₂ h₁ (not_le.mp hle).le).symm
  rcases eq_or_lt_of_le hle with rfl | hlt
  · rfl
  -- On Icc z₁ z₂, scaledWronskian is differentiable with derivWithin = 0.
  have hsub : Set.Icc z₁ z₂ ⊆ Set.Ioi 0 := by
    intro x hx; exact lt_of_lt_of_le h₁ hx.1
  have hHD : ∀ x ∈ Set.Icc z₁ z₂, HasDerivAt scaledWronskian 0 x := fun x hx =>
    hasDerivAt_scaledWronskian x (hsub hx)
  have hdiff : DifferentiableOn ℝ scaledWronskian (Set.Icc z₁ z₂) := fun x hx =>
    (hHD x hx).differentiableAt.differentiableWithinAt
  have hderiv : ∀ x ∈ Set.Ico z₁ z₂, derivWithin scaledWronskian (Set.Icc z₁ z₂) x = 0 := by
    intro x hx
    have hxIcc : x ∈ Set.Icc z₁ z₂ := ⟨hx.1, le_of_lt hx.2⟩
    have huniq : UniqueDiffWithinAt ℝ (Set.Icc z₁ z₂) x :=
      (uniqueDiffOn_Icc hlt) x hxIcc
    rw [(hHD x hxIcc).hasDerivWithinAt.derivWithin huniq]
  have := constant_of_derivWithin_zero hdiff hderiv z₂ (Set.right_mem_Icc.mpr hle)
  -- this : scaledWronskian z₂ = scaledWronskian z₁
  exact this.symm

/-! ## Limits as z → 0⁺ -/

/-! ### The integral in the derivative of A -/

/-- `exp(−(z·sinh s)) → 0` as `s → ∞` for `z > 0`. -/
private theorem tendsto_exp_neg_z_sinh_zero {z : ℝ} (hz : 0 < z) :
    Tendsto (fun s => Real.exp (-(z * Real.sinh s))) atTop (𝓝 0) := by
  rw [Real.tendsto_exp_comp_nhds_zero]
  exact tendsto_neg_atTop_atBot.comp (tendsto_z_mul_sinh_atTop hz)

/-- Antiderivative `g s = −e^{−z sinh s}` with `g'(s) = z·cosh s·e^{−z sinh s}`. -/
private theorem hasDerivAt_exp_neg_z_sinh (z s : ℝ) :
    HasDerivAt (fun s => -Real.exp (-(z * Real.sinh s)))
      (z * Real.cosh s * Real.exp (-(z * Real.sinh s))) s := by
  have hinner : HasDerivAt (fun s : ℝ => -(z * Real.sinh s)) (-(z * Real.cosh s)) s :=
    ((Real.hasDerivAt_sinh s).const_mul z).neg
  convert hinner.exp.neg using 1
  ring

/-- For `z > 0`, `∫₀^∞ z·cosh s·e^{−z sinh s} ds = 1`. -/
private theorem integral_z_cosh_exp_neg_sinh (z : ℝ) (hz : 0 < z) :
    (∫ s in Set.Ioi (0:ℝ), z * Real.cosh s * Real.exp (-(z * Real.sinh s))) = 1 := by
  -- integrability of `z·cosh·e^{−z sinh}` on Ioi 0
  have hint : MeasureTheory.IntegrableOn
      (fun s => z * Real.cosh s * Real.exp (-(z * Real.sinh s))) (Set.Ioi (0:ℝ)) := by
    have hc : MeasureTheory.IntegrableOn
        (fun s => Real.cosh s * Real.exp (-(z * Real.sinh s))) (Set.Ioi (0:ℝ)) := by
      -- same kind of bound as integrableOn_sinh_exp_neg_sinh; reuse cosh ≤ 1 + sinh? Use direct.
      have hz2 : 0 < z / 2 := by linarith
      have hdom : MeasureTheory.IntegrableOn
          (fun s => (Real.exp (-((z / 2) * Real.sinh s))
            + (2 / z) * Real.exp (-((z / 2) * Real.sinh s)))) (Set.Ioi (0:ℝ)) :=
        (integrableOn_exp_neg_sinh (z / 2) hz2).add
          ((integrableOn_exp_neg_sinh (z / 2) hz2).const_mul _)
      have hmeas : MeasureTheory.AEStronglyMeasurable
          (fun s => Real.cosh s * Real.exp (-(z * Real.sinh s)))
          (MeasureTheory.volume.restrict (Set.Ioi (0:ℝ))) := by
        apply Continuous.aestronglyMeasurable; fun_prop
      refine MeasureTheory.Integrable.mono' hdom hmeas ?_
      rw [MeasureTheory.ae_restrict_iff' measurableSet_Ioi]
      filter_upwards with s hs
      have hs0 : (0:ℝ) < s := hs
      have hsnn : 0 ≤ Real.sinh s := Real.sinh_nonneg_iff.mpr hs0.le
      have hep : 0 < Real.exp (-(z * Real.sinh s)) := Real.exp_pos _
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.cosh_pos s).le hep.le)]
      -- cosh ≤ 1 + sinh, and e^{−z sinh} = e^{−(z/2)sinh}·e^{−(z/2)sinh}
      have hcle : Real.cosh s ≤ 1 + Real.sinh s := by
        have := Real.cosh_sub_sinh s
        have hexp : Real.exp (-s) ≤ 1 := by
          rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by linarith)
        linarith
      have hexp2 : Real.exp (-((z/2) * Real.sinh s)) * Real.exp (-((z/2) * Real.sinh s))
          = Real.exp (-(z * Real.sinh s)) := by rw [← Real.exp_add]; congr 1; ring
      have hep2 : 0 < Real.exp (-((z/2) * Real.sinh s)) := Real.exp_pos _
      -- `e^{−z sinh s} ≤ e^{−(z/2) sinh s}`
      have h_a : Real.exp (-(z * Real.sinh s)) ≤ Real.exp (-((z/2) * Real.sinh s)) := by
        apply Real.exp_le_exp.mpr; nlinarith [hsnn]
      -- `sinh s · e^{−z sinh s} ≤ (2/z)·e^{−(z/2) sinh s}`
      have h_b : Real.sinh s * Real.exp (-(z * Real.sinh s))
          ≤ (2 / z) * Real.exp (-((z/2) * Real.sinh s)) := by
        have hsinhbound : Real.sinh s * Real.exp (-((z/2) * Real.sinh s)) ≤ 2 / z := by
          have := mul_exp_neg_le (z/2) (Real.sinh s) hz2 hsnn
          have h2z : (1 : ℝ) / (z/2) = 2 / z := by field_simp
          rw [h2z] at this; exact this
        have hsplit : Real.sinh s * Real.exp (-(z * Real.sinh s))
            = (Real.sinh s * Real.exp (-((z/2) * Real.sinh s)))
                * Real.exp (-((z/2) * Real.sinh s)) := by rw [mul_assoc, hexp2]
        rw [hsplit]
        exact mul_le_mul_of_nonneg_right hsinhbound hep2.le
      calc Real.cosh s * Real.exp (-(z * Real.sinh s))
          ≤ (1 + Real.sinh s) * Real.exp (-(z * Real.sinh s)) :=
            mul_le_mul_of_nonneg_right hcle hep.le
        _ = Real.exp (-(z * Real.sinh s)) + Real.sinh s * Real.exp (-(z * Real.sinh s)) := by ring
        _ ≤ Real.exp (-((z/2) * Real.sinh s)) + (2 / z) * Real.exp (-((z/2) * Real.sinh s)) :=
            add_le_add h_a h_b
    have hc' := hc.const_mul z
    refine (hc'.congr ?_)
    filter_upwards with s; ring
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto'
    (f := fun s => -Real.exp (-(z * Real.sinh s)))
    (f' := fun s => z * Real.cosh s * Real.exp (-(z * Real.sinh s)))
    (a := 0) (m := 0)
    (fun x _ => hasDerivAt_exp_neg_z_sinh z x)
    hint
    (by simpa using (tendsto_exp_neg_z_sinh_zero hz).neg)
  rw [hftc]
  simp [Real.sinh_zero]

/-- For `z > 0`, `|z·∫₀^∞ sinh s·e^{−z sinh s} ds − 1| ≤ z`. -/
private theorem zA'_near_one (z : ℝ) (hz : 0 < z) :
    |z * (∫ s in Set.Ioi (0:ℝ), Real.sinh s * Real.exp (-(z * Real.sinh s))) - 1| ≤ z := by
  -- the three integrability facts
  have hsinh_int : MeasureTheory.IntegrableOn
      (fun s => Real.sinh s * Real.exp (-(z * Real.sinh s))) (Set.Ioi (0:ℝ)) :=
    integrableOn_sinh_exp_neg_sinh z hz
  -- `I_d` integrand: z·e^{−s}·e^{−z sinh s}, dominated by z·e^{−s}
  have hd_int : MeasureTheory.IntegrableOn
      (fun s => z * (Real.exp (-s) * Real.exp (-(z * Real.sinh s)))) (Set.Ioi (0:ℝ)) := by
    have hdom : MeasureTheory.IntegrableOn (fun s => z * Real.exp (-s)) (Set.Ioi (0:ℝ)) :=
      (integrableOn_exp_neg_Ioi 0).const_mul z
    have hmeas : MeasureTheory.AEStronglyMeasurable
        (fun s => z * (Real.exp (-s) * Real.exp (-(z * Real.sinh s))))
        (MeasureTheory.volume.restrict (Set.Ioi (0:ℝ))) := by
      apply Continuous.aestronglyMeasurable; fun_prop
    refine MeasureTheory.Integrable.mono' hdom hmeas ?_
    rw [MeasureTheory.ae_restrict_iff' measurableSet_Ioi]
    filter_upwards with s hs
    have hsnn : 0 ≤ Real.sinh s := Real.sinh_nonneg_iff.mpr (le_of_lt hs)
    have hep : 0 < Real.exp (-(z * Real.sinh s)) := Real.exp_pos _
    have hes : 0 < Real.exp (-s) := Real.exp_pos _
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hle1 : Real.exp (-(z * Real.sinh s)) ≤ 1 := by
      rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by nlinarith [hz.le, hsnn])
    nlinarith [hz.le, hes.le, mul_le_mul_of_nonneg_left hle1 (mul_nonneg hz.le hes.le)]
  -- the cosh-integral equals 1
  have hcosh_eq : (∫ s in Set.Ioi (0:ℝ), z * Real.cosh s * Real.exp (-(z * Real.sinh s))) = 1 :=
    integral_z_cosh_exp_neg_sinh z hz
  -- pointwise: z·cosh·e = z·sinh·e + z·e^{−s}·e
  have hpt : ∀ s, z * Real.cosh s * Real.exp (-(z * Real.sinh s))
      = z * (Real.sinh s * Real.exp (-(z * Real.sinh s)))
        + z * (Real.exp (-s) * Real.exp (-(z * Real.sinh s))) := by
    intro s
    have hcs : Real.cosh s = Real.sinh s + Real.exp (-s) := by
      have := Real.cosh_sub_sinh s; linarith
    rw [hcs]; ring
  -- split the cosh-integral via linearity
  have hsplit : (∫ s in Set.Ioi (0:ℝ), z * Real.cosh s * Real.exp (-(z * Real.sinh s)))
      = z * (∫ s in Set.Ioi (0:ℝ), Real.sinh s * Real.exp (-(z * Real.sinh s)))
        + (∫ s in Set.Ioi (0:ℝ), z * (Real.exp (-s) * Real.exp (-(z * Real.sinh s)))) := by
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi (fun s _ => hpt s)]
    rw [MeasureTheory.integral_add (hsinh_int.const_mul z) hd_int]
    rw [MeasureTheory.integral_const_mul]
  -- I_d := ∫ z·e^{−s}·e^{−z sinh} ∈ [0, z]
  set Id := ∫ s in Set.Ioi (0:ℝ), z * (Real.exp (-s) * Real.exp (-(z * Real.sinh s))) with hId
  have hId_nonneg : 0 ≤ Id := by
    rw [hId]
    apply MeasureTheory.setIntegral_nonneg measurableSet_Ioi
    intro s _; positivity
  have hId_le : Id ≤ z := by
    have hbound : Id ≤ ∫ s in Set.Ioi (0:ℝ), z * Real.exp (-s) := by
      rw [hId]
      apply MeasureTheory.setIntegral_mono_on hd_int ((integrableOn_exp_neg_Ioi 0).const_mul z)
        measurableSet_Ioi
      intro s hs
      have hsnn : 0 ≤ Real.sinh s := Real.sinh_nonneg_iff.mpr (le_of_lt hs)
      have hle1 : Real.exp (-(z * Real.sinh s)) ≤ 1 := by
        rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by nlinarith [hz.le, hsnn])
      have hes : 0 < Real.exp (-s) := Real.exp_pos _
      nlinarith [hz.le, hes.le, mul_le_mul_of_nonneg_left hle1 (mul_nonneg hz.le hes.le)]
    have hez : (∫ s in Set.Ioi (0:ℝ), z * Real.exp (-s)) = z := by
      rw [MeasureTheory.integral_const_mul, integral_exp_neg_Ioi_zero, mul_one]
    rw [hez] at hbound; exact hbound
  -- z·∫ sinh·e = 1 − I_d, so |z·∫ sinh·e − 1| = |−I_d| = I_d ≤ z
  have hkey : z * (∫ s in Set.Ioi (0:ℝ), Real.sinh s * Real.exp (-(z * Real.sinh s))) - 1
      = -Id := by
    rw [← hcosh_eq, hsplit]; ring
  rw [hkey, abs_neg, abs_of_nonneg hId_nonneg]
  exact hId_le

/-! ### Limits of the derivatives -/

/-- `Tendsto (fun z => z) (𝓝[>] 0) (𝓝 0)`. -/
private theorem tendsto_id_nhdsWithin_pos : Tendsto (fun z : ℝ => z) (𝓝[>] (0:ℝ)) (𝓝 0) :=
  tendsto_nhdsWithin_of_tendsto_nhds tendsto_id

/-- `z·A'(z) → −1` as `z → 0⁺`. -/
private theorem tendsto_z_besselA' : Tendsto (fun z => z * besselA' z) (𝓝[>] (0:ℝ)) (𝓝 (-1)) := by
  rw [← tendsto_sub_nhds_zero_iff]
  apply squeeze_zero_norm' (a := fun z => z) _ tendsto_id_nhdsWithin_pos
  filter_upwards [self_mem_nhdsWithin] with z (hz : (0:ℝ) < z)
  -- z·A' z - (-1) = -(z·∫ sinh·e − 1); bound by z (= ‖z‖ on Ioi 0)
  have heq : z * besselA' z - (-1)
      = -(z * (∫ s in Set.Ioi (0:ℝ), Real.sinh s * Real.exp (-(z * Real.sinh s))) - 1) := by
    rw [besselA']; ring
  rw [heq, norm_neg, Real.norm_eq_abs]
  exact zA'_near_one z hz

/-- `|B'(z)| ≤ π/2` for all `z` (integrand `sin θ·cos(z sin θ)` bounded by `1` on `[0, π/2]`). -/
private theorem abs_besselB'_le (z : ℝ) : |besselB' z| ≤ Real.pi / 2 := by
  have hpi : (0:ℝ) ≤ Real.pi := Real.pi_pos.le
  have hbound : ‖∫ θ in (0:ℝ)..(Real.pi/2), Real.sin θ * Real.cos (z * Real.sin θ)‖
      ≤ 1 * |Real.pi/2 - 0| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro θ _
    rw [Real.norm_eq_abs, abs_mul]
    have h1 : |Real.sin θ| ≤ 1 := Real.abs_sin_le_one θ
    have h2 : |Real.cos (z * Real.sin θ)| ≤ 1 := Real.abs_cos_le_one _
    nlinarith [abs_nonneg (Real.sin θ), abs_nonneg (Real.cos (z * Real.sin θ))]
  rw [Real.norm_eq_abs] at hbound
  rw [show |Real.pi/2 - 0| = Real.pi/2 from by rw [sub_zero, abs_of_nonneg (by positivity)],
    one_mul] at hbound
  rw [besselB']
  exact hbound

/-- `z·B'(z) → 0` as `z → 0⁺`. -/
private theorem tendsto_z_besselB' : Tendsto (fun z => z * besselB' z) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  apply squeeze_zero_norm' (a := fun z => z * (Real.pi / 2)) _
  · -- z·(π/2) → 0
    have : Tendsto (fun z : ℝ => z * (Real.pi / 2)) (𝓝[>] (0:ℝ)) (𝓝 (0 * (Real.pi / 2))) :=
      tendsto_id_nhdsWithin_pos.mul_const _
    simpa using this
  · filter_upwards [self_mem_nhdsWithin] with z (hz : (0:ℝ) < z)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hz]
    exact mul_le_mul_of_nonneg_left (abs_besselB'_le z) hz.le

/-- `z·Y₀'(z) → 2/π` as `z → 0⁺`. -/
theorem tendsto_z_besselY0' :
    Tendsto (fun z => z * besselY0' z) (𝓝[>] (0:ℝ)) (𝓝 (2 / Real.pi)) := by
  have hcomb : Tendsto (fun z => -(2 / Real.pi) * (z * besselA' z - z * besselB' z))
      (𝓝[>] (0:ℝ)) (𝓝 (-(2 / Real.pi) * ((-1) - 0))) :=
    ((tendsto_z_besselA'.sub tendsto_z_besselB').const_mul (-(2 / Real.pi)))
  have hval : -(2 / Real.pi) * ((-1 : ℝ) - 0) = 2 / Real.pi := by ring
  rw [hval] at hcomb
  refine hcomb.congr ?_
  intro z; rw [besselY0']; ring

/-- `J₀(z) → 1` as `z → 0⁺`. -/
private theorem tendsto_besselJ0_one : Tendsto besselJ0 (𝓝[>] (0:ℝ)) (𝓝 1) := by
  have : Tendsto besselJ0 (𝓝 (0:ℝ)) (𝓝 (besselJ0 0)) := continuous_besselJ0.tendsto 0
  rw [besselJ0_zero] at this
  exact this.mono_left nhdsWithin_le_nhds

/-! ### The limit of z·J₀′(z)·Y₀(z) -/

/-- For `z > 0`, `0 ≤ z·A(z) ≤ z + 1`, where `A z = ∫₀^∞ e^{−z sinh s} ds`. -/
private theorem z_besselA_le (z : ℝ) (hz : 0 < z) : z * besselA z ≤ z + 1 := by
  have hsplit : Set.Ioi (0:ℝ) = Set.Ioc (0:ℝ) 1 ∪ Set.Ioi (1:ℝ) := by
    rw [Set.Ioc_union_Ioi_eq_Ioi (le_refl _ |>.trans zero_le_one)]
  -- integrability pieces
  have hAint : MeasureTheory.IntegrableOn
      (fun s => Real.exp (-(z * Real.sinh s))) (Set.Ioi (0:ℝ)) := integrableOn_exp_neg_sinh z hz
  have hAint1 : MeasureTheory.IntegrableOn
      (fun s => Real.exp (-(z * Real.sinh s))) (Set.Ioc (0:ℝ) 1) :=
    hAint.mono_set (by rw [hsplit]; exact Set.subset_union_left)
  have hAint2 : MeasureTheory.IntegrableOn
      (fun s => Real.exp (-(z * Real.sinh s))) (Set.Ioi (1:ℝ)) :=
    hAint.mono_set (by rw [hsplit]; exact Set.subset_union_right)
  -- A z = ∫_{Ioc 0 1} + ∫_{Ioi 1}
  have hAeq : besselA z = (∫ s in Set.Ioc (0:ℝ) 1, Real.exp (-(z * Real.sinh s)))
      + (∫ s in Set.Ioi (1:ℝ), Real.exp (-(z * Real.sinh s))) := by
    rw [besselA, hsplit, MeasureTheory.setIntegral_union (Set.Ioc_disjoint_Ioi_same)
      measurableSet_Ioi hAint1 hAint2]
  -- bound on Ioc 0 1: ∫ ≤ 1
  have hb1 : (∫ s in Set.Ioc (0:ℝ) 1, Real.exp (-(z * Real.sinh s))) ≤ 1 := by
    have hle : (∫ s in Set.Ioc (0:ℝ) 1, Real.exp (-(z * Real.sinh s)))
        ≤ ∫ _ in Set.Ioc (0:ℝ) 1, (1:ℝ) := by
      apply MeasureTheory.setIntegral_mono_on hAint1
        (MeasureTheory.integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))
          measurableSet_Ioc
      intro s hs
      have hsnn : 0 ≤ Real.sinh s := Real.sinh_nonneg_iff.mpr (le_of_lt hs.1)
      rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by nlinarith [hz.le, hsnn])
    rw [MeasureTheory.setIntegral_const, Real.volume_real_Ioc] at hle
    simpa using hle
  -- bound on Ioi 1: ∫ ≤ e^{−z}/z
  have hb2 : (∫ s in Set.Ioi (1:ℝ), Real.exp (-(z * Real.sinh s)))
      ≤ Real.exp (-z) / z := by
    have hexpint : MeasureTheory.IntegrableOn (fun s => Real.exp (-z * s)) (Set.Ioi (1:ℝ)) :=
      integrableOn_exp_mul_Ioi (by linarith) 1
    have hle : (∫ s in Set.Ioi (1:ℝ), Real.exp (-(z * Real.sinh s)))
        ≤ ∫ s in Set.Ioi (1:ℝ), Real.exp (-z * s) := by
      apply MeasureTheory.setIntegral_mono_on hAint2 hexpint measurableSet_Ioi
      intro s hs
      have hs1 : (1:ℝ) ≤ s := le_of_lt hs
      have hss : s ≤ Real.sinh s := Real.self_le_sinh_iff.mpr (by linarith)
      apply Real.exp_le_exp.mpr
      nlinarith [hss, hz.le]
    have heval : (∫ s in Set.Ioi (1:ℝ), Real.exp (-z * s)) = Real.exp (-z) / z := by
      rw [integral_exp_mul_Ioi (by linarith) 1]
      rw [mul_one]; field_simp
    rw [heval] at hle; exact hle
  -- assemble
  have hexpnn : Real.exp (-z) ≤ 1 := by
    rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by linarith)
  rw [hAeq, mul_add]
  have h2 : z * (∫ s in Set.Ioi (1:ℝ), Real.exp (-(z * Real.sinh s))) ≤ 1 := by
    have hmul := mul_le_mul_of_nonneg_left hb2 hz.le
    have hzz : z * (Real.exp (-z) / z) = Real.exp (-z) := by field_simp
    rw [hzz] at hmul
    linarith [hmul, hexpnn]
  have h1 : z * (∫ s in Set.Ioc (0:ℝ) 1, Real.exp (-(z * Real.sinh s))) ≤ z :=
    by nlinarith [mul_le_mul_of_nonneg_left hb1 hz.le]
  linarith

/-- `0 ≤ A(z)` (integrand `e^{−z sinh s} > 0`). -/
private theorem besselA_nonneg (z : ℝ) : 0 ≤ besselA z := by
  rw [besselA]
  apply MeasureTheory.setIntegral_nonneg measurableSet_Ioi
  intro s _; positivity

/-- `|B(z)| ≤ π/2` for all `z` (integrand `sin(z sin θ)` bounded by `1` on `[0, π/2]`). -/
private theorem abs_besselB_le (z : ℝ) : |besselB z| ≤ Real.pi / 2 := by
  have hbound : ‖∫ θ in (0:ℝ)..(Real.pi/2), Real.sin (z * Real.sin θ)‖
      ≤ 1 * |Real.pi/2 - 0| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro θ _
    rw [Real.norm_eq_abs]; exact Real.abs_sin_le_one _
  rw [Real.norm_eq_abs] at hbound
  rw [show |Real.pi/2 - 0| = Real.pi/2 from by rw [sub_zero, abs_of_nonneg (by positivity)],
    one_mul] at hbound
  rw [besselB]; exact hbound

/-- For `z > 0`, `|z·Y₀(z)| ≤ (2/π)·(z + 1) + z`. -/
private theorem abs_z_besselY0_le (z : ℝ) (hz : 0 < z) :
    |z * besselY0 z| ≤ (2 / Real.pi) * (z + 1) + z := by
  have hpi : 0 < Real.pi := Real.pi_pos
  -- z·Y₀ z = −(2/π)·(z·A z − z·B z)
  have heq : z * besselY0 z = -(2 / Real.pi) * (z * besselA z - z * besselB z) := by
    rw [besselY0, mehlerSonineCosLimit_eq]; ring
  rw [heq, abs_mul]
  have h2pi : |(-(2 / Real.pi))| = 2 / Real.pi := by
    rw [abs_neg, abs_of_nonneg (by positivity)]
  rw [h2pi]
  -- |z·A z − z·B z| ≤ z·A z + z·|B z| ≤ (z+1) + z·(π/2)
  have hzA : z * besselA z ≤ z + 1 := z_besselA_le z hz
  have hzAnn : 0 ≤ z * besselA z := mul_nonneg hz.le (besselA_nonneg z)
  have hzB : |z * besselB z| ≤ z * (Real.pi / 2) := by
    rw [abs_mul, abs_of_pos hz]
    exact mul_le_mul_of_nonneg_left (abs_besselB_le z) hz.le
  have hsub : |z * besselA z - z * besselB z| ≤ (z + 1) + z * (Real.pi / 2) := by
    calc |z * besselA z - z * besselB z|
        ≤ |z * besselA z| + |z * besselB z| := abs_sub _ _
      _ = z * besselA z + |z * besselB z| := by rw [abs_of_nonneg hzAnn]
      _ ≤ (z + 1) + z * (Real.pi / 2) := add_le_add hzA hzB
  -- (2/π)·((z+1) + z·(π/2)) = (2/π)(z+1) + z
  calc (2 / Real.pi) * |z * besselA z - z * besselB z|
      ≤ (2 / Real.pi) * ((z + 1) + z * (Real.pi / 2)) :=
        mul_le_mul_of_nonneg_left hsub (by positivity)
    _ = (2 / Real.pi) * (z + 1) + z := by field_simp

/-- `besselJ0Deriv` is continuous (it is differentiable everywhere). -/
theorem continuous_besselJ0Deriv : Continuous besselJ0Deriv := by
  rw [continuous_iff_continuousAt]
  intro x
  exact (hasDerivAt_besselJ0Deriv x).continuousAt

/-- `z·J₀'(z)·Y₀(z) → 0` as `z → 0⁺`. -/
private theorem tendsto_z_besselJ0Deriv_besselY0 :
    Tendsto (fun z => z * besselJ0Deriv z * besselY0 z) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  -- bound: |z·J₀' z·Y₀ z| = |J₀' z|·|z·Y₀ z| ≤ |J₀' z|·((2/π)(z+1)+z) =: g z, and g z → 0.
  set g : ℝ → ℝ := fun z => |besselJ0Deriv z| * ((2 / Real.pi) * (z + 1) + z) with hg
  have hglim : Tendsto g (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have h1 : Tendsto (fun z => |besselJ0Deriv z|) (𝓝[>] (0:ℝ)) (𝓝 0) := by
      have hc : Tendsto (fun z => |besselJ0Deriv z|) (𝓝 (0:ℝ)) (𝓝 |besselJ0Deriv 0|) :=
        (continuous_besselJ0Deriv.abs).tendsto 0
      have hz0 : besselJ0Deriv 0 = 0 := by rw [besselJ0Deriv]; simp
      rw [hz0, abs_zero] at hc
      exact hc.mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun z : ℝ => (2 / Real.pi) * (z + 1) + z)
        (𝓝[>] (0:ℝ)) (𝓝 ((2 / Real.pi) * (0 + 1) + 0)) := by
      have hcont : Continuous (fun z : ℝ => (2 / Real.pi) * (z + 1) + z) := by fun_prop
      exact (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
    have := h1.mul h2
    simpa [hg] using this
  apply squeeze_zero_norm' (a := g) _ hglim
  filter_upwards [self_mem_nhdsWithin] with z (hz : (0:ℝ) < z)
  rw [Real.norm_eq_abs, hg]
  -- |z·J₀'·Y₀| = |J₀'|·|z·Y₀| ≤ |J₀'|·((2/π)(z+1)+z)
  have heq : z * besselJ0Deriv z * besselY0 z = besselJ0Deriv z * (z * besselY0 z) := by ring
  rw [heq, abs_mul]
  apply mul_le_mul_of_nonneg_left (abs_z_besselY0_le z hz) (abs_nonneg _)

/-! ### The Wronskian identity -/

/-- The scaled Wronskian tends to `2/π` as `z → 0⁺`. -/
private theorem tendsto_scaledWronskian :
    Tendsto scaledWronskian (𝓝[>] (0:ℝ)) (𝓝 (2 / Real.pi)) := by
  -- Wt z = J₀ z·(z·Y₀' z) − (z·J₀' z·Y₀ z)
  have hprod : Tendsto (fun z => besselJ0 z * (z * besselY0' z)) (𝓝[>] (0:ℝ))
      (𝓝 (1 * (2 / Real.pi))) := tendsto_besselJ0_one.mul tendsto_z_besselY0'
  have hcomb : Tendsto (fun z => besselJ0 z * (z * besselY0' z)
      - z * besselJ0Deriv z * besselY0 z) (𝓝[>] (0:ℝ)) (𝓝 (1 * (2 / Real.pi) - 0)) :=
    hprod.sub tendsto_z_besselJ0Deriv_besselY0
  have hval : 1 * (2 / Real.pi) - 0 = 2 / Real.pi := by ring
  rw [hval] at hcomb
  refine hcomb.congr ?_
  intro z; rw [scaledWronskian]; ring

/-- **`scaledWronskian` is constantly `2/π` on `Ioi 0`.** -/
private theorem scaledWronskian_eq (z : ℝ) (hz : 0 < z) : scaledWronskian z = 2 / Real.pi := by
  -- Wt is constant on Ioi 0 and tends to 2/π as z→0⁺, so equals 2/π everywhere.
  have hconst : Tendsto scaledWronskian (𝓝[>] (0:ℝ)) (𝓝 (scaledWronskian z)) := by
    -- Wt is eventually equal to the constant `scaledWronskian z` on `𝓝[>] 0`
    apply Tendsto.congr' _ tendsto_const_nhds
    filter_upwards [self_mem_nhdsWithin] with w (hw : (0:ℝ) < w)
    exact (scaledWronskian_const hz hw)
  exact tendsto_nhds_unique hconst tendsto_scaledWronskian

/-- For `z > 0`, the Wronskian `J₀(z)·Y₀′(z) − J₀′(z)·Y₀(z)` equals `2/(πz)`. -/
theorem besselJ0_besselY0_wronskian (z : ℝ) (hz : 0 < z) :
    besselJ0 z * besselY0' z - besselJ0Deriv z * besselY0 z = 2 / (Real.pi * z) := by
  have hzne : z ≠ 0 := ne_of_gt hz
  have hpine : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  have hW := scaledWronskian_eq z hz
  rw [scaledWronskian] at hW
  -- z·(J₀Y₀' − J₀'Y₀) = 2/π  ⟹  J₀Y₀' − J₀'Y₀ = 2/(πz)
  field_simp at hW ⊢
  linarith [hW]

/-- The Wronskian of `J₀` and `Y₀` is nonzero at a positive argument. -/
theorem besselY0_nontrivial :
    ∃ z : ℝ, 0 < z ∧ besselJ0 z * besselY0' z - besselJ0Deriv z * besselY0 z ≠ 0 := by
  refine ⟨1, one_pos, ?_⟩
  rw [besselJ0_besselY0_wronskian 1 one_pos, mul_one]
  positivity

end Bessel
