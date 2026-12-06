/-
Copyright (c) 2026 Louis P. Slothouber. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic), Codex (OpenAI)
-/
import Bessel.Y0K0

/-!
# A limit for the Voronoi divisor kernel

The kernel in Voronoi's summation formula for the divisor function d(n) is
4K₀(4π√x) − 2πY₀(4π√x).
See [Chorge and Dixit, equation (1.1)][divisor-kernel].

For positive j, l, and N, `tendsto_voronoi_kernel_integral` identifies one quarter
of this kernel at x = jlN as a limit of symmetric truncations in the logarithmic
coordinate t = log(u/√(lN/j)).

[divisor-kernel]: https://adixit.people.iitgn.ac.in/wp/wp-content/uploads/2024/10/cd1.pdf#page=2
-/

namespace Bessel

open scoped Nat Real Topology
open MeasureTheory intervalIntegral Filter

/-! ## Product-to-sum -/

/-- Product-to-sum for the two-sided exponential chirp. For all real `a t`,
    `cos(a e^t) · cos(a e^{-t}) = (cos(2a cosh t) + cos(2a sinh t))/2`. -/
private theorem cos_exp_mul_cos_exp_neg (a t : ℝ) :
    Real.cos (a * Real.exp t) * Real.cos (a * Real.exp (-t))
      = (Real.cos (2*a * Real.cosh t) + Real.cos (2*a * Real.sinh t)) / 2 := by
  have hsum : a * Real.exp t + a * Real.exp (-t) = 2*a * Real.cosh t := by
    rw [Real.cosh_eq]; ring
  have hdiff : a * Real.exp t - a * Real.exp (-t) = 2*a * Real.sinh t := by
    rw [Real.sinh_eq]; ring
  have hprod := Real.two_mul_cos_mul_cos (a * Real.exp t) (a * Real.exp (-t))
  rw [hsum, hdiff] at hprod
  linarith

/-! ## Integrals of even functions -/

/-- For an even continuous integrand, `∫_{-S}^S f = 2 ∫_0^S f`. -/
private theorem integral_symm_even (f : ℝ → ℝ) (hf : Continuous f) (heven : ∀ t, f (-t) = f t)
    (S : ℝ) : ∫ t in (-S)..S, f t = 2 * ∫ t in (0:ℝ)..S, f t := by
  -- Split at 0: ∫_{-S}^S = ∫_{-S}^0 + ∫_0^S
  have hsplit : (∫ t in (-S)..S, f t)
      = (∫ t in (-S)..(0:ℝ), f t) + ∫ t in (0:ℝ)..S, f t := by
    rw [intervalIntegral.integral_add_adjacent_intervals]
    · exact hf.intervalIntegrable _ _
    · exact hf.intervalIntegrable _ _
  -- ∫_{-S}^0 f = ∫_0^S f, via the substitution t ↦ -t and evenness.
  have hneg : (∫ t in (-S)..(0:ℝ), f t) = ∫ t in (0:ℝ)..S, f t := by
    have h1 : (∫ t in (0:ℝ)..S, f (-t)) = ∫ t in (-S)..(-(0:ℝ)), f t :=
      intervalIntegral.integral_comp_neg f
    -- LHS integrand f(-t) = f t
    have h2 : (∫ t in (0:ℝ)..S, f (-t)) = ∫ t in (0:ℝ)..S, f t := by
      apply intervalIntegral.integral_congr
      intro t _
      exact heven t
    rw [h2] at h1
    rw [neg_zero] at h1
    exact h1.symm
  rw [hsplit, hneg]; ring

/-! ## Two-sided integral limit -/

/-- For `z > 0`,
    `∫_{-S}^S cos((z/2)e^t) cos((z/2)e^{-t}) → K₀ z - (π/2) Y₀ z` as `S → ∞`. -/
theorem voronoi_atom_two_sided (z : ℝ) (hz : 0 < z) :
    Filter.Tendsto (fun S => ∫ t in (-S)..S,
        Real.cos (z/2 * Real.exp t) * Real.cos (z/2 * Real.exp (-t)))
      Filter.atTop (𝓝 (besselK0 z - Real.pi/2 * besselY0 z)) := by
  -- The integrand g t = (cos(z cosh t) + cos(z sinh t))/2 (using 2·(z/2)=z), even.
  set g : ℝ → ℝ := fun t => (Real.cos (z * Real.cosh t) + Real.cos (z * Real.sinh t)) / 2 with hg
  have hcont_g : Continuous g := by rw [hg]; fun_prop
  have heven_g : ∀ t, g (-t) = g t := by
    intro t; simp [hg, Real.cosh_neg, Real.sinh_neg]
  -- Pointwise: the chirp product equals g t by product-to-sum with a = z/2.
  have hpt : ∀ t, Real.cos (z/2 * Real.exp t) * Real.cos (z/2 * Real.exp (-t)) = g t := by
    intro t
    have hdouble : 2 * (z / 2) = z := by ring
    rw [cos_exp_mul_cos_exp_neg (z/2) t, hdouble, hg]
  -- Rewrite the two-sided integral using evenness.
  have hrw : ∀ S : ℝ, (∫ t in (-S)..S,
        Real.cos (z/2 * Real.exp t) * Real.cos (z/2 * Real.exp (-t)))
      = 2 * ∫ t in (0:ℝ)..S, g t := by
    intro S
    rw [show (∫ t in (-S)..S, Real.cos (z/2 * Real.exp t) * Real.cos (z/2 * Real.exp (-t)))
          = ∫ t in (-S)..S, g t from intervalIntegral.integral_congr (fun t _ => hpt t)]
    exact integral_symm_even g hcont_g heven_g S
  -- 2 * ∫_0^S g = ∫_0^S cos(z cosh) + ∫_0^S cos(z sinh).
  have hsplit : ∀ S : ℝ, 2 * (∫ t in (0:ℝ)..S, g t)
      = (∫ t in (0:ℝ)..S, Real.cos (z * Real.cosh t))
        + ∫ t in (0:ℝ)..S, Real.cos (z * Real.sinh t) := by
    intro S
    have hc1 : Continuous (fun t => Real.cos (z * Real.cosh t)) := by fun_prop
    have hc2 : Continuous (fun t => Real.cos (z * Real.sinh t)) := by fun_prop
    rw [hg]
    rw [intervalIntegral.integral_div]
    rw [intervalIntegral.integral_add (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _)]
    ring
  -- Combine the limits.
  have hlim : Filter.Tendsto
      (fun S => (∫ t in (0:ℝ)..S, Real.cos (z * Real.cosh t))
        + ∫ t in (0:ℝ)..S, Real.cos (z * Real.sinh t))
      Filter.atTop (𝓝 ((-(Real.pi/2) * besselY0 z) + besselK0 z)) :=
    (besselY0_mehlerSonine z hz).add (cos_sinh_eq_besselK0 z hz)
  -- Target limit value matches.
  have hval : (-(Real.pi/2) * besselY0 z) + besselK0 z
      = besselK0 z - Real.pi/2 * besselY0 z := by ring
  rw [hval] at hlim
  -- Glue everything: rewrite the function with hrw then hsplit.
  refine hlim.congr (fun S => ?_)
  rw [hrw S, hsplit S]

/-! ## The kernel identity -/

/-- Sqrt algebra: `j · √(lN/j) = √(jlN)` for positive `j l N`. -/
private theorem j_mul_sqrt (j l N : ℝ) (hj : 0 < j) (hl : 0 < l) (hN : 0 < N) :
    j * Real.sqrt (l*N/j) = Real.sqrt (j*l*N) := by
  have hjsqrt : j = Real.sqrt (j^2) := (Real.sqrt_sq hj.le).symm
  rw [hjsqrt, ← Real.sqrt_mul (by positivity)]
  congr 1
  rw [← hjsqrt]
  field_simp

/-- Sqrt algebra: `lN / √(lN/j) = √(jlN)` for positive `j l N`. -/
private theorem lN_div_sqrt (j l N : ℝ) (hj : 0 < j) (hl : 0 < l) (hN : 0 < N) :
    l * N / Real.sqrt (l*N/j) = Real.sqrt (j*l*N) := by
  have hpos : 0 < Real.sqrt (l*N/j) := Real.sqrt_pos.mpr (by positivity)
  rw [div_eq_iff (ne_of_gt hpos)]
  -- goal: l*N = √(jlN) * √(lN/j)
  rw [← Real.sqrt_mul (by positivity)]
  have hlN : l * N = Real.sqrt ((l*N)^2) := (Real.sqrt_sq (by positivity)).symm
  rw [hlN]
  congr 1
  rw [← hlN]
  field_simp

/-- For positive `j l N`, the integral of `cos(2πju)·cos(2πlN/u)/u` over
`[c·exp(−S), c·exp(S)]` tends to `K₀(z) − (π/2)·Y₀(z)` as `S → ∞`, where
`c = √(lN/j)` and `z = 4π√(jlN)`. -/
theorem tendsto_voronoi_kernel_integral (j l N : ℝ) (hj : 0 < j) (hl : 0 < l) (hN : 0 < N) :
    Filter.Tendsto (fun S => ∫ u in (Real.sqrt (l*N/j) * Real.exp (-S))..
        (Real.sqrt (l*N/j) * Real.exp S),
        (1/u) * (Real.cos (2*Real.pi*j*u) * Real.cos (2*Real.pi*l*N/u)))
      Filter.atTop
      (𝓝 (besselK0 (4*Real.pi*Real.sqrt (j*l*N))
          - Real.pi/2 * besselY0 (4*Real.pi*Real.sqrt (j*l*N)))) := by
  set c : ℝ := Real.sqrt (l*N/j) with hc
  have hcpos : 0 < c := Real.sqrt_pos.mpr (by positivity)
  set z : ℝ := 4*Real.pi*Real.sqrt (j*l*N) with hz
  have hzpos : 0 < z := by
    rw [hz]; positivity
  -- Abbreviate the chirp integrand.
  set F : ℝ → ℝ := fun u => (1/u) * (Real.cos (2*Real.pi*j*u) * Real.cos (2*Real.pi*l*N/u)) with hF
  -- phi t = c·e^t, with derivative phi1 t = c·e^t.
  set phi : ℝ → ℝ := fun t => c * Real.exp t with hphi
  set phi1 : ℝ → ℝ := fun t => c * Real.exp t with hphi1
  -- Change of variables: ∫_{phi(-S)}^{phi(S)} F u = ∫_{-S}^S phi1(t) • (F ∘ phi) t.
  have hcov : ∀ S : ℝ, (∫ u in phi (-S)..phi S, F u)
      = ∫ t in (-S)..S, phi1 t • (F ∘ phi) t := by
    intro S
    have hderiv : ∀ x ∈ Set.uIcc (-S) S, HasDerivAt phi (phi1 x) x := by
      intro x _
      rw [hphi, hphi1]
      exact (Real.hasDerivAt_exp x).const_mul c
    have hcont' : ContinuousOn phi1 (Set.uIcc (-S) S) := by
      rw [hphi1]; fun_prop
    -- F is continuous on phi '' uIcc (-S) S because that image avoids 0 (⊂ Ioi 0).
    have hcontF : ContinuousOn F (phi '' Set.uIcc (-S) S) := by
      apply ContinuousOn.mono (s := Set.Ioi (0:ℝ))
      · rw [hF]
        apply ContinuousOn.mul
        · apply ContinuousOn.div continuousOn_const continuousOn_id
          intro u hu; exact ne_of_gt hu
        · apply ContinuousOn.mul
          · fun_prop
          · apply Real.continuous_cos.comp_continuousOn
            apply ContinuousOn.div continuousOn_const continuousOn_id
            intro u hu; exact ne_of_gt hu
      · rintro u ⟨t, _, rfl⟩
        rw [hphi]; exact mul_pos hcpos (Real.exp_pos t)
    exact (intervalIntegral.integral_deriv_smul_comp' hderiv hcont' hcontF).symm
  -- After substitution the integrand equals cos((z/2)e^t)cos((z/2)e^{-t}).
  have hsubst : ∀ t : ℝ, phi1 t • (F ∘ phi) t
      = Real.cos (z/2 * Real.exp t) * Real.cos (z/2 * Real.exp (-t)) := by
    intro t
    have hcet : (0:ℝ) < c * Real.exp t := mul_pos hcpos (Real.exp_pos t)
    rw [hphi, hphi1, hF, Function.comp_apply, smul_eq_mul]
    -- (c e^t) * ((1/(c e^t)) * (cos(2πj·c e^t) * cos(2πlN/(c e^t)))) = the two cosines
    have hcancel : (c * Real.exp t) * ((1/(c * Real.exp t)) *
        (Real.cos (2*Real.pi*j*(c * Real.exp t)) * Real.cos (2*Real.pi*l*N/(c * Real.exp t))))
        = Real.cos (2*Real.pi*j*(c * Real.exp t)) * Real.cos (2*Real.pi*l*N/(c * Real.exp t)) := by
      field_simp
    rw [hcancel]
    -- Now identify the arguments.
    -- 2πj·c·e^t = (z/2)·e^t   since 2πj·c = z/2 = 2π√(jlN).
    have harg1 : 2*Real.pi*j*(c * Real.exp t) = z/2 * Real.exp t := by
      have : 2*Real.pi*j*c = z/2 := by
        rw [hc, hz]
        rw [show 2*Real.pi*j*Real.sqrt (l*N/j) = 2*Real.pi*(j*Real.sqrt (l*N/j)) by ring]
        rw [j_mul_sqrt j l N hj hl hN]; ring
      calc 2*Real.pi*j*(c * Real.exp t) = (2*Real.pi*j*c) * Real.exp t := by ring
        _ = z/2 * Real.exp t := by rw [this]
    -- 2πlN/(c·e^t) = (z/2)·e^{-t}  since 2π·lN/c = z/2  and 1/e^t = e^{-t}.
    have harg2 : 2*Real.pi*l*N/(c * Real.exp t) = z/2 * Real.exp (-t) := by
      have hzc : z/2 * c = 2*Real.pi*l*N := by
        have hdiv : l * N / c = Real.sqrt (j * l * N) := by
          rw [hc]
          exact lN_div_sqrt j l N hj hl hN
        have hmul := (div_eq_iff (ne_of_gt hcpos)).mp hdiv
        rw [hz]
        linear_combination -2 * Real.pi * hmul
      rw [Real.exp_neg, div_eq_iff (ne_of_gt hcet)]
      have hcet' : (Real.exp t) ≠ 0 := ne_of_gt (Real.exp_pos t)
      field_simp
      linear_combination -2 * hzc
    rw [harg1, harg2]
  -- phi(-S) = c·e^{-S}, phi(S) = c·e^S — definitionally already matching.
  -- Glue: the integrand chain.
  have hchain : ∀ S : ℝ,
      (∫ u in (c * Real.exp (-S))..(c * Real.exp S), F u)
        = ∫ t in (-S)..S, Real.cos (z/2 * Real.exp t) * Real.cos (z/2 * Real.exp (-t)) := by
    intro S
    rw [show (∫ u in (c * Real.exp (-S))..(c * Real.exp S), F u)
          = ∫ u in phi (-S)..phi S, F u from by rw [hphi]]
    rw [hcov S]
    exact intervalIntegral.integral_congr (fun t _ => hsubst t)
  have hgoaleq : (fun S => ∫ u in (Real.sqrt (l*N/j) * Real.exp (-S))..
        (Real.sqrt (l*N/j) * Real.exp S),
        (1/u) * (Real.cos (2*Real.pi*j*u) * Real.cos (2*Real.pi*l*N/u)))
      = fun S => ∫ t in (-S)..S, Real.cos (z/2 * Real.exp t) * Real.cos (z/2 * Real.exp (-t)) := by
    funext S
    rw [← hc, ← hF]
    exact hchain S
  rw [hgoaleq]
  -- Apply the two-sided limit.
  exact voronoi_atom_two_sided z hzpos

end Bessel
