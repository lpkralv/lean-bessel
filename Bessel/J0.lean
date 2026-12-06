/-
Copyright (c) 2026 Louis P. Slothouber. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic), Codex (OpenAI)
-/
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# The order-zero Bessel function of the first kind

The real power series for J₀ converges at every real argument. It defines an even function
with J₀(0) = 1 and J₀′(0) = 0. The auxiliary series in x² gives explicit derivatives and
the equation x·J₀″(x) + J₀′(x) + x·J₀(x) = 0.
-/

namespace Bessel

open scoped Nat

/-- Coefficient of the auxiliary entire series:
    `c k = (-1)^k / (4^k · (k!)²)`, so that `J₀(x) = Σ c k · (x²)^k`. -/
noncomputable def c (k : ℕ) : ℝ := (-1 : ℝ) ^ k / (4 ^ k * (k.factorial : ℝ) ^ 2)

/-- The auxiliary entire function `f(y) = Σ_k c k · y^k`. Then `J₀(x) = f(x²)`. -/
noncomputable def besselJ0Aux (y : ℝ) : ℝ := ∑' k : ℕ, c k * y ^ k

/-- The Bessel function of the first kind of order zero: `J₀(x) = f(x²)`. -/
noncomputable def besselJ0 (x : ℝ) : ℝ := besselJ0Aux (x ^ 2)

/-! ## Summability -/

/-- For every real `y` and natural `k`, `|c k · y^k| ≤ (|y|/4)^k / k!`. -/
private theorem abs_term_le (y : ℝ) (k : ℕ) :
    |c k * y ^ k| ≤ (|y| / 4) ^ k / (k.factorial : ℝ) := by
  have hfac1 : (1 : ℝ) ≤ (k.factorial : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hfacpos : (0 : ℝ) < (k.factorial : ℝ) := by positivity
  rw [c]
  rw [abs_mul, abs_div]
  have h1 : |((-1 : ℝ) ^ k)| = 1 := by
    rw [abs_pow, abs_neg, abs_one, one_pow]
  rw [h1]
  have h2 : |(4 : ℝ) ^ k * (k.factorial : ℝ) ^ 2|
      = 4 ^ k * (k.factorial : ℝ) ^ 2 := by
    rw [abs_of_pos]; positivity
  rw [h2, abs_pow]
  -- LHS = |y|^k / (4^k · (k!)²);  RHS = (|y|/4)^k / k! = |y|^k / (4^k · k!)
  rw [div_pow, div_div]
  -- goal: 1 / (4^k * (k!)²) * |y|^k ≤ |y|^k / (4^k * k!)
  rw [div_mul_eq_mul_div, one_mul]
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  -- 4^k * k! ≤ 4^k * (k!)²
  have hmono : (k.factorial : ℝ) ≤ (k.factorial : ℝ) ^ 2 := by
    nlinarith [hfac1, hfacpos]
  nlinarith [hmono, (by positivity : (0:ℝ) ≤ (4:ℝ) ^ k)]

/-- The auxiliary series is absolutely summable for every real `y`. -/
theorem besselJ0Aux_summable (y : ℝ) : Summable (fun k => c k * y ^ k) := by
  apply Summable.of_abs
  apply Summable.of_nonneg_of_le (fun k => abs_nonneg _) (abs_term_le y)
  exact Real.summable_pow_div_factorial (|y| / 4)

/-! ## Value at zero and evenness -/

/-- `J₀(0) = 1`. -/
theorem besselJ0_zero : besselJ0 0 = 1 := by
  rw [besselJ0, besselJ0Aux]
  rw [show (0 : ℝ) ^ 2 = 0 by ring]
  rw [tsum_eq_single 0]
  · simp [c]
  · intro k hk
    rw [zero_pow hk, mul_zero]

/-- `J₀` is even, so `J₀(-x) = J₀(x)`. -/
theorem besselJ0_even (x : ℝ) : besselJ0 (-x) = besselJ0 x := by
  rw [besselJ0, besselJ0, neg_pow, neg_one_sq, one_mul]

/-! ## Initial coefficients and the recurrence -/

/-- The `k = 1` coefficient is `-1/4`. -/
theorem besselJ0Aux_coeff_one : c 1 = -1 / 4 := by
  rw [c]; norm_num

/-- The `k = 0` coefficient is `1`. -/
theorem besselJ0Aux_coeff_zero : c 0 = 1 := by
  rw [c]; norm_num

/-- The coefficients satisfy `4·(k+1)²·c(k+1) = -c(k)`. -/
theorem besselJ0_coeff_recurrence (k : ℕ) :
    4 * ((k : ℝ) + 1) ^ 2 * c (k + 1) = - c k := by
  rw [c, c]
  have hk1 : ((k + 1).factorial : ℝ) = ((k : ℝ) + 1) * (k.factorial : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hfacpos : (0 : ℝ) < (k.factorial : ℝ) := by positivity
  have h4pos : (0 : ℝ) < (4 : ℝ) ^ k := by positivity
  rw [hk1, pow_succ, pow_succ]
  field_simp
  ring

/-! ## Differentiability and the defining ODE

We show `besselJ0Aux` is differentiable everywhere with the term-by-term derivative,
using `hasDerivAt_tsum_of_isPreconnected` over an open ball of any radius `R`.
The key analytic input is summability of the bound on the derivative terms. -/

open scoped Topology
open Metric Filter

/-- For `R ≥ 0`, the derivative bounds `|c k| · k · R^(k-1)` are summable. -/
private theorem summable_deriv_bound (R : ℝ) (hR : 0 ≤ R) :
    Summable (fun k : ℕ => |c k| * (k : ℝ) * R ^ (k - 1)) := by
  rw [← summable_nat_add_iff 1]
  simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
  -- term at n: |c (n+1)| * (n+1) * R^n
  have key : ∀ n : ℕ, |c (n + 1)| * ((n : ℝ) + 1) * R ^ n
      ≤ (1 / 4) * ((R / 4) ^ n / (n.factorial : ℝ)) := by
    intro n
    have hcabs : |c (n + 1)| = 1 / (4 ^ (n + 1) * ((n + 1).factorial : ℝ) ^ 2) := by
      rw [c, abs_div, abs_pow, abs_neg, abs_one, one_pow]
      congr 1
      rw [abs_of_pos]; positivity
    rw [hcabs]
    have hfac1 : (1 : ℝ) ≤ (n.factorial : ℝ) := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hfacpos : (0 : ℝ) < (n.factorial : ℝ) := by positivity
    have hsucc : ((n + 1).factorial : ℝ) = ((n : ℝ) + 1) * (n.factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    rw [hsucc]
    have hRn : (0 : ℝ) ≤ R ^ n := by positivity
    have h4n : (0 : ℝ) < (4 : ℝ) ^ n := by positivity
    have hRdiv : (R / 4) ^ n = R ^ n / (4 : ℝ) ^ n := by rw [div_pow]
    rw [hRdiv]
    -- LHS = 1/(4^{n+1}((n+1)n!)²) * (n+1) * R^n,  RHS = 1/4 * (R^n/4^n / n!)
    -- both sides nonneg with positive denominators; clear via div_le_div_iff₀.
    rw [show (1 : ℝ) / (4 ^ (n + 1) * ((n + 1 : ℝ) * (n.factorial : ℝ)) ^ 2) * ((n : ℝ) + 1) * R ^ n
          = (((n : ℝ) + 1) * R ^ n) / (4 ^ (n + 1) * ((n + 1 : ℝ) * (n.factorial : ℝ)) ^ 2) by ring]
    rw [show (1 : ℝ) / 4 * (R ^ n / (4 : ℝ) ^ n / (n.factorial : ℝ))
          = R ^ n / (4 * (4 : ℝ) ^ n * (n.factorial : ℝ)) by ring]
    rw [div_le_div_iff₀ (by positivity) (by positivity), pow_succ]
    -- with m = (n+1)·n!, need (n+1)·R^n·(4·4^n·n!) ≤ R^n·(4·4^n·m²); use m ≤ m² and 1 ≤ n+1.
    set m : ℝ := ((n : ℝ) + 1) * (n.factorial : ℝ) with hm
    have hm1 : (1 : ℝ) ≤ m := by rw [hm]; nlinarith [hfac1]
    have hmsq : m ≤ m ^ 2 := by nlinarith [hm1]
    have hcommon : (0 : ℝ) ≤ R ^ n * (4 * (4 : ℝ) ^ n) := by positivity
    -- (n+1)·R^n·(4·4^n·n!) = R^n·(4·4^n)·m ≤ R^n·(4·4^n)·m² = R^n·(4·4^n·m²)
    nlinarith [mul_le_mul_of_nonneg_left hmsq hcommon, hRn, h4n.le, hfacpos]
  apply Summable.of_nonneg_of_le (fun n => by positivity) key
  apply Summable.mul_left
  exact Real.summable_pow_div_factorial (R / 4)

/-- Each term `y ↦ c k · y^k` has derivative `c k · (k · y^(k-1))`. -/
private theorem hasDerivAt_term (k : ℕ) (y : ℝ) :
    HasDerivAt (fun y => c k * y ^ k) (c k * ((k : ℝ) * y ^ (k - 1))) y :=
  (hasDerivAt_pow k y).const_mul (c k)

/-- For every real `y`, the derivative of `besselJ0Aux` is `Σ_k c k · k · y^(k-1)`. -/
private theorem hasDerivAt_besselJ0Aux (y : ℝ) :
    HasDerivAt besselJ0Aux (∑' k : ℕ, c k * ((k : ℝ) * y ^ (k - 1))) y := by
  set R : ℝ := |y| + 1 with hRdef
  have hRpos : 0 < R := by positivity
  have hy_mem : y ∈ Metric.ball (0 : ℝ) R := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero]; rw [hRdef]; linarith [abs_nonneg y]
  have hbound : Summable (fun k : ℕ => |c k| * (k : ℝ) * R ^ (k - 1)) :=
    summable_deriv_bound R hRpos.le
  refine hasDerivAt_tsum_of_isPreconnected
    (g := fun k z => c k * z ^ k)
    (g' := fun k z => c k * ((k : ℝ) * z ^ (k - 1)))
    hbound Metric.isOpen_ball ?_
    (fun k z _ => hasDerivAt_term k z) ?_ hy_mem ?_ hy_mem
  · exact (convex_ball (0 : ℝ) R).isPreconnected
  · -- bound: ‖c k · (k · z^(k-1))‖ ≤ |c k| · k · R^(k-1) for z in the ball
    intro k z hz
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hz
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    rw [show |((k : ℝ))| = (k : ℝ) from abs_of_nonneg (by positivity)]
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg z) (le_of_lt hz) (k - 1)
  · -- summability at the base point y
    exact besselJ0Aux_summable y

/-- The first derivative series coefficient is `d k = (k+1) · c (k+1)`. -/
noncomputable def d (k : ℕ) : ℝ := ((k : ℝ) + 1) * c (k + 1)

/-- The first-derivative auxiliary function `f'(y) = Σ_k d k · y^k`. -/
noncomputable def besselJ0Aux' (y : ℝ) : ℝ := ∑' k : ℕ, d k * y ^ k

/-- The reindexed derivative series is summable for every `y`. -/
private theorem besselJ0Aux'_summable (y : ℝ) : Summable (fun k => d k * y ^ k) := by
  apply Summable.of_abs
  have hbound : Summable (fun k : ℕ => ((k : ℝ) + 1) * |c (k + 1)| * |y| ^ k) := by
    have h := summable_deriv_bound (|y|) (abs_nonneg y)
    rw [← summable_nat_add_iff 1] at h
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] at h
    -- h : Summable fun n => |c (n+1)| * (n+1) * |y|^n
    convert h using 2 with k
    ring
  refine Summable.of_nonneg_of_le (fun k => abs_nonneg _) (fun k => ?_) hbound
  rw [d, abs_mul, abs_mul, abs_pow]
  rw [show |((k : ℝ) + 1)| = (k : ℝ) + 1 from abs_of_nonneg (by positivity)]

/-- The termwise derivative sum of `besselJ0Aux` equals the reindexed series `besselJ0Aux'`. -/
private theorem deriv_tsum_eq (y : ℝ) :
    (∑' k : ℕ, c k * ((k : ℝ) * y ^ (k - 1))) = besselJ0Aux' y := by
  rw [besselJ0Aux']
  have hsum : Summable (fun k : ℕ => c k * ((k : ℝ) * y ^ (k - 1))) := by
    apply Summable.of_abs
    refine Summable.of_nonneg_of_le (fun k => abs_nonneg _) (fun k => ?_)
      (summable_deriv_bound (|y| + 1) (by positivity))
    rw [abs_mul, abs_mul, abs_pow]
    rw [show |((k : ℝ))| = (k : ℝ) from abs_of_nonneg (by positivity), mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact pow_le_pow_left₀ (abs_nonneg y) (by linarith) (k - 1)
  rw [hsum.tsum_eq_zero_add]
  simp only [Nat.cast_zero, zero_mul, mul_zero, zero_add]
  apply tsum_congr
  intro k
  rw [d]
  push_cast
  ring

/-- **Clean first derivative:** `HasDerivAt besselJ0Aux (besselJ0Aux' y) y` for every `y`. -/
private theorem hasDerivAt_besselJ0Aux' (y : ℝ) :
    HasDerivAt besselJ0Aux (besselJ0Aux' y) y := by
  have h := hasDerivAt_besselJ0Aux y
  rwa [deriv_tsum_eq y] at h

/-! ### Generic term-by-term differentiation of an entire power series

To differentiate `besselJ0Aux'` (and hence get the second derivative of `besselJ0Aux`) we abstract
the argument: any coefficient sequence `a` whose derivative-bound `Σ |a k|·k·R^(k-1)` is summable
for every `R` defines an everywhere-differentiable sum with the term-by-term derivative. -/

/-- If for every radius the derivative bound of `a` is summable and `Σ a k y^k` is summable,
    then `y ↦ Σ a k y^k` has derivative `Σ a k · k · y^(k-1)`. -/
private theorem hasDerivAt_powerSeries (a : ℕ → ℝ)
    (hbound : ∀ R : ℝ, 0 ≤ R → Summable (fun k : ℕ => |a k| * (k : ℝ) * R ^ (k - 1)))
    (hsum : ∀ y : ℝ, Summable (fun k : ℕ => a k * y ^ k)) (y : ℝ) :
    HasDerivAt (fun y => ∑' k : ℕ, a k * y ^ k)
      (∑' k : ℕ, a k * ((k : ℝ) * y ^ (k - 1))) y := by
  set R : ℝ := |y| + 1 with hRdef
  have hRpos : 0 < R := by positivity
  have hy_mem : y ∈ Metric.ball (0 : ℝ) R := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero]; rw [hRdef]; linarith [abs_nonneg y]
  refine hasDerivAt_tsum_of_isPreconnected
    (g := fun k z => a k * z ^ k)
    (g' := fun k z => a k * ((k : ℝ) * z ^ (k - 1)))
    (hbound R hRpos.le) Metric.isOpen_ball ?_
    (fun k z _ => (hasDerivAt_pow k z).const_mul (a k)) ?_ hy_mem ?_ hy_mem
  · exact (convex_ball (0 : ℝ) R).isPreconnected
  · intro k z hz
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hz
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    rw [show |((k : ℝ))| = (k : ℝ) from abs_of_nonneg (by positivity), mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg z) (le_of_lt hz) (k - 1)
  · exact hsum y

/-- For `R ≥ 0`, the derivative bounds `|d k| · k · R^(k-1)` are summable. -/
private theorem summable_deriv_bound_d (R : ℝ) (hR : 0 ≤ R) :
    Summable (fun k : ℕ => |d k| * (k : ℝ) * R ^ (k - 1)) := by
  -- |d k|·k·R^{k-1} = (k+1)·|c(k+1)|·k·R^{k-1}.  Compare to 2nd-derivative factorial bound.
  rw [← summable_nat_add_iff 1]
  simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
  -- term at n: |d (n+1)| * (n+1) * R^n = (n+2)·|c(n+2)|·(n+1)·R^n
  have key : ∀ n : ℕ, |d (n + 1)| * ((n : ℝ) + 1) * R ^ n
      ≤ (1 / 16) * ((R / 4) ^ n / (n.factorial : ℝ)) := by
    intro n
    have hcabs : |c (n + 2)| = 1 / (4 ^ (n + 2) * ((n + 2).factorial : ℝ) ^ 2) := by
      rw [c, abs_div, abs_pow, abs_neg, abs_one, one_pow]
      congr 1; rw [abs_of_pos]; positivity
    have hdabs : |d (n + 1)| = ((n : ℝ) + 2) * |c (n + 2)| := by
      rw [d, abs_mul]
      congr 2
      rw [abs_of_nonneg (by positivity)]; push_cast; ring
    rw [hdabs, hcabs]
    have hfac1 : (1 : ℝ) ≤ (n.factorial : ℝ) := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hfacpos : (0 : ℝ) < (n.factorial : ℝ) := by positivity
    have hsucc2 : ((n + 2).factorial : ℝ)
        = ((n : ℝ) + 2) * ((n : ℝ) + 1) * (n.factorial : ℝ) := by
      rw [show n + 2 = (n + 1) + 1 from rfl, Nat.factorial_succ, Nat.factorial_succ]
      push_cast; ring
    rw [hsucc2]
    have hRn : (0 : ℝ) ≤ R ^ n := by positivity
    have h4n : (0 : ℝ) < (4 : ℝ) ^ n := by positivity
    rw [show (R / 4) ^ n = R ^ n / (4 : ℝ) ^ n from by rw [div_pow]]
    -- both sides are nonneg fractions; clear denominators.
    rw [show ((n : ℝ) + 2) * (1 / (4 ^ (n + 2) * (((n : ℝ) + 2) * ((n : ℝ) + 1)
            * (n.factorial : ℝ)) ^ 2)) * ((n : ℝ) + 1) * R ^ n
          = (((n : ℝ) + 2) * ((n : ℝ) + 1) * R ^ n)
            / (4 ^ (n + 2) * (((n : ℝ) + 2) * ((n : ℝ) + 1) * (n.factorial : ℝ)) ^ 2) by ring]
    rw [show (1 : ℝ) / 16 * (R ^ n / (4 : ℝ) ^ n / (n.factorial : ℝ))
          = R ^ n / (16 * (4 : ℝ) ^ n * (n.factorial : ℝ)) by ring]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    -- with m = (n+2)(n+1)n!: use m ≤ m² and 16·4^n = 4^{n+2}.
    set m : ℝ := ((n : ℝ) + 2) * ((n : ℝ) + 1) * (n.factorial : ℝ) with hm
    have hncast : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hm1 : (1 : ℝ) ≤ m := by
      rw [hm]
      have h1 : (1 : ℝ) ≤ (n : ℝ) + 2 := by linarith
      have h2 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith
      calc (1 : ℝ) = 1 * 1 * 1 := by ring
        _ ≤ ((n : ℝ) + 2) * ((n : ℝ) + 1) * (n.factorial : ℝ) := by
            gcongr
    have hmsq : m ≤ m ^ 2 := by nlinarith [hm1]
    have h4eq : (4 : ℝ) ^ (n + 2) = 16 * (4 : ℝ) ^ n := by rw [pow_add]; ring
    rw [h4eq]
    have hcommon : (0 : ℝ) ≤ R ^ n * (16 * (4 : ℝ) ^ n) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hmsq hcommon, hRn, h4n.le, hfacpos]
  apply Summable.of_nonneg_of_le (fun n => by positivity) key
  apply Summable.mul_left
  exact Real.summable_pow_div_factorial (R / 4)

/-- Second-derivative coefficient (clean powers): `e k = (k+1) · d (k+1) = (k+1)(k+2) · c (k+2)`. -/
noncomputable def e (k : ℕ) : ℝ := ((k : ℝ) + 1) * d (k + 1)

/-- The second-derivative auxiliary function `f''(y) = Σ_k e k · y^k`. -/
noncomputable def besselJ0Aux'' (y : ℝ) : ℝ := ∑' k : ℕ, e k * y ^ k

/-- The reindexed second-derivative series is summable for every `y`. -/
private theorem besselJ0Aux''_summable (y : ℝ) : Summable (fun k => e k * y ^ k) := by
  apply Summable.of_abs
  have hbound : Summable (fun k : ℕ => ((k : ℝ) + 1) * |d (k + 1)| * |y| ^ k) := by
    have h := summable_deriv_bound_d (|y|) (abs_nonneg y)
    rw [← summable_nat_add_iff 1] at h
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] at h
    convert h using 2 with k
    ring
  refine Summable.of_nonneg_of_le (fun k => abs_nonneg _) (fun k => ?_) hbound
  rw [e, abs_mul, abs_mul, abs_pow]
  rw [show |((k : ℝ) + 1)| = (k : ℝ) + 1 from abs_of_nonneg (by positivity)]

/-- The termwise derivative sum of `besselJ0Aux'` equals the reindexed series `besselJ0Aux''`. -/
private theorem deriv_tsum_eq' (y : ℝ) :
    (∑' k : ℕ, d k * ((k : ℝ) * y ^ (k - 1))) = besselJ0Aux'' y := by
  rw [besselJ0Aux'']
  have hsum : Summable (fun k : ℕ => d k * ((k : ℝ) * y ^ (k - 1))) := by
    apply Summable.of_abs
    refine Summable.of_nonneg_of_le (fun k => abs_nonneg _) (fun k => ?_)
      (summable_deriv_bound_d (|y| + 1) (by positivity))
    rw [abs_mul, abs_mul, abs_pow]
    rw [show |((k : ℝ))| = (k : ℝ) from abs_of_nonneg (by positivity), mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact pow_le_pow_left₀ (abs_nonneg y) (by linarith) (k - 1)
  rw [hsum.tsum_eq_zero_add]
  simp only [Nat.cast_zero, zero_mul, mul_zero, zero_add]
  apply tsum_congr
  intro k
  rw [e]
  push_cast
  ring

/-- **Clean second derivative of `besselJ0Aux`:**
    `HasDerivAt besselJ0Aux' (besselJ0Aux'' y) y`. -/
private theorem hasDerivAt_besselJ0Aux'' (y : ℝ) :
    HasDerivAt besselJ0Aux' (besselJ0Aux'' y) y := by
  have h := hasDerivAt_powerSeries d summable_deriv_bound_d besselJ0Aux'_summable y
  rwa [deriv_tsum_eq' y] at h

/-! ## The defining ODE -/

/-- The `k = 0` head coefficient vanishes: `4·d 0 + c 0 = 0` (equivalently `4 c 1 + c 0 = 0`). -/
private theorem ode_head_zero : 4 * d 0 + c 0 = 0 := by
  simp only [d]
  have h := besselJ0_coeff_recurrence 0
  simp only [Nat.cast_zero, zero_add, one_pow, mul_one] at h ⊢
  linarith [h]

/-- The aligned tail coefficient vanishes: `(4·d (k+1) + c (k+1)) + 4·e k = 0` for all `k`.
    This is the recurrence `4·(k+2)²·c(k+2) = -c(k+1)` repackaged. -/
private theorem ode_tail_zero (k : ℕ) :
    (4 * d (k + 1) + c (k + 1)) + 4 * e k = 0 := by
  simp only [e, d]
  -- 4·(k+2)·c(k+2) + c(k+1) + 4·(k+1)·(k+2)·c(k+2) = 4·(k+2)²·c(k+2) + c(k+1)
  have h := besselJ0_coeff_recurrence (k + 1)
  push_cast at h ⊢
  nlinarith [h]

/-- The auxiliary function `f = besselJ0Aux` satisfies `4·f'(y) + 4y·f''(y) + f(y) = 0`. -/
private theorem besselJ0Aux_ode (y : ℝ) :
    4 * besselJ0Aux' y + 4 * y * besselJ0Aux'' y + besselJ0Aux y = 0 := by
  rw [besselJ0Aux', besselJ0Aux'', besselJ0Aux]
  have hs_d : Summable (fun k : ℕ => d k * y ^ k) := besselJ0Aux'_summable y
  have hs_e : Summable (fun k : ℕ => e k * y ^ k) := besselJ0Aux''_summable y
  have hs_c : Summable (fun k : ℕ => c k * y ^ k) := besselJ0Aux_summable y
  -- Pull scalars inside: 4·∑ d_k y^k = ∑ 4 d_k y^k, 4y·∑ e_k y^k = ∑ 4 e_k y^{k+1}.
  rw [← hs_d.tsum_mul_left 4, ← hs_e.tsum_mul_left (4 * y)]
  -- Reassociate so the `4f'` and `f` series are adjacent: (A + B) + C → (A + C) + B.
  rw [add_right_comm]
  -- Combine the `4f'` and `f` series (both indexed plainly) into one summable series.
  have hs_dc : Summable (fun k : ℕ => 4 * (d k * y ^ k) + c k * y ^ k) :=
    (hs_d.mul_left 4).add hs_c
  rw [← Summable.tsum_add (hs_d.mul_left 4) hs_c]
  -- Now LHS = ∑ (4 d_k + c_k) y^k  +  ∑ 4 e_k y^{k+1}.  Peel the head off the first sum.
  rw [hs_dc.tsum_eq_zero_add]
  -- head term: 4·(d 0 · y^0) + c 0 · y^0 = (4 d 0 + c 0)·1 = 0
  have hhead : 4 * (d 0 * y ^ 0) + c 0 * y ^ 0 = 0 := by
    simp only [pow_zero, mul_one]; linarith [ode_head_zero]
  rw [hhead, zero_add]
  -- second sum: ∑ (4*y)·(e_k·y^k) = ∑ 4 e_k y^{k+1}.  rewrite each term.
  have hrw2 : (fun k : ℕ => 4 * y * (e k * y ^ k))
      = (fun k : ℕ => 4 * e k * y ^ (k + 1)) := by
    funext k; rw [pow_succ]; ring
  rw [hrw2]
  -- Now combine: ∑_k (4 d_{k+1}+c_{k+1}) y^{k+1}  +  ∑_k 4 e_k y^{k+1} = 0.
  have hs_tail : Summable
      (fun k : ℕ => 4 * (d (k + 1) * y ^ (k + 1)) + c (k + 1) * y ^ (k + 1)) := by
    have h := hs_dc
    rw [← summable_nat_add_iff 1] at h
    convert h using 2
  have hs_e1 : Summable (fun k : ℕ => 4 * e k * y ^ (k + 1)) := by
    have h : Summable (fun k : ℕ => 4 * (e k * y ^ k)) := hs_e.mul_left 4
    have h2 := h.mul_right y
    convert h2 using 2 with k
    rw [pow_succ]; ring
  rw [← Summable.tsum_add hs_tail hs_e1]
  -- each term is 0 by the tail recurrence, so the whole sum is the zero sum.
  rw [show (fun k : ℕ => 4 * (d (k + 1) * y ^ (k + 1)) + c (k + 1) * y ^ (k + 1)
        + 4 * e k * y ^ (k + 1)) = (fun _ : ℕ => (0 : ℝ)) from ?_]
  · exact tsum_zero
  · funext k
    have htail := ode_tail_zero k
    have hfac : 4 * (d (k + 1) * y ^ (k + 1)) + c (k + 1) * y ^ (k + 1) + 4 * e k * y ^ (k + 1)
        = ((4 * d (k + 1) + c (k + 1)) + 4 * e k) * y ^ (k + 1) := by ring
    rw [hfac, htail, zero_mul]

/-! ## Transfer to `J₀` via the chain rule

`J₀(x) = f(x²)`, so `J₀'(x) = 2x·f'(x²)` and `J₀''(x) = 2·f'(x²) + 4x²·f''(x²)`.
Substituting into the auxiliary ODE `4f'+4yf''+f=0` at `y=x²` yields the Bessel ODE
`x·J₀''(x) + J₀'(x) + x·J₀(x) = 0` and `J₀'(0)=0`. -/

/-- **First derivative of `J₀`:** `HasDerivAt besselJ0 (2x · f'(x²)) x`. -/
theorem hasDerivAt_besselJ0 (x : ℝ) :
    HasDerivAt besselJ0 (2 * x * besselJ0Aux' (x ^ 2)) x := by
  have hsq : HasDerivAt (fun x : ℝ => x ^ 2) (2 * x ^ 1) x := hasDerivAt_pow 2 x
  have hcomp := (hasDerivAt_besselJ0Aux' (x ^ 2)).comp x hsq
  -- hcomp : HasDerivAt (besselJ0Aux ∘ (·²)) (besselJ0Aux' (x²) * (2 x^1)) x
  have heq : besselJ0Aux' (x ^ 2) * (2 * x ^ 1) = 2 * x * besselJ0Aux' (x ^ 2) := by ring
  rw [heq] at hcomp
  exact hcomp

/-- The first-derivative function of `J₀` as an explicit map (for the second derivative). -/
noncomputable def besselJ0Deriv (x : ℝ) : ℝ := 2 * x * besselJ0Aux' (x ^ 2)

theorem deriv_besselJ0 (x : ℝ) : deriv besselJ0 x = besselJ0Deriv x :=
  (hasDerivAt_besselJ0 x).deriv

/-- **Second derivative of `J₀`:** `HasDerivAt besselJ0Deriv (2·f'(x²) + 4x²·f''(x²)) x`. -/
theorem hasDerivAt_besselJ0Deriv (x : ℝ) :
    HasDerivAt besselJ0Deriv
      (2 * besselJ0Aux' (x ^ 2) + 4 * x ^ 2 * besselJ0Aux'' (x ^ 2)) x := by
  -- besselJ0Deriv x = (2x) · (f' (x²)).  Product rule.
  have hsq : HasDerivAt (fun x : ℝ => x ^ 2) (2 * x ^ 1) x := hasDerivAt_pow 2 x
  -- u(x) = 2x with u' = 2
  have hu : HasDerivAt (fun x : ℝ => 2 * x) 2 x := by
    simpa using (hasDerivAt_id x).const_mul (2 : ℝ)
  -- v(x) = f'(x²) with v' = f''(x²)·(2x)
  have hv : HasDerivAt (fun x : ℝ => besselJ0Aux' (x ^ 2))
      (besselJ0Aux'' (x ^ 2) * (2 * x ^ 1)) x := by
    exact (hasDerivAt_besselJ0Aux'' (x ^ 2)).comp x hsq
  have hprod := hu.mul hv
  -- hprod : HasDerivAt (fun x => (2x)·f'(x²))  (2·f'(x²) + (2x)·(f''(x²)·2x^1)) x
  have heq : (2 : ℝ) * besselJ0Aux' (x ^ 2)
        + 2 * x * (besselJ0Aux'' (x ^ 2) * (2 * x ^ 1))
      = 2 * besselJ0Aux' (x ^ 2) + 4 * x ^ 2 * besselJ0Aux'' (x ^ 2) := by ring
  have hprod' : HasDerivAt (fun x : ℝ => 2 * x * besselJ0Aux' (x ^ 2))
      (2 * besselJ0Aux' (x ^ 2) + 4 * x ^ 2 * besselJ0Aux'' (x ^ 2)) x := by
    convert hprod using 1
    rw [← heq]
  exact hprod'

/-- `J₀'(0) = 0`. -/
theorem deriv_besselJ0_zero : deriv besselJ0 0 = 0 := by
  rw [deriv_besselJ0]; simp [besselJ0Deriv]

/-- For every real `x`, `x·J₀''(x) + J₀'(x) + x·J₀(x) = 0`. -/
theorem besselJ0_ode (x : ℝ) :
    x * deriv besselJ0Deriv x + besselJ0Deriv x + x * besselJ0 x = 0 := by
  rw [(hasDerivAt_besselJ0Deriv x).deriv]
  simp only [besselJ0Deriv, besselJ0]
  -- LHS = x·(2 f'(x²) + 4x² f''(x²)) + 2x f'(x²) + x f(x²)
  --     = x·(4 f'(x²) + 4x² f''(x²) + f(x²)) = x·0 = 0.
  have hode := besselJ0Aux_ode (x ^ 2)
  -- hode : 4·f'(x²) + 4·x²·f''(x²) + f(x²) = 0
  linear_combination x * hode

end Bessel
