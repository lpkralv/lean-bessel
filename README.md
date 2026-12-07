# lean-bessel: the Bessel functions J₀, Y₀ and K₀ in Lean 4

Built by AI (Claude and Codex). Maintained by Louis P. Slothouber
([ORCID 0009-0005-4535-3306](https://orcid.org/0009-0005-4535-3306)).

For order-zero Bessel functions, this package proves the Poisson integral and the bound
|J₀| ≤ 1, the Mehler–Sonine limits for J₀ and Y₀, and the second-contour limit for K₀.
It proves the differential equations for Y₀ and K₀ and the Wronskian
J₀(z)·Y₀′(z) − J₀′(z)·Y₀(z) = 2/(πz).

The bridge theorem `besselJ0_eq_complex_besselJ` connects these results to Mathlib's
`Complex.besselJ 0` at real arguments. The declarations are in the namespace `Bessel`.

## What it proves

J₀ is defined and studied for every real x. The results about Y₀ and K₀ in the table,
and every limit in the table, assume a positive Bessel argument. An integral over [0, ∞) that converges only conditionally is stated as a limit
of truncations,
`Tendsto (fun T => ∫ t in (0:ℝ)..T, f t) atTop (𝓝 L)`. In the table "→" means that limit, as T → ∞
or, in the last two rows, as S → ∞.

| Statement | Lean |
|---|---|
| J₀(x) = Σ_{k≥0} (−1)^k x^(2k) / (4^k (k!)²), convergent for every real x | `besselJ0` (definition), `besselJ0Aux_summable` |
| J₀(x) = `Complex.besselJ 0 x` (Mathlib's J₀) for every real x | `besselJ0_eq_complex_besselJ`, `besselJ0_eq_complex_besselJ_re` |
| J₀(0) = 1, J₀(−x) = J₀(x), J₀′(0) = 0 | `besselJ0_zero`, `besselJ0_even`, `deriv_besselJ0_zero` |
| x·J₀″(x) + J₀′(x) + x·J₀(x) = 0 | `besselJ0_ode` |
| Poisson integral: J₀(z) = (1/π) ∫₀^π cos(z sin θ) dθ | `besselJ0_poisson` |
| J₀ is continuous and \|J₀(z)\| ≤ 1 | `continuous_besselJ0`, `abs_besselJ0_le_one` |
| Mehler–Sonine: ∫₀^T sin(z cosh t) dt → (π/2)·J₀(z) | `besselJ0_mehlerSonine` |
| ∫₀^T cos(z cosh t) dt → L(z), where L(z) = ∫₀^∞ e^(−z sinh s) ds − ∫₀^(π/2) sin(z sin θ) dθ | `tendsto_mehlerSonineCos`, `mehlerSonineCosLimit` |
| Y₀(z) = −(2/π)·L(z), so that ∫₀^T cos(z cosh t) dt → −(π/2)·Y₀(z) | `besselY0` (definition), `besselY0_mehlerSonine` |
| K₀(z) = ∫₀^∞ e^(−z cosh t) dt (definition; the integral converges absolutely) | `besselK0`, `integrableOn_exp_neg_cosh` |
| K₀(z) > 0 | `besselK0_pos` |
| Second contour: ∫₀^T cos(z sinh t) dt → K₀(z) | `cos_sinh_eq_besselK0` |
| z·Y₀″(z) + Y₀′(z) + z·Y₀(z) = 0 | `besselY0_ode` |
| z·K₀″(z) + K₀′(z) − z·K₀(z) = 0 | `besselK0_ode` |
| Wronskian: J₀(z)·Y₀′(z) − J₀′(z)·Y₀(z) = 2/(πz) | `besselJ0_besselY0_wronskian` |
| ∫_{−S}^{S} cos((z/2)e^t) cos((z/2)e^(−t)) dt → K₀(z) − (π/2)·Y₀(z) | `voronoi_atom_two_sided` |
| For j, l, N > 0, with c = √(lN/j) and z = 4π√(jlN): ∫_{c·e^(−S)}^{c·e^S} (1/u) cos(2πju) cos(2πlN/u) du → K₀(z) − (π/2)·Y₀(z) | `tendsto_voronoi_kernel_integral` |

Derivatives are explicit functions with `HasDerivAt` theorems: `besselJ0Deriv`
(`hasDerivAt_besselJ0`, `deriv_besselJ0`), `besselY0'` and `besselY0''` (`hasDerivAt_besselY0`,
`hasDerivAt_besselY0'`), `besselK0'` and `besselK0''` (`hasDerivAt_besselK0`,
`hasDerivAt_besselK0'`). The ODEs and the Wronskian are stated with these functions; in
`besselJ0_ode` the second derivative is `deriv besselJ0Deriv x`.

## Design choices

* Real argument, order zero. Complex arguments and other orders are not treated here; for J of
  any order, Mathlib's `Complex.besselJ` now exists, and the bridge theorem connects the two.
* J₀ is its power series, written as J₀(x) = f(x²) with f(y) = Σ c_k y^k and
  c_k = (−1)^k / (4^k (k!)²) (`besselJ0Aux`, `c`). Working with f avoids the zero odd coefficients
  and reduces the ODE to the recurrence 4(k+1)²·c_(k+1) = −c_k (`besselJ0_coeff_recurrence`).
* `besselY0` is −(2/π) times the explicit limit L(z) in the table. The rectangle contour argument
  in `Bessel.Y0Atom` computes L(z), and `besselY0_mehlerSonine` restates the limit in terms of Y₀.
  The classical J₀ and Y₀ Mehler–Sonine formulas for positive arguments are [DLMF 10.9.9](https://dlmf.nist.gov/10.9.E9).
* K₀ is defined by the Lebesgue integral of exp(−z cosh t) over (0, ∞).
  The defining integral and the second-contour cosine integral are
  [DLMF 10.32.9 with ν = 0](https://dlmf.nist.gov/10.32.E9) and [DLMF 10.32.6](https://dlmf.nist.gov/10.32.E6), respectively.
* For z ≤ 0, Lean gives `besselK0 z = 0` and
  `besselY0 z` = (2/π) ∫₀^(π/2) sin(z sin θ) dθ. These are values of the total Lean definitions.
  Mathlib's Bochner integral evaluates the nonintegrable terms to zero. The classical
  identifications here concern z > 0.
* Conditionally convergent integrals are limits of truncated interval integrals.
  The proofs use integration by parts for the sine integral's convergence and Cauchy's theorem
  on rectangles for the Mehler–Sonine and second-contour limits.

## Known limitation

The ODE and Wronskian determine a second solution only up to adding a constant multiple c·J₀.
Since J₀(z) → 1 as z → 0⁺, that shift changes the additive constant at zero while preserving
the ratio asymptotic Y₀(z) ∼ (2/π)(log(z/2) + γ). The additive limit that fixes the constant is

    Y₀(z) − (2/π)·log(z/2) → 2γ/π as z → 0⁺,

where γ is Euler's constant. This limit and the series with a logarithm remain unformalized.
The limit follows classically from [DLMF 10.8.2](https://dlmf.nist.gov/10.8.E2).

## The Voronoi kernel

The kernel in Voronoi's summation formula for the divisor function d(n) is
4K₀(4π√x) − 2πY₀(4π√x). The theorem `tendsto_voronoi_kernel_integral` gives one quarter
of this kernel at x = jlN as a limit of symmetric truncations in the logarithmic coordinate
t = log(u/√(lN/j)). See [Chorge and Dixit, equation (1.1)](https://adixit.people.iitgn.ac.in/wp/wp-content/uploads/2024/10/cd1.pdf#page=2).

## Using it

Add the package to your project's `lakefile.toml`:

```toml
[[require]]
name = "bessel"
git = "https://github.com/lpkralv/lean-bessel"
rev = "v0.1.0"
```

Then import it:

```lean
import Bessel

open Bessel

example (z : ℝ) : |besselJ0 z| ≤ 1 := abs_besselJ0_le_one z
```

`import Bessel` brings in all eleven modules. The package is pinned to Lean v4.36.0 (`lean-toolchain`)
and Mathlib v4.36.0 (`lakefile.toml`); `lake-manifest.json` pins Mathlib and its dependencies to
exact commits.

## Build and checks

With elan installed, from the repository root:

    lake exe cache get   # downloads the Mathlib build cache
    lake build

`lake build` succeeds with no errors. The only warnings are Lean's suggestions to adopt the module
system. The source contains no `sorry`, `admit`, `native_decide`, `axiom` or `set_option`. Every
public declaration depends only on the axioms `propext`, `Classical.choice` and `Quot.sound`; to
see this for one theorem, put this in a Lean file that imports `Bessel`:

    #print axioms Bessel.tendsto_voronoi_kernel_integral

## Files

| Module | Contents |
|---|---|
| `Bessel.J0` | J₀ as a power series, its derivatives, the ODE |
| `Bessel.Poisson` | the Poisson integral, Wallis integrals in closed form |
| `Bessel.Bounds` | continuity, \|J₀\| ≤ 1, the substitution s = cosh t |
| `Bessel.MehlerSonine` | convergence of ∫₀^T sin(z cosh t) dt, by integration by parts |
| `Bessel.MSIdentify` | its limit is (π/2)·J₀(z), by a rectangle contour |
| `Bessel.Y0Atom` | convergence of ∫₀^T cos(z cosh t) dt, with an explicit limit |
| `Bessel.Y0K0` | definitions of Y₀ and K₀, K₀ > 0, the second contour |
| `Bessel.ODEAnchors` | the ODEs for Y₀ and K₀, by differentiation under the integral |
| `Bessel.Wronskian` | the Wronskian of J₀ and Y₀ |
| `Bessel.VoronoiKernel` | the kernel identity |
| `Bessel.MathlibBridge` | J₀ equals Mathlib's `Complex.besselJ 0` on the real line |

## How it was made

This package was built by AI. Claude (Anthropic) wrote the Lean development in June 2026, on Lean
and Mathlib v4.28.0. In December 2026 Codex (OpenAI) ported it to v4.36.0, proved the bridge to
Mathlib's `Complex.besselJ`, and cleaned up the code after an adversarial review: it removed four
raised heartbeat limits, made proof-local lemmas private, renamed `pse_voronoi_kernel` to
`tendsto_voronoi_kernel_integral`, and rewrote the docstrings. `PORT-NOTES.md` lists the changes.
Lean checks every proof; no person has reviewed the proofs line by line.

It grew out of Louis P. Slothouber's research, where it was needed to check one step in a proof
that the integrals ∫ (1/u) cos(2πju) cos(2πlN/u) du, weighted over j and l by a smooth window, form
a windowed Voronoi dual sum for the divisor function d(n), with the term n = N singled out. The
step is the evaluation of each integral as K₀(z) − (π/2)·Y₀(z) with z = 4π√(jlN), one quarter of
the Voronoi kernel (`tendsto_voronoi_kernel_integral`). Formalizing it showed that the earlier
statement of that step, with (π/2)[J₀(z) − Y₀(z)] in place of K₀(z) − (π/2)·Y₀(z), was wrong: the
integral ∫₀^∞ cos(z sinh t) dt that appears in the proof equals K₀(z), not (π/2)·J₀(z).
Louis decided that Y₀ would be defined by the Mehler–Sonine integral and not
by the series with a logarithm, and he decided to publish the package on its own. It is not
offered to Mathlib because it is AI-built: Mathlib accepts AI-written code only from an author who
understands all of it and can defend it as a Lean expert.

These checks were run on this version. A script compared the text of every declaration with the
June 2026 original, after removing comments and normalizing whitespace: all 197 theorem and
definition headers and all 31 definition bodies are unchanged, apart from that one rename and the `private` markers. The
script compares source text, not elaborated terms. Every file was compiled directly with
`lake env lean`, outside Lake's build cache, and `#print axioms` was run on all 89 public
declarations.

The package has not been reviewed by Mathlib maintainers. It is not a Mathlib contribution, and no
pull request to Mathlib has been opened for it.

## License and citation

The code is licensed under the Apache License 2.0; see `LICENSE`.

Zenodo DOI for v0.1.0: [10.5281/zenodo.24908314](https://doi.org/10.5281/zenodo.24908314). The concept DOI [10.5281/zenodo.24908313](https://doi.org/10.5281/zenodo.24908313) always points to the latest version.
