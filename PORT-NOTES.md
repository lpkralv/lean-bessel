# Port changelog

The package moved from Lean and Mathlib v4.28.0 to v4.36.0. The port uses Lean
commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9` and Mathlib commit
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.

## Changes by file

The release review added the copyright and license header to every Lean file
and moved the module summaries below the imports.

| File | v4.36.0 port | Release review |
| --- | --- | --- |
| `Bessel.lean` | Retained the umbrella import and added the Mathlib bridge. | Added a module summary. |
| `Bessel/J0.lean` | Imported the derivative of powers, supplied explicit summands and derivatives to the termwise differentiation lemma, and used the chain rule directly. | Replaced the blanket tactic import with specific imports, kept the original normed-space instance available through a direct Mathlib import, and made proof helpers private. |
| `Bessel/Poisson.lean` | Built as supplied. | Narrowed the tactic import and made proof helpers private. |
| `Bessel/Bounds.lean` | Switched to `intervalIntegral.integral_deriv_smul_comp` for the substitution. | Removed the blanket tactic import, made the linear sine integral helper private, and corrected the integration-by-parts notes to point to the convergence theorem. |
| `Bessel/MehlerSonine.lean` | Built as supplied. | Updated the convergence documentation to point to the identification theorem and made proof helpers private. |
| `Bessel/MSIdentify.lean` | Used `HasDerivAt.exp` and explicit scalar cancellation in `integral_exp_chord`. | Reused Mathlib's real and imaginary interval integral lemmas, made proof helpers private, and cited the sine Mehler–Sonine formula. |
| `Bessel/Y0Atom.lean` | Built as supplied. | Corrected the cosine Mehler–Sonine citation and made proof helpers private. |
| `Bessel/Y0K0.lean` | Used `HasDerivAt.exp` and explicit scalar cancellation in `integral_exp_neg_lin`. | Clarified the two K₀ integral references and made proof helpers private. |
| `Bessel/ODEAnchors.lean` | Used the specialized exponential, sine, and cosine derivative rules and simplified the derivative of the negated inner function in `hasDerivAt_A_anti`. | Removed four local heartbeat overrides, used the nonnegativity hypothesis in `mul_exp_neg_le`, corrected spacing, and made proof helpers private. |
| `Bessel/Wronskian.lean` | Used the product rule directly for the scaled Wronskian and the negation and exponential rules for the derivative of `exp(−z sinh s)`. | Stated the additive normalization at zero as unformalized and made proof helpers private. |
| `Bessel/VoronoiKernel.lean` | Wrote the scalar rewrite in the pointwise identity explicitly and switched to `intervalIntegral.integral_deriv_smul_comp'`. | Renamed the limit theorem to `tendsto_voronoi_kernel_integral`, cited the divisor-summation kernel, used Mathlib's product-to-sum theorem, reused the square-root division lemma, and made proof helpers private. |
| `Bessel/MathlibBridge.lean` | Added the two theorems identifying the real J₀ series with `Complex.besselJ 0`. | Updated the module summary. |
| `README.md` | Documented the version pins and the Mathlib bridge. | Led with the analytic results, corrected the references and Y₀ normalization, recorded the Lean values for nonpositive arguments, and explained the kernel's role. |
