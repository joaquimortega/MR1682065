# Formalization of Ortega-Cerdà – Seip, *Multipliers for entire functions and an interpolation problem of Beurling* (1999)

A Lean 4 / Mathlib formalization of

> J. Ortega-Cerdà, K. Seip, *Multipliers for entire functions and an interpolation problem of Beurling*, J. Funct. Anal. **162** (1999), 400–415. [doi:10.1006/jfan.1998.3357](https://doi.org/10.1006/jfan.1998.3357), MR1682065.

Page references ("p. 405") are to the journal pagination. The PDF used during the work is not included in this repository.

## What the paper proves

**The space.** The Bernstein space `𝓑_τ` consists of the entire functions of exponential type at most `τ` that are bounded on the real line. By the Phragmén–Lindelöf principle such functions satisfy `|f(z)| ≤ ‖f‖_{L^∞(ℝ)} e^{τ|Im z|}`. This makes `e^{-τ|Im λ|}` the natural weight for values at a point `λ ∈ ℂ`.

**Interpolating sequences.** A sequence `Λ ⊂ ℂ` is *interpolating* for `𝓑_τ` if every sequence of values with `sup |a_λ| e^{-τ|Im λ|} < ∞` is attained on `Λ` by some `f ∈ 𝓑_τ`. Beurling characterized the interpolating sequences that lie on the real line. The paper extends his result to arbitrary complex sequences (**Theorem 1**): `Λ` is interpolating if and only if
- it is separated;
- it satisfies the two-sided Carleson condition `∑_{λ ∈ D} |Im λ| ≤ C r(D)` for every disc `D` centred on the real axis;
- its upper uniform density, which counts points in long rectangles around the real axis, satisfies `D⁺(Λ) < τ/π`.

**The method.** The proof of sufficiency links Hardy-space (`H^∞`) techniques with entire functions of exponential type, in two steps.
- *A multiplier lemma (Lemma 3).* It builds entire functions with real, separated zeros whose modulus behaves like `e^U`, for a subharmonic `U` whose Laplacian is comparable to Lebesgue measure on the line. From these one obtains a function `H` that vanishes on `Λ`, with `|H(z)|` comparable to `e^{(τ−ε)|Im z|}` times the distance to its zeros.
- *Solving `∂̄` with uniform bounds (Lemma 4).* The data are interpolated with `f = H u`, where `∂̄u` is a discrete measure. The equation `∂̄u = μ` is solved with uniform bounds on the real line, using Jones' explicit solution of `∂̄` in a half-plane.

The necessity of the conditions follows from Carleson's interpolation theorem for `H^∞` and from Jensen's formula, together with two lemmas of Beurling.

**Sampling sequences.** `Λ` is *sampling* if `sup_ℂ |f| e^{-τ|Im z|} ≲ sup_Λ |f(λ)| e^{-τ|Im λ|}` for all `f ∈ 𝓑_τ`. The paper characterizes these as well (**Theorem 2**): `Λ` is sampling if and only if it contains a separated subsequence whose lower uniform density exceeds `τ/π`. The paper proves the necessity and omits the sufficiency, which follows Beurling's real-line argument.

## Status

**Work in progress** (blueprint stage, 2026-11-01). The plan is in `blueprint/README.md`. Errata and clarifications found in the source are collected in `NOTEBOOK.md`.

Planned main results:

| Paper | Lean (namespace `OCS`) | External hypotheses |
|---|---|---|
| Theorem 1 (interpolation) | `theorem1` | Beurling's Lemma 2 (`BeurlingLemma2`), quoted without proof in the paper |
| Theorem 1, sufficiency | `theorem1_sufficiency` | none |
| Theorem 1, necessity of separation and Carleson | `theorem1_necessity_separated_carleson` | none |
| Lemma 3 (multiplier lemma) | `lemma3` | none |
| Lemma 4 (`∂̄` with uniform bounds) | `lemma4`, `theoremOCS` | none (Jones' formula is proved) |
| Beurling's Lemma 1, Lemma 5 | `beurling_lemma1`, `lemma5` | none |
| Theorem 2, necessity | `theorem2_necessity_le` (`D⁻ ≥ τ/π`), `theorem2_necessity` (`D⁻ > τ/π`) | the strict form uses Beurling's stability theorem (`BeurlingStability`) |

External results enter only as explicit `Prop` hypotheses, never as axioms.

## Companion projects

- [joaquimortega/MR1949832](https://github.com/joaquimortega/MR1949832) (Ortega-Cerdà 2002) assumes Lemma 4 of this paper (`OC.TheoremOCS`). `OCS.TheoremOCS` here is a verbatim copy; proving it (`OCS.theoremOCS`) will make that project's Theorem 3 unconditional.
- [joaquimortega/MR1340337](https://github.com/joaquimortega/MR1340337) (Berndtsson–Ortega-Cerdà 1995).

The foundation files (`∂̄` calculus, Pompeiu formula, Weyl's lemma, polar coordinates) are copied from MR1949832 with provenance notes. This project depends only on Mathlib.

## Building

```sh
lake exe cache get   # once
lake build
```

Toolchain: Lean v4.35.0, Mathlib v4.35.0.

## License

Apache License 2.0 (see `LICENSE`).
