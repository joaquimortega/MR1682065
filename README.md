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

**All eleven main results are proved**, with no `sorry`. They depend only on the axioms `propext`, `Classical.choice` and `Quot.sound`, and are checked by [comparator](https://github.com/leanprover/comparator) against the self-contained statement file `OCSChallenge.lean` (see `comparator/README.md`).

| Paper | Lean (namespace `OCS`) | External hypotheses |
|---|---|---|
| Theorem 1 (interpolation): `Λ` interpolating ⟺ separated + two-sided Carleson + `D⁺(Λ) < τ/π` | `theorem1` | Beurling's Lemma 2 (`BeurlingLemma2`) |
| Theorem 1, sufficiency (§§3–4) | `theorem1_sufficiency` | none |
| Theorem 1, necessity of separation and of the Carleson condition | `theorem1_necessity_separated_carleson` | none |
| Theorem 1, necessity of `D⁺(Λ) < τ/π` | `theorem1_necessity_density` | `BeurlingLemma2` |
| Lemma 3 (multiplier lemma) | `lemma3` | none |
| Lemma 4 (`∂̄u = μ` with uniform bounds on ℝ) | `lemma4`, and `theoremOCS` (the form quoted in MR1949832) | none |
| Beurling's Lemma 1 (quoted without proof in the paper) | `beurling_lemma1` | none |
| Lemma 5 | `lemma5` | none |
| Theorem 2, necessity: `D⁻(Λ') ≥ τ/π` | `theorem2_necessity_le` | none |
| Theorem 2, necessity as printed: `D⁻(Λ') > τ/π` | `theorem2_necessity` | Beurling's stability theorem (`BeurlingStability`) |

**External results.**
- Two results the paper quotes without proof enter as explicit `Prop` hypotheses, never as axioms: Beurling's Lemma 2 and Beurling's stability theorem, in the complex-sequence forms the paper uses.
  - Caveat: [B] proves the real case. Nothing here shows that the complex version of Lemma 2 holds. If it did not, the two results that assume it would be vacuous (`NOTEBOOK.md`, N-12).
- Results the paper quotes from the literature but that are **proved** here:
  - the properties of Jones' explicit solution of `∂̄` in a half-plane;
  - the half of Carleson's interpolation theorem that is used (interpolating ⇒ uniformly separated ⇒ Carleson);
  - Beurling's Lemma 1;
  - the existence of the interpolation constant (open mapping theorem).

**Not formalized.** The sufficiency half of Theorem 2, whose proof the paper omits ("in essence identical to Beurling's proof"), and §5, an alternative proof of sufficiency via Earl's interpolating Blaschke products.

**Corrections to the paper** (details in `NOTEBOOK.md`, 39 entries checked by four independent referee agents).
- Lemma 4 is applied on p. 410 to a measure that does not satisfy its hypothesis at small scales. The formalization proves a large-scale version (`lemma4_strong`) and applies that, with a missing factor `π` restored (N-20).
- The function `h` of p. 408 is not constant for the printed `F_Λ` (N-04). The fix is corrected convergence factors.
- Estimate (5) and `|U_m − U_{m_R}| ≲ 1` fail when `Λ` approaches the real axis (N-35, N-36). One-sided bounds suffice.
- Several normalisation slips: N-01, N-02, N-03, N-09, N-23.

## Layout

| Path | Content |
|---|---|
| `blueprint/` | The plan: one Markdown file per module, with a detailed proof, the Lean statements and explicit dependencies, plus implementation notes. Start with `blueprint/README.md`. |
| `reviews/` | The four independent referee reports on the blueprint. |
| `OrtegaCerdaSeip/Defs.lean` | All definitions appearing in the main statements. Imports only Mathlib. |
| `OrtegaCerdaSeip/**.lean` | The formalization (about 18,000 lines in 45 files). |
| `OrtegaCerdaSeip/Main.lean` | Assembles Theorem 1 and imports every module with a main result. |
| `OCSChallenge.lean`, `OCSSolution.lean`, `comparator/` | The self-contained statement file and the comparator setup. |
| `NOTEBOOK.md` | Errata, gaps, clarifications and simplifications found in the source (N-xx), and implementation notes (I-xx). |
| `formalization.yaml` | Metadata in the [formalization.yaml](https://github.com/mathlib-initiative/formalization.yaml) format. |
| `scripts/` | `make_challenge.py`, `check_statements.py` (the statement freeze check), `make_imports.py`, `new_worktree.sh`. |

## Companion projects

- [joaquimortega/MR1949832](https://github.com/joaquimortega/MR1949832) (Ortega-Cerdà 2002) used Lemma 4 of this paper as the hypothesis `OC.TheoremOCS`. `OCS.TheoremOCS` here is a verbatim copy, and `OCS.theoremOCS` proves it. MR1949832 vendors the sorry-free part of this library that `theoremOCS` needs, so its Theorem 3 is now unconditional.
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
