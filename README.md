# Formalization of Ortega-Cerdà – Seip, *Multipliers for entire functions and an interpolation problem of Beurling* (1999)

A Lean 4 / Mathlib formalization of

> J. Ortega-Cerdà, K. Seip, *Multipliers for entire functions and an interpolation problem of Beurling*, J. Funct. Anal. **162** (1999), 400–415. [doi:10.1006/jfan.1998.3357](https://doi.org/10.1006/jfan.1998.3357), MR1682065.

Page references ("p. 405") are to the journal pagination. The PDF used during the work, and Beurling's *Collected Works* vol. 2 ([B], the source for phase 2), are not included in this repository.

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

**Beurling's results for complex sequences.** The paper quotes two results of Beurling, proved in [B] for real sequences, and applies them to complex sequences without proof:
- *Lemma 2*: a uniform lower bound for `ρ(x, Λ)`, the size at `x` of functions vanishing on `Λ`;
- the *stability theorem*: a sampling sequence for `𝓑_τ` is also sampling for `𝓑_{τ+δ}`.

Both are proved here for complex sequences, following Beurling's Mittag-Leffler lectures (*Collected Works*, vol. 2, Ch. IV–V) with one new ingredient. Beurling's duality between sampling and balayage of Fourier–Stieltjes transforms is replaced by a Hahn–Banach representation of point evaluations on the decaying functions of `𝓑_τ`. This makes every result above unconditional.

## Status

**All main results are proved, with no external hypotheses** and no `sorry`. The 18 theorems in `comparator/statements.lean` depend only on the axioms `propext`, `Classical.choice` and `Quot.sound`. They are checked by [comparator](https://github.com/leanprover/comparator) against the self-contained statement file `OCSChallenge.lean` (see `comparator/README.md`).

| Paper | Lean (namespace `OCS`) |
|---|---|
| Theorem 1 (interpolation): `Λ` interpolating ⟺ separated + two-sided Carleson + `D⁺(Λ) < τ/π` | `theorem1` |
| Theorem 1, sufficiency (§§3–4) | `theorem1_sufficiency` |
| Theorem 1, necessity of separation and of the Carleson condition | `theorem1_necessity_separated_carleson` |
| Theorem 1, necessity of `D⁺(Λ) < τ/π` | `theorem1_necessity_density` |
| Lemma 3 (multiplier lemma) | `lemma3` |
| Lemma 4 (`∂̄u = μ` with uniform bounds on ℝ) | `lemma4`, and `theoremOCS` (the form quoted in MR1949832) |
| Beurling's Lemma 1 (quoted without proof in the paper) | `beurling_lemma1` |
| Beurling's Lemma 2, complex sequences (quoted without proof) | `beurling_lemma2` |
| Lemma 5 | `lemma5` |
| Theorem 2 (sampling): `Λ` sampling ⟺ it contains a separated `Λ'` with `D⁻(Λ') > τ/π` | `theorem2` |
| Theorem 2, necessity, as printed: `D⁻(Λ') > τ/π` | `theorem2_necessity` (also `theorem2_necessity_le`: `≥`, without stability) |
| Theorem 2, sufficiency (omitted in the paper) | `theorem2_sufficiency` |
| Beurling's stability theorem, complex sequences (quoted without proof) | `beurling_stability` |

**The paper's route is kept.** `theorem1_of_beurlingLemma2`, `theorem1_necessity_density_of_beurlingLemma2` and `theorem2_necessity_of_beurlingStability` take Beurling's results as explicit hypotheses, the `Prop`s `BeurlingLemma2` and `BeurlingStability` of `Defs.lean`, exactly as the paper uses them. The unconditional theorems apply them to `beurling_lemma2` and `beurling_stability`.

**Results quoted from the literature and proved here:**
- the properties of Jones' explicit solution of `∂̄` in a half-plane;
- the half of Carleson's interpolation theorem that is used (interpolating ⇒ uniformly separated ⇒ Carleson);
- Beurling's Lemmas 1 and 2 and his stability theorem, for complex sequences;
- the existence of the interpolation constant (open mapping theorem).

**Not formalized.** §5, an alternative proof of sufficiency via Earl's interpolating Blaschke products.

**Corrections and gaps in the paper.** Details are in `NOTEBOOK.md`: 42 entries, checked by five rounds of independent referee agents. A corrected version of the paper, with these corrections incorporated, is in [`fixed/paper.pdf`](fixed/paper.pdf).
- Lemma 4 is applied on p. 410 to a measure that does not satisfy its hypothesis at small scales. The formalization proves a large-scale version (`lemma4_strong`) and applies that, with a missing factor `π` restored (N-20).
- The function `h` of p. 408 is not constant for the printed `F_Λ` (N-04). The fix is corrected convergence factors.
- Estimate (5) and `|U_m − U_{m_R}| ≲ 1` fail when `Λ` approaches the real axis (N-35, N-36). One-sided bounds suffice.
- Several normalisation slips: N-01, N-02, N-03, N-09, N-23.
- Beurling's Lemma 2 and his stability theorem, which the paper applies to complex sequences without comment, do hold for them (N-40, N-41). The omitted sufficiency half of Theorem 2 is indeed Beurling's argument (N-42).

**History.** v1.0 (tag `v1.0`) proved 11 results, with `BeurlingLemma2` and `BeurlingStability` as hypotheses. Phase 2 (tag `v2.0`, `blueprint/PHASE2.md`, modules M16–M19) proved them and Theorem 2's sufficiency.

## Layout

| Path | Content |
|---|---|
| `blueprint/` | The plan: one Markdown file per module, with a detailed proof, the Lean statements and explicit dependencies, plus implementation notes. Start with `blueprint/README.md`. |
| `reviews/` | The independent referee reports on the blueprint (rv1–rv4 for v1.0, rv5 for phase 2). |
| `OrtegaCerdaSeip/Defs.lean` | All definitions appearing in the main statements. Imports only Mathlib. |
| `OrtegaCerdaSeip/**.lean` | The formalization (about 20,600 lines in 50 files). `Beurling/` holds phase 2: weak limits, the stability theorem and Beurling's Lemma 2. |
| `OrtegaCerdaSeip/Main.lean` | Assembles Theorems 1 and 2 and imports every module with a main result. |
| `OCSChallenge.lean`, `OCSSolution.lean`, `comparator/` | The self-contained statement file and the comparator setup. |
| `NOTEBOOK.md` | Errata, gaps, clarifications and simplifications found in the source (N-xx), and implementation notes (I-xx). |
| `fixed/paper.pdf` | The corrected paper (its TeX source and the version with the changes marked are kept locally). |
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

Toolchain: Lean v4.36.0, Mathlib v4.36.0.

## Quality pass (Tau Ceti filters)

Final pass (November 2026, after the port to Lean/Mathlib v4.36.0). Mechanical filters, all
passing on the final tree:

- no `sorry`, `admit`, `axiom`, `native_decide`, `set_option`, `nolint` or `have _ := h` workarounds
  anywhere in `OrtegaCerdaSeip/` (`grep`); axioms of all 18 main results of
  `comparator/config.json`: `propext`, `Classical.choice`, `Quot.sound`;
- `lake build OrtegaCerdaSeip OCSChallenge OCSSolution` with the Mathlib standard linter set on
  `OrtegaCerdaSeip` (`weak.linter.mathlibStandardSet`, `unusedVariables.analyzeTactics`,
  `longFile = 1500`): **0 errors, 0 warnings, 0 infos** (only the `sorry` warnings of
  `OCSChallenge.lean`); every file has the copyright header and a module docstring; longest file
  1028 lines;
- Mathlib environment linters (`#lint in OrtegaCerdaSeip`, 15 linters incl. `docBlame`,
  `unusedArguments`): **0 errors in 1178 declarations**;
- no declaration is longer than 100 lines (57 of 51–100 lines remain).

Not applied (or only partly):

- Tau Ceti requires every file to be a `module`; here only `Defs.lean` is (it must be, for the
  comparator challenge); the proof files use plain `import`.
- No hypothesis of a main theorem was dropped (the frozen statements are kept for fidelity).
- Q1/Q2 were a systematic but heuristic sweep (short lemmas restating Mathlib, repeated blocks,
  statements repeated across files), not a statement-by-statement audit.

```
Quality pass:
- Q1 Mathlib duplicates: checked — no project lemma restates a Mathlib lemma; declined:
  `ennreal_limsup_add_le` stays (Mathlib's `ENNReal.limsup_add_le` needs a `CountableInterFilter`,
  which `atTop : Filter ℝ` is not).
- Q2 project duplicates: changed — the layer-cake argument shared by
  `IsCarlesonLarge.lintegral_poisson_le` and `IsCarlesonWith.lintegral_poisson_le_two` is now
  `lintegral_poisson_le_of_measure_lt_le`; the Poisson kernels `pker`/`pconv` and
  `poissonKer`/`poissonConv` (same definitions in two files) are merged; the norm identities of
  `SepCarleson` merged into `Products/Blaschke`; `isBlaschkeSeq_image_conj` (one-line wrapper)
  and a second copy of `abs_im_ofReal_mul` removed.
- Q3 hypotheses: checked — `unusedArguments` and the unused-variables linter report nothing in
  non-main statements; hypotheses of the main theorems are frozen.
- Q4 section variables: checked — no declaration picks up an unused `variable`.
- Q5 proofs: changed — the 6 declarations over 100 lines (`beurling_lemma2`,
  `eq_zero_of_dense_zeros`, `exists_finset_real_near`, `multErr_log_eq_neg_integral`,
  `exists_abs_sum_multErr_sub_log_infDist_le`, `integral_dbar_div_eq`) were split into helper
  lemmas; no declaration now exceeds 100 lines.
```

## License

Apache License 2.0 (see `LICENSE`).
