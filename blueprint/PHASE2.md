# Phase 2: Beurling's Lemma 2 and stability theorem for complex sequences

**Goal.** Remove the two external hypotheses of v1.0, and formalize the half of Theorem 2 that the paper omits:
- `BeurlingLemma2` (paper p. 403) ⇒ `theorem1` and `theorem1_necessity_density` become unconditional;
- `BeurlingStability` (paper p. 413) ⇒ `theorem2_necessity` becomes unconditional;
- Theorem 2, sufficiency (paper p. 413, "omitted") ⇒ `theorem2_sufficiency`, and `theorem2` as an equivalence.

**Source.** A. Beurling, *Collected Works*, vol. 2 (Birkhäuser 1989), Mittag-Leffler lectures 1977–78:
- Ch. IV, "Balayage of Fourier–Stieltjes transforms", §1 (pp. 341–345) and Theorem 5 (p. 346);
- Ch. V, "Interpolation for an interval on ℝ¹", §1 (pp. 351–356).

The paper's reference [B] is this text: its "Lemma 2 [B, p. 353]" is Beurling's Lemma 5, and its "[B, Theorem 4, p. 345]" is the stability theorem. Beurling treats real sequences. The paper uses complex versions without proof.

## 1. Route

Beurling's chain, and how each link is adapted:

| Beurling | Content | Here | Adaptation |
|---|---|---|---|
| IV Lemma 1, Thm 1 | representing measures; `K` l.s.c. under weak limits | M17 §§2–3 | Hahn–Banach on `ℓ^∞(Λ)` represents `f ↦ f(x₀)` on *decaying* `f ∈ 𝓑_τ` by `a ∈ ℓ¹(Λ)`, `‖a‖₁ ≤ C`. This replaces balayage, conditions (α)/(β) and Fourier–Stieltjes duality. Decaying approximants `f((1−1/j)z) csinc²` and dominated convergence extend the limit representation to all of `𝓑_τ`. |
| IV Thm 3 (⇐) | if all weak limits are uniqueness sets, then sampling | M16 Lemmas 3.2–3.3 | normal families along an ultrafilter |
| IV Thm 4 | stability | M17 §4 | same proof |
| IV Thm 5 (⇐) | `D⁻ > τ/π` ⇒ weak limits are uniqueness sets (Jensen) | M19 | rectangles of height `A` instead of intervals; geometric layering of Jensen's sum |
| V Lemma 1 | `K₀` l.s.c. under weak limits | M16 §4 | normal families |
| V Lemma 3 | interpolating ⇒ not a uniqueness set; `ρ(x, Λ) > 0` | M18 §1 | "sampling survives removal of a point" via stability (M17 §5) instead of the density theorem |
| V Lemma 4 | adding a point | `beurling_lemma1` (M09) | already proved |
| V Lemma 5 | `ρ(x, Λ) ≥ C(δ, k, τ)` | M18 §2 | same proof; ultrafilter limits; Euclidean separation from M10 |

Weak limits are **ultrafilter limits of sets** (`ulimSet`, M16 §2): no subsequence extraction and no topology on closed sets.

## 2. Modules

| Module | File | Main declarations | Depends on |
|---|---|---|---|
| M16 | `Beurling/WeakLimits.lean` | `ulimSet`, W1/W2, `isESep_ulimSet`, `isInterpolatingWithConst_ulimSet`, `exists_memBernstein_eq_zero_on_ulimSet`, `exists_witness_of_not_isSamplingConst`, `encard_inter_rect_le_ulimSet`, translation lemmas | M02, M08, M09, M10 |
| M17 | `Beurling/Representation.lean`, `Beurling/Stability.lean` | `decayApprox`, `IsSamplingConst.exists_representation`, `isSamplingConst_ulimSet`, **`beurling_stability`**, `IsSampling.diff_singleton`, `theorem2_necessity` | M16, M02, M08 |
| M18 | `Beurling/Lemma2.lean` | `IsInterpolatingWithConst.exists_ne_zero`, `exists_rho_pos`, **`beurling_lemma2`**, `theorem1_necessity_density` | M16, M17, M09, M10, M11 |
| M19 | `Sampling/Sufficiency.lean` | `eq_zero_of_dense_zeros`, **`theorem2_sufficiency`** | M16, M11, M08 |
| M15 | `Main.lean` | `theorem1` (unconditional), `theorem1_of_beurlingLemma2`, `theorem2` | all |

Implementation order: M16, then M17 ∥ M19, then M18, then M15.

## 3. Renames (conditional versions are kept, the paper's route)

| Old | New | File |
|---|---|---|
| `theorem1 (hB : BeurlingLemma2)` | `theorem1_of_beurlingLemma2` | `Main.lean` |
| `theorem1_necessity_density (hB : BeurlingLemma2)` | `theorem1_necessity_density_of_beurlingLemma2` | `Necessity/Density.lean` |
| `theorem2_necessity (hB : BeurlingStability)` | `theorem2_necessity_of_beurlingStability` | `Sampling/Density.lean` |

The old names then denote the unconditional theorems. The `Prop`s `BeurlingLemma2` and `BeurlingStability` stay in `Defs.lean`, and are now proved: `beurling_lemma2`, `beurling_stability`.

## 4. Main statements after Phase 2 (comparator)

`theorem1`, `theorem1_of_beurlingLemma2`, `theorem1_sufficiency`, `theorem1_necessity_separated_carleson`, `theorem1_necessity_density`, `theorem1_necessity_density_of_beurlingLemma2`, `lemma3`, `lemma4`, `theoremOCS`, `beurling_lemma1`, **`beurling_lemma2`**, `lemma5`, `theorem2_necessity_le`, `theorem2_necessity`, `theorem2_necessity_of_beurlingStability`, **`beurling_stability`**, **`theorem2_sufficiency`**, **`theorem2`**: 18 theorems.

## 5. Review and implementation

1. Independent referee review of M16–M19 (`reviews/rv5_*`): mathematics (especially the Hahn–Banach step and the order of limits in M17 §3), Lean statements, dependencies.
2. Implementation in worktrees (`scripts/new_worktree.sh`), one module per agent, merging into `main` in the order of §2.
3. Renames, `comparator/statements.lean`, `scripts/make_challenge.py`, comparator run, README / NOTEBOOK / `formalization.yaml`, push, tag `v2.0`.
