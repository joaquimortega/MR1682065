# Blueprint: Ortega-Cerdà – Seip, *Multipliers for entire functions and an interpolation problem of Beurling* (J. Funct. Anal. 162, 1999)

**Source.** J. Ortega-Cerdà and K. Seip, J. Funct. Anal. **162** (1999), 400–415, doi:10.1006/jfan.1998.3357, MR1682065.
- Reference copy (gitignored): `literature/1-s2.0-S0022123698933572-main.pdf` (16 pages = journal pp. 400–415).
- Page references `[p. 405]` are to the journal pagination.

**Lean project.** Library `OrtegaCerdaSeip`, namespace `OCS`, Lean v4.37.0-rc2, Mathlib `a7bad5a` (the blueprint was written for v4.35.0; the Lean statements quoted in it are those of the implementation, before the final quality pass, which split long proofs and merged duplicated auxiliary lemmas; the code is authoritative). The statement-level definitions are in `OrtegaCerdaSeip/Defs.lean` (imports only Mathlib); the main statements are in `comparator/statements.lean`.

**Companion projects.** Same author, same toolchain:
- `../MR1340337`: Berndtsson–Ortega-Cerdà 1995, namespace `BOC`.
- `../MR1949832`: Ortega-Cerdà 2002, namespace `OC`.

MR1949832's Theorem 3 assumes Lemma 4 of *this* paper, as the hypothesis `OC.TheoremOCS`. This project proves it (`OCS.theoremOCS`, M05), so MR1949832 can be made unconditional afterwards. **This project must not depend on MR1949832**, since MR1949832 will vendor this library. Foundation files are therefore *copied* from MR1949832 into M01, each with a provenance line.

## 0. Workflow and status

This follows the workflow of the companion projects:
1. Blueprint: one Markdown file per module, with a detailed proof, the Lean statements and explicit dependencies.
2. Scaffold: all statements compiled, proofs `sorry`.
3. Independent agent review of the blueprint and of every statement (`reviews/`).
4. Freeze the statements (`scripts/check_statements.py`, tag `scaffold-reviewed`).
5. Implementation in git worktrees (`scripts/new_worktree.sh`).
6. `comparator` check of the main results against the self-contained `OCSChallenge.lean`.
7. `formalization.yaml` and `NOTEBOOK.md`.

**Status (2026-11-02):** all modules M01–M15 are proved; the repository contains no `sorry`, `axiom` or `native_decide`. The eleven main results depend only on `propext`, `Classical.choice` and `Quot.sound` and are checked by comparator (`comparator/README.md`). The statements were frozen after four independent referee reviews (`reviews/rv1`–`rv4`; git tags `reviewed-wave1`, `reviewed-m09-m11`, `reviewed-m12-m14`) and did not change during the implementation (`scripts/check_statements.py`). Where the formal proofs deviate from the blueprint, the module docs record it in their "Implementation notes" sections.

**Phase 2 (2026-11-02):** modules M16–M19 (`PHASE2.md`) prove Beurling's Lemma 2 and his stability theorem for complex sequences, and the sufficiency half of Theorem 2. The external hypotheses are gone, and the main statements grow from 11 to 18 (the conditional versions are kept under `_of_…` names). The blueprints were refereed before and during implementation (`reviews/rv5_*`). Comparator accepts all 18.

## 1. What is formalized

| Paper | Content | Lean (namespace `OCS`) | Module | External hypotheses |
|---|---|---|---|---|
| Thm 1 (p. 401) | interpolating ⟺ separated + two-sided Carleson + `D⁺ < τ/π` | `theorem1` (paper's route: `theorem1_of_beurlingLemma2`) | M15 | none (v1.0: `BeurlingLemma2`) |
| Thm 1, ⇐ (§§3–4) | sufficiency | `theorem1_sufficiency` | M14 | none |
| Thm 1, ⇒ (§2, p. 403) | separation + Carleson | `theorem1_necessity_separated_carleson` | M10 | none (Carleson's theorem, *easy half*, is proved) |
| Thm 1, ⇒ (§2, pp. 403–405) | `D⁺(Λ) < τ/π` | `theorem1_necessity_density` (M18); paper's route `theorem1_necessity_density_of_beurlingLemma2` (M11) | M11, M18 | none |
| Lemma 1 (p. 403, Beurling) | `K(Λ ∪ {x}) ≤ (1 + 2K(Λ))/ρ(x,Λ)` | `beurling_lemma1` | M09 | none |
| Lemma 2 (p. 403, Beurling) | `ρ(x, Λ) ≥ C(δ, k, τ)`, complex `Λ` | `beurling_lemma2` | M18 | none |
| Lemma 3 (p. 405) | multiplier lemma | `lemma3` | M07 | none |
| Lemma 4 (p. 409) | `∂̄u = μ` with uniform bounds on `ℝ` | `lemma4` | M05 | none (Jones' formula is proved, M04) |
| Lemma 4, as quoted in MR1949832 | `OC.TheoremOCS` (verbatim copy) | `theoremOCS` | M05 | none |
| Lemma 5 (p. 413) | sampling ⇒ separated sampling subsequence | `lemma5` | M08 | none |
| Thm 2 (p. 413) | sampling ⟺ separated `Λ' ⊆ Λ` with `D⁻(Λ') > τ/π` | `theorem2` | M15 | none |
| Thm 2, ⇒ (§6) | `D⁻(Λ') ≥ τ/π` | `theorem2_necessity_le` | M08 | none |
| Thm 2, ⇒ (§6) | `D⁻(Λ') > τ/π`, as printed | `theorem2_necessity` (M17); paper's route `theorem2_necessity_of_beurlingStability` (M08) | M08, M17 | none |
| Thm 2, ⇐ (omitted, p. 413) | sufficiency | `theorem2_sufficiency` | M19 | none |
| [B, Thm 4] (p. 413) | stability, complex `Λ` | `beurling_stability` | M17 | none |

**Not formalized.**
- §5, the second proof of sufficiency via Earl's interpolating Blaschke products. It is an alternative to §4 and relies on Earl's theorem [E], [G pp. 308–313].

## 2. Global design decisions

1. **Sequences are sets.** `Λ : Set ℂ`, data `a : ℂ → ℂ`. The paper never uses the enumeration, only "distinct points".
2. **`𝓑_τ`.** `MemBernstein τ f`: entire, of exponential type `≤ τ` (`∀ ε > 0, |f(z)| ≤ C_ε e^{(τ+ε)|z|}`), bounded on `ℝ`. The norm `‖f‖ = sup_ℝ |f|` appears only through explicit bounds (`∀ x : ℝ, ‖f x‖ ≤ K * M`).
3. **Densities.** `upperDensity`/`lowerDensity` use `⨆_A limsup_r` / `⨆_A liminf_r`; see the `Defs.lean` docstring. The lemmas actually used are proved for these definitions.
4. **`ℝ≥0∞`** for sums over `Λ`, counts (`encard`), suprema and the integral in Lemma 4. In particular `‖x − z‖₊⁻¹ = ∞` at `z = x`, so an atom of `|μ|` at `x` makes the right side of Lemma 4 infinite, as it should.
5. **Complex measures** `μ = σ ν` with `ν = |μ|` finite and `|σ| = 1` (polar decomposition), as in MR1949832.
6. **`∂̄ = ½(∂_x + i∂_y)`** (`dbar`), so `∂̄(1/(πz)) = δ₀` and `∂̄((1/π)·sin ε w/(ε w²)) = δ₀`.
7. **No dependence on MR1949832 / MR1340337.** M01 copies what is needed (∂̄ calculus, Pompeiu, Weyl, polar coordinates, mean-value estimates) with provenance lines, renaming to namespace `OCS`.

## 3. Modules

| # | Doc | Lean | Content | Paper | Priority |
|---|---|---|---|---|---|
| M00 | `M00_Defs.md` | `Defs.lean` | definitions, main statements, black-box `Prop`s | — | P0 |
| M01 | `M01_Foundations.md` | `Foundations/*.lean` | copied from MR1949832: Wirtinger calculus, polar coordinates, Pompeiu formula and Cauchy transform, Weyl's lemma for `∂̄`, mean-value estimates | — | P0 |
| M02 | `M02_Bernstein.md` | `Bernstein/*.lean` | `𝓑_τ`: Phragmén–Lindelöf `|f(z)| ≤ ‖f‖e^{τ|Im z|}`, closure properties, the `sinc` functions, Cauchy/Bernstein estimates, normal families in `𝓑_τ` | p. 401, 413 | P1 |
| M03 | `M03_Carleson.md` | `Carleson/*.lean` | Carleson measures/sequences: dyadic tail sums, Poisson-integral bounds, counting for separated sequences, vertical shifts | pp. 401, 407, 409 | P1 |
| M04 | `M04_Jones.md` | `Jones/*.lean` | Jones' solution of `∂̄v = σ` in `ℂ⁺` [J]: weak equation, bound on the strip `0 ≤ Im z ≤ 2`, decay `O(|z|⁻²)`; layer-cake lemma `∫ e^{−P} dP ≤ 1` | pp. 409–410 | P1 |
| M05 | `M05_Lemma4.md` | `Lemma4/*.lean` | Lemma 4: kernel `sin ε w/(π ε w²)`, `u₁, u₂, u₃`; `lemma4`, `theoremOCS` | pp. 409–410 | P1 |
| M06 | `M06_Products.md` | `Products/*.lean` | genus-1 canonical products (convergence, zeros, `log|·|`); half-plane Blaschke products for separated Carleson sequences (convergence, `|B| ≳ ρ`, `|B'(λ)| ≍ 1/Im λ`) | pp. 406–408 | P2 |
| M07 | `M07_Lemma3.md` | `Lemma3/*.lean` | Lemma 3 (multiplier lemma): partition, barycentres, (4), (2), (3) | pp. 405–407 | P2 |
| M08 | `M08_Sampling.md` | `Sampling/*.lean` | Lemma 5, `D⁻ ≥ τ/π` for separated sampling sequences, Theorem 2 necessity | pp. 412–414 | P2 |
| M09 | `M09_InterpBasics.md` | `Interpolation/Basic.lean`, `Interpolation/OpenMapping.lean` | interpolation constant (open mapping), Beurling's Lemma 1, vertical shifts, restriction to `H^∞(ℂ_a^±)` | pp. 401, 403 | P3 |
| M10 | `M10_NecessityCarleson.md` | `Necessity/SepCarleson.lean` | interpolating for `H^∞` of a half-plane ⇒ separated + Carleson (finite Blaschke products, Schwarz–Pick, uniform separation ⇒ Carleson) | p. 403 | P3 |
| M11 | `M11_NecessityDensity.md` | `Necessity/Density.lean` | estimate (1) via Jensen; `D⁺(Λ) < τ/π` (assuming `BeurlingLemma2`) | pp. 403–405 | P3 |
| M12 | `M12_Potentials.md` | `Sufficiency/Potentials.lean` | `U_1(z) = π|Im z|`; Poisson identities; `Φ = log|F_A/B^±|` against `U_m` | pp. 407–408 | P4 |
| M13 | `M13_HA.md` | `Sufficiency/HA.lean` | the function `H_A`: averaged `m_R`, `G = F F_A`, estimate (5), perturbation of `Γ`, `|H_A|`, `|H_A'(λ_k)|` | pp. 407–408 | P4 |
| M14 | `M14_Sufficiency.md` | `Sufficiency/Theorem1.lean` | finite subsequences via Lemma 4 and Amar's extension; normal-family limit; `theorem1_sufficiency` | p. 410 | P4 |
| M15 | — | `Main.lean` | `theorem1`, `theorem2` and re-exports | — | P4 |
| M16 | `M16_WeakLimits.md` | `Beurling/WeakLimits.lean` | ultrafilter weak limits of translates; normal-family extraction; `K₀` l.s.c.; counting | [B] IV §1, V Lemma 1 | phase 2 |
| M17 | `M17_Stability.md` | `Beurling/Representation.lean`, `Beurling/Stability.lean` | Hahn–Banach representation; sampling constant l.s.c.; `beurling_stability`; removing a point; `theorem2_necessity` | [B] IV Thms 1, 4; p. 413 | phase 2 |
| M18 | `M18_Lemma2.md` | `Beurling/Lemma2.lean` | interpolating ⇒ not a uniqueness set; `ρ > 0`; `beurling_lemma2`; `theorem1_necessity_density` | [B] V Lemmas 3–5; p. 403 | phase 2 |
| M19 | `M19_SamplingSufficiency.md` | `Sampling/Sufficiency.lean` | Jensen uniqueness for `D⁻ > τ/π`; `theorem2_sufficiency` | [B] IV Thms 3, 5; p. 413 | phase 2 |

### Dependency graph

```
M00 ── M01 ─┬─ M02 ─┬─ M08 (Lemma 5, Thm 2 ⇒)
            │       ├─ M09 ─┬─ M10 (Thm 1 ⇒ sep+Carleson) ◄─ M06
            │       │       └─ M11 (Thm 1 ⇒ density)      ◄─ M03
            ├─ M03 ─┼─ M04 ── M05 (Lemma 4, TheoremOCS)
            │       └─ M07 (Lemma 3) ◄─ M06
            └─ M06 ── M12 ── M13 ◄─ M07
                              M14 ◄─ M13 M05 M02 M09
                              M15 ◄─ M14 M10 M11 M17 M18 M19
phase 2:  M16 ◄─ M02 M08 M09 M10      M17 ◄─ M16 M08      M18 ◄─ M16 M17 M09 M11      M19 ◄─ M16 M11
```

**Priority.** P1 (M01–M05) comes first, since it is what MR1949832 needs. Then P2: Lemma 3 and Theorem 2. Then P3: the necessity in Theorem 1. Then P4: the sufficiency in Theorem 1.

## 4. Known issues in the source (initial seeds; the verified list is `../NOTEBOOK.md`)

- **pp. 413–414, normalisation.** "It is enough to show `D⁻(Λ) ≥ τ`" and "assume `D⁻(Λ) = τ − ε`" should read `τ/π` and `(τ − ε)/π` (the theorem says `D⁻ > τ/π`, and the Phragmén–Lindelöf bound for `G` uses type `π·count/(R−2r)`).
- **p. 406, Lemma 3 (3).** The proof gives `log F − U − iV = ∫ H(t)/(z−t)² dt − ∫ H(t)/t² dt`. The real constant `c₀ = ∫ H/t²` must be absorbed by normalising `F` (by `e^{−c₀}` relative to the corrected sign of (4), NOTEBOOK N-23); otherwise (3) fails for large `|Im z|`, since `c₀ < 0`.
- **p. 408, `m = τ − ε − πw_A − πδ_A`.** With the paper's `U_m` one has `U_1(z) = π|Im z|`, and the Riesz measure of `U_m` is `2π m dx`, so harmonicity of `h = Φ + U_m − (τ−ε)|Im z|` forces `m = (τ−ε)/π − w_A − δ_A`. This is consistent with §5 (`m = ε/π − m_{Λ'}`) and with the bounds `w_{A,R} ≤ (τ−3ε)/π`, `δ_{A,R} ≤ ε/π`.
- **p. 407, `w_{A,R} = (1/R)∫_{−R}^{R}`.** This is twice an average; it should be `1/(2R)`, otherwise `w_{A,R} ≈ 2D⁺` and the bound `w_{A,R} ≤ (τ−3ε)/π` fails.
- **p. 408, "h is bounded on the real axis".** Not justified, and false for `F_A` as printed. A direct computation gives `h(z) = κ Re z + const`, with `κ = Σ_λ PV∫_{−1}^{1} P_{|η|}(t−ξ) dt/t` (`P` the Poisson kernel), and `κ ≠ 0` in general (e.g. `Λ = {1 + i}`). Fix: replace the convergence factors `e^{z Re(1/λ)}` of `F_A` by `e^{z c_λ}` with `c_λ = ∫(1 − χ_{[−1,1]}(t)) P_{|η|}(t − ξ) dt/t`, equivalently multiply `F_A` by `e^{−κz}`. To be verified by a referee.
- **p. 408, `|H_A(z)| ≃ e^{(τ−ε)|Im z|} σ(z, Γ)`.** It must refer to the zero set of `H_A`, i.e. `Λ` together with the perturbed `Γ`. (The product `F̃` itself converges absolutely: each factor is `1 + O(|z|/γ_k²)`.)
- **p. 401/406.** "`Γ = {γ_k} ∌ 0`" (printed with a slashed symbol): `0 ∉ Γ`.
- **p. 409, Lemma 4.** MR1949832 quotes it with `limsup = 0`; the proof gives this (M05).
- **p. 410.** The properties of Jones' formula are quoted from [J] without proof. M04 proves them; the key estimate on `ℝ` reduces to `∫ e^{−P} dP ≤ 1`.
- **p. 413, Lemma 5.** "for `σ(z, w) < 1`": the restriction is unnecessary (M02).
- **p. 403.** Beurling's Lemmas 1 and 2 are stated without proof. Lemma 1 is elementary (proved, M09); Lemma 2 is a hypothesis.
