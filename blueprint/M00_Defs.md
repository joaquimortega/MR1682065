# M00 — Definitions and main statements

**Lean files:** `OrtegaCerdaSeip/Defs.lean` (imports only Mathlib; copied verbatim into `OCSChallenge.lean`), `comparator/statements.lean` (main statements; proved in `OrtegaCerdaSeip/Main.lean` with the same names).

**Depends on:** Mathlib only.

## 1. Definitions and their fidelity to the paper

| Lean | Paper | Notes |
|---|---|---|
| `dbar f z = ½(f_x + i f_y)` | `∂̄` | Same as `OC.dbar` (MR1949832). |
| `IsWeakDbarSolMeasure u ν σ` | `∂̄u = μ`, `μ = σν` | `u ∈ L¹_loc`, `∫ u ∂̄α = −∫ α σ dν` for `α ∈ C_c^∞`. Same as `OC.IsWeakDbarSolMeasure`. |
| `IsTwoSidedCarleson ν` | two-sided Carleson measure (p. 409) | `ν(D(x,r)) ≤ K r` for `x ∈ ℝ`. Same as `OC.IsTwoSidedCarleson`. |
| `sigmaDist z ζ = |z−ζ|/(1+|z−ζ̄|)` | `σ(z, ζ)` (p. 401) | Note the conjugate in the denominator (400-dpi render). Symmetric. |
| `IsSeparated Λ` | separated (p. 401) | `∃ δ > 0, σ(a,b) ≥ δ` for `a ≠ b` in `Λ`. Equivalent to Euclidean separation together with pseudo-hyperbolic separation (`|a−b|/|a−b̄| ≥ δ'`) within each half-plane. |
| `IsTwoSidedCarlesonSeq Λ` | two-sided Carleson condition (p. 401) | `∑_{λ ∈ Λ ∩ D(x,r)} |Im λ| ≤ C r` (`ℝ≥0∞`-valued `tsum`). |
| `IsExpTypeLE τ f` | exponential type at most `τ` | `∀ ε > 0, ∃ C, |f(z)| ≤ C e^{(τ+ε)|z|}`, the standard definition (`limsup log M(r)/r ≤ τ`). |
| `MemBernstein τ f` | `f ∈ 𝓑_τ` (p. 401) | entire, type `≤ τ`, bounded on `ℝ`. |
| `IsInterpolating τ Λ` | interpolating for `𝓑_τ` (p. 401) | `∀ a` with `sup_Λ |a(λ)|e^{−τ|Im λ|} < ∞`, `∃ f ∈ 𝓑_τ`, `f = a` on `Λ`. |
| `IsInterpolatingWithConst τ Λ K` | interpolation constant `K(Λ) ≤ K` (p. 403) | the solution can be chosen with `sup_ℝ |f| ≤ K · sup_Λ |a|e^{−τ|Im|}`. |
| `IsSampling τ Λ` | sampling (p. 412) | `sup_ℂ |f|e^{−τ|Im z|} ≤ C sup_Λ |f|e^{−τ|Im λ|}` (`ℝ≥0∞` suprema). |
| `rect t r A`, `nPlus`, `nMinus` | `{t < x < t+r, |y| < A}`, `n^±_A(r)` | counts via `Set.encard` (`∞` allowed). |
| `upperDensity`, `lowerDensity` | `D^±(Λ) = lim_A lim_r n^±_A(r)/r` | `⨆_A limsup_r` resp. `⨆_A liminf_r`. `n^±_A(r)` is nondecreasing in `A`, so `lim_A = ⨆_A`. The inner limits exist for separated `Λ`, where they agree with `limsup`/`liminf`. For non-separated `Λ` they may not; the theorems never need them there (Theorem 1 assumes separation on the right; Theorem 2 passes to a separated `Λ'`). |
| `multU m C z` | `U(z)` of Lemma 3 (p. 405) | Bochner integral; integrable whenever `m` is bounded and measurable (to be proved in M07). |

## 2. Main statements (`comparator/statements.lean`)

See `blueprint/README.md` §1 for the table. Quantifier order follows the paper: constants (`C` in Lemma 4) are chosen after `ε, K` and before the measure, so they "depend only on `ε` and the Carleson constant".

Fidelity remarks.
- **Lemma 3.** `m ≃ 1` is `a ≤ m ≤ b` with `a > 0` and `m` measurable. The bound `π‖1/m‖_∞/|Im z|` is stated as `π/a/|Im z|`; with `a = ess inf m` this is the printed bound. Lemma 3 asserts the *existence* of `F`, so the normalisation of `F` needed for (3) (README §4) is internal to the proof. The harmonic conjugate `V` and the branch `L` of `log F` are existentially quantified, with `V(z̄) = −V(z)`, `L` holomorphic on `ℂ ∖ ℝ` and `exp L = F`.
- **Lemma 4.** "for any `x ∈ ℝ`" is kept. `u` is a specific function (the paper's explicit construction); at points where the right side is finite, the defining integrals converge absolutely.
- **`TheoremOCS`.** A verbatim copy of `OC.TheoremOCS`, so that MR1949832 can discharge its hypothesis by unfolding.
- **Theorem 1.** The equivalence is stated for every `Λ : Set ℂ` and `τ > 0`.

## 3. The external hypotheses

**`BeurlingLemma2`** is implied by Beurling's Lemma 2 [B, p. 353] as quoted on p. 403. That lemma gives `ρ(x, Λ) ≥ C(δ, k, τ)` with `ρ(x,Λ) = sup |φ(x)|`, the sup over `φ ∈ 𝓑_τ` vanishing on `Λ` with `|φ| ≤ 1` on `ℝ`. Some admissible `φ` then has `|φ(x)| ≥ C/2`, which is the `Prop` with `C/2`.
- **Caveat** (to record in NOTEBOOK): Beurling's lemmas are stated for real sequences in [B]. The paper applies them to complex `Λ` without comment. The `Prop` is the complex version, as used on p. 404.

**`BeurlingStability`** is the statement used on p. 413: "if `Λ` is a sampling sequence, then it is also a sampling sequence for a slightly bigger space `𝓑_{τ+δ}`", for separated `Λ` (the paper has just reduced to separated `Λ` by Lemma 5).
- **Source.** [B, Thm 4] concerns real sequences. For complex `Λ` the `Prop` is the paper's own extension of Beurling's theorem ("we may apply the same arguments", p. 413), not a quotation of [B].
- **Not vacuous.** It follows from Theorem 2 itself. A sampling `Λ` contains a separated `Λ''` with `D⁻(Λ'') > τ/π`. Choose `δ > 0` with `D⁻(Λ'') > (τ+δ)/π`; the (unformalized) sufficiency half at `τ + δ` makes `Λ'' ⊆ Λ`, hence `Λ`, sampling for `𝓑_{τ+δ}`. This argument does not use the `IsSeparated` hypothesis (referee rv2, F8). It shows consistency with Theorem 2, not an independent proof: the paper's necessity proof itself invokes this stability.

**Possible vacuity of `BeurlingLemma2`** (referee rv3, F2). Nothing in the project proves that the complex version of Beurling's Lemma 2 is true; [B] proves it for real sequences. If it were false, the results assuming it would be vacuous.

Both are explicit hypotheses of `theorem1`, `theorem1_necessity_density` and `theorem2_necessity` only. Every other main result is unconditional.
