# M18 — Beurling's Lemma 2 for complex sequences; Theorem 1 unconditional

**Lean file** (namespace `OCS`): `OrtegaCerdaSeip/Beurling/Lemma2.lean`.

**Source.** Beurling, *Collected Works* vol. 2, Ch. V §1, pp. 351–354:
- Lemma 1 (`K₀` is lower semicontinuous under weak limits);
- **Lemma 3** (`K₀(Λ) < ∞ ⇒ ρ(x, Λ) > 0` for `x ∉ Λ`). Its proof shows that an interpolating set is not a uniqueness set: otherwise it would also be sampling ("balayage possible"), and sampling survives the removal of one point (Ch. IV, Theorem 5), while the interpolating function for `δ_{λ₁}` vanishes on `Λ ∖ {λ₁}`;
- Lemma 4 (adding a point = the paper's Lemma 1, already `beurling_lemma1`, M09);
- **Lemma 5** (= the paper's Lemma 2, `BeurlingLemma2`): proof by contradiction with weak limits.

**Adaptation to complex `Λ`.** Beurling's Lemma 3 uses the *density characterization* of sampling (Ch. IV, Thm 5) only to see that sampling survives the removal of one point. Here that step is `IsSampling.diff_singleton` (M17 §5), which rests on the stability theorem `beurling_stability`. The rest of the argument carries over: weights `e^{-τ|Im λ|}` on the data, Euclidean separation from M10, and weak limits along ultrafilters (M16).

**Depends on:** M16 (`ulimSet` and its lemmas, `isInterpolatingWithConst_ulimSet`, `IsInterpolatingWithConst.isESep`, translation invariance), M17 (`IsSampling.diff_singleton`, `IsSamplingConst.eq_zero_of_eq_zero_on`), M09 (`beurling_lemma1`, `IsInterpolatingWithConst.one_le`, `isInterpolatingWithConst_empty_iff`, `IsInterpolatingWithConst.subset`), M10 (`IsInterpolatingWithConst.isSeparated`), M02 (`MemBernstein.norm_le`, `MemBernstein.norm_mul_exp_le`, `MemBernstein.abs_sub_le`, `MemBernstein.iSup_eq`, `MemBernstein.comp_sub_ofReal`), M11 (`theorem1_necessity_density`, to be renamed), M15 (`theorem1`, to be renamed). Mathlib: `dslope`, `Differentiable.dslope`/`DifferentiableAt.dslope` (entire), `AnalyticAt.analyticOrderAt`/`analyticOrderAt_eq_natCast` (finite order of a zero), `AnalyticOnNhd.eqOn_zero_of_preconnected_of_frequently_eq_zero` (identity theorem), `Set.Countable`.

**Exported to:** `Main.lean` (`theorem1`), comparator.

---

## 1. Interpolating sets are not uniqueness sets

**Lemma 1.1 (interpolating + uniqueness ⇒ sampling).** If `IsInterpolatingWithConst τ Λ K` and every `g ∈ 𝓑_τ` vanishing on `Λ` vanishes identically, then `IsSamplingConst τ Λ K` (with `K ≥ 0` coerced to `ℝ≥0`).

*Proof.* Let `f ∈ 𝓑_τ` and `B := sup_{λ∈Λ} |f(λ)| e^{-τ|Im λ|}` (in `ℝ≥0∞`). If `B = ∞` the inequality is trivial, unless `K = 0`; in that case `Λ = ∅` (`IsInterpolatingWithConst.one_le`), and the uniqueness hypothesis fails for `g = 1`. Otherwise interpolate the datum `f|_Λ` with `M = B`: there is `g ∈ 𝓑_τ`, `g = f` on `Λ`, `sup_ℝ |g| ≤ K B`. Uniqueness gives `f = g`, so `sup_ℂ |f| e^{-τ|Im|} = sup_ℝ |f| ≤ K B` (`MemBernstein.iSup_eq`). ∎

**Theorem 1.2 (Beurling's Lemma 3, first half, complex form).** Let `τ > 0`, `IsInterpolatingWithConst τ Λ K`. Then there is `φ ∈ 𝓑_τ`, not identically zero, vanishing on `Λ`.

*Proof.* If `Λ = ∅`, take `φ = 1`. Otherwise suppose every `g ∈ 𝓑_τ` vanishing on `Λ` is `0`. Then:
1. by Lemma 1.1, `Λ` is sampling for `𝓑_τ`;
2. `Λ` is separated (`IsInterpolatingWithConst.isSeparated`);
3. pick `w₁ ∈ Λ`; by `IsSampling.diff_singleton` (M17, via `beurling_stability`), `Λ ∖ {w₁}` is sampling;
4. interpolating the datum `a = indicator {w₁} (e^{τ|Im w₁|})` (bounded by `M = 1`) gives `φ₁ ∈ 𝓑_τ` with `φ₁(w₁) ≠ 0` and `φ₁ = 0` on `Λ ∖ {w₁}`;
5. a sampling set is a uniqueness set (`IsSamplingConst.eq_zero_of_eq_zero_on`), so `φ₁ ≡ 0`. Contradiction. ∎

**Lemma 1.3 (dividing out a zero, Beurling Lemma 3, second half).** Let `φ ∈ 𝓑_τ`, `φ ≢ 0`, `φ = 0` on `Λ`, and `y ∈ ℂ ∖ Λ`. Then there is `ψ ∈ 𝓑_τ` with `ψ = 0` on `Λ`, `sup_ℝ |ψ| ≤ 1` and `ψ(y) ≠ 0`.

*Proof.* `φ` has a zero of finite order `m` at `y` (identity theorem; `φ ≢ 0` entire). Put `ψ₀ := dslope^[m] φ y`, i.e. divide `m` times by `z − y`. Each step, `φ ↦ dslope φ y` with `φ(y) = 0`, preserves:
- entireness;
- vanishing on `Λ` (`y ∉ Λ`);
- `𝓑_τ`: for `|z − y| ≥ 1`, `|dslope φ y z| = |φ(z)|/|z − y| ≤ |φ(z)|`; on the closed unit disc around `y` it is bounded by continuity. This gives the exponential type (`IsExpTypeLE.of_bound`-style, or `memBernstein_of_norm_le`) and boundedness on `ℝ`.

Then `ψ₀(y) ≠ 0`. Normalize: `ψ := ψ₀ / sup_ℝ |ψ₀|` (positive, since `ψ₀ ≢ 0` on `ℝ`; otherwise `ψ₀ ≡ 0`). Alternatively induct on the order, without `dslope^[m]`. ∎

```lean
theorem IsInterpolatingWithConst.isSamplingConst_of_unique (hτ : 0 ≤ τ)
    (h : IsInterpolatingWithConst τ Λ K)
    (hu : ∀ g, MemBernstein τ g → (∀ w ∈ Λ, g w = 0) → ∀ z, g z = 0) :
    IsSamplingConst τ Λ K.toNNReal
theorem IsInterpolatingWithConst.exists_ne_zero (hτ : 0 < τ) (h : IsInterpolatingWithConst τ Λ K) :
    ∃ φ, MemBernstein τ φ ∧ (∀ w ∈ Λ, φ w = 0) ∧ ∃ z, φ z ≠ 0
theorem exists_rho_pos (hτ : 0 < τ) (h : IsInterpolatingWithConst τ Λ K) {y : ℂ} (hy : y ∉ Λ) :
    ∃ ψ, MemBernstein τ ψ ∧ (∀ w ∈ Λ, ψ w = 0) ∧ (∀ x : ℝ, ‖ψ x‖ ≤ 1) ∧ ψ y ≠ 0
```

## 2. Beurling's Lemma 2 (his Lemma 5)

**Theorem 2.1.** `BeurlingLemma2`.

*Proof.* Fix `τ, δ > 0` and `k`. Suppose no `C > 0` works. Then for each `n : ℕ` there are `Λ_n` with `IsInterpolatingWithConst τ Λ_n k`, `x_n ∈ ℝ` with `dist(x_n, Λ_n) ≥ δ`, and every `φ ∈ 𝓑_τ` vanishing on `Λ_n` with `|φ| ≤ 1` on `ℝ` has `|φ(x_n)| < 1/(n+1)`.

If some `Λ_n` is empty, `φ = 1` contradicts this. So all `Λ_n` are nonempty, and `k ≥ 1` (`IsInterpolatingWithConst.one_le`).

**Step 0 (translate).** `Λ'_n := Λ_n − x_n`. Interpolation with constant `k` is invariant under real translation (M16 §3). Now `dist(0, Λ'_n) ≥ δ`, and every `φ ∈ 𝓑_τ` vanishing on `Λ'_n` with `|φ| ≤ 1` on `ℝ` has `|φ(0)| < 1/(n+1)`. All `Λ'_n` are `s`-separated, `s = 1/(4k e^{2τ})` (`IsInterpolatingWithConst.isESep`).

**Step 1 (weak limit).** `𝒰` a free ultrafilter on `ℕ`, `Λ* := ulimSet 𝒰 Λ'`. Then:
- `Λ*` is `s`-separated (M16 2.3), hence countable;
- `dist(0, Λ*) ≥ δ` (M16 2.5), so `0 ∉ Λ*`;
- if `Λ* ≠ ∅`, `IsInterpolatingWithConst τ Λ* k` (M16 4.1).

**Step 2 (one more point).** Choose `y ∈ ℝ`, `y ≠ 0`, `(y : ℂ) ∉ Λ*` (the reals in `Λ*` are countable). Then `Λ* ∪ {y}` is interpolating with some constant `k'`:
- if `Λ* = ∅`, take `{y}` with `k' = 1` (constant functions; note `|a(y)| ≤ M` at a real point);
- otherwise, by `exists_rho_pos` for `Λ*` at `y` and `beurling_lemma1` (M09), `k' = (1 + 2k)/c` with `c = |ψ(y)| > 0`.

Then `0 ∉ Λ* ∪ {y}`, and `exists_rho_pos` for `Λ* ∪ {y}` at `0` gives `φ ∈ 𝓑_τ`, `|φ| ≤ 1` on `ℝ`, `φ = 0` on `Λ* ∪ {y}`, `φ(0) ≠ 0`.

**Step 3 (a decaying function).** `ψ := dslope φ y`, i.e. `φ(z)/(z − y)` with the removable singularity filled. Then:
- `ψ ∈ 𝓑_τ`, `ψ = 0` on `Λ*`, and `ψ(0) = φ(0)/(−y) ≠ 0`;
- for `|z − y| ≥ 1`, `|ψ(z)| e^{-τ|Im z|} ≤ 1/|z − y|` (Phragmén–Lindelöf for `φ`);
- `L := sup_ℝ |ψ| < ∞`.

**Step 4 (small on `Λ'_n`).** Claim: `ε_n := sup_{λ ∈ Λ'_n} |ψ(λ)| e^{-τ|Im λ|} → 0` along `𝒰`. Given `η > 0`, choose `R ≥ |y| + 1 + 1/η`. For `‖λ‖ > R`, the bound is `≤ η`. For `‖λ‖ ≤ R`: `𝒰`-eventually (W2) there is `z ∈ Λ*` with `‖λ − z‖ < η e^{-2τ}/L`. Then `ψ(z) = 0` and `MemBernstein.abs_sub_le` gives `|ψ(λ)| e^{-τ|Im λ|} ≤ η`.

**Step 5 (correct ψ on `Λ'_n`).** For `𝒰`-many `n`, `ε_n ≤ η`. Interpolate the datum `ψ|_{Λ'_n}` (bounded by `M = η`): `φ_n ∈ 𝓑_τ`, `φ_n = ψ` on `Λ'_n`, `sup_ℝ |φ_n| ≤ kη`. Then

  `χ_n := (ψ − φ_n)/(L + kη) ∈ 𝓑_τ`,

which vanishes on `Λ'_n`, has `|χ_n| ≤ 1` on `ℝ`, and

  `|χ_n(0)| ≥ (|ψ(0)| − kη)/(L + kη)`,

because `0 ∈ ℝ` gives `|φ_n(0)| ≤ kη`.

**Step 6 (contradiction).** Choose `η` with `(|ψ(0)| − kη)/(L + kη) ≥ |ψ(0)|/(2L) =: c₀ > 0`. The set of `n` with `ε_n ≤ η` is in `𝒰`, hence infinite (`𝒰` free). Take such an `n` with `1/(n+1) ≤ c₀`. Then `χ_n` contradicts Step 0. ∎

```lean
theorem beurling_lemma2 : BeurlingLemma2
```

## 3. Unconditional Theorem 1

Renames (statements otherwise unchanged; they record the paper's route):
- `Necessity/Density.lean`: `theorem1_necessity_density (hB : BeurlingLemma2) …` becomes **`theorem1_necessity_density_of_beurlingLemma2`**;
- `Main.lean`: `theorem1 (hB : BeurlingLemma2) …` becomes **`theorem1_of_beurlingLemma2`**.

New, with the *original* names and without the hypothesis:

```lean
-- Beurling/Lemma2.lean
theorem theorem1_necessity_density {τ : ℝ} (hτ : 0 < τ) (Λ : Set ℂ) (h : IsInterpolating τ Λ) :
    upperDensity Λ < ENNReal.ofReal (τ / Real.pi) :=
  theorem1_necessity_density_of_beurlingLemma2 beurling_lemma2 hτ Λ h
-- Main.lean
theorem theorem1 {τ : ℝ} (hτ : 0 < τ) (Λ : Set ℂ) :
    IsInterpolating τ Λ ↔
      IsSeparated Λ ∧ IsTwoSidedCarlesonSeq Λ ∧ upperDensity Λ < ENNReal.ofReal (τ / Real.pi)
```

(Copy the exact hypothesis list of the existing `theorem1_necessity_density`.)

## 4. Implementation notes

`OrtegaCerdaSeip/Beurling/Lemma2.lean` (300 lines) adapts the complete Lean draft written by referee rv5 while checking this blueprint (`reviews/rv5_M18_M19.md`, Appendix A). The draft stubbed `IsSampling.diff_singleton` with `sorry`; the merged M17 lemma replaced the stub.

- `MemBernstein.dslope_mem (hτ : 0 ≤ τ) (hφ : MemBernstein τ φ) (y : ℂ) : MemBernstein τ (dslope φ y)` is not in the blueprint. The blueprint uses it twice without stating it (rv5 [GAP]).
- Lemma 1.3 is `IsInterpolatingWithConst.exists_rho_pos`. It divides by `(z − y)^{order}` via `(Function.swap dslope y)^[p.order] φ`, using `HasFPowerSeriesAt.eq_pow_order_mul_iterate_dslope` and `iterate_dslope_fslope_ne_zero`. It normalises by `M + 1` rather than by the supremum. The blueprint's `dslope^[m]`, `Differentiable.dslope` and `DifferentiableAt.dslope` are not Lean names (rv5 [LEAN]).
- In Theorem 1.2, `IsSamplingConst.eq_zero_of_eq_zero_on` (M17) took the unused `_hτ` second (deleted in the lint pass of 2026-11-04).
- In Theorem 2.1, Step 2 gives the empty limit set the constant `0` (`isInterpolatingWithConst_empty`). Step 6 takes `η = |ψ(0)|/(3k)`.
- `theorem1_necessity_density` is here. `theorem1` (unconditional) and `theorem1_of_beurlingLemma2` are in `Main.lean`.
