# M08 — Lemma 5 and the necessity in Theorem 2

**Lean files** (namespace `OCS`, all statements compiled, proofs `sorry`):
- `OrtegaCerdaSeip/Sampling/Lemma5.lean`: sampling constants, separation, a maximal separated subset, **`lemma5`**;
- `OrtegaCerdaSeip/Sampling/Density.lean`: the test function of p. 414, the counting estimate, `D⁻(Λ) ≥ τ/π`, **`theorem2_necessity_le`**, **`theorem2_necessity`**.

**Paper:** §6, pp. 412–414 (sampling sequences, `D⁻`, Theorem 2, Lemma 5 and its proof, the necessity proof).

**Depends on:**
- M00 (`Defs.lean`): `IsSampling`, `IsSeparated`, `sigmaDist`, `MemBernstein`, `rect`, `nMinus`, `lowerDensity`, `BeurlingStability`.
- M02 (exact names):
  - `MemBernstein.iSup_eq`, `MemBernstein.iSup_ne_top`, `MemBernstein.norm_mul_exp_le`, `MemBernstein.abs_sub_le_sigmaDist` (Lemma 5);
  - `MemBernstein.mono`, `MemBernstein.mul`, `MemBernstein.const_mul`, `memBernstein_csinc`, `memBernstein_sineProduct`, `norm_le_mul_exp_abs_im` (or `MemBernstein.norm_le`), `norm_csinc_mul_sub_le`, `csinc_mul_sub_self`, `sineProduct_eq_zero`, `exists_max_sineProduct` (density).
- Mathlib:
  - Zorn: `zorn_subset` (or Teichmüller–Tukey `IsOfFiniteCharacter.exists_maximal`).
  - Order/`ℝ≥0∞`: `le_iSup`, `le_iInf`, `iSup₂_le`, `Filter.le_liminf_of_le`, `ENNReal.le_div_iff_mul_le`, `ENNReal.ofReal_mul'`, `ENNReal.ofReal_lt_ofReal_iff`, `ENNReal.ofReal_lt_ofReal_iff_of_nonneg`, `ENNReal.ofReal_le_ofReal`, `ENNReal.ofReal_of_nonpos`, `ENNReal.ofReal_toReal`, `ENNReal.continuous_ofReal`.
  - Counting: `Set.Finite.encard_eq_coe_toFinset_card`, `Set.encard_eq_top_iff`, `Set.Finite.mem_toFinset`.
  - Limits: `le_of_tendsto`, `Ioo_mem_nhdsGT`, `nhdsWithin_le_nhds`.
  - Geometry: `Complex.abs_re_le_norm`, `Complex.abs_im_le_norm`.

**Exported to M15 (`Main.lean`):** `lemma5`, `theorem2_necessity_le`, `theorem2_necessity`, with **exactly** the statements of `comparator/statements.lean`. They are declared here; `Main.lean` must re-export them, not redeclare them (same names).

---


> **Correction (2026-11-01, project lead).** The paper's distance is `σ(z, ζ) = |z − ζ|/(1 + |z − ζ̄|)` (checked on a 400-dpi render of p. 401; the bar over `ζ` is invisible at 110 dpi). `Defs.sigmaDist` now uses it. `σ`-separation is Euclidean separation plus pseudo-hyperbolic separation in each half-plane (`IsSeparated.isHypSeparated`, M06). Statements below that assumed `σ = |z−ζ|/(1+|z−ζ|)` have been adjusted.

## 0. The paper

All formulas below were read from the page images (pp. 412–414).

**p. 412.** "We say that `Λ = {λ_k} ⊂ ℂ` is a *sampling sequence* for `𝓑_τ` if the inequality

`sup_{z∈ℂ} |f(z)| e^{−τ|Im|} ≲ sup_{λ∈Λ} |f(λ)| e^{−τ|Im λ|}`

holds for all `f ∈ 𝓑_τ`." (Sic: `|Im|` for `|Im z|`.)

**p. 413.** "Suppose `Λ` is separated. Denote by `n⁻_A(r)` the minimum number of points from `Λ` to be found in a rectangle of the form `{z = x + iy : t < x < t + r, |y| < A}`, where `t` is any real number. The lower uniform density of `Λ` is defined to be `D⁻(Λ) = lim_{A→∞} lim_{r→∞} n⁻_A(r)/r`."

"**Theorem 2.** A sequence `Λ` is sampling for `𝓑_τ` if and only if there exists a separated subsequence `Λ' ⊂ Λ` such that `D⁻(Λ') > τ/π`."

The sufficiency is omitted in the paper ("in essence identical to Beurling's proof", [B, p. 346]).

"**Lemma 5.** If `Λ` is a sampling sequence for `𝓑_τ`, then there exists a separated subsequence `Λ' ⊂ Λ` which is also a sampling sequence for `𝓑_τ`."

"*Proof.* The lemma is a consequence of a basic Bernstein-type inequality for functions `f ∈ 𝓑_τ`:

`||f(z)| e^{−τ|Im z|} − |f(w)| e^{−τ|Im w|}| ≲ σ(z, w) ‖f‖,   for σ(z, w) < 1.`

[gradient argument: M02 §0] ∎"

"We may assume from now on that `Λ` itself is separated. Since for any `x ∈ ℝ` the operator `T_x : 𝓑_τ → 𝓑_τ` defined as `T_x f(z) = f(z − x)` is an isometry, we may apply the same arguments as in [B, Theorem 4, p. 345] and conclude that if `Λ` is a sampling sequence, then it is also a sampling sequence for a slightly bigger space `𝓑_{τ+δ}`. Therefore, in order to prove the theorem it is enough to show that `D⁻(Λ) ≥ τ`."

**p. 414.** "We finally prove the inequality `D⁻(Λ) ≥ τ`. We assume to the contrary that `D⁻(Λ) = τ − ε` for some `ε > 0` and show that this leads to a contradiction. Set `S_r(t, R) = {x + iy ∈ ℂ : t ≤ x < t + R, |y| < r}` and

`G(z) = ∏_{λ_k ∈ S_r(t,R)} sin(π(z − λ_k)/(R − 2r)),`

for `R > 2r > 0`. Take `x*` to be the maximum of `|G(x)|` in the interval `[t + r, t + R − r)`, and note that `x*` is in fact a global maximum of `|G(x)|` since `|G(x)|` is an `(R − 2r)`-periodic function. Define

`f(z) = (G(z)/G(x*)) · (sin δ(z − x*))/(δ(z − x*)),`

where `δ = ε/2`. By our assumption `D⁻(Λ) = τ − ε`, we can find a `t ∈ ℝ` and `R > 2r` such that `G` is of type less than `τ − δ`. By the Phragmén–Lindelöf principle, `|G(z)| ≤ |G(x*)| e^{(τ−δ)|Im z|}` for all `z`, and so `‖f‖ = 1` and

`|f(λ_k)| e^{−τ|Im λ_k|} ≤ 1/(δr).`

Since `r` can be chosen arbitrarily big, we have reached a contradiction."

---

## 1. Detailed proof

Notation: `h_f(z) := |f(z)| e^{−τ|Im z|}`. In `Defs.lean`:
- `IsSampling τ Λ` is `∃ C : ℝ≥0, ∀ f, MemBernstein τ f → ⨆_{z∈ℂ} ofReal(h_f z) ≤ C · ⨆_{w∈Λ} ofReal(h_f w)`;
- `rect t r A = {t < Re z < t + r, |Im z| < A}`;
- `nMinus Λ A r = ⨅_t encard(Λ ∩ rect t r A)` (in `ℝ≥0∞`);
- `lowerDensity Λ = ⨆_A liminf_{r→∞} nMinus Λ A r / ofReal r`.

### 1.1 Sampling constants (`Lemma5.lean`)

`IsSamplingConst τ Λ C` is the body of `IsSampling`, so `IsSampling τ Λ ↔ ∃ C, IsSamplingConst τ Λ C` is `Iff.rfl`.

**Lemma 1.1 (`IsSamplingConst.norm_mul_exp_le`, real form).** If `IsSamplingConst τ Λ C`, `f ∈ 𝓑_τ`, `0 ≤ B` and `h_f(w) ≤ B` for all `w ∈ Λ`, then `h_f(z) ≤ C B` for all `z ∈ ℂ`.

*Proof.* `⨆_{w∈Λ} ofReal(h_f w) ≤ ofReal B` (`iSup₂_le`). So `ofReal(h_f z) ≤ ⨆_ℂ ≤ C · ofReal B = ofReal(C B)` (`ENNReal.ofReal_mul`, `ENNReal.ofReal_coe_nnreal`). Since `C B ≥ 0`, `ENNReal.ofReal_le_ofReal_iff` gives the claim. `0 ≤ B` is needed: for `Λ = ∅` and `B < 0` the hypothesis is vacuous but the conclusion `h_f z ≤ C B < 0` is false. ∎

### 1.2 Separation (`Lemma5.lean`)

Separation is used directly in the distance `σ(z, w) = |z − w|/(1 + |z − w̄|)` of `IsSeparated`; there is no reduction to Euclidean separation. Euclidean separation does **not** imply `IsSeparated`: `Λ = {i4^k, 1 + i4^k : k ≥ 1}` has Euclidean separation 1, but `σ(i4^k, 1 + i4^k) = 1/(1 + √(1 + 4·16^k)) → 0`. (An earlier version of this blueprint had a Lemma 1.2 `isSeparated_iff_exists_le_norm_sub` claiming the converse. It was written for the misread `σ = |z − w|/(1 + |z − w|)`, is false for the paper's `σ`, and has been removed from the scaffold; referee rv2, F2.)

**Lemma 1.2 (`sigmaDist_comm`).** `σ(z, w) = σ(w, z)`.

*Proof.* `|z − w| = |w − z|`, and `|z − w̄| = |conj(z − w̄)| = |z̄ − w| = |w − z̄|`. ∎

**Lemma 1.3 (`exists_maximal_separated_subset`).** For `η > 0` there is `Λ' ⊆ Λ` with `σ(a, b) ≥ η` for distinct `a, b ∈ Λ'`, and such that every `w ∈ Λ` has some `w' ∈ Λ'` with `σ(w, w') < η`.

*Proof.* Let `𝒮 = {T ⊆ Λ | ∀ a ≠ b ∈ T, η ≤ σ(a, b)}`, ordered by inclusion.
- `∅ ∈ 𝒮`.
- The union of a chain in `𝒮` is in `𝒮`: two distinct points of the union lie in members `T₁, T₂` of the chain, and the larger of the two contains both.
- `zorn_subset` gives a maximal `Λ' ∈ 𝒮`.
- Suppose some `w ∈ Λ` had `σ(w, w') ≥ η` for all `w' ∈ Λ'`.
  - Then `w ∉ Λ'`: otherwise `w' = w` gives `0 = σ(w, w) ≥ η > 0`.
  - `insert w Λ' ∈ 𝒮`. Pairs `(w, w')` are covered by the assumption, and pairs `(w', w)` by `σ(w', w) = σ(w, w')` (Lemma 1.2).
  - So `insert w Λ'` strictly contains `Λ'`, contradicting maximality. ∎

Only symmetry and `σ(w, w) = 0` are used; `σ` need not satisfy the triangle inequality. (Mathlib's `Metric.IsCover.of_maximal_isSeparated` is for a metric, and its strict/closed conventions `ε < edist`, `edist ≤ ε` do not match the `≥ η` / `< η` pair needed here. The direct Zorn argument is short.)

### 1.3 Lemma 5 (`Lemma5.lean`)

**Lemma 1.4 (`IsSamplingConst.of_forall_exists_near`).** Let `0 ≤ τ`, `IsSamplingConst τ Λ C`, `0 ≤ η`, `C · 8e^{2τ} · η ≤ 1/2`, and suppose every `w ∈ Λ` has a `w' ∈ Λ'` with `σ(w, w') < η`. Then `IsSamplingConst τ Λ' (2C)`.

*Proof.* Let `f ∈ 𝓑_τ`.
1. **Set-up.** Put `S := ⨆_{z∈ℂ} ofReal(h_f z)`. It is finite (M02 `MemBernstein.iSup_ne_top`). Put `M := S.toReal ≥ 0`; then `h_f(z) ≤ M` for all `z`. In particular `|f(x)| = h_f(x) ≤ M` on `ℝ`, so `M` is an admissible bound in M02.
2. **`T' := ⨆_{w'∈Λ'} ofReal(h_f w')` is finite**, since `T' ≤ S`. Put `T := T'.toReal`, so `h_f(w') ≤ T` for `w' ∈ Λ'`.
3. **For `w ∈ Λ`**, pick `w' ∈ Λ'` with `σ(w, w') < η`. The Bernstein-type inequality in `σ`-form (M02 `MemBernstein.abs_sub_le_sigmaDist` with the bound `M`) gives

   `h_f(w) ≤ h_f(w') + 8e^{2τ} M σ(w, w') ≤ T + 8e^{2τ} M η.`
4. **Lemma 1.1** with `B := T + 8e^{2τ}Mη ≥ 0` gives `h_f(z) ≤ C T + C · 8e^{2τ} η · M ≤ C T + M/2` for all `z`.
5. **Take the supremum over `z`:** `M ≤ CT + M/2`, i.e. `M ≤ 2CT` (in `ℝ`; use `ENNReal.ofReal_toReal` and `iSup_le` to pass from pointwise bounds to `M`).
6. **Back to `ℝ≥0∞`:** `S = ofReal M ≤ ofReal(2CT) = (2C) · T'`.

If `Λ = ∅`, step 4 gives `M ≤ 0` directly and the conclusion is trivial. ∎

**Theorem (`lemma5`, Lemma 5, p. 413).** `0 < τ`, `IsSampling τ Λ` ⇒ there is `Λ' ⊆ Λ`, `IsSeparated Λ'`, `IsSampling τ Λ'`.

*Proof.* Let `C` be a sampling constant. Put `η := 1/(16(C + 1)e^{2τ}) > 0`, so that `C · 8e^{2τ} · η = C/(2(C + 1)) ≤ 1/2`.
- Lemma 1.3 gives `Λ'`. It is `σ`-separated with constant `η`, which is literally `IsSeparated Λ'` (the triple `⟨η, hη0, hsep⟩`).
- Lemma 1.4 gives the sampling constant `2C`.

(Script §5.1, typechecked against the current scaffold.) ∎

*Remark.* The paper's `≲` hides the constant; here the separation constant `η` depends only on `C` and `τ`, and the new sampling constant is `2C`.

### 1.4 The test function (`Density.lean`)

Fix a finite set `s ⊆ ℂ` (`= Λ ∩ rect t R r`), `P > 0` (`= R − 2r`), `δ > 0`, and `x₀ ∈ ℝ` with `G(x₀) ≠ 0` and `|G(x)| ≤ |G(x₀)|` on `ℝ`, where `G = sineProduct s P` (M02 `exists_max_sineProduct`). Let

`f := samplingTestFn s P δ x₀ = G(z)/G(x₀) · csinc(δ(z − x₀))`.

1. **`samplingTestFn_self`:** `f(x₀) = G(x₀)/G(x₀) · csinc 0 = 1` (needs `G(x₀) ≠ 0`; M02 `csinc_mul_sub_self`).
2. **`samplingTestFn_eq_zero`:** for `w ∈ s`, `G(w) = 0` (M02 `sineProduct_eq_zero`), so `f(w) = 0`. This holds even if `G(x₀) = 0`, by the junk value `0/0 = 0`.
3. **`memBernstein_samplingTestFn`:** `f ∈ 𝓑_{π|s|/P + δ}`. Indeed `G ∈ 𝓑_{π|s|/P}` (M02 `memBernstein_sineProduct`), so `G(x₀)⁻¹ G ∈ 𝓑_{π|s|/P}` (`MemBernstein.const_mul`), and `csinc(δ(· − x₀)) ∈ 𝓑_δ` (`memBernstein_csinc`, `0 ≤ δ`). Conclude with `MemBernstein.mul`.
4. **`norm_samplingTestFn_le`:** for `z ≠ x₀`, `|f(z)| ≤ e^{(π|s|/P + δ)|Im z|}/(δ|z − x₀|)`.
   - Phragmén–Lindelöf for `G` (type `π|s|/P ≥ 0`, bound `|G(x₀)|` on `ℝ`; M02 `norm_le_mul_exp_abs_im`): `|G(z)| ≤ |G(x₀)| e^{(π|s|/P)|Im z|}`.
   - `|csinc(δ(z − x₀))| ≤ e^{δ|Im z|}/(δ|z − x₀|)` (M02 `norm_csinc_mul_sub_le`).
   - Multiply, and divide by `|G(x₀)| > 0`.

### 1.5 Geometry (`Density.lean`)

**Lemma 1.5 (`le_norm_sub_of_notMem_rect`).** If `x₀ ∈ [t + r, t + R − r]` and `w ∉ rect t R r`, then `r ≤ |w − x₀|`.

*Proof.* `w ∉ rect t R r` means `Re w ≤ t`, or `Re w ≥ t + R`, or `|Im w| ≥ r`.
- If `Re w ≤ t`: `|w − x₀| ≥ x₀ − Re w ≥ (t + r) − t = r`.
- If `Re w ≥ t + R`: `|w − x₀| ≥ Re w − x₀ ≥ (t + R) − (t + R − r) = r`.
- If `|Im w| ≥ r`: `|w − x₀| ≥ |Im(w − x₀)| = |Im w| ≥ r`.

No sign condition on `r` is needed. (Script §5.1.) ∎

With the open rectangle the boundary points `Re w = t` are outside it. They are still at distance `≥ r` from `x₀`. So the paper's half-open `S_r(t,R)` is not needed, and the rectangles are exactly those of `nMinus`.

### 1.6 The key estimate (`Density.lean`)

**Lemma 1.6 (`IsSamplingConst.mul_le_of_rect`).** Let `IsSamplingConst τ Λ C`, `δ > 0`, `2r < R`, let `Λ ∩ rect t R r` be finite with `N` points, and suppose `πN/(R − 2r) + δ ≤ τ`. Then `δ r ≤ C`.

*Proof.* If `r ≤ 0` then `δr ≤ 0 ≤ C`. Let `r > 0`, `P := R − 2r > 0`, `s := Λ ∩ rect t R r` (as a `Finset`).
1. **The point `x₀`.** M02 `exists_max_sineProduct s hP (t + r)` gives `x₀ ∈ [t + r, t + r + P] = [t + r, t + R − r]` with `G(x₀) ≠ 0` and `|G| ≤ |G(x₀)|` on `ℝ`.
2. **`f ∈ 𝓑_τ`.** `f := samplingTestFn s P δ x₀ ∈ 𝓑_{πN/P + δ} ⊆ 𝓑_τ` (§1.4.3 and `MemBernstein.mono`).
3. **Bound on `Λ`.** For `w ∈ Λ`:
   - if `w ∈ rect t R r` then `w ∈ s` and `f(w) = 0` (§1.4.2), so `h_f(w) = 0 ≤ 1/(δr)`;
   - otherwise `|w − x₀| ≥ r > 0` (Lemma 1.5), so `w ≠ x₀`, and by §1.4.4

     `h_f(w) ≤ e^{(πN/P + δ − τ)|Im w|}/(δ|w − x₀|) ≤ 1/(δ|w − x₀|) ≤ 1/(δr)`,

     since `πN/P + δ − τ ≤ 0`.
4. **Conclusion.** Lemma 1.1 with `B = 1/(δr)`, at `z = x₀`: `1 = h_f(x₀) ≤ C/(δr)`, i.e. `δr ≤ C`.

(Script §5.3.) ∎

This is the paper's p. 414 argument with the contradiction made explicit: the sampling constant `C` bounds `δr` for every rectangle that is too sparse.

### 1.7 Counting (`Density.lean`)

**Lemma 1.7 (`IsSamplingConst.ofReal_le_nMinus`).** Let `IsSamplingConst τ Λ C`, `δ > 0`, `C < δA` and `2A < R`. Then

`ofReal((τ − δ)(R − 2A)/π) ≤ nMinus Λ A R`.

*Proof.* `nMinus Λ A R = ⨅_t encard(Λ ∩ rect t R A)`, so it suffices to bound every term (`le_iInf`).
- **Infinite case:** if `Λ ∩ rect t R A` is infinite, its `encard` is `⊤`.
- **Finite case:** let it be finite with `N` points (`Set.Finite.encard_eq_coe_toFinset_card`). If `N < (τ − δ)(R − 2A)/π`, then `πN < (τ − δ)(R − 2A)`, i.e. `πN/(R − 2A) + δ < τ`. Lemma 1.6 (with `r = A`) gives `δA ≤ C`, contradicting `C < δA`. So `N ≥ (τ − δ)(R − 2A)/π` and `ofReal((τ − δ)(R − 2A)/π) ≤ N`.

(Script §5.2.) ∎

### 1.8 `D⁻(Λ) ≥ τ/π` (`Density.lean`)

**Theorem 1.8 (`ofReal_div_pi_le_lowerDensity`).** If `IsSampling τ Λ` then `ofReal(τ/π) ≤ lowerDensity Λ`. No separation is assumed.

*Proof.* If `τ ≤ 0` the left side is `0`. Let `τ > 0` and `C` a sampling constant.
1. **Claim: for every `0 < δ < τ`, `ofReal((τ − 2δ)/π) ≤ lowerDensity Λ`.** Put `A := (C + 1)/δ`, so `δA = C + 1 > C`.
   - `lowerDensity Λ ≥ liminf_R nMinus Λ A R/ofReal R` (`le_iSup`).
   - For `R > 2A` and `R ≥ 2A(τ − δ)/δ`, Lemma 1.7 gives

     `nMinus Λ A R / ofReal R ≥ ofReal((τ − δ)(R − 2A)/(πR)) ≥ ofReal((τ − 2δ)/π)`.

     The last step is `(τ − δ)(R − 2A) ≥ (τ − 2δ)R ⟺ δR ≥ 2A(τ − δ)`. The division step uses `ENNReal.le_div_iff_mul_le` and `ENNReal.ofReal_mul'`.
   - Hence `liminf ≥ ofReal((τ − 2δ)/π)` (`Filter.le_liminf_of_le`, eventually in `atTop`).
2. **`δ → 0⁺`.** `ofReal((τ − 2δ)/π) → ofReal(τ/π)` (continuity of `ENNReal.ofReal`), and step 1 holds for `δ ∈ (0, τ)` (`Ioo_mem_nhdsGT`). `le_of_tendsto` concludes.

(Script §5.4.) ∎

The paper's normalisation: `G` has type `πN/(R − 2r)` and `N ≈ D⁻ · R`, so the threshold is `πD⁻` vs `τ`, i.e. `D⁻ ≥ τ/π`. The printed "`D⁻(Λ) ≥ τ`" and "`D⁻(Λ) = τ − ε`" must read `τ/π` and `(τ − ε)/π` (§3).

### 1.9 Theorem 2, necessity (`Density.lean`)

**`theorem2_necessity_le`** (unconditional). `lemma5` gives `Λ' ⊆ Λ` separated and sampling; Theorem 1.8 applied to `Λ'` gives `ofReal(τ/π) ≤ D⁻(Λ')`. (Script §5.1.)

**`theorem2_necessity`** (assuming `BeurlingStability`).
- `lemma5` gives `Λ'` separated and sampling for `𝓑_τ`.
- `hB τ hτ Λ' hsep hsamp` gives `δ > 0` with `IsSampling (τ + δ) Λ'`.
- Theorem 1.8 at `τ + δ`: `ofReal((τ + δ)/π) ≤ D⁻(Λ')`.
- `ofReal(τ/π) < ofReal((τ + δ)/π)` by `ENNReal.ofReal_lt_ofReal_iff` (needs `0 < (τ + δ)/π`) and `τ/π < (τ + δ)/π`.

(Script §5.1.) ∎

---

## 2. Lean statements

Namespace `OCS`; `open MeasureTheory Metric Set Complex Filter Topology`, `open scoped ENNReal NNReal ComplexConjugate`. Proofs `sorry`, except `isSampling_iff_exists_isSamplingConst` (`Iff.rfl`).

### 2.1 `Sampling/Lemma5.lean` (imports `OrtegaCerdaSeip.Bernstein.Estimate`)

```lean
def IsSamplingConst (τ : ℝ) (Λ : Set ℂ) (C : ℝ≥0) : Prop :=
  ∀ f : ℂ → ℂ, MemBernstein τ f →
    (⨆ z : ℂ, ENNReal.ofReal (‖f z‖ * Real.exp (-τ * |z.im|))) ≤
      C * ⨆ w ∈ Λ, ENNReal.ofReal (‖f w‖ * Real.exp (-τ * |w.im|))

theorem isSampling_iff_exists_isSamplingConst {τ : ℝ} {Λ : Set ℂ} :
    IsSampling τ Λ ↔ ∃ C, IsSamplingConst τ Λ C                          -- Iff.rfl

theorem IsSamplingConst.norm_mul_exp_le {τ : ℝ} {Λ : Set ℂ} {C : ℝ≥0}
    (h : IsSamplingConst τ Λ C) {f : ℂ → ℂ} (hf : MemBernstein τ f) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ w ∈ Λ, ‖f w‖ * Real.exp (-τ * |w.im|) ≤ B) (z : ℂ) :
    ‖f z‖ * Real.exp (-τ * |z.im|) ≤ C * B

/-- `σ` is symmetric: `|z − w̄| = |w − z̄|`. -/
theorem sigmaDist_comm (z w : ℂ) : sigmaDist z w = sigmaDist w z

/-- A maximal `η`-separated subset for `σ` (Zorn): its points are `σ`-separated by `η`, and every
point of `Λ` is within `σ`-distance `η` of it. -/
theorem exists_maximal_separated_subset (Λ : Set ℂ) {η : ℝ} (hη : 0 < η) :
    ∃ Λ' ⊆ Λ, (∀ a ∈ Λ', ∀ b ∈ Λ', a ≠ b → η ≤ sigmaDist a b) ∧
      ∀ w ∈ Λ, ∃ w' ∈ Λ', sigmaDist w w' < η

/-- If every point of a sampling set `Λ` is `σ`-close (within `η`) to `Λ'` and
`8 C e^{2τ} η ≤ 1/2`, then `Λ'` is sampling with constant `2C` (uses
`MemBernstein.abs_sub_le_sigmaDist`). -/
theorem IsSamplingConst.of_forall_exists_near {τ η : ℝ} (hτ : 0 ≤ τ) {C : ℝ≥0} {Λ Λ' : Set ℂ}
    (h : IsSamplingConst τ Λ C) (hη : 0 ≤ η) (hCη : (C : ℝ) * (8 * Real.exp (2 * τ)) * η ≤ 1 / 2)
    (hnear : ∀ w ∈ Λ, ∃ w' ∈ Λ', sigmaDist w w' < η) : IsSamplingConst τ Λ' (2 * C)

/-- **Lemma 5** (p. 413). A sampling sequence contains a separated sampling subsequence. -/
theorem lemma5 {τ : ℝ} (hτ : 0 < τ) (Λ : Set ℂ) (h : IsSampling τ Λ) :
    ∃ Λ' ⊆ Λ, IsSeparated Λ' ∧ IsSampling τ Λ'
```

### 2.2 `Sampling/Density.lean` (imports `Sampling.Lemma5`, `Bernstein.Sinc`)

```lean
def samplingTestFn (s : Finset ℂ) (P δ x₀ : ℝ) (z : ℂ) : ℂ :=
  sineProduct s P z / sineProduct s P x₀ * csinc (δ * (z - x₀))

theorem samplingTestFn_self (s : Finset ℂ) (P δ x₀ : ℝ) (h : sineProduct s P x₀ ≠ 0) :
    samplingTestFn s P δ x₀ x₀ = 1
theorem samplingTestFn_eq_zero (s : Finset ℂ) (P δ x₀ : ℝ) {w : ℂ} (hw : w ∈ s) :
    samplingTestFn s P δ x₀ w = 0
theorem memBernstein_samplingTestFn (s : Finset ℂ) {P δ : ℝ} (hP : 0 < P) (hδ : 0 ≤ δ) (x₀ : ℝ) :
    MemBernstein (Real.pi * s.card / P + δ) (samplingTestFn s P δ x₀)
theorem norm_samplingTestFn_le (s : Finset ℂ) {P δ x₀ : ℝ} (hP : 0 < P) (hδ : 0 < δ)
    (hmax : ∀ x : ℝ, ‖sineProduct s P x‖ ≤ ‖sineProduct s P x₀‖)
    (hne : sineProduct s P x₀ ≠ 0) {z : ℂ} (hz : z ≠ x₀) :
    ‖samplingTestFn s P δ x₀ z‖ ≤ Real.exp ((Real.pi * s.card / P + δ) * |z.im|) / (δ * ‖z - x₀‖)
theorem le_norm_sub_of_notMem_rect {t R r x₀ : ℝ} (hx₀ : x₀ ∈ Icc (t + r) (t + R - r)) {w : ℂ}
    (hw : w ∉ rect t R r) : r ≤ ‖w - x₀‖

theorem IsSamplingConst.mul_le_of_rect {τ δ r R t : ℝ} {Λ : Set ℂ} {C : ℝ≥0}
    (hC : IsSamplingConst τ Λ C) (hδ : 0 < δ) (hR : 2 * r < R) (hfin : (Λ ∩ rect t R r).Finite)
    (htype : Real.pi * hfin.toFinset.card / (R - 2 * r) + δ ≤ τ) : δ * r ≤ C
theorem IsSamplingConst.ofReal_le_nMinus {τ δ A R : ℝ} {Λ : Set ℂ} {C : ℝ≥0}
    (hC : IsSamplingConst τ Λ C) (hδ : 0 < δ) (hA : (C : ℝ) < δ * A) (hR : 2 * A < R) :
    ENNReal.ofReal ((τ - δ) * (R - 2 * A) / Real.pi) ≤ nMinus Λ A R
theorem ofReal_div_pi_le_lowerDensity {τ : ℝ} {Λ : Set ℂ} (h : IsSampling τ Λ) :
    ENNReal.ofReal (τ / Real.pi) ≤ lowerDensity Λ

/-- **Theorem 2, necessity, non-strict form** (§6, pp. 413–414), with no external hypothesis:
a sampling sequence contains a separated subsequence with `D⁻(Λ') ≥ τ/π`. -/
theorem theorem2_necessity_le {τ : ℝ} (hτ : 0 < τ) (Λ : Set ℂ) (h : IsSampling τ Λ) :
    ∃ Λ' ⊆ Λ, IsSeparated Λ' ∧ ENNReal.ofReal (τ / Real.pi) ≤ lowerDensity Λ'

/-- **Theorem 2, necessity** (§6), as printed (`D⁻(Λ') > τ/π`), assuming Beurling's stability
theorem [B, Thm 4], which the paper quotes. -/
theorem theorem2_necessity (hB : BeurlingStability) {τ : ℝ} (hτ : 0 < τ) (Λ : Set ℂ)
    (h : IsSampling τ Λ) :
    ∃ Λ' ⊆ Λ, IsSeparated Λ' ∧ ENNReal.ofReal (τ / Real.pi) < lowerDensity Λ'
```

The three main statements (`lemma5`, `theorem2_necessity_le`, `theorem2_necessity`) are character-for-character those of `comparator/statements.lean`, docstrings included.

**Count.** 2 definitions (`IsSamplingConst`, `samplingTestFn`); 16 theorems (3 main), of which `isSampling_iff_exists_isSamplingConst` is proved.

**Edge cases checked.**
- `IsSamplingConst.norm_mul_exp_le` needs `0 ≤ B` (§1.1).
- `norm_samplingTestFn_le` needs `z ≠ x₀` (division by `0`).
- `mul_le_of_rect` holds for every `r`, since `r ≤ 0` is trivial.
- `ofReal_div_pi_le_lowerDensity` holds for every `τ`, since `τ ≤ 0` is trivial.
- `samplingTestFn_eq_zero` holds even when `G(x₀) = 0`.
- `memBernstein_samplingTestFn` holds even when `G(x₀) = 0`, since then `f ≡ 0`.

---

## 3. Notes for NOTEBOOK

- **p. 412 (T).** In the sampling inequality, `e^{−τ|Im|}` on the left should be `e^{−τ|Im z|}`.
- **p. 413 (D).** `n⁻_A(r)` and `D⁻` are defined only "suppose `Λ` is separated". `lowerDensity` is defined for every `Λ` as `⨆_A liminf_r` (M00). The inequality `D⁻ ≥ τ/π` is proved for that definition and **every** sampling sequence (Theorem 1.8).
- **p. 413 (G).** Lemma 5: the paper says the lemma "is a consequence of" the Bernstein-type inequality but does not say how. Construction (§1.3):
  - take a maximal `σ`-separated subset `Λ' ⊆ Λ` with separation constant `η` (Zorn), with `η = 1/(16(C+1)e^{2τ})` and `C` the sampling constant;
  - every point of `Λ` is within `σ`-distance `η` of `Λ'`;
  - the inequality in `σ`-form (constant `8e^{2τ}`) then gives `‖f‖ ≤ C sup_{Λ'} + ‖f‖/2`, so `Λ'` is sampling with constant `2C`.
- **p. 413 (S).** "for `σ(z,w) < 1`" is an unnecessary restriction (M02 §3). The maximal subset in Lemma 5 is taken `σ`-separated (`exists_maximal_separated_subset`), with `8 C e^{2τ} η ≤ 1/2`.
- **pp. 413–414 (T, normalisation), README §4.** "It is enough to show that `D⁻(Λ) ≥ τ`", "We finally prove the inequality `D⁻(Λ) ≥ τ`" and "assume … `D⁻(Λ) = τ − ε`" should read `τ/π`, `τ/π` and `(τ − ε)/π`.
  - Theorem 2 says `D⁻(Λ') > τ/π`.
  - `G` has type `πN/(R − 2r)` with `N ≈ D⁻ · R`.
  - With `D⁻ = (τ − ε)/π` the type of `G` is `≈ (τ − ε)R/(R − 2r) < τ − ε/2` for `R` large, exactly as the proof needs.
- **p. 414 (D, notation).** `S_r(t, R)` uses `r` as half-height and `R` as width, whereas `n⁻_A(r)` uses `A` as half-height and `r` as width. Also `S_r(t,R)` is half-open in `x` (`t ≤ x < t + R`) while `n⁻` counts points in open rectangles. The formal proof uses `rect t R r` (open, as in `nMinus`): points with `Re λ = t` are at distance `≥ r` from `x* ∈ [t + r, t + R − r]` anyway (Lemma 1.5).
- **p. 414 (G).** "By our assumption `D⁻(Λ) = τ − ε`, we can find a `t ∈ ℝ` and `R > 2r` such that `G` is of type less than `τ − δ`". This needs:
  - that the inner `liminf_R n⁻_A(R)/R` for the **fixed** half-height `A = r` is `≤ D⁻`, which holds because `D⁻` is a supremum (limit of an increasing function) over `A`;
  - that `r` is fixed **before** `R` and `t`: first `r > C/δ`, with `C` the sampling constant, then `R` large and `t` from the infimum.

  The paper's "since `r` can be chosen arbitrarily big" is this order of quantifiers.
- **p. 414 (G, minor).** "`‖f‖ = 1` and `|f(λ_k)| e^{−τ|Im λ_k|} ≤ 1/(δr)`" uses three unstated facts:
  - `f(λ_k) = 0` for `λ_k ∈ S_r(t,R)`;
  - `|λ_k − x*| ≥ r` for `λ_k ∉ S_r(t,R)` (because `x* ∈ [t + r, t + R − r]`);
  - the `sinc` bound.

  The contradiction is with the sampling constant: `1 = sup_ℂ |f|e^{−τ|Im z|} ≤ C · 1/(δr)`.
- **p. 414 (G).** `G(x*) ≠ 0` is not stated (M02 §3).
- **p. 414 (S).** The argument by contradiction can be made direct and quantitative (Lemma 1.7). If `C` is a sampling constant and `δ > 0`, every rectangle `{t < x < t + R, |y| < A}` with `A > C/δ` and `R > 2A` contains at least `(τ − δ)(R − 2A)/π` points of `Λ`. This gives `D⁻(Λ) ≥ τ/π` without assuming `D⁻` finite or of the form `τ − ε`.
- **p. 414 (S).** Separation of `Λ` is not used in the proof of `D⁻ ≥ τ/π`. It is needed only to invoke Beurling's stability theorem (`BeurlingStability` takes `IsSeparated Λ`).
- **p. 413 (D).** The necessity of Theorem 2 is formalized twice:
  - `theorem2_necessity_le` (`D⁻(Λ') ≥ τ/π`, unconditional);
  - `theorem2_necessity` (`> τ/π`, as printed, from `BeurlingStability`: the paper cites [B, Theorem 4] "with the same arguments" for complex `Λ`).

  The sufficiency is omitted by the paper and not formalized.

---

## 4. Implementation notes

### 4.1 Status of the proof skeleton

*(Superseded: all M08 leaves are proved; see §4.5.)*

The deductions
- `lemma5` ⇐ Lemmas 1.2–1.4;
- `le_norm_sub_of_notMem_rect` (complete);
- `mul_le_of_rect` ⇐ §1.4 and M02;
- `ofReal_le_nMinus` ⇐ `mul_le_of_rect`;
- `ofReal_div_pi_le_lowerDensity` ⇐ `ofReal_le_nMinus`;
- `theorem2_necessity_le`, `theorem2_necessity` ⇐ `lemma5` and Theorem 1.8

were **typechecked** against the compiled scaffold, with the leaf lemmas `sorry`, in scratch files (not committed); the scripts are in §5. They compile without errors in Lean/Mathlib v4.35.0. After the `σ` correction, the referee (rv2, F2) found that the old `lemma5` script no longer compiled: it used the removed `isSeparated_iff_exists_le_norm_sub` and the old `η = 1/(2(C+1)e^{2τ})`. §5.1 now has the corrected script (`η = 1/(16(C+1)e^{2τ})`). All §5 scripts were re-run against the current scaffold on 2026-11-01 and compile without errors. What remains is:
- M08 leaves: §1.1, Lemma 1.2, Lemma 1.3, Lemma 1.4, §1.4.1–1.4.4;
- the M02 lemmas listed in the header.

### 4.2 API notes

- **Zorn (Lemma 1.3).**
  - `zorn_subset (S : Set (Set α)) (h : ∀ c ⊆ S, IsChain (· ⊆ ·) c → ∃ ub ∈ S, ∀ s ∈ c, s ⊆ ub) : ∃ m, Maximal (· ∈ S) m`. Read `Order/Zorn.lean` l. 148 for the exact form.
  - The upper bound of a chain `c` is `⋃₀ c`, or `∅` if `c = ∅`; use `IsChain.total` for two members.
  - Maximality: `Maximal.eq_of_subset` / `Maximal.not_lt` against `insert w Λ'`. The pairs `(w', w)` need `sigmaDist_comm`; `w ∉ Λ'` needs `sigmaDist w w = 0` (`sub_self`, `norm_zero`, `zero_div`).
- **`sigmaDist_comm`.** Unfold `sigmaDist`; `norm_sub_rev` for the numerator. For the denominator, `‖z - conj w‖ = ‖conj (z - conj w)‖ = ‖conj z - w‖` (`Complex.norm_conj`, `map_sub`, `Complex.conj_conj`), then `norm_sub_rev`.
- **Lemma 1.4.** Work in `ℝ` as in §1.3:
  - `S.toReal`, `T'.toReal` with `ENNReal.ofReal_toReal` / `ENNReal.ofReal_le_iff_le_toReal`;
  - `M ≤ CT + M/2` from `iSup_le` over the pointwise bounds;
  - finish with `ENNReal.ofReal_mul`, `ENNReal.coe_mul`, `ENNReal.ofReal_coe_nnreal`.
- **`IsSamplingConst` vs `IsSampling`.** `IsSampling τ Λ` unfolds to `∃ C, ∀ f, …`. Dot notation on the unfolded hypothesis fails (`hC.of_forall_exists_near` is `Function.…`). Restate it first: `have hC' : IsSamplingConst τ Λ C := hC`.
- **`ℕ∞ → ℝ≥0∞` cast in `nMinus`:** `((N : ℕ∞) : ℝ≥0∞) = ENNReal.ofReal N` is `by simp`; the infinite case is `Set.encard_eq_top_iff.2 hfin` then `simp` (`⊤` casts to `⊤`).
- **`liminf`.** `Filter.le_liminf_of_le (by isBoundedDefault) (h : ∀ᶠ R in atTop, b ≤ u R)`; complete lattice, so the coboundedness side condition is automatic.

### 4.3 Estimated size

| Lemma | Lines |
|---|---|
| §1.1 `IsSamplingConst.norm_mul_exp_le` | 15 |
| Lemma 1.2 `sigmaDist_comm` | 5 |
| Lemma 1.3 `exists_maximal_separated_subset` | 35 |
| Lemma 1.4 `of_forall_exists_near` | 50 |
| `lemma5` | 15 (§5.1) |
| §1.4 test function (4 lemmas) | 50 |
| Lemma 1.5 | 15 (§5.1) |
| Lemmas 1.6–1.8, main theorems | 110 (§5) |
| **Total** | **≈ 295** |

### 4.4 Risks

Low.
- The only analytic inputs are M02's Phragmén–Lindelöf, Bernstein-type estimate, `csinc` and sine-product lemmas.
- The `ℝ≥0∞` bookkeeping of the density part is already validated (§5).
- The main remaining effort is Lemma 1.4 (`ℝ≥0∞` ↔ `ℝ`) and Zorn.

**Doubts about the main statements.** None found.
- `theorem2_necessity_le` holds unconditionally, even for non-separated `Λ'` (Theorem 1.8).
- `theorem2_necessity` follows from `lemma5` and `BeurlingStability` as formulated in `Defs.lean`, which assumes separation, exactly what `lemma5` provides.
- `lowerDensity` uses open rectangles and `⨆_A liminf_r`; the proof works directly with that definition.

### 4.5 Implementation record (impl-m08, 2026-11-02)

**Status.** All 15 `sorry`s of `Sampling/Lemma5.lean` (5) and `Sampling/Density.lean` (10) are proved; no frozen statement changed (`check_statements.py reviewed-wave1` prints `OK`). `#print axioms` on `lemma5`, `theorem2_necessity_le`, `theorem2_necessity` gives `propext`, `Classical.choice`, `Quot.sound` and `sorryAx`. The `sorryAx` comes only from the 13 M02 leaves used (checked by walking the dependency graph): `MemBernstein.mono`, `.mul`, `.const_mul`, `.iSup_ne_top`, `.abs_sub_le_sigmaDist`, `memBernstein_csinc`, `norm_csinc_mul_sub_le`, `differentiable_sineProduct`, `isExpTypeLE_sineProduct`, `memBernstein_sineProduct`, `sineProduct_eq_zero`, `exists_max_sineProduct`, `norm_le_mul_exp_abs_im`.

**Deviations from §1–§5.** None of substance.
- One helper lemma: `sigmaDist_self : sigmaDist w w = 0` (used in Lemma 1.3).
- The §5 scripts (`lemma5`, Lemma 1.5, 1.6, 1.7, 1.8 and both forms of Theorem 2) were used verbatim and compiled unchanged.
- Lemma 1.4 follows §1.3 step by step, with `ENNReal.ofReal_le_iff_le_toReal` for the pointwise bounds `h_f ≤ M`, `h_f ≤ T` and `ENNReal.toReal_le_of_le_ofReal` for `M ≤ CT + M/2`.
- `memBernstein_samplingTestFn`: `convert` against `(G·const).mul csinc`, then `funext` and `ring`.
- `norm_samplingTestFn_le`: Phragmén–Lindelöf via `norm_le_mul_exp_abs_im` with `differentiable_sineProduct` and `isExpTypeLE_sineProduct`, rather than `MemBernstein.norm_le`.

**Lean notes.**
- `rw [ENNReal.ofReal_mul C.2]` fails for `C : ℝ≥0`. `C.2 : 0 ≤ C.val` produces the pattern `ofReal (C.val * ?)`, which does not match the target's `ofReal (↑C * B)` syntactically. Use `C.coe_nonneg` instead.
- `norm_sub_rev` without arguments rewrites the first match. In `sigmaDist_comm` that undid the earlier `norm_sub_rev z w`, so the arguments must be given: `norm_sub_rev (conj z) w`.
- Zorn: `zorn_subset` with upper bound `⋃₀ c`, which also covers the empty chain. `IsChain.total` works directly for `(· ⊆ ·)`. Maximality is used through `Maximal.eq_of_subset`.

**Size.** `Lemma5.lean` 170 lines and `Density.lean` 218 lines, including statements and docstrings. The proofs add about 240 lines, against the 295 estimated in §4.3.

---

## 5. Appendix: proof scripts (typechecked against the scaffold)

All in `namespace OCS` with the `open`s of §2, importing `OrtegaCerdaSeip.Sampling.Density`. Each compiles with Lean/Mathlib v4.35.0, using the `sorry`ed leaf lemmas of M02/M08. All were last re-run against the current scaffold on 2026-11-01, after the `σ` correction (§4.1).

### 5.1 Main theorems, `lemma5`, Lemma 1.5

```lean
example {τ : ℝ} (hτ : 0 < τ) (Λ : Set ℂ) (h : IsSampling τ Λ) :
    ∃ Λ' ⊆ Λ, IsSeparated Λ' ∧ ENNReal.ofReal (τ / Real.pi) ≤ lowerDensity Λ' := by
  obtain ⟨Λ', hsub, hsep, hs⟩ := lemma5 hτ Λ h
  exact ⟨Λ', hsub, hsep, ofReal_div_pi_le_lowerDensity hs⟩

example (hB : BeurlingStability) {τ : ℝ} (hτ : 0 < τ) (Λ : Set ℂ)
    (h : IsSampling τ Λ) :
    ∃ Λ' ⊆ Λ, IsSeparated Λ' ∧ ENNReal.ofReal (τ / Real.pi) < lowerDensity Λ' := by
  obtain ⟨Λ', hsub, hsep, hs⟩ := lemma5 hτ Λ h
  obtain ⟨δ, hδ, hs'⟩ := hB τ hτ Λ' hsep hs
  refine ⟨Λ', hsub, hsep, lt_of_lt_of_le ?_ (ofReal_div_pi_le_lowerDensity hs')⟩
  rw [ENNReal.ofReal_lt_ofReal_iff (by positivity)]
  exact div_lt_div_of_pos_right (by linarith) Real.pi_pos

example {τ : ℝ} (hτ : 0 < τ) (Λ : Set ℂ) (h : IsSampling τ Λ) :
    ∃ Λ' ⊆ Λ, IsSeparated Λ' ∧ IsSampling τ Λ' := by
  obtain ⟨C, hC⟩ := h
  have hC' : IsSamplingConst τ Λ C := hC
  set η : ℝ := 1 / (16 * ((C : ℝ) + 1) * Real.exp (2 * τ)) with hη
  have hη0 : 0 < η := by positivity
  obtain ⟨Λ', hsub, hsep, hnear⟩ := exists_maximal_separated_subset Λ hη0
  refine ⟨Λ', hsub, ⟨η, hη0, hsep⟩, 2 * C,
    hC'.of_forall_exists_near hτ.le hη0.le ?_ hnear⟩
  rw [hη]
  have h1 : (0 : ℝ) < Real.exp (2 * τ) := Real.exp_pos _
  have h2 : (0 : ℝ) ≤ C := C.2
  field_simp
  nlinarith

example {t R r x₀ : ℝ} (hx₀ : x₀ ∈ Icc (t + r) (t + R - r)) {w : ℂ}
    (hw : w ∉ rect t R r) : r ≤ ‖w - x₀‖ := by
  simp only [rect, mem_ofPred_eq, not_and_or, not_lt] at hw
  obtain ⟨h1, h2⟩ := hx₀
  have hre : |w.re - x₀| ≤ ‖w - x₀‖ := by
    simpa using Complex.abs_re_le_norm (w - x₀)
  have him : |w.im| ≤ ‖w - x₀‖ := by
    simpa using Complex.abs_im_le_norm (w - x₀)
  rcases hw with h | h | h
  · have := le_abs_self (x₀ - w.re); rw [abs_sub_comm] at this; linarith
  · have := le_abs_self (w.re - x₀); linarith
  · linarith
```

### 5.2 `IsSamplingConst.ofReal_le_nMinus`

```lean
example {τ δ A R : ℝ} {Λ : Set ℂ} {C : ℝ≥0}
    (hC : IsSamplingConst τ Λ C) (hδ : 0 < δ) (hA : (C : ℝ) < δ * A) (hR : 2 * A < R) :
    ENNReal.ofReal ((τ - δ) * (R - 2 * A) / Real.pi) ≤ nMinus Λ A R := by
  unfold nMinus
  refine le_iInf fun t ↦ ?_
  by_cases hfin : (Λ ∩ rect t R A).Finite
  · rw [hfin.encard_eq_coe_toFinset_card]
    set N := hfin.toFinset.card
    by_contra hlt
    rw [not_le] at hlt
    have hN : (N : ℝ) < (τ - δ) * (R - 2 * A) / Real.pi := by
      have : ((N : ℕ∞) : ℝ≥0∞) = ENNReal.ofReal (N : ℝ) := by simp
      rw [this, ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)] at hlt
      exact hlt
    have hP : 0 < R - 2 * A := by linarith
    have htype : Real.pi * hfin.toFinset.card / (R - 2 * A) + δ ≤ τ := by
      rw [lt_div_iff₀ Real.pi_pos] at hN
      rw [div_add' _ _ _ hP.ne', div_le_iff₀ hP]
      nlinarith
    have := hC.mul_le_of_rect hδ hR hfin htype
    linarith
  · rw [Set.encard_eq_top_iff.2 hfin]
    simp
```

### 5.3 `IsSamplingConst.mul_le_of_rect`

```lean
example {τ δ r R t : ℝ} {Λ : Set ℂ} {C : ℝ≥0}
    (hC : IsSamplingConst τ Λ C) (hδ : 0 < δ) (hR : 2 * r < R) (hfin : (Λ ∩ rect t R r).Finite)
    (htype : Real.pi * hfin.toFinset.card / (R - 2 * r) + δ ≤ τ) : δ * r ≤ C := by
  rcases le_or_gt r 0 with hr | hr
  · nlinarith [C.2]
  set s := hfin.toFinset
  set P := R - 2 * r with hPdef
  have hP : 0 < P := by rw [hPdef]; linarith
  obtain ⟨x₀, hx₀, hne, hmax⟩ := exists_max_sineProduct s hP (t + r)
  have hx₀' : x₀ ∈ Icc (t + r) (t + R - r) := by
    refine ⟨hx₀.1, ?_⟩; have := hx₀.2; rw [hPdef] at this; linarith
  set f := samplingTestFn s P δ x₀
  have hf : MemBernstein τ f := (memBernstein_samplingTestFn s hP hδ.le x₀).mono htype
  have hB0 : 0 ≤ 1 / (δ * r) := by positivity
  have hbound : ∀ w ∈ Λ, ‖f w‖ * Real.exp (-τ * |w.im|) ≤ 1 / (δ * r) := by
    intro w hw
    by_cases hwr : w ∈ rect t R r
    · have : w ∈ s := hfin.mem_toFinset.2 ⟨hw, hwr⟩
      rw [show f w = 0 from samplingTestFn_eq_zero s P δ x₀ this, norm_zero, zero_mul]
      exact hB0
    · have hd := le_norm_sub_of_notMem_rect hx₀' hwr
      have hwne : w ≠ x₀ := by
        intro h; rw [h, sub_self, norm_zero] at hd; linarith
      have h1 := norm_samplingTestFn_le s hP hδ hmax hne hwne
      have h2 : Real.exp ((Real.pi * s.card / P + δ) * |w.im|) * Real.exp (-τ * |w.im|) ≤ 1 := by
        rw [← Real.exp_add, Real.exp_le_one_iff]
        have := abs_nonneg w.im
        nlinarith
      calc ‖f w‖ * Real.exp (-τ * |w.im|)
          ≤ Real.exp ((Real.pi * s.card / P + δ) * |w.im|) / (δ * ‖w - x₀‖) *
              Real.exp (-τ * |w.im|) := by gcongr
        _ = (Real.exp ((Real.pi * s.card / P + δ) * |w.im|) * Real.exp (-τ * |w.im|)) /
              (δ * ‖w - x₀‖) := by ring
        _ ≤ 1 / (δ * ‖w - x₀‖) := by gcongr
        _ ≤ 1 / (δ * r) := by gcongr
  have := hC.norm_mul_exp_le hf hB0 hbound x₀
  rw [show f x₀ = 1 from samplingTestFn_self s P δ x₀ hne] at this
  simp only [norm_one, ofReal_im, abs_zero, mul_zero, Real.exp_zero, mul_one] at this
  rw [mul_one_div, le_div_iff₀ (by positivity), one_mul] at this
  exact this
```

### 5.4 `ofReal_div_pi_le_lowerDensity`

```lean
example {τ : ℝ} {Λ : Set ℂ} (h : IsSampling τ Λ) :
    ENNReal.ofReal (τ / Real.pi) ≤ lowerDensity Λ := by
  rcases le_or_gt τ 0 with hτ | hτ
  · rw [ENNReal.ofReal_of_nonpos (div_nonpos_of_nonpos_of_nonneg hτ Real.pi_pos.le)]
    exact zero_le
  obtain ⟨C, hC⟩ := h
  have hC' : IsSamplingConst τ Λ C := hC
  have key : ∀ δ : ℝ, 0 < δ → δ < τ →
      ENNReal.ofReal ((τ - 2 * δ) / Real.pi) ≤ lowerDensity Λ := by
    intro δ hδ hδτ
    set A : ℝ := ((C : ℝ) + 1) / δ with hAdef
    have hA0 : 0 < A := by positivity
    have hA : (C : ℝ) < δ * A := by rw [hAdef]; field_simp; linarith
    refine le_trans ?_ (le_iSup _ A)
    refine Filter.le_liminf_of_le (by isBoundedDefault) ?_
    filter_upwards [eventually_gt_atTop (2 * A), eventually_ge_atTop (2 * A * (τ - δ) / δ)]
      with R hR hR'
    have hRpos : 0 < R := by linarith
    have h1 := hC'.ofReal_le_nMinus hδ hA hR
    rw [ENNReal.le_div_iff_mul_le (Or.inl (by simpa using hRpos)) (Or.inl ENNReal.ofReal_ne_top)]
    refine le_trans ?_ h1
    rw [← ENNReal.ofReal_mul' hRpos.le]
    apply ENNReal.ofReal_le_ofReal
    rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right Real.pi_pos]
    have : 2 * A * (τ - δ) ≤ δ * R := by
      rwa [div_le_iff₀ hδ, mul_comm R] at hR'
    nlinarith
  have hlim : Tendsto (fun δ : ℝ ↦ ENNReal.ofReal ((τ - 2 * δ) / Real.pi)) (𝓝[>] 0)
      (𝓝 (ENNReal.ofReal (τ / Real.pi))) := by
    have : Tendsto (fun δ : ℝ ↦ (τ - 2 * δ) / Real.pi) (𝓝 0) (𝓝 (τ / Real.pi)) := by
      have hc : Continuous (fun δ : ℝ ↦ (τ - 2 * δ) / Real.pi) := by fun_prop
      simpa using hc.tendsto 0
    exact (ENNReal.continuous_ofReal.tendsto _).comp (this.mono_left nhdsWithin_le_nhds)
  refine le_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsGT hτ] with δ hδ
  exact key δ hδ.1 hδ.2
```
