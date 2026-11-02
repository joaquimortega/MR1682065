# M14 — Theorem 1, sufficiency

**Lean file:** `OrtegaCerdaSeip/Sufficiency/Theorem1.lean`.

**Paper:** §3, p. 407 (the vertical-shift reduction "we may assume `η_k ≠ 0`"), §4, p. 410 (finite subsequences via Lemma 4 and the extension argument of [A]; the normal-family limit).

**Depends on:**
- M00: `IsInterpolating`, `MemBernstein`, `IsSeparated`, `IsTwoSidedCarlesonSeq`, `upperDensity`, `nPlus`, `rect`, `IsWeakDbarSolMeasure`, `dbar`.
- M01: `weyl_dbar` (`Foundations/Weyl.lean`), `integral_holo_mul_dbar_div` (`Foundations/HoloKernel.lean`), `locallyIntegrable_inv_sub` (`Foundations/Polar.lean`).
- M02: `memBernstein_of_norm_le`, `MemBernstein.norm_le`, `MemBernstein.norm_deriv_le`, `MemBernstein.comp_sub`, `MemBernstein.exists_clusterPt`, `memBernstein_const`.
- M03: `diracSum`, `diracSum_apply`, `expImMeasure`, `IsCarlesonLarge`, `isCarlesonLarge_diracSum` / `tsum_one_add_abs_im_le` (for the scaled version), `IsSeparated.exists_pos_le_norm_sub`, `IsSeparated.countable`, `encard_inter_ball_le`, `IsSeparated.image_add`, `IsTwoSidedCarlesonSeq.image_add_ofReal_mul_I`.
- M05: `lemma4Sol`, `lemma4_strong` (large-scale Carleson hypothesis, `‖σ‖ ≤ 1`; not the printed `lemma4`, NOTEBOOK N-20).
- M13: `exists_HA`.
- Mathlib: `MeasureTheory.withDensity_sum`, `MeasureTheory.withDensity_smul_measure`, `MeasureTheory.dirac_withDensity`, `MeasureTheory.lintegral_sum_measure`, `MeasureTheory.Measure.restrict_sum`, `MeasureTheory.lintegral_dirac`, `MeasureTheory.integral_sum_measure`, `MeasureTheory.integral_dirac`, `MeasureTheory.integral_smul_measure`, `Set.Finite.measurableSet`, `Measure.eqOn_open_of_ae_eq`, `dslope`, `dslope_same`, `differentiableOn_dslope`, `Convex.norm_image_sub_le_of_norm_deriv_le`, `IsCompact.exists_bound_of_continuousOn`, `Filter.Tendsto` on `cocompact`, `Filter.atTop_neBot`, `Finset.map`, `Function.Embedding.subtype`, `Set.Countable.dense_compl`, `ENNReal.ofReal_le_ofReal_iff`, `ENNReal.toReal_le_toReal`.

**Used by:** M15 (`theorem1`).

---

## 0. The paper

**p. 407.** "We may assume for convenience that `η_k ≠ 0` for all `k` because `Λ` may be shifted vertically: `Λ` is interpolating if and only if `Λ + ia` is interpolating, and the density and separation conditions of Theorem 1 are also stable under vertical shifts."

**Lemma 4 (p. 409).** *Let `μ ∈ M(ℂ)` be a compactly supported measure such that `e^{−ε|Im z|} dμ(z)` is a two-sided Carleson measure. Then there is a solution `u` to `∂̄u = μ` such that `limsup_{z→∞} |u(z)| e^{−ε|Im z|} < ∞` and `|u(x)| ≤ C(1 + ∫_{|z−x|<1} d|μ|(z)/|x − z|)` for any `x ∈ ℝ`, where `C` depends only on `ε` and on the Carleson constant of `μ`. In particular, it does not depend on the support of `μ`.*

**p. 410.** "We will now solve the problem `f(λ'_k) = a_k` for all finite subsequences `Λ' ⊂ Λ` in such a way that the bounds on `f` are independent of the number of points from `Λ'`. Then by using a normal family argument, we will obtain a solution to the original interpolation problem for the infinite sequence `Λ`.

We use an extension argument which goes as follows (see [A]): We take the function `H_Λ` constructed in the previous section and solve the equation
`∂̄u = Σ_{λ_k ∈ Λ'} (a_k/H'_Λ(λ_k)) δ_{λ_k}`;
then `f = H_Λ u` is a holomorphic function such that `f(λ_k) = a_k` for all `λ_k ∈ Λ'`. Thus what we need is to find a solution `u` with the restriction `|u(x)| ≤ M/dist(x, Λ')` for `x ∈ ℝ` and `limsup_{|z|→∞} |u(z)| e^{−ε|Im z|} < ∞`. This function `u` is obtained from Lemma 4, because the measure `μ = Σ_{λ_k ∈ Λ'} (a_k/H'_Λ(λ_k)) δ_{λ_k}` satisfies the hypothesis of that lemma."

(`H_Λ` is the function of p. 408, M13 §0; `ε` there satisfies `4ε = τ − πD⁺(Λ)`.)

---

## 1. Detailed proof

### 1.1 Measures carried by finitely many points

For `Λ' ⊆ ℂ` and weights `c : ℂ → ℝ≥0∞`, `diracSum Λ' c = Σ_{λ ∈ Λ'} c(λ) δ_λ` (M03).

**Lemma 1.1** (`expImMeasure_diracSum`). `e^{−ε|Im z|} d(diracSum Λ' c) = diracSum Λ' (c(λ) e^{−ε|Im λ|})`.
*Proof.* `withDensity_sum`, `withDensity_smul_measure`, `dirac_withDensity` (`ℂ` has measurable singletons). ∎

**Lemma 1.2** (`setLIntegral_diracSum`). For measurable `S` and any `g : ℂ → ℝ≥0∞`: `∫_S g d(diracSum Λ' c) = Σ_{λ ∈ Λ' ∩ S} c(λ) g(λ)`.
*Proof.* `Measure.restrict_sum`, `lintegral_sum_measure`, `lintegral_smul_measure`, `lintegral_dirac` on `(δ_λ)|_S = [λ ∈ S] δ_λ`; reindex the `tsum` over `Λ'` with the indicator of `S` as a `tsum` over `Λ' ∩ S`. ∎

**Lemma 1.3** (`exists_isCarlesonLarge_diracSum_le_mul`). For `Λ` separated and two-sided Carleson there is `K_Λ` such that, for all `Λ' ⊆ Λ`, `B ≥ 0` and weights `c ≤ B(1 + |Im λ|)` on `Λ'`, `diracSum Λ' c` is large-scale Carleson with constant `K_Λ B`.
*Proof.* M03 `tsum_one_add_abs_im_le` gives `Σ_{λ ∈ Λ ∩ D(x, r)} (1 + |Im λ|) ≤ K_Λ r` for `r ≥ 1`; by Lemma 1.2 (`S = D(x, r)`) `diracSum Λ' c (D(x, r)) ≤ B Σ_{λ ∈ Λ' ∩ D(x,r)} (1 + |Im λ|) ≤ K_Λ B r`. (This is M03 `isCarlesonLarge_diracSum` with the factor `B`.) ∎

For a finite `s ⊆ ℂ` and `c : ℂ → ℂ` put `ν_s = Σ_{λ ∈ s} |c_λ| δ_λ` (`finMeasure s c`) and `σ_s(z) = Σ_{λ ∈ s} 1_{\{λ\}}(z) c_λ/|c_λ|` (`finPolar s c`; `0/0 = 0`), so that `σ_s ν_s = Σ_{λ ∈ s} c_λ δ_λ`.

**Lemma 1.4** (`isFiniteMeasure_finMeasure`, `finMeasure_compl`, `measurable_finPolar`, `norm_finPolar_le_one`, `finPolar_mul_norm`). `ν_s` is finite and carried by the compact set `s`; `σ_s` is measurable (a finite sum of indicators of singletons), `|σ_s| ≤ 1`, and `σ_s(λ)|c_λ| = c_λ` for `λ ∈ s` (both sides `0` if `c_λ = 0`). ∎

### 1.2 `H u` is entire

For `H, u, a : ℂ → ℂ` and `s ⊆ ℂ`: `f = finInterp H u s a` is `a` on `s` and `H u` off `s`.

**Lemma 1.5** (`differentiable_finInterp`). Let `s` be finite, `H` entire with `H = 0` on `s`, `c_λ H'(λ) = π a(λ)` for `λ ∈ s`, `u` a weak solution of `∂̄u = σ_s ν_s` (i.e. of `∂̄u = Σ_{λ ∈ s} c_λ δ_λ`) holomorphic on `ℂ ∖ s`. Then `f` is entire.

*Proof.* Off `s`: `s` is closed, so `f = H u` near `z ∉ s`, holomorphic. Fix `λ ∈ s` and `r > 0` with `D(λ, r) ∩ s = {λ}`; let `Ω = D(λ, r)`. For a test function `α` with `tsupport α ⊆ Ω`:
- the weak equation gives `∫ u ∂̄α = −∫ α σ_s dν_s = −Σ_{λ' ∈ s} α(λ') σ_s(λ')|c_{λ'}| = −c_λ α(λ)` (`integral_sum_measure`, `integral_smul_measure`, `integral_dirac`, Lemma 1.4; `α = 0` at the other points of `s`);
- `integral_holo_mul_dbar_div` (M01) with the constant `c_λ` on `Ω` gives `∫ c_λ ∂̄α(z)/(π(z − λ)) dz = −c_λ α(λ)`.
So `v = u − c_λ/(π(· − λ))` satisfies `∫ v ∂̄α = 0`; `v` is locally integrable on `Ω` (`IsWeakDbarSolMeasure` includes `LocallyIntegrable u`; `locallyIntegrable_inv_sub`). Weyl's lemma (`weyl_dbar`) gives `g` holomorphic on `Ω` with `v = g` a.e. on `Ω`; both are continuous on the open set `Ω ∖ {λ}`, so `v = g` there (`Measure.eqOn_open_of_ae_eq`). Hence, on `Ω ∖ {λ}`,
`H u = H g + (c_λ/π) H(z)/(z − λ) = H g + (c_λ/π) dslope H λ`   (`H(λ) = 0`),
and the right side `G` is holomorphic on `Ω` (`differentiableOn_dslope`) with `G(λ) = H(λ)g(λ) + (c_λ/π)H'(λ) = a(λ)` (`dslope_same`). So `f = G` on `Ω`. ∎

This is the paper's "`f = H_Λ u` is a holomorphic function such that `f(λ_k) = a_k`", with the factor `π` of NOTEBOOK N-20: with `∂̄ = ½(∂_x + i∂_y)`, `∂̄(1/(πz)) = δ_0`, so the residue of `u` at `λ` is `c_λ/π`, and `c_λ = π a(λ)/H'(λ)`.

### 1.3 `H` near its zeros

**Lemma 1.6** (`norm_le_mul_norm_sub_of_eq_zero`). If `H ∈ 𝓑_{τ'}` (`τ' ≥ 0`), `|H| ≤ C` on `ℝ`, `H(λ) = 0` with `|Im λ| ≤ 1`, then `|H(x)| ≤ C e^{2τ'} |x − λ|` for `x ∈ ℝ`.
*Proof.* M02 `MemBernstein.norm_deriv_le`: `|H'(p)| ≤ C e^{τ'} e^{τ'|Im p|} ≤ C e^{2τ'}` on the segment `[λ, x]` (where `|Im p| ≤ |Im λ| ≤ 1`); mean value inequality `Convex.norm_image_sub_le_of_norm_deriv_le`. ∎

This replaces the paper's appeal to `|H_Λ(z)| ≃ e^{(τ−ε)|Im z|}σ(z, Γ)`: what is needed on `ℝ` is `|H_Λ(x)| ≲ dist(x, Λ)` near the points of `Λ` (N-05).

### 1.4 Finite subsets with uniform bounds

**Lemma 1.7** (`exists_finite_interp`). Let `0 < ε < τ`, `Λ` separated, two-sided Carleson, `Λ ∩ ℝ = ∅`, and `H` entire with `H = 0` on `Λ`, `|H(z)| ≤ C e^{(τ−ε)|Im z|}`, `|H'(λ)| ≥ c e^{(τ−ε)|Im λ|}/(1 + |Im λ|)` on `Λ` (`c > 0`). For every `M` there is `K` such that for every `a` with `|a(λ)| e^{−τ|Im λ|} ≤ M` on `Λ` and every finite `s ⊆ Λ` some `f ∈ 𝓑_τ` interpolates `a` on `s` with `|f| ≤ K` on `ℝ`.

*Proof.* Put `M₊ = max(M, 0)`, `B = πM₊/c`, `K_Λ` from Lemma 1.3, `C_L = C(ε, K_Λ B)` the constant of `lemma4_strong`, `N₁ = ⌊(2/δ_E + 1)²⌋` (max number of points of `Λ` in a unit disc, `encard_inter_ball_le`), `L = C e^{2(τ−ε)}`. Set
`K = C_L (C + 2 e^{ε} N₁ L B)`  (and `K ≥ 0`).
Given `a` and `s`: `c_λ = π a(λ)/H'(λ)` (`H'(λ) ≠ 0`), `ν = ν_s`, `σ = σ_s`, `u = lemma4Sol ε ν σ`.
1. *Hypotheses of `lemma4_strong`.* `ν` finite, carried by the compact `s` (Lemma 1.4), `σ` measurable, `|σ| ≤ 1`. By Lemma 1.1 `e^{−ε|Im|}dν = diracSum s (|c_λ| e^{−ε|Im λ|})` and `|c_λ| e^{−ε|Im λ|} ≤ π M e^{τ|Im λ|}(1 + |Im λ|) e^{−ε|Im λ|}/(c e^{(τ−ε)|Im λ|}) = B(1 + |Im λ|)`; Lemma 1.3 gives `IsCarlesonLarge (expImMeasure ε ν) (K_Λ B)`, *with a constant independent of `s`*. So `u` is a weak solution of `∂̄u = Σ_{λ∈s} c_λ δ_λ`, holomorphic off `s`, `|u(z)|e^{−ε|Im z|} → 0` as `z → ∞`, and `|u(x)| ≤ C_L(1 + ∫_{D(x,1)} dν(w)/|x − w|)` on `ℝ`.
2. *`f = finInterp H u s a` is entire* (Lemma 1.5) and `f = a` on `s`.
3. *Type `≤ τ`.* Choose `R₁` with `|u(z)| ≤ e^{ε|Im z|}` for `|z| ≥ R₁`; then `|f(z)| ≤ C e^{τ|Im z|}` there (`z ∉ s` for `|z|` large). On the compact disc `|z| ≤ R₁`, `f` is bounded by some `B₁` (`IsCompact.exists_bound_of_continuousOn`). So `|f(z)| ≤ max(C, B₁) e^{τ|Im z|}` and `f ∈ 𝓑_τ` (M02 `memBernstein_of_norm_le`).
4. *Bound on `ℝ`.* For `x ∈ ℝ`, `x ∉ s` (`Λ ∩ ℝ = ∅`), so `f(x) = H(x)u(x)`. By Lemma 1.2, `∫_{D(x,1)} dν(w)/|x − w| = Σ_{λ ∈ s ∩ D(x,1)} |c_λ|/|x − λ|`. For `λ ∈ D(x, 1)`, `|Im λ| < 1`, so `|c_λ| ≤ B(1 + |Im λ|)e^{ε|Im λ|} ≤ 2e^{ε}B`, and `|H(x)| ≤ L|x − λ|` (Lemma 1.6 with `τ' = τ − ε`, `H ∈ 𝓑_{τ−ε}` by `memBernstein_of_norm_le`, `|H| ≤ C` on `ℝ`). There are at most `N₁` such `λ`. Hence `|f(x)| ≤ C_L(|H(x)| + Σ |c_λ||H(x)|/|x − λ|) ≤ C_L(C + N₁ · 2e^{ε}B · L) = K`. ∎

(The paper's "`|u(x)| ≤ M/dist(x, Λ')`" is a loose paraphrase of Lemma 4's bound: for separated `Λ` the latter is `≲ 1 + 1/dist(x, Λ')`, and only the product `|H(x)||u(x)|` matters.)

### 1.5 The normal-family limit

**Lemma 1.8** (`isInterpolating_of_finite`). Let `τ ≥ 0`. If for every `M` there is `K` such that every admissible `a` (bound `M`) is interpolated on every finite `s ⊆ Λ` by some `f ∈ 𝓑_τ` with `|f| ≤ K` on `ℝ`, then `Λ` is interpolating for `𝓑_τ`.

*Proof.* Given `a` with bound `M`, take `K`. Index by `ι = Finset Λ` with the filter `atTop` (`NeBot`: `ι` is a nonempty directed set); for `i ∈ ι` let `F_i ∈ 𝓑_τ` interpolate `a` on the image of `i` in `ℂ` (`Finset.map (Function.Embedding.subtype _)`), `|F_i| ≤ K` on `ℝ`. M02 `MemBernstein.exists_clusterPt` gives `f ∈ 𝓑_τ` with `∀ z, ∀ η > 0, ∃ᶠ i in atTop, |F_i(z) − f(z)| < η`. For `λ ∈ Λ`, eventually `{λ} ⊆ i`, so `F_i(λ) = a(λ)` eventually; hence `|a(λ) − f(λ)| < η` for every `η > 0`, i.e. `f(λ) = a(λ)`. ∎

(M02's normal-family lemma itself rests on Phragmén–Lindelöf: `|F_i(z)| ≤ K e^{τ|Im z|}`, so the family is locally bounded, and Montel.)

### 1.6 Vertical shifts

Write `Λ_b = Λ + ib = (· + bI) '' Λ`.

**Lemma 1.9** (`exists_im_add_ne_zero`). If `Λ` is countable there is `b ∈ ℝ` with `Λ_b ∩ ℝ = ∅`: take `b ∉ {−Im λ : λ ∈ Λ}` (countable, `Set.Countable.dense_compl` or cardinality). ∎

**Lemma 1.10** (`upperDensity_image_add_le`). `D⁺(Λ_b) ≤ D⁺(Λ)`.
*Proof.* `λ + ib ∈ rect t r A` implies `λ ∈ rect t r (A + |b|)`, and `λ ↦ λ + ib` is injective; so `n⁺_A(r)(Λ_b) ≤ n⁺_{A+|b|}(r)(Λ)`, hence `limsup_r n⁺_A(r)(Λ_b)/r ≤ limsup_r n⁺_{A+|b|}(r)(Λ)/r ≤ D⁺(Λ)`; take `⨆_A`. ∎

**Lemma 1.11** (`IsInterpolating.of_image_add`). If `τ ≥ 0` and `Λ_b` is interpolating for `𝓑_τ`, so is `Λ`.
*Proof.* Given `a` on `Λ` with `|a(λ)|e^{−τ|Im λ|} ≤ M`, put `a_b(w) = a(w − ib)`. For `w = λ + ib`, `|a_b(w)| e^{−τ|Im w|} ≤ |a(λ)|e^{−τ|Im λ|} e^{τ|b|} ≤ M e^{τ|b|}`. Let `g ∈ 𝓑_τ` interpolate `a_b` on `Λ_b`; `f(z) = g(z + ib) = g(z − (−ib)) ∈ 𝓑_τ` (M02 `MemBernstein.comp_sub`, Phragmén–Lindelöf) and `f(λ) = a(λ)`. ∎

Separation and the Carleson condition of `Λ_b`: M03 `IsSeparated.image_add`, `IsTwoSidedCarlesonSeq.image_add_ofReal_mul_I` (the latter needs separation, NOTEBOOK N-22).

### 1.7 Theorem 1, sufficiency

**Lemma 1.12** (`theorem1_sufficiency_of_im_ne_zero`). If moreover `Λ ∩ ℝ = ∅`: M13 `exists_HA` gives `ε, C, c, H`; Lemma 1.7 for each `M`; Lemma 1.8 (`τ > 0`). ∎

**Theorem 1.13** (`theorem1_sufficiency`, verbatim from `comparator/statements.lean`). *If `τ > 0`, `Λ` is separated, two-sided Carleson and `D⁺(Λ) < τ/π`, then `Λ` is interpolating for `𝓑_τ`.*
*Proof.* `Λ` is countable (M03 `IsSeparated.countable`); Lemma 1.9 gives `b`; `Λ_b` is separated, two-sided Carleson (M03), `D⁺(Λ_b) ≤ D⁺(Λ) < τ/π` (Lemma 1.10) and `Λ_b ∩ ℝ = ∅`; Lemma 1.12 for `Λ_b`; Lemma 1.11. ∎

No external hypothesis is used (Beurling's lemmas enter only the necessity part).

---

## 2. Lean statements

Generated from the scaffold (proofs `sorry` removed). Imports: `OrtegaCerdaSeip.Sufficiency.HA`, `OrtegaCerdaSeip.Lemma4.Main`, `OrtegaCerdaSeip.Bernstein.NormalFamily`, `OrtegaCerdaSeip.Foundations.Weyl`, `OrtegaCerdaSeip.Foundations.HoloKernel`. Namespace `OCS`; `open MeasureTheory Metric Set Complex Filter Topology`, `open scoped ENNReal NNReal ComplexConjugate`.

```lean
/-- `e^{−ε|Im z|} d(Σ c_λ δ_λ) = Σ c_λ e^{−ε|Im λ|} δ_λ`.  (General; belongs to M03.) -/
theorem expImMeasure_diracSum (ε : ℝ) (Λ : Set ℂ) (c : ℂ → ℝ≥0∞) :
    expImMeasure ε (diracSum Λ c) =
      diracSum Λ fun w ↦ c w * ENNReal.ofReal (Real.exp (-ε * |w.im|))

/-- `∫_S g d(Σ c_λ δ_λ) = Σ_{λ ∈ Λ ∩ S} c_λ g(λ)`.  (General; belongs to M03.) -/
theorem setLIntegral_diracSum (Λ : Set ℂ) (c : ℂ → ℝ≥0∞) {S : Set ℂ} (hS : MeasurableSet S)
    (g : ℂ → ℝ≥0∞) :
    ∫⁻ z in S, g z ∂(diracSum Λ c) = ∑' w : ↥(Λ ∩ S), c w * g w

/-- Scaled form of M03 `isCarlesonLarge_diracSum`: weights `c(λ) ≤ B(1 + |Im λ|)` give the
constant `K B`, with `K` independent of `Λ' ⊆ Λ`, `B` and `c`.  (Belongs to M03.) -/
theorem exists_isCarlesonLarge_diracSum_le_mul {Λ : Set ℂ} (hsep : IsSeparated Λ)
    (hC : IsTwoSidedCarlesonSeq Λ) :
    ∃ K : ℝ≥0, ∀ Λ' ⊆ Λ, ∀ B : ℝ≥0, ∀ c : ℂ → ℝ≥0∞,
      (∀ w ∈ Λ', c w ≤ B * ENNReal.ofReal (1 + |w.im|)) →
        IsCarlesonLarge (diracSum Λ' c) (K * B)

/-- The finite measure `ν = Σ_{λ ∈ s} |c_λ| δ_λ`. -/
def finMeasure (s : Finset ℂ) (c : ℂ → ℂ) : Measure ℂ :=
  diracSum (s : Set ℂ) fun w ↦ ENNReal.ofReal ‖c w‖

/-- The polar part `σ(λ) = c_λ/|c_λ|` for `λ ∈ s` (`0` elsewhere and where `c_λ = 0`), so that
`μ = σ ν = Σ_{λ ∈ s} c_λ δ_λ`. -/
def finPolar (s : Finset ℂ) (c : ℂ → ℂ) (z : ℂ) : ℂ :=
  ∑ w ∈ s, ({w} : Set ℂ).indicator (fun _ ↦ c w / (‖c w‖ : ℂ)) z

/-- (A theorem, not an instance, so that the `sorry` does not propagate through instance
resolution; use `haveI`.) -/
theorem isFiniteMeasure_finMeasure (s : Finset ℂ) (c : ℂ → ℂ) :
    IsFiniteMeasure (finMeasure s c)

theorem finMeasure_compl (s : Finset ℂ) (c : ℂ → ℂ) : finMeasure s c (s : Set ℂ)ᶜ = 0

theorem measurable_finPolar (s : Finset ℂ) (c : ℂ → ℂ) : Measurable (finPolar s c)

theorem norm_finPolar_le_one (s : Finset ℂ) (c : ℂ → ℂ) (z : ℂ) : ‖finPolar s c z‖ ≤ 1

theorem finPolar_mul_norm (s : Finset ℂ) (c : ℂ → ℂ) {w : ℂ} (hw : w ∈ s) :
    finPolar s c w * ‖c w‖ = c w

open scoped Classical in
/-- `f = H u` off `s` and `f = a` on `s` (the holomorphic extension of `H u` across the
removable singularities, p. 410). -/
def finInterp (H u : ℂ → ℂ) (s : Set ℂ) (a : ℂ → ℂ) (z : ℂ) : ℂ :=
  if z ∈ s then a z else H z * u z

/-- **`H u` is entire** (p. 410, "then `f = H_Λ u` is a holomorphic function such that
`f(λ_k) = a_k`").  Near `λ ∈ s`, `u − c_λ/(π(z − λ))` is weakly holomorphic (the weak equation and
`integral_holo_mul_dbar_div`), hence holomorphic (`weyl_dbar`), and
`H u = (c_λ/π) dslope H λ + H g` with value `c_λ H'(λ)/π = a(λ)` at `λ`. -/
theorem differentiable_finInterp {H u a c : ℂ → ℂ} {s : Finset ℂ} (hH : Differentiable ℂ H)
    (hHs : ∀ w ∈ s, H w = 0) (hc : ∀ w ∈ s, c w * deriv H w = Real.pi * a w)
    (hu : IsWeakDbarSolMeasure u (finMeasure s c) (finPolar s c))
    (hud : DifferentiableOn ℂ u (s : Set ℂ)ᶜ) :
    Differentiable ℂ (finInterp H u (s : Set ℂ) a)

/-- **`|H(x)| ≤ L |x − λ|` near a zero** (`|Im λ| ≤ 1`, `x ∈ ℝ`), from the Cauchy estimate
`|H'| ≤ C e^{τ'} e^{τ'|Im|}` (M02 `MemBernstein.norm_deriv_le`) on the segment `[λ, x]`. -/
theorem norm_le_mul_norm_sub_of_eq_zero {τ' C : ℝ} {H : ℂ → ℂ} (hτ' : 0 ≤ τ')
    (hH : MemBernstein τ' H) (hC : ∀ x : ℝ, ‖H x‖ ≤ C) {w : ℂ} (hw : H w = 0)
    (hwim : |w.im| ≤ 1) (x : ℝ) :
    ‖H x‖ ≤ C * Real.exp (2 * τ') * ‖(x : ℂ) - w‖

/-- **Interpolation on finite subsets with uniform bounds** (p. 410).  Given `H` as in
`exists_HA` and a bound `M` for the data, there is `K` such that every datum `a` with
`|a(λ)| e^{−τ|Im λ|} ≤ M` on `Λ` is interpolated on every finite `s ⊆ Λ` by some `f ∈ 𝓑_τ` with
`|f| ≤ K` on `ℝ`. -/
theorem exists_finite_interp {τ ε C c : ℝ} (hτ : 0 < τ) (hε : 0 < ε) (hετ : ε < τ) (hc : 0 < c)
    {Λ : Set ℂ} (hsep : IsSeparated Λ) (hC : IsTwoSidedCarlesonSeq Λ)
    (hreal : ∀ w ∈ Λ, w.im ≠ 0) {H : ℂ → ℂ} (hHd : Differentiable ℂ H) (hH0 : ∀ w ∈ Λ, H w = 0)
    (hHle : ∀ z : ℂ, ‖H z‖ ≤ C * Real.exp ((τ - ε) * |z.im|))
    (hH' : ∀ w ∈ Λ, c * Real.exp ((τ - ε) * |w.im|) / (1 + |w.im|) ≤ ‖deriv H w‖) (M : ℝ) :
    ∃ K : ℝ, ∀ a : ℂ → ℂ, (∀ w ∈ Λ, ‖a w‖ * Real.exp (-τ * |w.im|) ≤ M) →
      ∀ s : Finset ℂ, (s : Set ℂ) ⊆ Λ →
        ∃ f : ℂ → ℂ, MemBernstein τ f ∧ (∀ w ∈ s, f w = a w) ∧ ∀ x : ℝ, ‖f x‖ ≤ K

/-- **From finite to infinite interpolation** (p. 410, "by using a normal family argument"):
cluster points along `atTop : Filter (Finset Λ)` (M02 `MemBernstein.exists_clusterPt`). -/
theorem isInterpolating_of_finite {τ : ℝ} (hτ : 0 ≤ τ) {Λ : Set ℂ}
    (h : ∀ M : ℝ, ∃ K : ℝ, ∀ a : ℂ → ℂ, (∀ w ∈ Λ, ‖a w‖ * Real.exp (-τ * |w.im|) ≤ M) →
      ∀ s : Finset ℂ, (s : Set ℂ) ⊆ Λ →
        ∃ f : ℂ → ℂ, MemBernstein τ f ∧ (∀ w ∈ s, f w = a w) ∧ ∀ x : ℝ, ‖f x‖ ≤ K) :
    IsInterpolating τ Λ

/-- A countable `Λ` can be shifted vertically off the real axis. -/
theorem exists_im_add_ne_zero {Λ : Set ℂ} (hΛ : Λ.Countable) :
    ∃ b : ℝ, ∀ w ∈ (fun v ↦ v + (b : ℂ) * I) '' Λ, w.im ≠ 0

/-- `D⁺(Λ + ib) ≤ D⁺(Λ)` (`n⁺_A(r)(Λ + ib) ≤ n⁺_{A+|b|}(r)(Λ)`).  (Belongs to M03/M09.) -/
theorem upperDensity_image_add_le (b : ℝ) (Λ : Set ℂ) :
    upperDensity ((fun v ↦ v + (b : ℂ) * I) '' Λ) ≤ upperDensity Λ

/-- If `Λ + ib` is interpolating, so is `Λ` (`f(z) = g(z + ib)`, M02 `MemBernstein.comp_sub`).
(Belongs to M09.) -/
theorem IsInterpolating.of_image_add {τ : ℝ} (hτ : 0 ≤ τ) {Λ : Set ℂ} (b : ℝ)
    (h : IsInterpolating τ ((fun v ↦ v + (b : ℂ) * I) '' Λ)) : IsInterpolating τ Λ

/-- Sufficiency for `Λ ∩ ℝ = ∅` (`exists_HA`, `exists_finite_interp`, `isInterpolating_of_finite`). -/
theorem theorem1_sufficiency_of_im_ne_zero {τ : ℝ} (hτ : 0 < τ) {Λ : Set ℂ}
    (hsep : IsSeparated Λ) (hC : IsTwoSidedCarlesonSeq Λ)
    (hD : upperDensity Λ < ENNReal.ofReal (τ / Real.pi)) (hreal : ∀ w ∈ Λ, w.im ≠ 0) :
    IsInterpolating τ Λ

/-- **Theorem 1, sufficiency** (§§3–4), with no external hypothesis. -/
theorem theorem1_sufficiency {τ : ℝ} (hτ : 0 < τ) (Λ : Set ℂ) (hsep : IsSeparated Λ)
    (hC : IsTwoSidedCarlesonSeq Λ) (hD : upperDensity Λ < ENNReal.ofReal (τ / Real.pi)) :
    IsInterpolating τ Λ
```

`theorem1_sufficiency` is character-for-character the statement of `comparator/statements.lean`.

---

## 3. Notes for NOTEBOOK

| # | Page | Type | Item |
|---|---|---|---|
| P14-1 | p. 410 | G | **Confirms N-20**, both parts: (i) `μ = Σ (a_k/H'_Λ(λ_k)) δ_{λ_k}` is not Carleson at small scales (atoms of size `≈ 1 + |Im λ_k|` after damping); every estimate of Lemma 4 uses only radii `≥ 1` (`lemma4_strong`, `IsCarlesonLarge`), and the constant is independent of `Λ'` (Lemma 1.3); (ii) with `∂̄(1/(πz)) = δ_0` one must solve `∂̄u = π Σ (a_k/H'_Λ(λ_k)) δ_{λ_k}`. |
| P14-2 | p. 410 | G | "then `f = H_Λ u` is a holomorphic function": needs the removable-singularity argument (weak equation near `λ_k`, Weyl's lemma, `dslope`), Lemma 1.5; and `f` must be *defined* as `a_k` at `λ_k` (the value of `u` there is meaningless). |
| P14-3 | p. 410 | G | "`|u(x)| ≤ M/dist(x, Λ')`" paraphrases Lemma 4's bound; boundedness of `f = H_Λ u` on `ℝ` needs `|H_Λ(x)| ≲ |x − λ_k|` near the points of `Λ` (Lemma 1.6), which the printed `|H_Λ| ≃ e^{(τ−ε)|Im z|}σ(z, Γ)` does not give (`Γ` is the wrong set, N-05). |
| P14-4 | p. 410 | G | Type of `f`: `|H_Λ u| ≤ C e^{(τ−ε)|Im z|} · o(e^{ε|Im z|})` at `∞` plus a compactness argument gives `|f| ≤ C' e^{τ|Im z|}`, hence `f ∈ 𝓑_τ` by Phragmén–Lindelöf (M02). |
| P14-5 | p. 410 | G | The normal-family argument is not spelled out: cluster point along the directed set of finite subsets (M02 `MemBernstein.exists_clusterPt`); the limit interpolates because each `λ` eventually belongs to the finite set. |
| P14-6 | p. 407 | G | **Confirms N-22**: the Carleson condition of `Λ + ia` needs separation; `D⁺(Λ + ia) ≤ D⁺(Λ)` because `D⁺` takes the supremum over all heights `A`; "`Λ` interpolating iff `Λ + ia` interpolating" needs Phragmén–Lindelöf for complex translations and the weight change `e^{τ|a|}` of the data. Only the direction "`Λ + ia` interpolating ⇒ `Λ` interpolating" is used. |
| P14-7 | p. 407 | G | The shift `a` with `η_k + a ≠ 0` exists because `Λ` is countable. It cannot in general be chosen with `inf_k |η_k + a| > 0` (M12 P12-5), which is why (5) fails and M13 avoids it. |

Status of the NOTEBOOK entries concerning M12–M14 (details in the M12/M13 tables):
- **N-01** (Lemma 3, constant `c₀`): not re-derived; M13 uses M07's normalised `multF` (`multBeta`), so it is consistent with the fix.
- **N-02, N-03, N-04, N-05, N-20, N-21, N-22, N-25: confirmed** (N-04 with the exact formula `h = κ Re z`, no constant; N-05 extended: (5) itself fails when `inf |η_k| = 0`).
- **N-23, N-24, N-26** (Lemma 3 internals): not re-derived; the M07 statements used here (`multF_estimate_two`, `log_norm_multF_sub_multU_eq_multG`, `norm_multG_le` with the constant `π/(2a)`) already incorporate them.
- **New:** M12 P12-4 (`|U_m − U_{m_R}| ≲ 1` false), P12-5 (two-sided `|Φ + U_{m_R} − (τ − ε)|Im z|| ≲ 1` and (5) false when `inf|η_k| = 0`; not fixable by a shift), P12-7 (D: Poisson lift instead of box average), M13 P13-3 (derivative bound obtained directly), P14-2–P14-5 above.

---

## 4. Implementation notes

**Mathlib API.** See the header. Points of attention:
- Lemma 1.5: the weak equation is stated with `∫ u ∂̄α = −∫ α σ dν`; for `ν = diracSum s w` with `s` finite, `∫ g d(diracSum s w)` is a finite sum (`integral_sum_measure` needs integrability for each summand; finite index `↥s`, so `integral_sum_measure` applies with every summand integrable). The subtraction of the Cauchy kernel uses `integral_sub` with `integrable_mul_dbar_of_locallyIntegrableOn` (M01 `Weyl.lean`).
- Lemma 1.5: `weyl_dbar` gives an a.e. statement on `Ω`; continuity of `v` on `Ω ∖ {λ}` comes from `hud.continuousOn` and continuity of `1/(z − λ)`.
- Lemma 1.7: the bound of `lemma4_strong` is in `ℝ≥0∞` (`ENNReal.ofReal ‖u x‖ ≤ C (1 + ∫⁻ …)`, with `‖x − z‖₊⁻¹`); convert with Lemma 1.2 (`g = ‖x − ·‖₊⁻¹`, `S = ball x 1`) to a finite real sum, then `ENNReal.toReal_le_toReal`.
- Lemma 1.7, step 3: from `Tendsto (‖u z‖ e^{−ε|Im z|}) (cocompact ℂ) (𝓝 0)` get `R₁` via `Metric.cobounded_eq_cocompact` (or `isCompact_closedBall` and `Filter.mem_cocompact`).
- Lemma 1.8: `atTop : Filter (Finset ↥Λ)`; `Filter.eventually_ge_atTop {⟨λ, hλ⟩}` gives `{λ} ⊆ i` eventually; `Frequently.and_eventually`.
- Lemma 1.10: `upperDensity` is `⨆ A, limsup …`; monotonicity `limsup_le_limsup` with `Filter.Eventually.of_forall`, then `iSup_mono'` with `A ↦ A + |b|`.

**Estimated size.**

| Lemma(s) | Lines |
|---|---|
| 1.1–1.4 (finite measures) | 150 |
| 1.5 (holomorphy of `H u`) | 200 |
| 1.6 (Lipschitz near zeros) | 40 |
| 1.7 (finite interpolation, bounds) | 250 |
| 1.8 (normal families) | 80 |
| 1.9–1.11 (shifts) | 120 |
| 1.12–1.13 (assembly) | 40 |
| **Total** | **≈ 880** |

**Risks.**
1. Lemma 1.5 combines four M01 ingredients (weak equation, Cauchy kernel, Weyl, a.e. → pointwise); the bookkeeping of test functions supported in `D(λ, r)` is the delicate part.
2. Lemma 1.7 mixes `ℝ≥0∞` (Lemma 4) and real bounds; keep `K` explicit.
3. M14 depends on sorry'd statements of M02 (`exists_clusterPt`, `norm_deriv_le`, `comp_sub`, `memBernstein_of_norm_le`), M03, M05 (`lemma4_strong`) and M13 (`exists_HA`).
4. Lemmas 1.1–1.3 and 1.10–1.11 are general and belong to M03 (measures) and M09 (shifts, `IsInterpolating`); they are stated here because those modules do not provide them. **Reconcile** when M09 is merged (it may contain `IsInterpolating` shift lemmas).

### Implementation record (branch `impl/impl-m14`, 2026-11-02)

All 18 `sorry`s of `Sufficiency/Theorem1.lean` are proved. No frozen statement was changed: `scripts/check_statements.py reviewed-m12-m14 .` prints `OK`. Every M14 declaration depends only on `propext`, `Classical.choice` and `Quot.sound`, except `theorem1_sufficiency_of_im_ne_zero` and `theorem1_sufficiency`: they also show `sorryAx`, which comes only from M13 `exists_HA` (not yet merged). Size: 586 lines, against the estimate of ≈ 880.

**Helpers added** (namespace `OCS`, in `Theorem1.lean`):
- `finPolar_apply`: `σ_s(z) = if z ∈ s then c_z/|c_z| else 0`.
- `integral_finMeasure`: `∫ g dν_s = Σ_{λ ∈ s} |c_λ| g(λ)`. It uses Mathlib's `integral_sum_dirac` (`ℂ` is finite-dimensional over `ℝ`), which needs no integrability hypothesis, and `Finset.tsum_subtype'`.
- `integral_mul_dbar_eq_of_finMeasure`: the weak equation tested against an `α` whose support meets `s` only at `z` gives `∫ u ∂̄α = −α(z) c_z`.
- `memBernstein_of_eq_mul_off_compact`: Lemma 1.7, step 3, stated separately.
- `norm_div_deriv_mul_exp_le`: `|c_λ| e^{−ε|Im λ|} ≤ (π max(M, 0)/c)(1 + |Im λ|)`.
- `norm_mul_le_of_lemma4_bound`: Lemma 1.7, step 4, stated separately.

**Deviations from §1 / §4.**
- Lemma 1.11 (`IsInterpolating.of_image_add`) is a single line, `(isInterpolating_image_add_ofReal_mul_I_iff hτ b).1 h`. M09 has since been merged into `main` and proved, and it is merged here; `Theorem1.lean` now imports `Interpolation.Basic`. This settles risk 4 for the shift of `IsInterpolating`. Lemmas 1.1–1.3 and 1.10 are still stated here.
- Lemma 1.2 uses `lintegral_indicator` + `lintegral_sum_measure` + `lintegral_dirac`, followed by the same `tsum_subtype`/`indicator_indicator` reindexing as M03 `diracSum_apply`. It does not use `Measure.restrict_sum`.
- Lemma 1.5:
  - The Cauchy kernel is written `c_λ/(π(z − λ))`, so that `integral_holo_mul_dbar_div` applies verbatim, with `H` the constant `c_λ`.
  - Its local integrability is `(locallyIntegrable_inv_sub λ).smul`.
  - The disc `D(λ, r)` with `D(λ, r) ∩ s = {λ}` comes from `Metric.isOpen_iff` applied to the complement of the closed set `s.erase λ`.
- Lemma 1.7, step 3: there is no explicit radius. `mem_cocompact`, applied to the conjunction of `|u| e^{−ε|Im|} ≤ 1` and `z ∉ s` (`IsCompact.compl_mem_cocompact`), gives a compact `K`. On `K`, `f` is bounded by `IsCompact.exists_bound_of_continuousOn`.
- Lemma 1.7, constant: `K = C_L (C + (2/δ + 1)² · 2e^{ε} B · C e^{2(τ−ε)})` with `B = π max(M, 0)/c`. The count is the real number `(2/δ + 1)²` of `encard_inter_ball_le`, not its floor. The weights `c_λ ≤ B(1 + |Im λ|)e^{ε|Im λ|}` enter `lemma4_strong` with Carleson constant `K_Λ · B.toNNReal`.
- Lemma 1.9: `Cardinal.not_countable_real` and `Set.ne_univ_iff_exists_notMem`.
- Lemma 1.10: `Set.image_inter_preimage`, `Function.Injective.encard_image` and `limsup_le_limsup` (in `ℝ≥0∞` the boundedness autoparams are discharged automatically).

**Lean / Mathlib v4.35 pitfalls met.**
- `rw` sees through local definitions introduced by `set`. `rw [ENNReal.ofReal_mul h]` rewrote inside `ENNReal.ofReal T`, where `T` had been `set`. Give the instance of the pattern explicitly.
- `gcongr` on `a * b * c ≤ d * e * f` pairs the factors by syntactic shape. Use `mul_le_mul` when the intended grouping differs.
- After `tsum_fintype`, `Finset.sum_coe_sort` does not match sums over `↥(↑s : Set ℂ)`. Use `Finset.tsum_subtype'` instead.
- `mul_le_mul_left'` does not exist. In `ℝ≥0∞`, `mul_le_mul_right h a : a * b ≤ a * c` (I-01).
- `LocallyIntegrable.smul` concludes about `c • f` (a `Pi` smul). State the target as `c • fun y ↦ …`.
- `Set.diff_subset` is deprecated in favour of `Set.sdiff_subset` (I-08).
- `finInterp` is defined with `open scoped Classical`. `simp only [finInterp, h, ↓reduceIte]` needs `h : z ∉ (s : Set ℂ)` literally: a hypothesis `h : z ∈ (↑s)ᶜ` is not used, so restate it with `have`.
