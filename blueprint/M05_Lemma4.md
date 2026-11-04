# M05 — Lemma 4: the `∂̄`-equation with uniform estimates on `ℝ`; `theoremOCS`

**Lean files:**
- `OrtegaCerdaSeip/Lemma4/Kernel.lean`: the kernel `k(w) = sin εw/(πεw²)` and the operator `kerSol` (the paper's `u₁`, `u₃`);
- `OrtegaCerdaSeip/Lemma4/Upper.lean`: the part of `μ` in `Im ≥ 10` (`u₂ − u₃`, via Jones' formula);
- `OrtegaCerdaSeip/Lemma4/Weak.lean`: generic facts on `IsWeakDbarSolMeasure` (sum, reflection, holomorphy off the support);
- `OrtegaCerdaSeip/Lemma4/Main.lean`: `lemma4Sol`, `lemma4_strong`, `lemma4`, `theoremOCS`;
- `OrtegaCerdaSeip/Foundations/HoloKernel.lean`: `integral_holo_mul_dbar_div`, copied (with proofs) from MR1949832 `ModelKernels.lean`.

**Paper:** Lemma 4 (p. 409); proof pp. 409–410; application p. 410 (second paragraph).

**Depends on:**
- M00: `dbar`, `IsWeakDbarSolMeasure`, `TheoremOCS`.
- M01: `integral_holo_mul_dbar_div` (HoloKernel), `differentiableOn_of_isWeakDbarSol_zero`, `IsWeakDbarSol`, `integrable_mul_of_locallyIntegrableOn`, `integrable_mul_dbar_of_locallyIntegrableOn`, `contDiff_one_of_top` (Weyl), `lintegral_inv_norm_sub_le_of_set`, `continuous_dbar`, `hasCompactSupport_dbar`, `tsupport_dbar_subset` (Pompeiu), `dbar_mul`, `dbar_eq_zero_of_differentiableAt`, `dbar_congr`, `fderiv_conj_apply` (Wirtinger).
- M03: `IsCarlesonLarge`, `IsCarlesonWith.isCarlesonLarge`, `expImMeasure`, `isFiniteMeasure_expImMeasure`, `expImMeasure_absolutelyContinuous`, `expImMeasure_restrict`, `expImMeasure_map_conj`, `IsCarlesonLarge.mono`, `IsCarlesonLarge.map_conj`, `IsCarlesonLarge.of_expImMeasure`, `isCarlesonLarge_of_isFiniteMeasure`, `IsCarlesonLarge.lintegral_tail_le`, `IsCarlesonLarge.lintegral_poisson_le`, `isCarlesonWith_volume_strip`.
- M04: `jonesSol`, `norm_jonesSol_le_strip`, `jonesSol_decay`, `jonesSol_isWeakDbarSol`, `continuousOn_jonesSol`.
- Mathlib:
  - `dslope`, `dslope_same`, `dslope_of_ne`, `Complex.differentiableOn_dslope`;
  - `Convex.norm_image_sub_le_of_norm_deriv_le`, `Complex.norm_exp`, `Complex.sin`, `Complex.cos`, `Complex.hasDerivAt_sin`;
  - `Real.smoothTransition`, `Real.smoothTransition.contDiff`, `Real.smoothTransition.zero_of_nonpos`, `Real.smoothTransition.one_of_one_le`;
  - `LinearIsometryEquiv.measurePreserving` (with `Complex.conjLIE`), `MeasureTheory.MeasurePreserving.integral_comp`, `MeasurableEmbedding.integral_map`, `integral_conj`;
  - `MeasureTheory.integral_withDensity_eq_integral_toReal_smul`, `MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero`, `MeasureTheory.integral_add_measure`, `MeasureTheory.Measure.restrict_add_restrict_compl`, `MeasureTheory.Measure.map_map`;
  - `MeasureTheory.integral_integral_swap`, `MeasureTheory.lintegral_lintegral_swap`, `MeasureTheory.AEStronglyMeasurable.integral_prod_right'`, `MeasureTheory.enorm_integral_le_lintegral_enorm`, `MeasureTheory.integral_sub_left_eq_self`;
  - `MeasureTheory.continuousAt_of_dominated`, `MeasureTheory.continuous_of_dominated`;
  - `Metric.cobounded_eq_cocompact`, `Filter.hasBasis_cobounded_norm`, `tendsto_norm_atTop_iff_cobounded`, `Homeomorph.comap_cocompact` (for `conj`).

---

## 0. The paper

**Definition (p. 409).** "We say that a measure `μ ∈ M(ℂ)` is a two-sided Carleson measure whenever there is a constant `K` such that `|μ|(D) ≤ K r(D)`, where `D` is any disk of radius `r(D)` with its center on the real axis. The smallest such constant `K` is called the Carleson constant of `μ`."

**Lemma 4 (p. 409).** "Let `μ ∈ M(ℂ)` be a compactly supported measure such that `e^{−ε|Im z|} dμ(z)` is a two-sided Carleson measure. Then there is a solution `u` to `∂̄u = μ` such that

`limsup_{z→∞} |u(z)| e^{−ε|Im z|} < ∞` and `|u(x)| ≤ C (1 + ∫_{|z−x|<1} d|μ|(z)/|x − z|)`

for any `x ∈ ℝ`, where `C` depends only on `ε` and on the Carleson constant of `μ`. In particular, it does not depend on the support of `μ`."

**Proof (pp. 409–410), as printed.**
1. "We split the measure `μ` into two measures `μ₁ + μ₂`, where the support of `μ₁` is contained in the strip `|Im z| ≤ 10`, and the support of `μ₂` is contained in `|Im z| ≥ 10`. We solve the problems `∂̄u₁ = μ₁` and `∂̄u₂ = μ₂` separately. For the measure `μ₁` we take as solution `u₁(z) = (1/π) ∫_ℂ sin ε(z−ζ)/(ε(z−ζ)²) dμ₁(ζ)`."
2. "Because the support `μ₁` is contained in `|Im z| ≤ 10`, it is plain that `u₁` has the properties `limsup |u₁(z)| e^{−ε|Im z|} < ∞` and `|u₁(x)| ≤ C(1 + ∫_{|z−x|<1} d|μ|(z)/|x−z|)`. The problem lies then in solving `∂̄u₂ = μ₂` with the right estimates."
3. Jones' solution `v₁` of `∂̄v₁ = e^{iεz} dμ₂` in `ℂ₀⁺` and its properties (M04 §0). "Analogously, there is a solution `v₂` to the equation `∂̄v₂ = e^{−iεz} dμ₂` in the lower half-plane with similar estimates."
4. "We take as an approximate solution to `∂̄u₂ = μ₂` the function `u₂ = φ(z) e^{iεz} v₂(z)` in the lower half-plane and `u₂ = φ(z) e^{iεz} v₁(z)` in the upper half-plane, where `φ` is a cut-off function which equals 0 in a strip of width one along the real axis and 1 outside a strip of width 2 along the real axis." (Both exponents are printed `e^{iεz}`, checked at 600 dpi.)
5. "The function `u₂` has the right growth, but it does not satisfy `∂̄u₂ = μ₂` because of the cut-off function. This can be remedied by correcting `u₂` with the help of a new function `u₃` satisfying `∂̄u₃ = ∂̄u₂ − μ₂`: Since `|∂̄u₂|` is bounded by a constant times the characteristic function of two strips which lie along the real axis (containing the support of `∇φ`), we choose `u₃(z) = (1/π) ∫_{1<|Im ζ|<2} sin ε(z−ζ)/(ε(z−ζ)²) ∂̄u₂(ζ) dm(ζ)`."
6. "We conclude that the function `u = u₁ + u₂ − u₃` satisfies the equation `∂̄u = μ` and has the desired growth properties. ∎"

**Application (p. 410).** "…solve the equation `∂̄u = Σ_{λ_k ∈ Λ'} (a_k/H'_Λ(λ_k)) δ_{λ_k}`; then `f = H_Λ u` is a holomorphic function such that `f(λ_k) = a_k` … This function `u` is obtained from Lemma 4, because the measure `μ = Σ (a_k/H'_Λ(λ_k)) δ_{λ_k}` satisfies the hypothesis of that lemma."

**As quoted in MR1949832 (p. 375 there)** — `TheoremOCS`: `limsup = 0` instead of `< ∞`, and `u` holomorphic off the support.

---

## 1. Detailed proof

**Conventions.** `μ = σν` with `ν` finite, `ν(Lᶜ) = 0` for a compact `L`, `σ` measurable, `|σ| ≤ 1`. The hypothesis is `IsCarlesonLarge (expImMeasure ε ν) K`, i.e. `∫_{D(x,r)} e^{−ε|Im z|} dν ≤ K r` for `x ∈ ℝ`, `r ≥ 1`. This is implied by the printed hypothesis (M03 §1.1, `IsCarlesonWith.isCarlesonLarge`), and it is what the application on p. 410 provides (M03 §3, G1). `‖σ‖ ≤ 1` instead of `= 1` is a harmless generalization, convenient for M14.

Pieces of the measure: `A = {|Im w| < 10}`, `B = {Im w ≥ 10}`, `C = {Im w ≤ −10}` (a measurable partition of `ℂ`). `ν₁ = ν|_A`, `ν₊ = ν|_B`, `ν₋ = ν|_C`.

### 1.1 The kernel (`Lemma4/Kernel.lean`)

`k(w) = sin(εw)/(πεw²)` (`sinKernel ε w`), `ε > 0`.

1. **`norm_sinKernel_le_sq`: `|k(w)| ≤ e^{ε|Im w|}/(πε|w|²)`.** `sin a = (e^{ia} − e^{−ia})/(2i)` and `|e^{±ia}| = e^{∓Im a}`, so `|sin a| ≤ cosh(Im a) ≤ e^{|Im a|}`. Take `a = εw`. For `w = 0` both sides are `0` (`x/0 = 0`).
2. **`norm_sinKernel_le`: `|k(w)| ≤ e^{ε|Im w|}/(π|w|)`.** Similarly `|cos ξ| ≤ e^{|Im ξ|}`. On the segment `[0, a]`, `|Im ξ| ≤ |Im a|`, so the mean value inequality (`Convex.norm_image_sub_le_of_norm_deriv_le`, `(sin)' = cos`) gives `|sin a| = |sin a − sin 0| ≤ |a| e^{|Im a|}`. With `a = εw`: `|k(w)| ≤ ε|w| e^{ε|Im w|}/(πε|w|²)`.
3. **`sinKernelFactor`, `differentiable_sinKernelFactor`, `sinKernelFactor_self`, `sinKernel_sub_eq`.** `G_ζ(z) = dslope (z ↦ sin(ε(z − ζ))) ζ z / ε` is entire (`Complex.differentiableOn_dslope` with `s = univ`). `G_ζ(ζ) = (d/dz) sin(ε(z−ζ))|_{z=ζ}/ε = ε cos 0/ε = 1` (`dslope_same`). For `z ≠ ζ`, `G_ζ(z) = sin(ε(z−ζ))/(ε(z−ζ))` (`dslope_of_ne`, `sin 0 = 0`). Hence `k(z − ζ) = G_ζ(z)/(π(z − ζ))` for all `z` (both sides `0` at `z = ζ`; for `ε = 0` both sides are `0`).
4. **`integral_sinKernel_mul_dbar`: `∫ k(z − ζ) ∂̄α(z) dm(z) = −α(ζ)`** for `α ∈ C_c^∞`. By 3 the integrand is `G_ζ(z) ∂̄α(z)/(π(z−ζ))`. Apply `integral_holo_mul_dbar_div` with `Ω = univ` and `G_ζ(ζ) = 1`. *So `∂̄k = δ₀`: `k = (1/(πw)) · (entire function equal to `1` at `0`)`.*
5. `measurable_sinKernel`: composition of measurable operations.

### 1.2 The operator `kerSol ε ν θ (z) = ∫ k(z − ζ) θ(ζ) dν(ζ)`

**Lemma 1.2.1 (`kerSol_isWeakDbarSolMeasure`).** If `ν` is s-finite, `θ ∈ L¹(ν)`, and `θ(ζ) ≠ 0 ⇒ |Im ζ| ≤ b` for `ν`-a.e. `ζ`, then `∂̄(kerSol ε ν θ) = θν` weakly.

*Proof.*
- *Uniform local bound.* For a compact `Q ⊆ D̄(0, R)` and `|Im ζ| ≤ b`: `|Im(z − ζ)| ≤ R + b` on `Q`, so by 1.1.2 and `lintegral_inv_norm_sub_le_of_set`,

  `∫_Q |k(z − ζ)| dm(z) ≤ (e^{ε(R+b)}/π)(2π + |Q|) =: C_Q`.
- *Measurability.* `(z, ζ) ↦ k(z − ζ)θ(ζ)` is `AEStronglyMeasurable` on `volume.prod ν`, so `kerSol` is `AEStronglyMeasurable` (`AEStronglyMeasurable.integral_prod_right'`, needs `SFinite ν`).
- *Local integrability.* `∫_Q |kerSol| ≤ ∫_ζ |θ(ζ)| ∫_Q |k(z−ζ)| dm dν ≤ C_Q ‖θ‖_{L¹(ν)}` (Tonelli; where `θ(ζ) = 0` the integrand vanishes).
- *Identity.* For `α ∈ C_c^∞` with `Q = tsupport α`, the same bound times `sup|∂̄α|` gives integrability of `(z,ζ) ↦ k(z − ζ)θ(ζ)∂̄α(z)` on `m × ν`. Fubini and 1.1.4 give `∫ kerSol · ∂̄α = ∫ θ(ζ)(−α(ζ)) dν = −∫ αθ dν`. ∎

**Lemma 1.2.2 (`enorm_kerSol_real_le`, the estimate on `ℝ`).** If `IsCarlesonLarge ν K`, `|θ| ≤ M` and `θν` is carried by `|Im ζ| ≤ b`, then for `x ∈ ℝ`:

`|kerSol(x)| ≤ M ( (e^{εb}/π) ∫_{D(x,1)} dν(ζ)/|x − ζ| + 6 e^{εb} K/(πε) )`.

*Proof.* `‖∫ f‖ₑ ≤ ∫⁻ ‖f‖ₑ` (`enorm_integral_le_lintegral_enorm`; no integrability needed). For a.e. `ζ` with `θ(ζ) ≠ 0`, `|Im(x − ζ)| = |Im ζ| ≤ b`, so:
- on `D(x, 1)`: `|k(x − ζ)| ≤ e^{εb}/(π|x − ζ|)` (1.1.2; at `ζ = x`, `k(0) = 0`);
- off `D(x, 1)`: `|k(x − ζ)| ≤ e^{εb}/(πε|x − ζ|²)` (1.1.1), and `∫_{|x−ζ|≥1} dν/|x−ζ|² ≤ 6K` (M03 `lintegral_tail_le`, `R = 1`). ∎

This is the paper's "it is plain that `u₁` has the properties" (step 2). The Carleson hypothesis is used only through the tail bound.

**Lemma 1.2.3 (`continuousOn_kerSol`).** For finite `ν` with `ν(Lᶜ) = 0`, `L` compact, and `θ` bounded: `kerSol` is continuous on `Lᶜ`.

*Proof.* Let `z₀ ∉ L`, `δ = dist(z₀, L)/2 > 0`, `L ⊆ D̄(0, R₀)`. For `z ∈ D(z₀, δ)` and `ζ ∈ L`: `|z − ζ| ≥ δ`, so `|k(z−ζ)θ(ζ)| ≤ M e^{ε(|Im z₀| + δ + R₀)}/(πδ)`, a constant. `z ↦ k(z − ζ)` is continuous at `z₀` (`z₀ ≠ ζ`). Then `continuousAt_of_dominated`. ∎

**Lemma 1.2.4 (`tendsto_kerSol`).** Same hypotheses: `|kerSol(z)| e^{−ε|Im z|} → 0` as `z → ∞`.

*Proof.* For `|z| ≥ 2R₀ + 1` and `ζ ∈ L`: `|z − ζ| ≥ |z|/2 ≥ 1`. Moreover `e^{ε|Im(z−ζ)|} e^{−ε|Im z|} ≤ e^{ε|Im ζ|} ≤ e^{εR₀}`. So `|kerSol(z)| e^{−ε|Im z|} ≤ 4M e^{εR₀} ν(ℂ)/(πε|z|²)`. Conclude with `cocompact = comap ‖·‖ atTop` (`Metric.cobounded_eq_cocompact`, `comap_norm_atTop`). ∎

**Lemmas 1.2.5–1.2.7 (Lebesgue densities; for `u₃`).** Let `g` be bounded by `M`, with `g(z) ≠ 0 ⇒ |Im z| ≤ b`.
- `kerSol_volume_eq_restrict`: if `g = 0` off a measurable `S`, then `kerSol ε volume g = kerSol ε (volume|_S) g` (`setIntegral_eq_integral_of_forall_compl_eq_zero`).
- `continuous_kerSol_volume` (`g` continuous). Substitute `ζ = z − w` (`integral_sub_left_eq_self`): `kerSol(z) = ∫ k(w) g(z − w) dm(w)`. For `z ∈ D(z₀, 1)` the integrand is bounded by `M |k(w)| 1_{|Im w| ≤ B}`, `B = |Im z₀| + 1 + b`. This bound is integrable: `∫_{|w|<1} e^{εB}/(π|w|) = 2e^{εB}`, and `∫_{|Im w| ≤ B, |w| ≥ 1} e^{εB}/(πε|w|²) ≤ e^{εB}/(πε) · 6 · 4B` (M03 `isCarlesonWith_volume_strip` with constant `4B`, then `lintegral_tail_le` at `x = 0`). The integrand is continuous in `z` for each `w`; `continuousAt_of_dominated`.
- `tendsto_kerSol_volume` (`g → 0` at `∞`). Let `H(w) = min(1/(π|w|), 1/(πε|w|²))`; then `|k(z − ζ)| e^{−ε|Im z|} ≤ e^{εb} H(z − ζ)` for `|Im ζ| ≤ b`. The integral `I_b = sup_z ∫_{|Im ζ| ≤ b} H(z − ζ) dm(ζ)` is finite: `≤ 2 + 24b/(πε)`, using the shifted strip `{|Im ζ − …| ≤ b}` and the tail lemma at `x = Re z`. Given `η > 0`, take `R` with `|g| ≤ η` off `D̄(0, R)`. Then

  `|kerSol(z)| e^{−ε|Im z|} ≤ e^{εb}(η I_b + M · πR² · 4/(πε|z|²))` for `|z| ≥ 2R + 2`,

  which is `< 2e^{εb} I_b η` for large `|z|`. ∎

### 1.3 The part in `Im z ≥ 10` (`Lemma4/Upper.lean`)

**Setting.** `ν` finite, `ν(Lᶜ) = 0`, `L` compact, `L ⊆ {Im ≥ 10}`, `σ` measurable, `|σ| ≤ 1`, `ε > 0`.
- `ρ = expImMeasure ε ν = e^{−ε|Im w|}ν` is finite (M03), with `ρ(Lᶜ) = 0` (absolute continuity) and `Im w ≥ 10` `ρ`-a.e. (`ae_ten_le_im_expImMeasure`).
- `θ(w) = e^{iε Re w} σ(w)` (`upperTheta`), `|θ| ≤ 1` (`norm_upperTheta_le`).
- `v₁ = jonesSol ρ θ`.

Since `e^{−ε|Im w|} = e^{−ε Im w}` on `L`: `θρ = e^{iε Re w} e^{−ε Im w} σν = e^{iεw} σν`, the paper's `dσ = e^{iεz}dμ₂` (`integral_upperTheta`: `∫ βθ dρ = ∫ β e^{iεw} σ dν` for continuous `β`, by `integral_withDensity_eq_integral_toReal_smul` and a pointwise identity on `L`).

**Cut-off.** `φ(z) = χ(Im z − 1)` with `χ = Real.smoothTransition` (`cutoff`). It is `C^∞`, with `φ = 0` for `Im z ≤ 1` and `φ = 1` for `Im z ≥ 2` (`cutoff_eq_zero`, `cutoff_eq_one`, `contDiff_cutoff`). `∂̄φ = 0` off `1 ≤ Im z ≤ 2` (`dbar_cutoff_eq_zero`: `φ` is locally constant there, `dbar_congr`), and `|∂̄φ| ≤ C_φ` (`exists_norm_dbar_cutoff_le`: `∂̄φ = (i/2)χ'(Im z − 1)` and `χ'` is continuous with support in `[0, 1]`).

**Definitions.**
- `u₂ = φ e^{−iεz} v₁`. The paper prints `e^{iεz} v₁` (§3 T1). With `e^{−iεz}`, `∂̄u₂ = e^{−iεz}e^{iεz}μ₂ = μ₂` where `φ = 1`.
- `g = (∂̄φ) e^{−iεz} v₁` (`upperG`) is the paper's `∂̄u₂ − μ₂`.
- `u₃ = kerSol ε volume g`.
- `upperSol = u₂ − u₃`.

**Lemma 1.3.1 (properties of `g`).**
1. `upperG_eq_zero`: `g = 0` off `1 ≤ Im z ≤ 2`.
2. `norm_upperG_le` (uniform): `|g| ≤ C₀ e^{12K}` with `C₀ = C_φ e^{2ε} · 3/π`, whenever `IsCarlesonLarge ρ K`. On `1 ≤ Im z ≤ 2`, `|e^{−iεz}| = e^{ε Im z} ≤ e^{2ε}`, and M04 `norm_jonesSol_le_strip` gives `|v₁| ≤ (3/π)e^{12K}`.
3. `continuous_upperG`: `v₁` is continuous on `{0 < Im} ∩ Lᶜ ⊇ {0 < Im < 10}` (M04 `continuousOn_jonesSol`). `∂̄φ e^{−iεz}` is continuous and vanishes on the open sets `{Im < 1}`, `{Im > 2}`. So `g` is continuous on the open cover `{1/2 < Im < 10} ∪ {Im < 1} ∪ {Im > 2}` of `ℂ`.
4. `tendsto_upperG`: by M04 `jonesSol_decay`, `|g(z)| ≤ C_φ e^{2ε} C/|z|²` for large `|z|` with `Im z ≥ 0`, and `g = 0` for `Im z < 1`.
5. `integrable_upperG`: `g` is continuous and `|g(z)| ≤ C' 1_S(z)/(1 + |z|²)` (from 2 with `K = ρ(ℂ)` via `isCarlesonLarge_of_isFiniteMeasure`, and 4), where `S = {1 ≤ Im ≤ 2}`. Moreover `∫_S dm/(1 + |z|²) ≤ 3 · 2 = 6` (M03: `vol|_S` is Carleson with constant `2`; Poisson with `s = 0`, `t = 1`).

**Theorem 1.3.2 (`upperSol_isWeakDbarSolMeasure`): `∂̄(u₂ − u₃) = σν`.**

*Proof.* Write `Φ = (φ : ℂ)` and `e(z) = e^{−iεz}` (entire). Let `α ∈ C_c^∞`.
1. `β := Φ e α` is `C_c^∞` with `tsupport β ⊆ {Im ≥ 1} ⊆ ℂ⁺`, and `∂̄β = e(Φ ∂̄α + α ∂̄Φ)` (`dbar_mul` twice, `dbar_eq_zero_of_differentiableAt` for `e`).
2. M04 `jonesSol_isWeakDbarSol`: `∫ v₁ ∂̄β = −∫ βθ dρ = −∫ Φ e α e^{iεw} σ dν = −∫ ασ dν`, by `integral_upperTheta` and `Φ = 1`, `e(w)e^{iεw} = 1` on `L ⊆ {Im ≥ 10}`.
3. Hence `∫ u₂ ∂̄α = ∫ v₁ e Φ ∂̄α = ∫ v₁ ∂̄β − ∫ v₁ e α ∂̄Φ = −∫ασ dν − ∫ α g dm`. All three integrands are integrable: `v₁ ∈ L¹_loc(ℂ⁺)` times continuous functions with compact support in `ℂ⁺` (`integrable_mul_of_locallyIntegrableOn`), and `αg` is continuous with compact support.
4. Lemma 1.2.1 (`ν = volume`, `θ = g`, `b = 2`, `g ∈ L¹` by 1.3.1.5): `∫ u₃ ∂̄α = −∫ α g dm`.
5. Subtract: `∫ (u₂ − u₃) ∂̄α = −∫ ασ dν`.

*Local integrability:* `u₂` is locally integrable on the open set `{Im > 1/2}`: `v₁ ∈ L¹_loc(ℂ⁺)` times the continuous `Φe`. On the open set `{Im < 1}`, `u₂ = 0`. These two open sets cover `ℂ`. `u₃` is continuous (1.3.3). ∎

**Theorem 1.3.3 (`continuousOn_upperSol`).** `u₂` is continuous on `({0 < Im} ∩ Lᶜ) ∪ {Im < 1} ⊇ Lᶜ`: there `v₁` is continuous, resp. `u₂ ≡ 0`. `u₃` is continuous on `ℂ` (1.2.6 with `g` continuous, bounded, `b = 2`).

**Theorem 1.3.4 (`tendsto_upperSol`).** For `Im z ≥ 0`: `|u₂(z)| e^{−ε|Im z|} = φ(z)|v₁(z)| ≤ |v₁(z)| → 0` (M04 decay), and `u₂ = 0` for `Im z < 1`. For `u₃`: Lemma 1.2.7 with `g` bounded (1.3.1.2), `b = 2`, `g → 0` (1.3.1.4).

**Theorem 1.3.5 (`norm_upperSol_real_le`, the estimate on `ℝ`).** For `x ∈ ℝ`: `φ(x) = 0`, so `upperSol(x) = −u₃(x) = −kerSol ε (vol|_S) g (x)` (1.2.5). By Lemma 1.2.2 with `ν = vol|_S` (Carleson constant `2`), `b = 2`, `M = C₀e^{12K}`, and `∫_{D(x,1)} d(vol|_S)/|x − ζ| = 0` (because `D(x, 1) ∩ S = ∅`):

`|upperSol(x)| ≤ C₀ e^{12K} · 12 e^{2ε}/(πε) =: C₊(ε, K)`. ∎

### 1.4 Generic facts (`Lemma4/Weak.lean`)

1. **`IsWeakDbarSolMeasure.add`.** For finite `ν₁, ν₂` and bounded measurable `σ`: `∫(u₁ + u₂)∂̄α = −∫ασ dν₁ − ∫ασ dν₂ = −∫ασ d(ν₁ + ν₂)` (`integral_add`, using `L¹_loc × C_c`; `integral_add_measure`, with `ασ` bounded hence integrable).
2. **`reflectFun f (z) = conj(f(z̄))`**; `reflectFun_reflectFun`, `norm_reflectFun`, `reflectFun_ofReal` (proved one-liners), `measurable_reflectFun`, `continuousOn_reflectFun`, `tendsto_reflectFun` (`conj` is an isometric involution and `|Im z̄| = |Im z|`; `cocompact` is `conj`-invariant).
3. **`dbar_reflectFun`.** `D(conj ∘ f ∘ conj)(z) = conj ∘ L ∘ conj` with `L = Df(z̄)`. Then `½(conj L(1) + i conj L(−i)) = conj(½(L(1) + i L(i)))`, i.e. `∂̄(reflectFun f)(z) = conj(∂̄f(z̄))` (`fderiv_conj_apply` in Wirtinger, chain rule with the ℝ-linear `conj`).
4. **`IsWeakDbarSolMeasure.reflect`.** If `∂̄u = σν`, then `∂̄(reflectFun u) = (reflectFun σ) · conj_*ν`. For `β ∈ C_c^∞` let `α = reflectFun β` (again `C_c^∞`). Then:
   - `∫ conj(u(z̄)) ∂̄β(z) dm = conj ∫ u(w) conj(∂̄β(w̄)) dm(w)` (`conj` preserves `volume`: `Complex.conjLIE.measurePreserving`; `integral_conj`);
   - `conj(∂̄β(w̄)) = ∂̄α(w)` (3), and `∫ u ∂̄α = −∫ ασ dν`;
   - `conj ∫ conj(β(w̄)) σ(w) dν(w) = ∫ β(w̄) conj σ(w) dν(w) = ∫ β · reflectFun σ d(conj_*ν)` (`MeasurableEmbedding.integral_map`).

   No integrability is needed (the identities `integral_conj` and `integral_map` hold for all functions). `reflectFun u` is locally integrable since `conj` is a measure-preserving homeomorphism.
5. **`IsWeakDbarSolMeasure.differentiableOn`.** If `L` is closed, `ν(Lᶜ) = 0` and `u` is continuous on `Lᶜ`, then `IsWeakDbarSol Lᶜ u 0`: for `α` with `tsupport α ⊆ Lᶜ`, `ασ = 0` on `L ⊇` (a.e.) the support of `ν`, so `∫ασ dν = 0`. Then M01 `differentiableOn_of_isWeakDbarSol_zero`. *This is how the holomorphy off `L` required by `TheoremOCS` is obtained; the paper does not state it.*

### 1.5 Assembly (`Lemma4/Main.lean`)

`lemma4Sol ε ν σ = kerSol ε ν₁ σ + upperSol ε ν₊ σ + reflectFun (upperSol ε (conj_*ν₋) (reflectFun σ))`.

- **`restrict_add_restrict_add_restrict`.** `ν₁ + ν₊ + conj_*(conj_*ν₋) = ν` (`Measure.map_map`, `conj ∘ conj = id`, `Measure.restrict_add_restrict_compl` twice).
- **Data for the lower piece.** `ν₋* = conj_*ν₋` is finite and carried by `L₋* = conj(L ∩ C)`, which is compact, contained in `{Im ≥ 10}`, and `ν₋*(L₋*ᶜ) = ν(C ∖ L) = 0`. `σ* = reflectFun σ` is measurable with `|σ*| ≤ 1`. Carleson: `expImMeasure ε ν₋* = conj_*(expImMeasure ε ν₋)` (M03 `expImMeasure_map_conj`), so `IsCarlesonLarge … K` by `map_conj` and `mono` (`expImMeasure ε ν₋ = (expImMeasure ε ν)|_C ≤ expImMeasure ε ν`, M03 `expImMeasure_restrict`). The same holds for `ν₊` with `L₊ = L ∩ B`.
- **`lemma4Sol_isWeakDbarSolMeasure`.** 1.2.1 for `ν₁` (`b = 10`, `σ ∈ L¹(ν₁)`), 1.3.2 for `ν₊`, 1.3.2 + 1.4.4 for `ν₋*` (with `reflectFun σ* = σ`), then 1.4.1 twice and the partition.
- **`continuousOn_lemma4Sol`.** 1.2.3 (`L` for `ν₁`), 1.3.3 (`L₊ ⊆ L`), and 1.3.3 + 1.4.2 for the lower piece: continuous on `conj⁻¹(L₋*ᶜ) = (L ∩ C)ᶜ ⊇ Lᶜ`.
- **`tendsto_lemma4Sol`.** Sum of three terms tending to `0` (1.2.4, 1.3.4, 1.3.4 + `tendsto_reflectFun`).
- **`lemma4Sol_real_le` (constants).** Let `I(x) = ∫_{D(x,1)} dν/|x − ζ|`.
  - `ν₁` is Carleson with constant `e^{10ε}K` (M03 `of_expImMeasure`, `b = 10`, applied to `ν₁`, whose damped measure is `≤` that of `ν`). By 1.2.2 (`M = 1`, `b = 10`): `|u₁(x)| ≤ (e^{10ε}/π) I(x) + 6e^{20ε}K/(πε)` (`∫ … dν₁ ≤ ∫ … dν`).
  - Upper and lower pieces: `≤ C₊(ε, K)` each (1.3.5; `|reflectFun F (x)| = |F(x)|` for real `x`).
  - Hence `|u(x)| ≤ C(1 + I(x))` with `C = max(e^{10ε}/π, 6e^{20ε}K/(πε) + 2C₊)`, which depends only on `ε` and `K`.

### 1.6 The main statements

- **`lemma4_strong`.** `C` from `lemma4Sol_real_le`. The weak equation, `tendsto` and the estimate come from §1.5. Holomorphy comes from 1.4.5 with `continuousOn_lemma4Sol` (`L` is compact, hence closed).
- **`lemma4`** (statement of `comparator/statements.lean`). `|σ| = 1 ⇒ |σ| ≤ 1`. The hypothesis measure is literally `expImMeasure ε ν`, and `IsCarlesonWith ⇒ IsCarlesonLarge`. Take `u = lemma4Sol ε ν σ`. Growth: `tendsto … (cocompact ℂ) (𝓝 0)` gives `‖u z‖e^{−ε|Im z|} ≤ 1` eventually along `cocompact = cobounded` (`Metric.cobounded_eq_cocompact`, `Filter.hasBasis_cobounded_norm`), i.e. for `‖z‖ ≥ R`. So `M = 1`.
- **`theoremOCS`.** Unfold `TheoremOCS`. For `α > 0`, `K`, take `C` from `lemma4_strong` with `ε = α`. Everything matches except the estimate, which is required only for `x ∉ L` in the form `ofReal(1/‖x − z‖)`. Since `x ∈ Lᶜ`, `ν{x} = 0`, and `ofReal(1/‖x−z‖) = ‖x − z‖₊⁻¹` for `z ≠ x` (`ENNReal.ofReal_inv_of_pos`). So the two `lintegral`s over `D(x,1)` agree (`lintegral_congr_ae`). (At `z = x` the two integrands differ, `0` versus `∞`. This is why Lemma 4 is stated with `‖·‖₊⁻¹`: then an atom at `x ∈ ℝ` makes the right side infinite, as it should.)

---

## 2. Lean statements

All compile; proofs `sorry` except the one-liners `cutoff_eq_zero`, `cutoff_eq_one`, `reflectFun_reflectFun`, `norm_reflectFun`, `reflectFun_ofReal` (proved), and `Foundations/HoloKernel.lean` (copied, proved; listed in M04 §2).

```lean
-- OrtegaCerdaSeip/Lemma4/Kernel.lean
def sinKernel (ε : ℝ) (w : ℂ) : ℂ :=
  Complex.sin (ε * w) / ((Real.pi : ℂ) * ε * w ^ 2)

def sinKernelFactor (ε : ℝ) (ζ z : ℂ) : ℂ :=
  dslope (fun z ↦ Complex.sin (ε * (z - ζ))) ζ z / ε

theorem differentiable_sinKernelFactor (ε : ℝ) (ζ : ℂ) :
    Differentiable ℂ (sinKernelFactor ε ζ)

theorem sinKernelFactor_self {ε : ℝ} (hε : ε ≠ 0) (ζ : ℂ) : sinKernelFactor ε ζ ζ = 1

theorem sinKernel_sub_eq (ε : ℝ) (ζ z : ℂ) :
    sinKernel ε (z - ζ) = sinKernelFactor ε ζ z / ((Real.pi : ℂ) * (z - ζ))

theorem measurable_sinKernel (ε : ℝ) : Measurable (sinKernel ε)

theorem norm_sinKernel_le {ε : ℝ} (hε : 0 < ε) (w : ℂ) :
    ‖sinKernel ε w‖ ≤ Real.exp (ε * |w.im|) / (Real.pi * ‖w‖)

theorem norm_sinKernel_le_sq {ε : ℝ} (hε : 0 < ε) (w : ℂ) :
    ‖sinKernel ε w‖ ≤ Real.exp (ε * |w.im|) / (Real.pi * ε * ‖w‖ ^ 2)

theorem integral_sinKernel_mul_dbar {ε : ℝ} (hε : 0 < ε) {α : ℂ → ℂ}
    (hα : ContDiff ℝ (⊤ : ℕ∞) α) (hαc : HasCompactSupport α) (ζ : ℂ) :
    ∫ z, sinKernel ε (z - ζ) * dbar α z = -α ζ

def kerSol (ε : ℝ) (ν : Measure ℂ) (θ : ℂ → ℂ) (z : ℂ) : ℂ :=
  ∫ ζ, sinKernel ε (z - ζ) * θ ζ ∂ν

theorem kerSol_isWeakDbarSolMeasure {ε : ℝ} (hε : 0 < ε) {ν : Measure ℂ} [SFinite ν]
    {θ : ℂ → ℂ} (hθ : Integrable θ ν) {b : ℝ} (hb : ∀ᵐ ζ ∂ν, θ ζ ≠ 0 → |ζ.im| ≤ b) :
    IsWeakDbarSolMeasure (kerSol ε ν θ) ν θ

theorem enorm_kerSol_real_le {ε : ℝ} (hε : 0 < ε) {ν : Measure ℂ} {θ : ℂ → ℂ} {b : ℝ}
    {K M : ℝ≥0} (hC : IsCarlesonLarge ν K) (hθ : ∀ ζ, ‖θ ζ‖ ≤ M)
    (hb : ∀ᵐ ζ ∂ν, θ ζ ≠ 0 → |ζ.im| ≤ b) (x : ℝ) :
    ‖kerSol ε ν θ x‖ₑ ≤
      M * (ENNReal.ofReal (Real.exp (ε * b) / Real.pi) *
          ∫⁻ ζ in ball (x : ℂ) 1, (‖(x : ℂ) - ζ‖₊ : ℝ≥0∞)⁻¹ ∂ν +
        ENNReal.ofReal (6 * Real.exp (ε * b) / (Real.pi * ε)) * K)

theorem continuousOn_kerSol {ε : ℝ} (hε : 0 < ε) {ν : Measure ℂ} [IsFiniteMeasure ν]
    {L : Set ℂ} (hL : IsCompact L) (hνL : ν Lᶜ = 0) {θ : ℂ → ℂ}
    (hθ : AEStronglyMeasurable θ ν) {M : ℝ} (hθM : ∀ ζ, ‖θ ζ‖ ≤ M) :
    ContinuousOn (kerSol ε ν θ) Lᶜ

theorem tendsto_kerSol {ε : ℝ} (hε : 0 < ε) {ν : Measure ℂ} [IsFiniteMeasure ν]
    {L : Set ℂ} (hL : IsCompact L) (hνL : ν Lᶜ = 0) {θ : ℂ → ℂ} {M : ℝ} (hθM : ∀ ζ, ‖θ ζ‖ ≤ M) :
    Tendsto (fun z ↦ ‖kerSol ε ν θ z‖ * Real.exp (-ε * |z.im|)) (cocompact ℂ) (𝓝 0)

theorem kerSol_volume_eq_restrict (ε : ℝ) {g : ℂ → ℂ} {S : Set ℂ} (hg : ∀ z ∉ S, g z = 0) :
    kerSol ε volume g = kerSol ε (volume.restrict S) g

theorem continuous_kerSol_volume {ε : ℝ} (hε : 0 < ε) {g : ℂ → ℂ} (hg : Continuous g)
    {b M : ℝ} (hgM : ∀ z, ‖g z‖ ≤ M) (hgb : ∀ z, g z ≠ 0 → |z.im| ≤ b) :
    Continuous (kerSol ε volume g)

theorem tendsto_kerSol_volume {ε : ℝ} (hε : 0 < ε) {g : ℂ → ℂ}
    (hg : AEStronglyMeasurable g volume) {b M : ℝ} (hgM : ∀ z, ‖g z‖ ≤ M)
    (hgb : ∀ z, g z ≠ 0 → |z.im| ≤ b) (hg0 : Tendsto g (cocompact ℂ) (𝓝 0)) :
    Tendsto (fun z ↦ ‖kerSol ε volume g z‖ * Real.exp (-ε * |z.im|)) (cocompact ℂ) (𝓝 0)
```

```lean
-- OrtegaCerdaSeip/Lemma4/Upper.lean
def cutoff (z : ℂ) : ℝ :=
  Real.smoothTransition (z.im - 1)

theorem cutoff_eq_zero {z : ℂ} (hz : z.im ≤ 1) : cutoff z = 0

theorem cutoff_eq_one {z : ℂ} (hz : 2 ≤ z.im) : cutoff z = 1

theorem contDiff_cutoff : ContDiff ℝ (⊤ : ℕ∞) (fun z ↦ (cutoff z : ℂ))

theorem dbar_cutoff_eq_zero {z : ℂ} (hz : z.im < 1 ∨ 2 < z.im) :
    dbar (fun z ↦ (cutoff z : ℂ)) z = 0

theorem exists_norm_dbar_cutoff_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ z, ‖dbar (fun z ↦ (cutoff z : ℂ)) z‖ ≤ C

def upperTheta (ε : ℝ) (σ : ℂ → ℂ) (w : ℂ) : ℂ :=
  Complex.exp ((ε * w.re : ℝ) * I) * σ w

def upperG (ε : ℝ) (ν : Measure ℂ) (σ : ℂ → ℂ) (z : ℂ) : ℂ :=
  dbar (fun z ↦ (cutoff z : ℂ)) z * Complex.exp (-(I * ε * z)) *
    jonesSol (expImMeasure ε ν) (upperTheta ε σ) z

def upperSol (ε : ℝ) (ν : Measure ℂ) (σ : ℂ → ℂ) (z : ℂ) : ℂ :=
  (cutoff z : ℂ) * Complex.exp (-(I * ε * z)) * jonesSol (expImMeasure ε ν) (upperTheta ε σ) z -
    kerSol ε volume (upperG ε ν σ) z

theorem norm_upperTheta_le {ε : ℝ} {σ : ℂ → ℂ} (hσ1 : ∀ z, ‖σ z‖ ≤ 1) (w : ℂ) :
    ‖upperTheta ε σ w‖ ≤ 1

theorem upperG_eq_zero (ε : ℝ) (ν : Measure ℂ) (σ : ℂ → ℂ) {z : ℂ}
    (hz : z.im < 1 ∨ 2 < z.im) : upperG ε ν σ z = 0

section Hyp

variable {ε : ℝ} {ν : Measure ℂ} {σ : ℂ → ℂ} {L : Set ℂ}

theorem ae_ten_le_im_expImMeasure (hνL : ν Lᶜ = 0) (hL10 : ∀ w ∈ L, 10 ≤ w.im) :
    ∀ᵐ w ∂(expImMeasure ε ν), 10 ≤ w.im

theorem integral_upperTheta (hνL : ν Lᶜ = 0) (hL10 : ∀ w ∈ L, 10 ≤ w.im) (β : ℂ → ℂ) :
    ∫ w, β w * upperTheta ε σ w ∂(expImMeasure ε ν) =
      ∫ w, β w * Complex.exp (I * ε * w) * σ w ∂ν

variable [IsFiniteMeasure ν]

theorem norm_upperG_le (hε : 0 < ε) :
    ∃ C₀ : ℝ, ∀ (K : ℝ≥0) (ν : Measure ℂ) (σ : ℂ → ℂ) (L : Set ℂ), IsFiniteMeasure ν →
      ν Lᶜ = 0 → (∀ w ∈ L, 10 ≤ w.im) → (∀ z, ‖σ z‖ ≤ 1) →
      IsCarlesonLarge (expImMeasure ε ν) K →
      ∀ z, ‖upperG ε ν σ z‖ ≤ C₀ * Real.exp (12 * K)

theorem continuous_upperG (hε : 0 < ε) (hL : IsCompact L) (hνL : ν Lᶜ = 0)
    (hL10 : ∀ w ∈ L, 10 ≤ w.im) (hσ : Measurable σ) (hσ1 : ∀ z, ‖σ z‖ ≤ 1) :
    Continuous (upperG ε ν σ)

theorem tendsto_upperG (hε : 0 < ε) (hL : IsCompact L) (hνL : ν Lᶜ = 0)
    (hL10 : ∀ w ∈ L, 10 ≤ w.im) (hσ1 : ∀ z, ‖σ z‖ ≤ 1) :
    Tendsto (upperG ε ν σ) (cocompact ℂ) (𝓝 0)

theorem integrable_upperG (hε : 0 < ε) (hL : IsCompact L) (hνL : ν Lᶜ = 0)
    (hL10 : ∀ w ∈ L, 10 ≤ w.im) (hσ : Measurable σ) (hσ1 : ∀ z, ‖σ z‖ ≤ 1) :
    Integrable (upperG ε ν σ)

theorem upperSol_isWeakDbarSolMeasure (hε : 0 < ε) (hL : IsCompact L) (hνL : ν Lᶜ = 0)
    (hL10 : ∀ w ∈ L, 10 ≤ w.im) (hσ : Measurable σ) (hσ1 : ∀ z, ‖σ z‖ ≤ 1) :
    IsWeakDbarSolMeasure (upperSol ε ν σ) ν σ

theorem continuousOn_upperSol (hε : 0 < ε) (hL : IsCompact L) (hνL : ν Lᶜ = 0)
    (hL10 : ∀ w ∈ L, 10 ≤ w.im) (hσ : Measurable σ) (hσ1 : ∀ z, ‖σ z‖ ≤ 1) :
    ContinuousOn (upperSol ε ν σ) Lᶜ

theorem tendsto_upperSol (hε : 0 < ε) (hL : IsCompact L) (hνL : ν Lᶜ = 0)
    (hL10 : ∀ w ∈ L, 10 ≤ w.im) (hσ : Measurable σ) (hσ1 : ∀ z, ‖σ z‖ ≤ 1) :
    Tendsto (fun z ↦ ‖upperSol ε ν σ z‖ * Real.exp (-ε * |z.im|)) (cocompact ℂ) (𝓝 0)

end Hyp

theorem norm_upperSol_real_le {ε : ℝ} (hε : 0 < ε) (K : ℝ≥0) :
    ∃ C : ℝ, ∀ (ν : Measure ℂ) (σ : ℂ → ℂ) (L : Set ℂ), IsFiniteMeasure ν → ν Lᶜ = 0 →
      (∀ w ∈ L, 10 ≤ w.im) → (∀ z, ‖σ z‖ ≤ 1) → IsCarlesonLarge (expImMeasure ε ν) K →
      ∀ x : ℝ, ‖upperSol ε ν σ x‖ ≤ C
```

```lean
-- OrtegaCerdaSeip/Lemma4/Weak.lean
def reflectFun (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  conj (f (conj z))

theorem reflectFun_reflectFun (f : ℂ → ℂ) : reflectFun (reflectFun f) = f

theorem norm_reflectFun (f : ℂ → ℂ) (z : ℂ) : ‖reflectFun f z‖ = ‖f (conj z)‖

theorem reflectFun_ofReal (f : ℂ → ℂ) (x : ℝ) : reflectFun f x = conj (f x)

theorem measurable_reflectFun {f : ℂ → ℂ} (hf : Measurable f) : Measurable (reflectFun f)

theorem continuousOn_reflectFun {f : ℂ → ℂ} {s : Set ℂ} (hf : ContinuousOn f s) :
    ContinuousOn (reflectFun f) (starRingEnd ℂ ⁻¹' s)

theorem dbar_reflectFun {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f (conj z)) :
    dbar (reflectFun f) z = conj (dbar f (conj z))

theorem tendsto_reflectFun {f : ℂ → ℂ} {ε : ℝ}
    (h : Tendsto (fun z ↦ ‖f z‖ * Real.exp (-ε * |z.im|)) (cocompact ℂ) (𝓝 0)) :
    Tendsto (fun z ↦ ‖reflectFun f z‖ * Real.exp (-ε * |z.im|)) (cocompact ℂ) (𝓝 0)

theorem IsWeakDbarSolMeasure.reflect {u : ℂ → ℂ} {ν : Measure ℂ} {σ : ℂ → ℂ}
    (h : IsWeakDbarSolMeasure u ν σ) :
    IsWeakDbarSolMeasure (reflectFun u) (ν.map (starRingEnd ℂ)) (reflectFun σ)

theorem IsWeakDbarSolMeasure.add {u₁ u₂ : ℂ → ℂ} {ν₁ ν₂ : Measure ℂ} [IsFiniteMeasure ν₁]
    [IsFiniteMeasure ν₂] {σ : ℂ → ℂ} (hσ : Measurable σ) {M : ℝ} (hσM : ∀ z, ‖σ z‖ ≤ M)
    (h₁ : IsWeakDbarSolMeasure u₁ ν₁ σ) (h₂ : IsWeakDbarSolMeasure u₂ ν₂ σ) :
    IsWeakDbarSolMeasure (u₁ + u₂) (ν₁ + ν₂) σ

theorem IsWeakDbarSolMeasure.differentiableOn {u : ℂ → ℂ} {ν : Measure ℂ} {σ : ℂ → ℂ}
    {L : Set ℂ} (h : IsWeakDbarSolMeasure u ν σ) (hL : IsClosed L) (hνL : ν Lᶜ = 0)
    (hc : ContinuousOn u Lᶜ) : DifferentiableOn ℂ u Lᶜ
```

```lean
-- OrtegaCerdaSeip/Lemma4/Main.lean
def lemma4Sol (ε : ℝ) (ν : Measure ℂ) (σ : ℂ → ℂ) (z : ℂ) : ℂ :=
  kerSol ε (ν.restrict {w | |w.im| < 10}) σ z + upperSol ε (ν.restrict {w | 10 ≤ w.im}) σ z +
    reflectFun (upperSol ε ((ν.restrict {w | w.im ≤ -10}).map (starRingEnd ℂ)) (reflectFun σ)) z

theorem restrict_add_restrict_add_restrict (ν : Measure ℂ) :
    ν.restrict {w | |w.im| < 10} + ν.restrict {w | 10 ≤ w.im} +
      ((ν.restrict {w | w.im ≤ -10}).map (starRingEnd ℂ)).map (starRingEnd ℂ) = ν

section Hyp

variable {ε : ℝ} {ν : Measure ℂ} [IsFiniteMeasure ν] {σ : ℂ → ℂ} {L : Set ℂ}

theorem lemma4Sol_isWeakDbarSolMeasure (hε : 0 < ε) (hL : IsCompact L) (hνL : ν Lᶜ = 0)
    (hσ : Measurable σ) (hσ1 : ∀ z, ‖σ z‖ ≤ 1) :
    IsWeakDbarSolMeasure (lemma4Sol ε ν σ) ν σ

theorem continuousOn_lemma4Sol (hε : 0 < ε) (hL : IsCompact L) (hνL : ν Lᶜ = 0)
    (hσ : Measurable σ) (hσ1 : ∀ z, ‖σ z‖ ≤ 1) :
    ContinuousOn (lemma4Sol ε ν σ) Lᶜ

theorem tendsto_lemma4Sol (hε : 0 < ε) (hL : IsCompact L) (hνL : ν Lᶜ = 0)
    (hσ : Measurable σ) (hσ1 : ∀ z, ‖σ z‖ ≤ 1) :
    Tendsto (fun z ↦ ‖lemma4Sol ε ν σ z‖ * Real.exp (-ε * |z.im|)) (cocompact ℂ) (𝓝 0)

end Hyp

theorem lemma4Sol_real_le {ε : ℝ} (hε : 0 < ε) (K : ℝ≥0) :
    ∃ C : ℝ≥0, ∀ (ν : Measure ℂ) (σ : ℂ → ℂ) (L : Set ℂ), IsFiniteMeasure ν → IsCompact L →
      ν Lᶜ = 0 → (∀ z, ‖σ z‖ ≤ 1) → IsCarlesonLarge (expImMeasure ε ν) K →
      ∀ x : ℝ, ENNReal.ofReal ‖lemma4Sol ε ν σ x‖ ≤
        C * (1 + ∫⁻ z in ball (x : ℂ) 1, (‖(x : ℂ) - z‖₊ : ℝ≥0∞)⁻¹ ∂ν)

theorem lemma4_strong {ε : ℝ} (hε : 0 < ε) (K : ℝ≥0) :
    ∃ C : ℝ≥0, ∀ (ν : Measure ℂ) (σ : ℂ → ℂ) (L : Set ℂ),
      IsFiniteMeasure ν → IsCompact L → ν Lᶜ = 0 → Measurable σ → (∀ z, ‖σ z‖ ≤ 1) →
      IsCarlesonLarge (expImMeasure ε ν) K →
      IsWeakDbarSolMeasure (lemma4Sol ε ν σ) ν σ ∧ DifferentiableOn ℂ (lemma4Sol ε ν σ) Lᶜ ∧
        Tendsto (fun z ↦ ‖lemma4Sol ε ν σ z‖ * Real.exp (-ε * |z.im|)) (cocompact ℂ) (𝓝 0) ∧
        ∀ x : ℝ, ENNReal.ofReal ‖lemma4Sol ε ν σ x‖ ≤
          C * (1 + ∫⁻ z in ball (x : ℂ) 1, (‖(x : ℂ) - z‖₊ : ℝ≥0∞)⁻¹ ∂ν)

theorem lemma4 {ε : ℝ} (hε : 0 < ε) (K : ℝ≥0) :
    ∃ C : ℝ≥0, ∀ (ν : Measure ℂ) (σ : ℂ → ℂ), IsFiniteMeasure ν →
      (∃ L : Set ℂ, IsCompact L ∧ ν Lᶜ = 0) → Measurable σ → (∀ z, ‖σ z‖ = 1) →
      (∀ x : ℝ, ∀ r : ℝ, 0 < r →
        (ν.withDensity fun z ↦ ENNReal.ofReal (Real.exp (-ε * |z.im|))) (ball (x : ℂ) r) ≤
          K * ENNReal.ofReal r) →
      ∃ u : ℂ → ℂ, IsWeakDbarSolMeasure u ν σ ∧
        (∃ M R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → ‖u z‖ * Real.exp (-ε * |z.im|) ≤ M) ∧
        ∀ x : ℝ, ENNReal.ofReal ‖u x‖ ≤
          C * (1 + ∫⁻ z in ball (x : ℂ) 1, (‖(x : ℂ) - z‖₊ : ℝ≥0∞)⁻¹ ∂ν)

theorem theoremOCS : TheoremOCS
```

`lemma4` and `theoremOCS` are verbatim copies of `comparator/statements.lean` (checked by script: whitespace-normalised text identical).

**Exported:** `lemma4_strong` (M14: large-scale Carleson, `|σ| ≤ 1`, explicit `u = lemma4Sol ε ν σ`, holomorphic off `L`); `lemma4`, `theoremOCS` (main results; MR1949832 discharges `OC.TheoremOCS` with `OCS.theoremOCS`); `IsWeakDbarSolMeasure.add/.reflect/.differentiableOn` (generic).

---

## 3. Notes for NOTEBOOK

| # | Page | Type | Issue | Resolution |
|---|---|---|---|---|
| T1 | 410 | **T** | "`u₂ = φ(z) e^{iεz} v₁(z)` in the upper half-plane": must be `e^{−iεz} v₁`, since `∂̄v₁ = e^{iεz}dμ₂` (and `|e^{−iεz}| = e^{ε Im z}` is the right growth). The lower half-plane formula `φ e^{iεz} v₂` is correct. | `upperSol` uses `Complex.exp (-(I * ε * z))`. |
| T2 | 410 | **T** | Jones' kernel denominator `(z − ζ)(z − ζ)` should be `(z − ζ)(z − ζ̄)` (M04 T1). | M04. |
| C3 | 410 | **C** | "`φ` equals 0 in a strip of width one along the real axis and 1 outside a strip of width 2": with the integration region `1 < |Im ζ| < 2` of `u₃`, this means `φ = 0` for `|Im z| ≤ 1` and `φ = 1` for `|Im z| ≥ 2` ("width" = half-width). | `cutoff z = smoothTransition (Im z − 1)`; the lower half-plane uses the reflected cut-off. |
| C4 | 409 | **C** | The split "`|Im z| ≤ 10`" / "`|Im z| ≥ 10`" overlaps on `|Im z| = 10`. | `|Im| < 10`, `Im ≥ 10`, `Im ≤ −10`. |
| G5 | 409 | **G** | "It is plain that `u₁` has the properties": needs the kernel bounds `e^{ε|Im w|}/(π|w|)` and `e^{ε|Im w|}/(πε|w|²)`, the transfer `|μ₁| ≤ e^{10ε}·(e^{−ε|Im|}|μ|)` on the strip, and the tail bound for Carleson measures. | §1.1–§1.2, `enorm_kerSol_real_le`. |
| G6 | 410 | **G** | `u₃` integrates over the non-compact strips `1 < |Im ζ| < 2`. Boundedness of `∂̄u₂` suffices for the estimate on `ℝ` (the kernel is `O(|w|⁻²)` and the strips have finite height), but the weak equation (Fubini) and the growth of `u₃` need `∂̄u₂ ∈ L¹` and `∂̄u₂ → 0`. These follow from the decay of `v₁` (compact support of `μ`). | `integrable_upperG`, `tendsto_upperG`, `tendsto_kerSol_volume`. |
| X7 | 409 | **X** | The proof gives `|u(z)|e^{−ε|Im z|} → 0` (not only `limsup < ∞`), and `u` is holomorphic off `supp μ`, as quoted in MR1949832. | `lemma4_strong`, `theoremOCS`. |
| G8 = M03 G1 | 410 | **G** | The measure `Σ (a_k/H'(λ_k)) δ_{λ_k}` is not two-sided Carleson at small scales, so Lemma 4 as printed does not apply. | Lemma 4 under the large-scale condition (`lemma4_strong`); M03 `isCarlesonLarge_diracSum`. |
| E9 | 410 | **E** (normalisation, for M14) | With `∂̄ = ∂/∂z̄` (the normalisation of the paper's kernels: `(1/π)·1/(z − ζ)` has `∂̄ = δ_ζ`), a solution of `∂̄u = Σ c_k δ_{λ_k}` has residue `c_k/π` at `λ_k`. So `f = H_Λ u` has `f(λ_k) = H'_Λ(λ_k) c_k/π = a_k/π`, not `a_k`. | Solve `∂̄u = π Σ (a_k/H'(λ_k)) δ_{λ_k}` (or multiply `f` by `π`); harmless for the estimates. |
| S10 | 410 | **S** | "Analogously, there is a solution `v₂` … in the lower half-plane": obtained by reflection `z ↦ z̄` of the whole upper construction rather than a second Jones formula. | `IsWeakDbarSolMeasure.reflect`, `lemma4Sol`. |
| S11 | 409–410 | **S** | Holomorphy off `L` is obtained from continuity off `L` plus the weak equation (Weyl), avoiding differentiation under the integral sign for `u₂ − u₃` (which is not holomorphic piecewise on the strip). | `IsWeakDbarSolMeasure.differentiableOn`. |

---

## 4. Implementation notes

| Lemma | Est. lines | Notes |
|---|---|---|
| kernel bounds (`norm_sinKernel_le`, `_le_sq`) | 30 + 20 | Prove `‖Complex.sin a‖ ≤ Real.exp |a.im|` and `‖Complex.cos a‖ ≤ Real.exp |a.im|` from `Complex.sin`/`cos` via `exp` (`Complex.norm_exp`, `Complex.exp_re`). M02 (Bernstein worktree) has `norm_sin_le_exp_abs_im`; at integration use one copy (different names here to avoid clashes). |
| `sinKernelFactor` lemmas | 30 | `dslope_of_ne`, `dslope_same`, `HasDerivAt.deriv` for `sin(ε(z − ζ))`; `Complex.differentiableOn_dslope`. (Equals `csinc (ε(z − ζ))` of M02.) |
| `integral_sinKernel_mul_dbar` | 15 | `integral_holo_mul_dbar_div isOpen_univ`. |
| `kerSol_isWeakDbarSolMeasure` | 120 | Model: `isWeakDbarSol_kernel` of MR1949832 (`ModelKernels.lean`), with `ν` in place of `volume.restrict Ω`. The uniform local bound `∫_Q |k(z−ζ)| ≤ C_Q` for `|Im ζ| ≤ b` should be a separate lemma. |
| `enorm_kerSol_real_le` | 50 | `lintegral_mono_ae`, split with `lintegral_add_compl _ measurableSet_ball`. |
| `continuousOn_kerSol`, `tendsto_kerSol` | 50 + 40 | `continuousAt_of_dominated`; `Metric.infDist`; `IsCompact.isBounded.subset_closedBall`. |
| `kerSol_volume_eq_restrict`, `continuous_kerSol_volume`, `tendsto_kerSol_volume` | 10 + 60 + 80 | The two strip integrals of `H` are the only computations; reduce them to M03 (`isCarlesonWith_volume_strip`, `lintegral_tail_le`) after a horizontal/vertical translation (`MeasurePreserving` of `· + c`, `measure_preimage_add`). |
| cut-off lemmas | 40 | `Real.smoothTransition.contDiff`, `ContDiff.comp`, `Complex.ofRealCLM`; local constancy: `Filter.EventuallyEq` on `{Im < 1}` (open, `isOpen_lt continuous_im continuous_const`). |
| `integral_upperTheta` | 30 | `integral_withDensity_eq_integral_toReal_smul`, `integral_congr_ae` on `L`. |
| `norm_upperG_le`, `continuous_upperG`, `tendsto_upperG`, `integrable_upperG` | 30 + 40 + 30 + 40 | `Integrable.mono'` with `C' · 1_S/(1+|z|²)`; its integrability from M03 Poisson (`lintegral_poisson_le` with `ν = vol|_S`). |
| `upperSol_isWeakDbarSolMeasure` | 120 | Steps 1–5 of 1.3.2. Local integrability of `u₂` on `ℂ`: `LocallyIntegrableOn` on two open sets covering `ℂ`. |
| `continuousOn_upperSol`, `tendsto_upperSol`, `norm_upperSol_real_le` | 30 + 40 + 40 | |
| reflection (`dbar_reflectFun`, `reflect`, misc.) | 30 + 70 + 30 | `Complex.conjLIE.measurePreserving` (ℂ's `volume` is the inner-product-space volume: `Complex.measureSpace` agrees, see `Mathlib/MeasureTheory/Measure/Lebesgue/Complex.lean`), `MeasurePreserving.integral_comp'` with `Complex.conjLIE.toMeasurableEquiv`-type equivalence. |
| `add`, `differentiableOn` | 40 + 25 | |
| Main: partition, weak, continuity, tendsto, estimate | 30 + 50 + 40 + 30 + 80 | Constants as in §1.5. Write the pieces' hypotheses once as `have`s. |
| `lemma4_strong`, `lemma4`, `theoremOCS` | 20 + 30 + 40 | |

**Risks.**
1. *Integrability side conditions* in 1.3.2 (several products of `L¹_loc(ℂ⁺)` functions with test functions) and in `tendsto_kerSol_volume`. They are routine but numerous.
2. *`conj` as a measure-preserving map of `(ℂ, volume)`.* `LinearIsometryEquiv.measurePreserving` needs `volume` to be the `InnerProductSpace` Haar measure. For `ℂ` this is the case (Mathlib states it in `Lebesgue/Complex.lean`), but if the instance path does not unify, a fallback is `Complex.volume_preserving_equiv_real_prod` and `(x, y) ↦ (x, −y)` (`Measure.prod` with `Measure.IsNegInvariant` of `volume` on `ℝ`).
3. *The comparator statements* `lemma4`, `theoremOCS` are fixed. Both follow from `lemma4_strong` without further analysis.

Total estimate for M05: 1500–1800 lines.

### Implementation record (M05b: `Upper.lean`, `Main.lean`, `WeakAux.lean`)

Done; no `sorry` in these three files (1073 lines: `Upper` 571, `Main` 324, `WeakAux` 178). `theoremOCS` depends on `sorryAx` only through M03, M04 and `Kernel.lean` declarations.

- **I-a (`WeakAux.lean`).** `Weak.lean` belongs to M05a. The facts used by the assembly are proved in `Lemma4/WeakAux.lean` with the same statements and the suffix `_aux`: `continuousOn_reflectFun_aux`, `tendsto_reflectFun_aux`, `dbar_reflectFun_aux`, `IsWeakDbarSolMeasure.reflect_aux`, `.add_aux`, `.differentiableOn_aux`, plus `measurable_reflectFun_aux`. Once `Weak.lean` is proved, delete `WeakAux.lean` and revert these names in `Main.lean`. All helper names in `WeakAux.lean` carry the suffix `_aux`, to avoid clashes with M05a. The two helpers `norm_reflectFun_le_one_aux` and `integrable_testFun_mul_aux` would then move to `Main.lean` or `Weak.lean`.
- **I-b (risk 2 resolved).** `Complex.conjLIE.measurePreserving` is accepted as `MeasurePreserving (starRingEnd ℂ) volume volume`. `MeasurableEmbedding (starRingEnd ℂ)` comes from `Complex.conjLIE.toHomeomorph.measurableEmbedding`. `reflect` needs no integrability: `integral_conj`, `MeasurePreserving.integral_comp`, `MeasurableEmbedding.integral_map`. Local integrability of `reflectFun u` uses `locallyIntegrable_iff` and `MeasurePreserving.integrableOn_comp_preimage`.
- **I-c (`exists_norm_dbar_cutoff_le`).** Proved by real-translation invariance instead of computing `χ'`: `dbar_comp_sub` gives `∂̄φ(z) = ∂̄φ(i Im z)`. Then `∂̄φ` is continuous on the compact segment `i[1, 2]` and vanishes elsewhere.
- **I-d (factored lemmas).** `upperG_decay` (`|g| ≤ D/|z|²` for `|z| ≥ R`, with `D ≥ 0`, `R ≥ 1`) and `upperG_bounded` (via `norm_upperG_le` with `K = ρ(ℂ)`) are each used three times: integrability, growth, continuity. `integrableOn_strip_inv_one_add_sq` is the Poisson bound for `vol|_{1 ≤ Im ≤ 2}` (`s = 0`, `t = 1`).
- **I-e (lower piece).** The compact set for `conj_*(ν|_{Im ≤ −10})` is the preimage `conj⁻¹(L ∩ {Im ≤ −10})` rather than the image, so `Measure.map_apply` applies directly. Compactness: `Set.image_eq_preimage_of_inverse`.
- **I-f (constant).** `lemma4Sol_real_le` uses `C = max(e^{10ε}/π, (6e^{10ε}/(πε))·e^{10ε}K + 2C₊)`. This is §1.5's constant (`e^{20ε}` written as a product).
- **I-g (unused hypotheses, frozen statements).** `integral_upperTheta` does not use `hε, hL, hσ, hσ1, hβ`. The pointwise identity on `L` suffices. `ae_ten_le_im_expImMeasure` and `integral_upperTheta` carry an auto-included, unused `[IsFiniteMeasure ν]`. These were linter warnings only; the lint pass of 2026-11-04 removed them: `integral_upperTheta` now takes only `hνL`, `hL10` and `β`, and `[IsFiniteMeasure ν]` enters the section variables only after these two theorems.
- **I-h (Lean technique).** In `upperSol_isWeakDbarSolMeasure` the pointwise identity `(u₂ − u₃)∂̄α = v₁∂̄β − gα − u₃∂̄α` is stated with the explicit test function `β = fun w ↦ φ(w) e^{−iεw} α(w)`, not with `set` abbreviations. This keeps the `ring` atoms syntactic. `∂̄β` is `dbar_upperTest`.
- **Mathlib v4.35 renames met.** `Set.mem_setOf_eq` is deprecated (use `Set.mem_ofPred_eq`). `ofReal_norm_eq_enorm` became `ofReal_norm`. `push_neg` became `push Not`. `mul_le_mul_left'` and `ContinuousAt.continuousOn` are absent (use `gcongr` and `continuousOn_of_forall_continuousAt`).

### 4.1 Implementation status: `Kernel.lean`, `Weak.lean` (M05a, branch `impl/impl-m05a`)

All declarations of `Lemma4/Kernel.lean` and `Lemma4/Weak.lean` are proved (no `sorry`; 743 + 169 lines). `#print axioms`: only `propext`, `Classical.choice`, `Quot.sound`, except that `enorm_kerSol_real_le`, `continuous_kerSol_volume` and `tendsto_kerSol_volume` inherit `sorryAx` from M03 (`IsCarlesonLarge.lintegral_tail_le`, `isCarlesonWith_volume_strip`) until M03 is merged.

Helper lemmas (public, namespace `OCS`):
- `Kernel.lean`: `norm_csin_le_exp`, `norm_ccos_le_exp`, `norm_csin_le_mul_exp` (`|sin a| ≤ e^{|Im a|}`, `|cos a| ≤ e^{|Im a|}`, `|sin a| ≤ |a|e^{|Im a|}`; named so as not to clash with M02's `norm_sin_le_exp_abs_im`), `norm_sinKernel_eq`, `abs_im_ofReal_mul`, `enorm_sinKernel_le_inv`, `enorm_sinKernel_le_inv_sq` (the two kernel bounds in `ℝ≥0∞` form), `continuousAt_sinKernel` (`w ≠ 0`), `lintegral_sinKernel_sub_le` (uniform local bound `C_Q`), `aestronglyMeasurable_sinKernel_prod`, `lintegral_lintegral_sinKernel_le` (Tonelli bound `∫_Q∫|kθ| ≤ C_Q‖θ‖₁`), `ofReal_inv_norm_le`, `enorm_le_coe_of_norm_le`, `measurableSet_strip`, `lintegral_sinKernel_strip_le` (`∫_{a≤Im w≤a'} |k| ≤ e^{εB}(2 + 12(a'−a)/(πε))`), `lintegral_sinKernel_sub_strip_le` (translated version, `≤ e^{ε(|Im z|+b)}(2 + 24b/(πε))`), `lintegral_enorm_sinKernel_sub_mul_le`, `integrable_sinKernel_sub_mul`, `norm_kerSol_volume_le` (uniform bound for `kerSol ε volume θ`, `|θ| ≤ M` carried by `|Im| ≤ b`).
- `Weak.lean`: `tendsto_starRingEnd_cocompact`, `volume_preserving_conj` (`Complex.conjLIE.measurePreserving` works directly: risk 2 did not materialise), `measurableEmbedding_starRingEnd`, `reflectFun_locallyIntegrable`. (Names chosen to avoid clashing with the stopgap copies in M05b's `WeakAux.lean`, which can be deleted after the merge.)

Deviations from §1:
- 1.2.3 (`continuousOn_kerSol`): the radius is taken from `Metric.isOpen_iff` on `Lᶜ` instead of `dist(z₀, L)/2` (no `L.Nonempty` needed).
- 1.2.6 (`continuous_kerSol_volume`): as planned (`integral_sub_left_eq_self`, dominated by `M|k|1_{|Im w|≤B}`); the strip integral is `lintegral_sinKernel_strip_le` with `a = −B`, `a' = B`.
- 1.2.7 (`tendsto_kerSol_volume`): instead of the explicit bound `M·πR²·4/(πε|z|²)` for the compact part, split `g = 1_{D̄(0,R)} g + 1_{D̄(0,R)ᶜ} g`; the first part is `kerSol ε (vol|_{D̄(0,R)}) (1_{D̄(0,R)} g)` (by `kerSol_volume_eq_restrict`) and `tendsto_kerSol` applies to it; the second is `≤ η e^{εb}(2 + 24b/(πε))` uniformly by `norm_kerSol_volume_le`. A negative `b` is replaced by `max b 0`.
- `tendsto_kerSol` does not use its hypothesis `hθ` (the bound `‖∫f dν‖ ≤ C ν(ℂ)` needs no measurability), and `kerSol_volume_eq_restrict` does not use `hS` (`setIntegral_eq_integral_of_forall_compl_eq_zero` needs no measurability); both were harmless (unused-variable linter warnings on frozen statements) and were removed in the lint pass of 2026-11-04.
