# M13 — The function `H_Λ`

**Lean file:** `OrtegaCerdaSeip/Sufficiency/HA.lean`.

**Paper:** §3, pp. 407–408: the choice of `ε, A, R`, Lemma 3 applied to `U = U_{m_R}`, `G = F F_Λ`, estimate (5), the perturbation `F̃` of `F`, and `H_Λ = F̃ F_Λ` with its two estimates.

**Depends on:**
- M00: `IsSeparated`, `IsTwoSidedCarlesonSeq`, `upperDensity`, `nPlus`, `rect`, `multU`.
- M03: `diracSum`, `isTwoSidedCarlesonSeq_iff`, `IsCarlesonWith.isCarlesonLarge`, `IsCarlesonLarge.lintegral_abs_im_ge_le`, `IsSeparated.exists_pos_le_norm_sub`, `IsSeparated.countable`, `encard_inter_ball_le`.
- M06: `IsGenusOneData`, `canonicalProd`, `differentiable_canonicalProd`, `canonicalProd_eq_zero_iff`, `hasDerivAt_canonicalProd_of_mem`, `hasSum_log_norm_canonicalProd`, `multipliable_genusOneFactor`, `pseudoHyp`, `blaschkeProd`, `hasSum_log_pseudoHyp`, `exists_uniformSep`, `isBlaschkeSeq_of_carleson`, `IsSeparated.isHypSeparated`, `IsHypSeparated.mono`, `isTwoSidedCarlesonSeq_mono`, `isSeparated_image_conj`, `isTwoSidedCarlesonSeq_image_conj`, `isHypSeparated_image_conj`.
- M07: `IsMultWeight`, `multGamma`, `multGammaC`, `multBary`, `strictMono_multBary`, `multBary_sub_ge`, `zero_notMem_multGamma`, `summable_multBary_inv_sq`, `multIdx_mem`, `multBary_mem`, `multF`, `multKappa`, `multBeta`, `multF_eq_zero_iff`, `differentiable_multF`, `multF_estimate_two`, `log_norm_multF_sub_multU_eq_multG`, `norm_multG_le` (the explicit API; the existential `lemma3` is not used).
- M12: `poissonKer`, `liftHeight`, `suffWeight`, `suffConv`, `sameSide`, `suffPsi`, `suffWeight_le`, `liftHeight_pos`, `abs_im_le_liftHeight`, `isGenusOneData_suffConv`, `log_norm_canonicalProd_le_suffPhi`, `log_norm_deriv_canonicalProd`, `suffPsi_le`, `suffPsi_ge`, `integral_poissonKer`.
- Mathlib: `Filter.eventually_lt_of_limsup_lt` (in `ℝ≥0∞`), `le_iSup`, `MeasureTheory.lintegral_eq_lintegral_meas_lt` (layer cake), `MeasureTheory.lintegral_tsum`, `Measurable.ennreal_tsum`, `ENNReal.measurable_toReal`, `Summable.tsum_subtype_add_tsum_subtype_compl`, `Multipliable.tprod_mul`, `multipliable_one_add_of_summable`, `Multipliable.norm_tprod`, `Set.Countable.dense_compl`, `IsClosed.closure_subset_iff`, `Dense.closure_eq`, `Function.Injective.injOn`, `Finset.exists_ne_map_eq_of_card_lt_of_maps_to` (pigeonhole), `Metric.infDist_le_dist_of_mem`, `Metric.le_infDist`, `HasDerivAt.mul`, `Real.log_le_log`, `Real.exp_log`.

**Used by:** M14 (`exists_HA` only).

---

## 0. The paper

The definitions of `δ_A`, `w_A`, `F_Λ`, `B^±`, `Φ`, `w_{A,R}`, `δ_{A,R}`, `m`, `m_R`, `U_m`, `U_{m_R}` and the claim `|Φ + U_{m_R} − (τ − ε)|Im z|| ≲ 1` are quoted in M12 §0. The paper continues (p. 408):

"We apply Lemma 3 to `U = U_{m_R}` and define `G(z) = F(z)F_Λ(z)`. It follows that
`|G(z)| ≃ e^{(τ−ε)|Im z|}|B^±(z)|`  (5)
in the respective half-planes `ℂ_0^±`, if the distance from `z` to `Γ` is bounded from below.

We would like to keep a positive distance between `Λ` and `Γ`, and this can be achieved by a small perturbation of `Γ`. So if necessary, set
`F̃(z) = F(z) ∏_{γ_k ∈ Γ} (1 − z/(γ_k + iδ_k))/(1 − z/γ_k)`,
where the `δ_k` are chosen so that there is a positive distance between `Λ` and `{γ_k + iδ_k}` and `|δ_k| ≤ 1` for all `k`. Then it follows from (5), the separation of `Λ`, and the fact that `B^±` are interpolating Blaschke products, that the function `H_Λ(z) = F̃(z)F_Λ(z)` satisfies
`|H_Λ(z)| ≃ e^{(τ−ε)|Im z|} σ(z, Γ)`,  `|H'_Λ(λ_k)| ≃ e^{(τ−ε)|Im λ_k|}/(1 + |Im λ_k|)`;
here the second estimate is a consequence of the first."

Lemma 3 (p. 405) and its proof are quoted in M07 §0. On p. 410 only the following is used: `H_Λ` is entire, vanishes on `Λ`, has exponential type `τ − ε` (so that `H_Λ u ∈ 𝓑_τ`), is bounded by `M/dist(x, Λ')`-compatible quantities on `ℝ`, and `|H'_Λ(λ_k)| ≳ e^{(τ−ε)|Im λ_k|}/(1 + |Im λ_k|)`.

---

## 1. Detailed proof

**Standing hypotheses.** `τ > 0`; `Λ ⊆ ℂ` separated (`IsSeparated`, hence Euclidean `δ_E`-separated, M03, and pseudo-hyperbolically separated in each half-plane, M06 `IsSeparated.isHypSeparated`), two-sided Carleson with constant `K` (as a measure: `ν = Σ|η|δ_λ`, `IsCarlesonWith ν K`), `D⁺(Λ) < τ/π`, and `Λ ∩ ℝ = ∅` (M14 reduces to this by a vertical shift). Notation as in M12.

**What is proved, and why it differs from the paper.** The paper states the two-sided estimates (5) and `|H_Λ| ≃ e^{(τ−ε)|Im z|}σ(z, Γ)` and derives the derivative bound from them. (5) is false when `inf_k |η_k| = 0` (M12 §1.9(e)), `σ(z, Γ)` is the wrong set (NOTEBOOK N-05), and M14 needs only (i) `H` entire vanishing on `Λ`, (ii) `|H(z)| ≤ C e^{(τ−ε)|Im z|}`, (iii) `|H'(λ)| ≥ c e^{(τ−ε)|Im λ|}/(1 + |Im λ|)` on `Λ`. We prove exactly (i)–(iii) (`exists_HA`), (ii) from the *upper* bound `Ψ ≤ C₀` and (iii) from the lower bound of `Ψ` *at the points of `Λ`* (M12), where the bad factor `min(1, 2|η₀|)` cancels against `1/(2|η₀|)`.

### 1.1 The parameters `ε, A, R`

**Lemma 1.1** (`exists_tsum_poissonKer_high_le`; the paper's `‖δ_A‖_∞ → 0`). For `η > 0` there is `A > 0` with `π δ_A(t) := Σ_{|Im λ| ≥ A} P_{|Im λ|}(t − Re λ)·π ≤ πη`, i.e. `Σ_{|Im λ| ≥ A} P_{|Im λ|}(t − Re λ) ≤ η` for all `t ∈ ℝ`.

*Proof.* Take `A = max(1, 6K/(πη))`. `P_{|η|}(t − ξ) = |η|/(π|t − λ|²)`, so `Σ_{|η| ≥ A} P_{|η|}(t − ξ) = (1/π)∫_{|Im w| ≥ A} |t − w|⁻² dν(w) ≤ 6K/(πA) ≤ η` (M03 `IsCarlesonLarge.lintegral_abs_im_ge_le`, `A ≥ 1`). If the real family is not summable its `tsum` is `0`. Only the Carleson condition is used (NOTEBOOK N-21). ∎

**Lemma 1.2** (`exists_tsum_poissonKer_low_le`; "by the definition of `D⁺(Λ)` … `w_{A,R} ≤ (τ − 3ε)/π`"). If `A > 0`, `D⁺(Λ) < d < d'`, there is `R₀ > 0` such that for `R ≥ R₀` and all `t`: `Σ_{|Im λ| < A} P_{|Im λ|+R}(t − Re λ) ≤ d'`.

*Proof.* (We may assume `d > 0`.)
1. *Counting.* `limsup_{r→∞} n⁺_A(r)/r ≤ D⁺(Λ) < d` (`le_iSup`), so there is `r₀ > 0` with `n⁺_A(r) ≤ d r` for `r ≥ r₀` (`eventually_lt_of_limsup_lt` in `ℝ≥0∞`). `n⁺_A` is monotone in `r` (`rect t r A ⊆ rect t r' A`), hence `n⁺_A(r) ≤ d(r + r₀)` for all `r ≥ 0`.
2. *Comparison.* For `|η| < A`, `P_{|η|+R}(u) = (|η| + R)/(π(u² + (|η| + R)²)) ≤ (A + R)/(π(u² + R²)) = (1 + A/R) P_R(u)`.
3. *Layer cake.* For `0 < v < 1/(πR)`, `{u : P_R(u) > v} = (−ℓ(v), ℓ(v))`, `ℓ(v) = √(R/(πv) − R²)`, and the set is empty for `v ≥ 1/(πR)`. So (Tonelli, `lintegral_tsum`)
`Σ_{|η| < A} P_R(t − ξ) = ∫_0^{1/(πR)} #{λ : |η| < A, |t − ξ| < ℓ(v)} dv ≤ ∫_0^{1/(πR)} d(2ℓ(v) + r₀) dv = d(1 + r₀/(πR))`,
because `#{…} = #(Λ ∩ rect (t − ℓ) (2ℓ) A) ≤ n⁺_A(2ℓ)` and `∫_0^{1/(πR)} 2ℓ(v) dv = ∫ P_R = 1` (layer cake for Lebesgue measure, `lintegral_eq_lintegral_meas_lt`, and M12 Lemma 1.1).
4. Hence the sum is `≤ (1 + A/R) d (1 + r₀/(πR))`, which is `≤ d'` for `R ≥ R₀`. ∎

No separation is used here. (With the paper's box average the corresponding step also needs the tails `Σ_{ξ far} ω(λ, [x − R, x + R])`, which are controlled by the number of points of `Λ ∩ {|η| < A}` per unit length, i.e. by separation.)

**Lemma 1.3** (`exists_suffParams`). There are `ε, A, R` with `0 < ε < τ`, `A, R > 0` and `m := suffWeight τ ε A R Λ ≥ ε/π` on `ℝ`.

*Proof.* `D⁺(Λ) < τ/π < ∞`; let `D = D⁺(Λ)` (real) and `ε = (τ − πD)/4 ∈ (0, τ/4]` (the paper's `4ε = τ − πD⁺(Λ)`). Lemma 1.1 with `η = ε/π` gives `A`. Lemma 1.2 with `d = D + ε/(4π)`, `d' = D + ε/(2π)` gives `R`. Fix `t`. If `(P_{h_λ}(t − ξ))_{λ ∈ Λ}` is not summable, `m(t) = (τ − ε)/π ≥ ε/π` (`τ ≥ 4ε`). Otherwise split the sum into `|η| < A` (where `h_λ = |η| + R`) and `|η| ≥ A` (where `h_λ = |η|`) (`Summable.tsum_subtype_add_tsum_subtype_compl`): `Σ_λ P_{h_λ}(t − ξ) ≤ d' + ε/π = (τ − 4ε)/π + 3ε/(2π)`, so `m(t) ≥ (τ − ε)/π − (τ − 2.5ε)/π = 1.5ε/π`. ∎

**Lemma 1.4** (`isMultWeight_suffWeight`). If `Λ` is countable, `ε > 0`, `R ≥ 0` and `m ≥ ε/π`, then `IsMultWeight m (ε/π) ((τ − ε)/π)`.

*Proof.* Upper bound: M12 `suffWeight_le`. Measurability: for nonnegative terms `Σ' f_λ(t) = (Σ' ENNReal.ofReal f_λ(t)).toReal` (both sides vanish when the sum diverges); `Measurable.ennreal_tsum` (countable index) of continuous functions, and `ENNReal.measurable_toReal`. ∎

From now on `a = ε/π`, `b = (τ − ε)/π`, `U = multU m 0` and `F = multF m 0` (Lemma 3, M07), `Γ = multGamma m`, `Γ_ℂ = multGammaC m`. M07 provides: `c₁ dist(z, Γ) ≤ |F(z)|e^{−U(z)} ≤ c₂ dist(z, Γ)` for `|Im z| ≤ 1` (`multF_estimate_two`), and `log|F(z)| − U(z) = −Re G(z)` with `|G(z)| ≤ π/(2a|Im z|) = π²/(2ε|Im z|)` off `ℝ` (`log_norm_multF_sub_multU_eq_multG`, `norm_multG_le`). Moreover `Γ` has spacing `≥ g := a/b²` (`multBary_sub_ge`) and every `x ∈ ℝ` has `dist(x, Γ) ≤ 1/a` (`multIdx_mem`, `multBary_mem`, `|I_j| ≤ 1/a`).

**Lemma 1.5** (internal to Lemma 1.9: the two estimates of Lemma 3 in one formula). For `z ∉ Γ_ℂ`:
`|log|F(z)| − U(z) − log min(1, dist(z, Γ))| ≤ K_F := max(|log c₁|, |log c₂|) + log(1 + 1/a) + π/(2a)`.
*Proof.* For `|Im z| ≤ 1`: `dist(z, Γ) ≤ 1 + 1/a`, so `0 ≤ log dist − log min(1, dist) ≤ log(1 + 1/a)`, and (2) gives `|log|F| − U − log dist| ≤ max(|log c₁|, |log c₂|)`. For `|Im z| ≥ 1`: `dist ≥ 1`, `log min(1, dist) = 0` and `|log|F| − U| ≤ |G| ≤ π/(2a)`. ∎

### 1.2 The perturbation of `Γ`

**Lemma 1.6** (`exists_perturbation`). For every `Γ ⊆ ℝ` there are `δ : ℝ → ℝ` and `d > 0` with `|δ(t)| ≤ ½` and `|γ + iδ(γ) − λ| ≥ d` for all `γ ∈ Γ`, `λ ∈ Λ`. Explicitly `d = 1/(4(N + 1))`, `N = ⌊(2/δ_E + 1)²⌋` (the bound of M03 `encard_inter_ball_le` for discs of radius `1`).

*Proof.* Fix `γ`. At most `N` points `λ_1, …, λ_n` of `Λ` lie in `D(γ, 1)`. Consider the `N + 1` heights `t_j = −½ + j/N` (`j = 0, …, N`; `t_0 = 0` if `N = 0`). If `|γ + it_j − λ_i| < d` then `|t_j − Im λ_i| < d < 1/(2N)`, so each `λ_i` excludes at most one `t_j`; by pigeonhole some `t_j` is excluded by none. Set `δ(γ) = t_j`. For `λ ∉ D(γ, 1)`: `|γ + iδ(γ) − λ| ≥ 1 − ½ ≥ d`. (Choice: `Classical.choose`; `δ = 0` off `Γ`.) ∎

`Γ̃ = {γ + iδ(γ) : γ ∈ Γ}` (`perturbedGammaC m δ`) and
`F̃(z) = e^{−κz + β} ∏_{γ ∈ Γ} (1 − z/(γ + iδ_γ)) e^{z/γ}` (`perturbedF m 0 δ`),
i.e. the canonical product over `Γ̃` with the convergence factors `1/Re γ̃ = 1/γ` of `F`.

**Lemma 1.7** (`isGenusOneData_perturbedGammaC`, `differentiable_perturbedF`). `IsGenusOneData Γ̃ (w ↦ 1/Re w)`; `F̃` is entire.
*Proof.* `t ↦ t + iδ(t)` is injective (`Re`), so sums over `Γ̃` are sums over `Γ`. `0 ∉ Γ̃` since `Re γ̃ = γ ≠ 0` (`zero_notMem_multGamma`). `|γ̃|⁻² ≤ γ⁻²` (`summable_multBary_inv_sq`). `|1/γ − 1/γ̃| = |δ_γ|/(|γ||γ̃|) ≤ 1/(2γ²)`. `differentiable_canonicalProd` and `Complex.differentiable_exp`. ∎

**Lemma 1.8** (`perturbedF_eq_mul_tprod`; NOTEBOOK N-05). For `z ∉ Γ_ℂ`: `F̃(z) = F(z) ∏_{γ ∈ Γ} (1 − z/(γ + iδ_γ))/(1 − z/γ)`, the product being absolutely convergent.
*Proof.* `(1 − z/γ̃)/(1 − z/γ) − 1 = z(γ̃ − γ)/(γ̃(γ − z))`, of modulus `≤ |z|/γ²` when `|γ| ≥ 2|z|`; summable, so multipliable (`multipliable_one_add_of_summable`). Factorwise `genusOneFactor γ̃ (1/γ) z = genusOneFactor γ (1/γ) z · (1 − z/γ̃)/(1 − z/γ)`; reindex `Γ̃ ≅ Γ ≅ Γ_ℂ` and apply `Multipliable.tprod_mul` (both factors multipliable: `multipliable_genusOneFactor`). ∎

**Lemma 1.9** (`exists_abs_log_norm_perturbedF_sub_le`). There is `K` with `|log|F̃(z)| − U(z) − log min(1, dist(z, Γ̃))| ≤ K` for `z ∉ Γ_ℂ ∪ Γ̃`.

*Proof.* By Lemma 1.5 it suffices to show `|log|F̃(z)/F(z)| − log min(1, dist(z, Γ̃)) + log min(1, dist(z, Γ))| ≤ K_Q`. By Lemma 1.8 (`Multipliable.norm_tprod`, logarithms of an absolutely convergent product), `log|F̃(z)/F(z)| = Σ_γ ℓ_γ(z)` with
`ℓ_γ(z) = log|z − γ̃| − log|z − γ| − ½ log(1 + δ_γ²/γ²)`.
The last terms sum to at most `Σ_γ 1/(8γ²)`.
- *Far `γ`* (`|z − γ|² ≥ ½ + 2|y|`): `|z − γ̃|²/|z − γ|² = 1 + u`, `u = (δ_γ² − 2δ_γ y)/|z − γ|² ∈ [−½, ½]`, so `|log|z − γ̃| − log|z − γ|| ≤ |u| ≤ (¼ + |y|)/|z − γ|²`. Since `Γ` is `g`-separated on `ℝ`, `Σ_γ (¼ + |y|)/|z − γ|²` over far `γ` is bounded uniformly in `z` (group `γ` by `x − γ ∈ [kg, (k + 1)g)`; for `|y| ≥ 1` use `Σ_k |y|/((kg)² + y²) ≤ 2 + π/g`).
- *Near `γ`* (`|z − γ|² < ½ + 2|y|`, hence `|y| < 3` and `|x − γ| < 3`): at most `N_g = ⌊6/g⌋ + 1` of them. Let `γ₁` be the point of `Γ` nearest to `z` and `γ̃₂` that of `Γ̃`. For near `γ ≠ γ₁`, `g/2 ≤ |z − γ| ≤ 3` (separation), and for near `γ` with `γ̃ ≠ γ̃₂`, `min(g/2, √½ − ½) ≤ |z − γ̃| ≤ 4` (`Γ̃` is `g`-separated horizontally). Hence `Σ_{near}(log|z − γ̃| − log|z − γ|) = log|z − γ̃₂|·[γ̃₂ near] − log|z − γ₁|·[γ₁ near] + O(N_g |log(g/8)|)`; and `log min(1, dist(z, Γ))` differs from `log|z − γ₁|·[γ₁ near]` by at most `log 3 + log √2`, likewise for `Γ̃`. ∎

**Lemma 1.10** (`exists_norm_perturbedF_le`, `exists_norm_perturbedF_ge`). (a) `|F̃(z)| ≤ e^{K} e^{U(z)}` for `z ∉ Γ_ℂ` (on `Γ̃` both sides are `≥ 0 = |F̃|`). (b) For `d > 0`: if `z ∉ Γ_ℂ` and `|z − γ̃| ≥ d` for all `γ̃ ∈ Γ̃`, then `|F̃(z)| ≥ min(1, d) e^{−K} e^{U(z)}`. (Lemma 1.9; `infDist ≥ d` by `Metric.le_infDist`.) ∎

### 1.3 Uniform separation of `Λ ∩ ℂ^±`

**Lemma 1.11** (`exists_neg_le_tsum_log_pseudoHyp`; "`B^±` are interpolating Blaschke products"). There is `C_u` with `Σ_{λ ∈ S(λ₀)} log ρ(λ₀, λ) ≥ −C_u` for all `λ₀ ∈ Λ` (`S(λ₀) = sameSide Λ λ₀`).

*Proof.* `Λ⁺ = Λ ∩ ℂ⁺` is separated, Carleson (`isTwoSidedCarlesonSeq_mono`), Blaschke (`isBlaschkeSeq_of_carleson`) and pseudo-hyperbolically separated (`IsSeparated.isHypSeparated`, `IsHypSeparated.mono`). M06 `exists_uniformSep` gives `δ⁺ > 0` with `|B_{Λ⁺∖{λ₀}}(λ₀)| ≥ δ⁺`, and `hasSum_log_pseudoHyp` (at `λ₀ ∉ Λ⁺ ∖ {λ₀}`) identifies `log|B_{Λ⁺∖{λ₀}}(λ₀)| = Σ_{S(λ₀)} log ρ(λ₀, λ)` for `λ₀ ∈ Λ⁺`. For `λ₀ ∈ Λ⁻ = Λ ∩ ℂ⁻` apply the same to `conj '' Λ⁻ ⊆ ℂ⁺` (`isSeparated_image_conj`, `isTwoSidedCarlesonSeq_image_conj`, `isHypSeparated_image_conj`) and use `ρ(λ̄₀, λ̄) = ρ(λ₀, λ)`. `C_u = −log min(δ⁺, δ⁻)`. ∎

This is the only place where uniform separation (M06) enters; only the lower bound `∏ρ ≥ δ` of Carleson's theorem is needed.

### 1.4 `H_Λ = F̃ F_Λ`

`F_Λ := P_{Λ,c}`, `c_λ = c(h_λ, ξ)` (`suffE A R Λ`, M12), and `H := F̃ · F_Λ` (`suffH τ ε A R Λ δ`), for parameters as in Lemma 1.3 and `δ, d` from Lemma 1.6 applied to `Γ = multGamma m`.

**Lemma 1.12** (`differentiable_suffH`, `suffH_eq_zero`). `H` is entire and `H(λ) = 0` for `λ ∈ Λ`. (Lemma 1.7; M12 `isGenusOneData_suffConv`, M06 `differentiable_canonicalProd`, `canonicalProd_eq_zero_iff`.) ∎

**Lemma 1.13** (`exists_norm_suffH_le`). `|H(z)| ≤ C_H e^{(τ−ε)|Im z|}` for all `z`, `C_H = e^{K + C₀}` (`C₀` from M12 `suffPsi_le`).

*Proof.* For `z ∉ Λ ∪ Γ_ℂ`: `log|H(z)| = log|F̃(z)| + log|F_Λ(z)| ≤ (K + U(z)) + Φ(z)` (Lemma 1.10(a), M12 `log_norm_canonicalProd_le_suffPhi`) `= K + Ψ(z) + (τ − ε)|Im z| ≤ K + C₀ + (τ − ε)|Im z|` (M12 `suffPsi_le`; `Ψ = Φ + U − (τ − ε)|Im z|`). (If `H(z) = 0` there is nothing to prove.) The exceptional set `Λ ∪ Γ_ℂ` is countable, so its complement is dense (`Set.Countable.dense_compl`); both sides are continuous, so the inequality holds everywhere (`IsClosed.closure_subset_iff`). ∎

**Lemma 1.14** (`exists_norm_deriv_suffH_ge`). If moreover `|γ + iδ_γ − λ| ≥ d` for `γ ∈ Γ`, `λ ∈ Λ`, then `|H'(λ₀)| ≥ c_H e^{(τ−ε)|Im λ₀|}/(1 + |Im λ₀|)` on `Λ`, with `c_H = ½ min(1, d) e^{−K − C₁ − C_u}`.

*Proof.* Let `s₀ = |Im λ₀| > 0`. `F_Λ(λ₀) = 0`, so `H'(λ₀) = F̃(λ₀) F'_Λ(λ₀)` (`HasDerivAt.mul`).
- `|F̃(λ₀)| ≥ min(1, d) e^{−K} e^{U(λ₀)}` (Lemma 1.10(b); `λ₀ ∉ ℝ ⊇ Γ_ℂ`).
- `log|F'_Λ(λ₀)| = Φ(λ₀) − log(2s₀) + Σ_{S(λ₀)} log ρ(λ₀, λ)` (M12 `log_norm_deriv_canonicalProd`) `≥ Ψ(λ₀) − U(λ₀) + (τ − ε)s₀ − log(2s₀) − C_u` (Lemma 1.11).
- `Ψ(λ₀) ≥ log min(1, 2s₀) − C₁` (M12 `suffPsi_ge`).
Adding: `log|H'(λ₀)| ≥ log min(1, d) − K − C₁ − C_u + (τ − ε)s₀ + log(min(1, 2s₀)/(2s₀))`, and `min(1, 2s₀)/(2s₀) = min(1, 1/(2s₀)) ≥ 1/(2(1 + s₀))`. ∎

**Theorem 1.15** (`exists_HA`). Under the standing hypotheses there are `0 < ε < τ`, `C`, `c > 0` and an entire `H` with `H = 0` on `Λ`, `|H(z)| ≤ C e^{(τ−ε)|Im z|}` and `|H'(λ)| ≥ c e^{(τ−ε)|Im λ|}/(1 + |Im λ|)` on `Λ`.
*Proof.* Lemma 1.3 (`ε, A, R`), Lemma 1.4 (with `IsSeparated.countable`), Lemma 1.6 for `Γ = multGamma m` (`δ, d`), Lemmas 1.12–1.14. ∎

**Constants, summarised.** `ε = (τ − πD⁺)/4`; `A = max(1, 6K/ε)`; `R` from Lemma 1.2; Lemma 3 with `a = ε/π`, `b = (τ − ε)/π` (`c₁, c₂`, `π/(2a) = π²/(2ε)`); `K = K_F + K_Q` (Lemmas 1.5, 1.9; depend on `a, b`); `d = 1/(4(N + 1))` (Lemma 1.6; depends on `δ_E`); `C₀, C₁` (M12; depend on `A, R, δ_E`, the box counts and `K`); `C_u` (M06; depends on `K` and the hyperbolic separation constant). `C_H = e^{K + C₀}`, `c_H = ½ min(1, d) e^{−K − C₁ − C_u}`.

### 1.5 Comparison with the paper's estimates

- **(5)** `|G| ≃ e^{(τ−ε)|Im z|}|B^±|` "if the distance from `z` to `Γ` is bounded from below": the upper half `|G| ≲ e^{(τ−ε)|Im z|}|B^±|` holds (Lemma 1.13's argument with `F`, using `log|F_Λ| = Φ + log|B^±|` in `ℂ^±`); the lower half fails near `Re λ_k` when `λ_k ∈ ℂ^∓` is close to `ℝ` (M12 §1.9(e)). A correct two-sided version must also stay away from `Λ ∩ ℂ^∓`, or carry the factor `∏_{λ ∈ Λ^∓ near z} |z − λ|`.
- **`|H_Λ(z)| ≃ e^{(τ−ε)|Im z|}σ(z, Γ)`**: `H_Λ` vanishes on `Λ ∪ Γ̃`, not on `Γ`, so `σ(z, Γ)` must be replaced by the distance to the zero set (N-05). The upper half with `σ(z, Λ ∪ Γ̃)` follows from Lemmas 1.9, 1.13 and Cauchy estimates; not needed.
- **"the second estimate is a consequence of the first"**: with the corrected first estimate it follows by a Cauchy estimate on discs of radius `≍ min(1, |Im λ_k|)` around `λ_k`. Our Lemma 1.14 instead computes `|F'_Λ(λ₀)|` exactly from the product (M12 Lemma 1.14), which avoids the two-sided estimate altogether.
- **`|δ_k| ≤ 1`**: we take `|δ_k| ≤ ½` so that `F̃` has no zeros on `|Im z| ≥ 1` and Lemma 3's estimate (3) region `|Im z| ≥ 1` transfers to `F̃` with bounded error.

---

## 2. Lean statements

Generated from the scaffold (proofs `sorry` removed). Imports: `OrtegaCerdaSeip.Sufficiency.Potentials`, `OrtegaCerdaSeip.Lemma3.Main`. Namespace `OCS`; `open MeasureTheory Metric Set Complex Filter Topology`, `open scoped ENNReal NNReal ComplexConjugate`.

```lean
/-- **`‖δ_A‖_∞ → 0`** (p. 407; by the Carleson condition, NOTEBOOK N-21):
`Σ_{|η| ≥ A} P_{|η|}(t − ξ) ≤ 6K/(πA)`. -/
theorem exists_tsum_poissonKer_high_le {Λ : Set ℂ} (hC : IsTwoSidedCarlesonSeq Λ) {η : ℝ}
    (hη : 0 < η) :
    ∃ A : ℝ, 0 < A ∧ ∀ t : ℝ,
      ∑' w : ↥(Λ ∩ {v : ℂ | A ≤ |v.im|}), poissonKer |(w : ℂ).im| (w : ℂ).re t ≤ η

/-- **The density estimate** (p. 408, "by the definition of `D⁺(Λ)`"): if `D⁺(Λ) < d < d'`, then
for `R` large `Σ_{|η| < A} P_{|η|+R}(t − ξ) ≤ d'` for all `t`.  (Layer cake for `P_R`, and
`n⁺_A(r) ≤ d(r + r₀)`.) -/
theorem exists_tsum_poissonKer_low_le {Λ : Set ℂ} {A d d' : ℝ} (hA : 0 < A)
    (hd : upperDensity Λ < ENNReal.ofReal d) (hdd' : d < d') :
    ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ R : ℝ, R₀ ≤ R → ∀ t : ℝ,
      ∑' w : ↥(Λ ∩ {v : ℂ | |v.im| < A}), poissonKer (|(w : ℂ).im| + R) (w : ℂ).re t ≤ d'

/-- **Choice of `ε, A, R`** (pp. 407–408): `ε/π ≤ m = suffWeight τ ε A R Λ` on `ℝ`. -/
theorem exists_suffParams {τ : ℝ} (hτ : 0 < τ) {Λ : Set ℂ} (hC : IsTwoSidedCarlesonSeq Λ)
    (hD : upperDensity Λ < ENNReal.ofReal (τ / Real.pi)) :
    ∃ ε A R : ℝ, 0 < ε ∧ ε < τ ∧ 0 < A ∧ 0 < R ∧
      ∀ t : ℝ, ε / Real.pi ≤ suffWeight τ ε A R Λ t

/-- `m` is an admissible weight for Lemma 3: `ε/π ≤ m ≤ (τ − ε)/π`, measurable. -/
theorem isMultWeight_suffWeight {τ ε A R : ℝ} {Λ : Set ℂ} (hΛ : Λ.Countable) (hε : 0 < ε)
    (hR : 0 ≤ R) (hm : ∀ t : ℝ, ε / Real.pi ≤ suffWeight τ ε A R Λ t) :
    IsMultWeight (suffWeight τ ε A R Λ) (ε / Real.pi) ((τ - ε) / Real.pi)

/-- The perturbed zeros `Γ̃ = {γ + iδ_γ : γ ∈ Γ}`. -/
def perturbedGammaC (m : ℝ → ℝ) (δ : ℝ → ℝ) : Set ℂ :=
  (fun t : ℝ ↦ (t : ℂ) + (δ t : ℂ) * I) '' multGamma m

/-- `F̃(z) = e^{−κz+β} ∏_{γ ∈ Γ} (1 − z/(γ + iδ_γ)) e^{z/γ}` (the convergence factors of `F` are
kept, so that `F̃/F = ∏ (1 − z/(γ + iδ_γ))/(1 − z/γ)`). -/
def perturbedF (m : ℝ → ℝ) (C : ℝ) (δ : ℝ → ℝ) (z : ℂ) : ℂ :=
  Complex.exp (-(multKappa m : ℂ) * z + multBeta m C) *
    canonicalProd (perturbedGammaC m δ) (fun w ↦ ((w.re⁻¹ : ℝ) : ℂ)) z

/-- **Choice of the perturbation** (p. 408): `|δ_γ| ≤ 1/2` and `dist(γ + iδ_γ, Λ) ≥ d > 0`.
Only Euclidean separation of `Λ` is used (each vertical segment of length 1 meets at most `N`
discs `D(λ, d)` with `2dN < 1`). -/
theorem exists_perturbation (Γ : Set ℝ) {Λ : Set ℂ} (hsep : IsSeparated Λ) :
    ∃ (δ : ℝ → ℝ) (d : ℝ), 0 < d ∧ (∀ t, |δ t| ≤ 1 / 2) ∧
      ∀ γ ∈ Γ, ∀ w ∈ Λ, d ≤ ‖(γ : ℂ) + (δ γ : ℂ) * I - w‖

theorem isGenusOneData_perturbedGammaC {m : ℝ → ℝ} {a b : ℝ} (hw : IsMultWeight m a b)
    {δ : ℝ → ℝ} (hδ : ∀ t, |δ t| ≤ 1 / 2) :
    IsGenusOneData (perturbedGammaC m δ) (fun w ↦ ((w.re⁻¹ : ℝ) : ℂ))

theorem differentiable_perturbedF {m : ℝ → ℝ} {a b : ℝ} (hw : IsMultWeight m a b)
    {δ : ℝ → ℝ} (hδ : ∀ t, |δ t| ≤ 1 / 2) (C : ℝ) : Differentiable ℂ (perturbedF m C δ)

/-- The paper's formula `F̃ = F ∏_{γ ∈ Γ} (1 − z/(γ + iδ_γ))/(1 − z/γ)` off `Γ`; the product
converges absolutely (each factor is `1 + O(|z|/γ²)`, NOTEBOOK N-05). -/
theorem perturbedF_eq_mul_tprod {m : ℝ → ℝ} {a b : ℝ} (hw : IsMultWeight m a b)
    {δ : ℝ → ℝ} (hδ : ∀ t, |δ t| ≤ 1 / 2) (C : ℝ) {z : ℂ} (hz : z ∉ multGammaC m) :
    perturbedF m C δ z = multF m C z *
      ∏' γ : multGamma m, (1 - z / (((γ : ℝ) : ℂ) + (δ γ : ℂ) * I)) / (1 - z / ((γ : ℝ) : ℂ))

/-- **Estimate (2)–(3) for `F̃`**: `log|F̃(z)| − U(z) = log min(1, dist(z, Γ̃)) + O(1)` off
`Γ ∪ Γ̃` (from `multF_estimate_two`, `log_norm_multF_sub_multU_eq_multG`, `norm_multG_le` and a
second-order estimate of `log|F̃/F|`). -/
theorem exists_abs_log_norm_perturbedF_sub_le {m : ℝ → ℝ} {a b : ℝ} (hw : IsMultWeight m a b)
    {δ : ℝ → ℝ} (hδ : ∀ t, |δ t| ≤ 1 / 2) (C : ℝ) :
    ∃ K : ℝ, ∀ z : ℂ, z ∉ multGammaC m → z ∉ perturbedGammaC m δ →
      |Real.log ‖perturbedF m C δ z‖ - multU m C z -
          Real.log (min 1 (infDist z (perturbedGammaC m δ)))| ≤ K

/-- Upper bound `|F̃| ≤ K e^U` off `Γ`. -/
theorem exists_norm_perturbedF_le {m : ℝ → ℝ} {a b : ℝ} (hw : IsMultWeight m a b)
    {δ : ℝ → ℝ} (hδ : ∀ t, |δ t| ≤ 1 / 2) (C : ℝ) :
    ∃ K : ℝ, ∀ z : ℂ, z ∉ multGammaC m → ‖perturbedF m C δ z‖ ≤ K * Real.exp (multU m C z)

/-- Lower bound `|F̃| ≥ c e^U` at distance `≥ d` from `Γ̃` (off `Γ`). -/
theorem exists_norm_perturbedF_ge {m : ℝ → ℝ} {a b : ℝ} (hw : IsMultWeight m a b)
    {δ : ℝ → ℝ} (hδ : ∀ t, |δ t| ≤ 1 / 2) (C : ℝ) {d : ℝ} (hd : 0 < d) :
    ∃ c : ℝ, 0 < c ∧ ∀ z : ℂ, z ∉ multGammaC m → (∀ γ ∈ perturbedGammaC m δ, d ≤ ‖z - γ‖) →
      c * Real.exp (multU m C z) ≤ ‖perturbedF m C δ z‖

/-- **`B^±` are interpolating Blaschke products** (p. 408), in the form used:
`Σ_{λ ≠ λ₀, same side} log ρ(λ₀, λ) ≥ −C` for all `λ₀ ∈ Λ`.  From M06 `exists_uniformSep` for
`Λ ∩ ℂ⁺` and for the reflection of `Λ ∩ ℂ⁻`; pseudo-hyperbolic separation comes from
`IsSeparated.isHypSeparated`. -/
theorem exists_neg_le_tsum_log_pseudoHyp {Λ : Set ℂ} (hsep : IsSeparated Λ)
    (hC : IsTwoSidedCarlesonSeq Λ) (hreal : ∀ w ∈ Λ, w.im ≠ 0) :
    ∃ C : ℝ, ∀ w₀ ∈ Λ,
      -C ≤ ∑' w : sameSide Λ w₀, Real.log (pseudoHyp w₀ w)

/-- The paper's `F_A` with the corrected convergence factors `c(h_λ, Re λ)` (NOTEBOOK N-04). -/
def suffE (A R : ℝ) (Λ : Set ℂ) : ℂ → ℂ :=
  canonicalProd Λ fun w ↦ (suffConv A R w : ℂ)

/-- `H_Λ = F̃ F_A` (p. 408), for the density `m = suffWeight τ ε A R Λ` and the perturbation `δ`. -/
def suffH (τ ε A R : ℝ) (Λ : Set ℂ) (δ : ℝ → ℝ) (z : ℂ) : ℂ :=
  perturbedF (suffWeight τ ε A R Λ) 0 δ z * suffE A R Λ z

section suffH

variable {τ ε A R d : ℝ} {Λ : Set ℂ} {δ : ℝ → ℝ}

theorem differentiable_suffH (hsep : IsSeparated Λ) (hC : IsTwoSidedCarlesonSeq Λ)
    (hreal : ∀ w ∈ Λ, w.im ≠ 0) (hε : 0 < ε) (hA : 0 < A) (hR : 0 < R)
    (hm : ∀ t : ℝ, ε / Real.pi ≤ suffWeight τ ε A R Λ t) (hδ : ∀ t, |δ t| ≤ 1 / 2) :
    Differentiable ℂ (suffH τ ε A R Λ δ)

theorem suffH_eq_zero (hsep : IsSeparated Λ) (hC : IsTwoSidedCarlesonSeq Λ)
    (hreal : ∀ w ∈ Λ, w.im ≠ 0) (hA : 0 < A) (hR : 0 < R) {w : ℂ} (hw : w ∈ Λ) :
    suffH τ ε A R Λ δ w = 0

/-- **Upper bound** `|H(z)| ≤ C e^{(τ−ε)|Im z|}` on `ℂ` (off the countable set `Λ ∪ Γ ∪ Γ̃` from
`log|F̃| − U ≤ K`, `log|F_A| ≤ Φ` and `Ψ ≤ C`; everywhere by continuity and density). -/
theorem exists_norm_suffH_le (hsep : IsSeparated Λ) (hC : IsTwoSidedCarlesonSeq Λ)
    (hreal : ∀ w ∈ Λ, w.im ≠ 0) (hε : 0 < ε) (hA : 0 < A) (hR : 0 < R)
    (hm : ∀ t : ℝ, ε / Real.pi ≤ suffWeight τ ε A R Λ t) (hδ : ∀ t, |δ t| ≤ 1 / 2) :
    ∃ C : ℝ, ∀ z : ℂ, ‖suffH τ ε A R Λ δ z‖ ≤ C * Real.exp ((τ - ε) * |z.im|)

/-- **Lower bound** `|H'(λ)| ≥ c e^{(τ−ε)|Im λ|}/(1 + |Im λ|)` on `Λ` (p. 408). -/
theorem exists_norm_deriv_suffH_ge (hsep : IsSeparated Λ) (hC : IsTwoSidedCarlesonSeq Λ)
    (hreal : ∀ w ∈ Λ, w.im ≠ 0) (hε : 0 < ε) (hA : 0 < A) (hR : 0 < R)
    (hm : ∀ t : ℝ, ε / Real.pi ≤ suffWeight τ ε A R Λ t) (hδ : ∀ t, |δ t| ≤ 1 / 2)
    (hd : 0 < d)
    (hδΛ : ∀ γ ∈ multGamma (suffWeight τ ε A R Λ), ∀ w ∈ Λ,
      d ≤ ‖(γ : ℂ) + (δ γ : ℂ) * I - w‖) :
    ∃ c : ℝ, 0 < c ∧ ∀ w ∈ Λ,
      c * Real.exp ((τ - ε) * |w.im|) / (1 + |w.im|) ≤ ‖deriv (suffH τ ε A R Λ δ) w‖

end suffH

/-- **The function `H_Λ`** (pp. 407–408), in the form used on p. 410: for `Λ` separated, two-sided
Carleson, `D⁺(Λ) < τ/π` and `Λ ∩ ℝ = ∅`, there are `0 < ε < τ` and an entire `H` vanishing on `Λ`
with `|H(z)| ≤ C e^{(τ−ε)|Im z|}` and `|H'(λ)| ≥ c e^{(τ−ε)|Im λ|}/(1 + |Im λ|)` on `Λ`. -/
theorem exists_HA {τ : ℝ} (hτ : 0 < τ) {Λ : Set ℂ} (hsep : IsSeparated Λ)
    (hC : IsTwoSidedCarlesonSeq Λ) (hD : upperDensity Λ < ENNReal.ofReal (τ / Real.pi))
    (hreal : ∀ w ∈ Λ, w.im ≠ 0) :
    ∃ (H : ℂ → ℂ) (ε C c : ℝ), 0 < ε ∧ ε < τ ∧ 0 < c ∧ Differentiable ℂ H ∧
      (∀ w ∈ Λ, H w = 0) ∧ (∀ z : ℂ, ‖H z‖ ≤ C * Real.exp ((τ - ε) * |z.im|)) ∧
      ∀ w ∈ Λ, c * Real.exp ((τ - ε) * |w.im|) / (1 + |w.im|) ≤ ‖deriv H w‖
```

---

## 3. Notes for NOTEBOOK

| # | Page | Type | Item |
|---|---|---|---|
| P13-1 | p. 408 | G | **Confirms N-05** (the estimate must refer to the zero set `Λ ∪ Γ̃` of `H_Λ`) and its correction: `F̃ = F ∏(1 − z/(γ_k + iδ_k))/(1 − z/γ_k)` converges absolutely (`perturbedF_eq_mul_tprod`). |
| P13-2 | p. 408, (5) | E | (5) is false in general (lower half), see M12 P12-5. Only `|G| ≲ e^{(τ−ε)|Im z|}|B^±|` and the bound at the points of `Λ` survive, and they suffice. |
| P13-3 | p. 408 | G | "The second estimate is a consequence of the first": not with `σ(z, Γ)`; with the zero set it needs a Cauchy estimate at scale `min(1, |Im λ_k|)`. The formalization computes `|H'_Λ(λ_k)|` directly: `log|F'_Λ(λ₀)| = Φ(λ₀) − log 2|Im λ₀| + log|B^±_{Λ∖λ₀}(λ₀)|`, and the factor `min(1, 2|Im λ₀|)` in the lower bound of `Ψ(λ₀)` cancels `1/(2|Im λ₀|)`. |
| P13-4 | p. 408 | G | Choice of the `δ_k`: pigeonhole on `N + 1` heights, `d = 1/(4(N + 1))`, `N` the maximal number of points of `Λ` in a unit disc (Euclidean separation only). |
| P13-5 | p. 408 | S | `|δ_k| ≤ ½` instead of `≤ 1` keeps the zeros of `F̃` inside `|Im z| < 1`, so `log|F̃| − U_{m} = log min(1, dist(z, Γ̃)) + O(1)` on all of `ℂ` (`exists_abs_log_norm_perturbedF_sub_le`). |
| P13-6 | p. 408 | G | "By the definition of `D⁺(Λ)` … we can find an `R`": needs `n⁺_A(r) ≤ d(r + r₀)` for all `r` (monotonicity of `n⁺_A`) and a layer-cake (Poisson average) or tail (box average) estimate; with the box average the tails need the number of points per unit length in the strip `|Im| < A`, i.e. separation. |
| P13-7 | p. 408 | G | "the fact that `B^±` are interpolating Blaschke products": only uniform separation `∏_{λ ≠ λ₀} ρ(λ₀, λ) ≥ δ` is used (M06 `exists_uniformSep`), and it needs pseudo-hyperbolic separation in each half-plane, which is part of the paper's `σ`-separation (`IsSeparated.isHypSeparated`). |
| P13-8 | p. 408 | C | Lemma 3 is applied with `m ≥ ε/π`, `m ≤ (τ − ε)/π`, which confirms the normalisation of N-02 (M12 P12-1); the constant in (3) is `π/(2a) = π²/(2ε)`. |

---

## 4. Implementation notes

**Mathlib API.** See the header. Points of attention:
- Lemma 1.2: `upperDensity` is a `⨆` of `limsup`s in `ℝ≥0∞`; `le_iSup` then `eventually_lt_of_limsup_lt` (bounded-under is automatic in a complete lattice). Convert `nPlus Λ A r / ENNReal.ofReal r < ENNReal.ofReal d` to `nPlus Λ A r ≤ ENNReal.ofReal (d * r)` with `ENNReal.div_lt_iff`.
- Lemma 1.2, layer cake: apply `lintegral_eq_lintegral_meas_lt` to the counting measure `diracSum (Λ ∩ {|Im| < A}) 1` with `f(w) = P_R(t − Re w)`, compare the level sets with `rect`, and use the same formula for Lebesgue measure and `f = P_R` (`∫ P_R = 1`). Alternatively compute `∫_0^{1/(πR)} 2ℓ(v) dv = 1` directly.
- Lemma 1.6: `Classical.choose` per `γ`; pigeonhole by `Finset.exists_ne_map_eq_of_card_lt_of_maps_to` or a direct argument with `Finset.card_le_card`.
- Lemma 1.9 reuses the near/far bookkeeping of M07 Lemma 1.23 (`exists_abs_sum_multErr_sub_log_infDist_le`); sharing a lemma "`Σ_γ (1 + |Im z|)/|z − γ|²` over a `g`-separated real set, restricted to `|z − γ| ≥ r₀`, is bounded" with M07 is advisable.
- Lemma 1.13: density of the complement of a countable set: `Set.Countable.dense_compl ℝ`; closedness of `{z | ‖H z‖ ≤ C e^{(τ−ε)|Im z|}}` from continuity.
- `HA.lean` reuses M07's `multF` only through its estimates; nothing of M07's internals is needed.

**Estimated size.**

| Lemma(s) | Lines |
|---|---|
| 1.1 (`δ_A`) | 40 |
| 1.2 (density, layer cake) | 220 |
| 1.3–1.4 (parameters, weight) | 100 |
| 1.5–1.6 (Lemma 3 combined, perturbation) | 120 |
| 1.7–1.8 (genus-one data, product formula) | 120 |
| 1.9–1.10 (estimates for `F̃`) | 300 |
| 1.11 (uniform separation, both half-planes) | 100 |
| 1.12–1.15 (`H`) | 150 |
| **Total** | **≈ 1150** |

**Risks.**
1. Lemma 1.9 is the longest elementary estimate (near/far split, two separated sets `Γ`, `Γ̃`).
2. Lemma 1.2 needs `ℝ≥0∞` manipulations of `limsup` and the layer-cake formula for a counting measure.
3. Lemma 1.11 transfers M06 to the lower half-plane by reflection; M06's lower-half-plane API is partial (only holomorphy, `|B| ≤ 1`, zeros), so the reflection is done by hand (`blaschkeProd_image_conj` is not needed: only `ρ(λ̄₀, λ̄) = ρ(λ₀, λ)` and reindexing along `conj`).
4. Everything depends on sorry'd M06/M07/M12 lemmas.

### 4.1 Implementation (branch `impl/impl-m13`)

**Files.**
- `Sufficiency/HAAux.lean`: `sum_range_mul_div_sq_add_sq_le` (`Σ_{n=1}^{N} cs/(c²n² + s²) ≤ π/2`, by telescoping `arctan` and the mean value theorem) and its `tsum` form; `summable_and_tsum_le_of_ennreal` (a bound on `Σ' ofReal f` in `ℝ≥0∞` gives summability and the real bound).
- `Sufficiency/HADensity.lean`: Lemmas 1.1 and 1.2 in `ℝ≥0∞` (`ennreal_tsum_poissonKer_high_le`, `ennreal_tsum_poissonKer_low_le`).
- `Sufficiency/HAPerturb.lean`: the geometric core of Lemma 1.9 (`exists_abs_tsum_log_norm_sub_le`), stated for `γ_j = multBary m j` and `γ̃_j = γ_j + iδ(γ_j)` indexed by `ℤ`.
- `Sufficiency/HA.lean`: everything else. All 17 frozen statements are proved there.

**Deviations from §1.**
- *Lemma 1.2 without layer cake.* The points with `|Im λ| < A` are grouped in blocks `nL ≤ |Re λ − t| < (n + 1)L`. Each block lies in two rectangles of length `L + 1`, so it has at most `2d(L + 1)` points once `L + 1 ≥ r₀`. On block `n`, `P_{|η|+R}(t − ξ) ≤ (1 + A/R) P_R(nL)`, and `Σ_n P_R(nL) ≤ 1/(πR) + 1/(2L)` by the `arctan` bound. The total is `≤ d(1 + 1/L)(1 + A/R)(1 + 2L/(πR))`, which is `≤ d'` for `L` and then `R` large. No integral is computed.
- *Lemmas 1.1–1.2 in `ℝ≥0∞`.* Lemma 1.3 splits `Σ_{λ∈Λ}` with `ENNReal.tsum_union_le` and recovers summability and the real bound with `summable_and_tsum_le_of_ennreal`. Constants: `ε = (τ − πD)/4`, `d = D + ε/(4π)`, `d' = D + ε/(2π)`, giving `m ≥ 1.5ε/π`.
- *Lemma 1.6 by rounding.* `N = ⌊(2/δ_E + 1)²⌋` bounds `#(Λ ∩ D(γ, 1))` (M03 `encard_inter_ball_le`). The candidate heights are `s_j = −½ + j/(N + 1)`, `0 ≤ j ≤ N`. The point `λ` excludes only `j = round((Im λ + ½)(N + 1))`, and some `j` is not excluded (`Finset.exists_mem_notMem_of_card_lt_card`). `d = 1/(4(N + 1))`, and `δ` is chosen for every real `t` (`choose`).
- *Indexing by `ℤ`.* `pertPt m δ j = γ_j + iδ(γ_j)`. `perturbedGammaC m δ = range (pertPt m δ)` and `multGammaC m = range (γ_j)`. Products and sums are moved to `ℤ` with `Equiv.ofInjective` (`hasProd_canonicalProd_range`, `hasSum_log_norm_canonicalProd_range`).
- *Lemma 1.8* via `HasProd.unique`. The ratio product converges because `‖(1 − z/γ̃)/(1 − z/γ) − 1‖ ≤ |z|γ⁻²` once `|γ| > 2|z| + 1` (`norm_pert_ratio_sub_one_le`), which holds for cofinitely many `j` (`Summable.tendsto_cofinite_zero`).
- *Lemma 1.9, geometric core (HAPerturb).* `k = multIdx m (Re z)`, `g = a/b²`; `|Re z − γ_j| ≥ (g/2)|j − k|` (from `multBary_mem`, `multIdx_mem` and `γ_j − γ_i ≥ (j − i)g`, by induction from `multBary_sub_ge`) and `|Re z − γ_j| ≤ (|j − k| + 1)/a`. Window `W = [k − M, k + M]`, `M = ⌈4b²/a⌉`. Far terms (`j ∉ W`, or all `j` when `|Im z| ≥ 3`) are bounded by `(¼ + |y|)/((g/2)²(j − k)² + y²)`, summed over `ℤ` by splitting into `ℕ` and the negative integers and the `arctan` bound. Near terms (`|Im z| < 3`): the nearest window point realises `min(1, dist(z, Γ))` (`Finset.exists_min_image`), the others are `≥ g/2` away; the same argument applies verbatim to `Γ̃` (horizontal separation `≥ g`).
- *Lemma 1.9.* `log|F̃(z)| − log|F(z)| = Σ_j (e_j − c_j)`, where `e_j = log|z − γ̃_j| − log|z − γ_j|` (HAPerturb) and `c_j = log|γ̃_j| − log|γ_j| ∈ [0, γ_j⁻²/8]` (`log_norm_pertPt_sub_bounds`). Lemma 1.5 (`exists_abs_log_norm_multF_sub_le`) gets `dist(z, Γ) > 0` from the upper half of (2) and `F(z) ≠ 0`, so it never needs `Γ` to be closed.
- *Lemma 1.11.* The lower half-plane is handled by reflecting `Λ ∩ ℂ⁻` and reindexing the sum along `conj` (`tsum_image`, `Set.image_sdiff`). It uses `ρ(λ̄₀, λ̄) = ρ(λ₀, λ)`.
- *Lemma 1.13.* The countable exceptional set is `Λ ∪ Γ`. Points of `Γ̃` need no exception, because `F̃ = 0` there. Density of the complement comes from `Set.Countable.dense_compl ℝ`.
- *Helpers* not used outside their file are `private`, to avoid name clashes with modules proved in parallel (a public helper `exists_encard_inter_rect_le` clashed with M11's).

**Size.** `HA.lean` 965 lines, `HADensity.lean` 304, `HAPerturb.lean` 708, `HAAux.lean` 91: 2068 lines in all (estimate: 1150). Lemma 1.9 (≈ 1000 lines with HAPerturb) and Lemma 1.2 (≈ 300) account for most of the excess.

**Axioms.** `#print axioms OCS.exists_HA`: `propext, Classical.choice, Quot.sound` and `sorryAx`. The four M13 files contain no `sorry`; `sorryAx` comes from the unmerged M06 (Blaschke), M07 and M12 files.
