# M06 — Canonical products and Blaschke products

**Lean files:**
- `OrtegaCerdaSeip/Products/Canonical.lean` — genus-one canonical products `P_{Z,c}` (§1.1–§1.4);
- `OrtegaCerdaSeip/Products/Blaschke.lean` — pseudo-hyperbolic distance, Blaschke factors, infinite Blaschke products in a half-plane, finite Blaschke products and the division lemma (§1.5–§1.7);
- `OrtegaCerdaSeip/Products/BlaschkeCarleson.lean` — Poisson bound for Carleson sequences, the Blaschke condition, convergence of `F_A`, lower bounds for `|B|`, uniform separation (§1.8–§1.9).

**Paper:** p. 403 (Carleson's interpolation theorem in `ℂ_a^±`), p. 406 (the Weierstrass product of Lemma 3, implicit), pp. 407–408 (`F_A`, `B^±`, "`B^±` are interpolating Blaschke products", `F̃`), p. 411 (normalisation `λ̄/λ` of `B_0^±`), p. 412 (`F_{Λ'}`).

**Depends on:**
- M00 (`Defs.lean`): `IsSeparated`, `sigmaDist`, `IsTwoSidedCarlesonSeq`.
- M01, M03: not imported. The Poisson bound `sum_poisson_le_of_carleson` and the dyadic estimate behind `isBlaschkeSeq_of_carleson` belong thematically to M03 ("Carleson measures/sequences: dyadic tail sums, Poisson-integral bounds"); they are stated here because M03 did not exist when this blueprint was written. **Reconcile:** if M03 provides them, M06 should use M03's versions and drop its own.
- Mathlib:
  - products: `HasProd`, `Multipliable`, `tprod`, `Multipliable.tprod_mul`, `Multipliable.tprod_union_disjoint`, `Multipliable.tprod_eq_mul_tprod_ite`, `Equiv.tprod_eq`, `HasProd.map`, `Multipliable.map`, `multipliable_of_exists_eq_zero`, `tprod_of_exists_eq_zero`, `Multipliable.norm_tprod`, `HasProd.norm`;
  - convergence of `∏(1 + f_i)`: `multipliable_one_add_of_summable`, `tprod_one_add_ne_zero_of_summable`, `Summable.summable_log_norm_one_add`, `Real.rexp_tsum_eq_tprod`, `Complex.cexp_tsum_eq_tprod`, `HasSum.cexp`, `Complex.summable_log_one_add_of_summable` (`Analysis/SpecialFunctions/Log/Summable.lean`, `Analysis/SpecialFunctions/Exp.lean`);
  - locally uniform products: `Summable.hasProdUniformlyOn_one_add`, `hasProdLocallyUniformlyOn_of_forall_compact`, `HasProdLocallyUniformlyOn` (a `TendstoLocallyUniformlyOn` of finite products, so `TendstoLocallyUniformlyOn.differentiableOn` applies, as in `differentiableOn_tprod_one_sub_pow`, `NumberTheory/ModularForms/DedekindEta.lean`), `Complex.differentiableOn_tsum_of_summable_norm`;
  - elementary bounds: `Complex.norm_exp_sub_one_le` (`‖eˣ − 1‖ ≤ 2‖x‖`, `‖x‖ ≤ 1`), `Complex.norm_exp_sub_one_sub_id_le` (`‖eˣ − 1 − x‖ ≤ ‖x‖²`), `Complex.norm_log_one_add_sub_self_le`, `Complex.norm_log_one_add_half_le_self`, `Real.one_sub_inv_le_log_of_pos`;
  - complex log: `Complex.slitPlane`, `Complex.mem_slitPlane_iff`, `Complex.differentiableAt_log`, `Complex.exp_log`, `Complex.log_conj`, `Complex.mem_slitPlane_iff_arg`, `Complex.conj_tsum`;
  - holomorphy: `differentiableOn_dslope` / `Complex.differentiableOn_dslope` (removable singularities), `Complex.norm_le_of_forall_mem_frontier_norm_le` (maximum modulus on bounded sets).

**Used by:** M07 (`canonicalProd`, `canonicalLog`), M10 (`finBlaschke`, `norm_le_mul_norm_finBlaschke`, `pseudoHyp`), M12–M14 (`canonicalProd` for `F_A` and the perturbed `F̃`, `blaschkeProd` for `B^±`, the Carleson estimates).

---


> **Correction (2026-11-01, project lead).** The paper's distance is `σ(z, ζ) = |z − ζ|/(1 + |z − ζ̄|)` (checked on a 400-dpi render of p. 401; the bar over `ζ` is invisible at 110 dpi). `Defs.sigmaDist` now uses it. `σ`-separation is Euclidean separation plus pseudo-hyperbolic separation in each half-plane (`IsSeparated.isHypSeparated`, M06). Statements below that assumed `σ = |z−ζ|/(1+|z−ζ|)` have been adjusted.

## 0. The paper

**p. 403.** "If `Λ` is an interpolating sequence for `𝓑_τ`, then `Λ ∩ ℂ_a^+` is an interpolating sequence for … `H^∞(ℂ_a^+)` … Therefore, by Carleson's interpolation theorem [G, p. 287], we may conclude that the sequence `Λ` is hyperbolically separated and verifies the (one-sided) Carleson condition in any half-plane `ℂ_a^+` or `ℂ_a^−`. **This statement is equivalent to the separation and two-sided Carleson condition of Theorem 1.**"

**p. 407.** "The Carleson condition implies `Σ |Im λ_k/λ_k²| < ∞`, and we may therefore define `F_A(z) = ∏_{λ_k ∈ Λ} (1 − z/λ_k) e^{z Re(1/λ_k)}`. We denote by `B^±` the two Blaschke products of the sequences `Λ ∩ ℂ_0^±` in the upper and lower half-planes `ℂ_0^±`. Put `w_A(x) = (1/π) Σ_{|η_k| < A} |η_k|/((x − ξ_k)² + η_k²)`, and observe that `2π(w_A(x) + δ_A(x)) dx` is the Riesz measure of the subharmonic function `Φ(z)` defined as `log|F_A/B^±|` in the respective half-planes `ℂ_0^±`."

**p. 408.** "We would like to keep a positive distance between `Λ` and `Γ` … set `F̃(z) = F(z) ∏_{γ_k ∈ Γ} (1 − z/(γ_k + iδ_k))/(1 − z/γ_k)`, where the `δ_k` are chosen so that there is a positive distance between `Λ` and `{γ_k + iδ_k}` and `|δ_k| ≤ 1` for all `k`. Then it follows from (5), the separation of `Λ`, and **the fact that `B^±` are interpolating Blaschke products**, that the function `H_A(z) = F̃(z) F_A(z)` satisfies `|H_A(z)| ≃ e^{(τ−ε)|Im z|} σ(z, Γ)`, `|H_A'(λ_k)| ≃ e^{(τ−ε)|Im λ_k|}/(1 + |Im λ_k|)`."

**p. 411.** `B_0^+(z) = ∏_{Im λ_k ≥ A} (λ̄'_k/λ'_k) (z − λ'_k)/(z − λ̄'_k)`, and similarly `B_0^−` over `Im λ_k ≤ −A`.

**p. 412.** `F_{Λ'}(z) = ∏_{|Im λ_k| ≥ A} (1 − z/λ'_k) e^{z Re(1/λ'_k)}`.

Lemma 3 (p. 406) uses, without naming it, the Weierstrass product `∏_j (1 − z/γ_j)e^{z/γ_j}` over the real separated sequence `Γ` (M07, L3-3).

---

## 1. Detailed proofs

### 1.1 Genus-one factors and the hypotheses (`Canonical.lean`)

`genusOneFactor a c z = (1 − z/a) e^{zc}`; `canonicalProd Z c z = ∏'_{a ∈ Z} (1 − z/a) e^{z c_a}` (unconditional product over the subtype `↥Z`); `IsGenusOneData Z c`: `0 ∉ Z`, `Σ_{a∈Z} |a|^{−2} < ∞`, `Σ_{a∈Z} |c_a − a^{−1}| < ∞`.

Instances: `c_a = a⁻¹` (Lemma 3); `c_λ = Re(1/λ)` (the paper's `F_A`), where `|Re(1/λ) − 1/λ| = |Im(1/λ)| = |Im λ|/|λ|²`; the README §4 fix `c_λ = ∫(1 − χ_{[−1,1]}) P_{|η|}(t − ξ) dt/t` (to be checked in M12).

**Lemma 1.1** (`IsGenusOneData.mono`, `.union`, `.of_summable_sub`, `.finite_inter_ball`, `.countable`). Monotone in `Z`; stable under finite unions; `c` may be changed by a summable amount (`Σ|c' − 1/a| ≤ Σ|c' − c| + Σ|c − 1/a|`); `Z ∩ B(0, R)` is finite (each point contributes `≥ R^{−2}` to a convergent sum); `Z` is countable (summable family of positive reals: `Summable.countable_support_nnreal` after `Real.toNNReal`, or directly `Z ∩ B(0,R)` finite for every `R`).

**Lemma 1.2** (factor estimate, internal). For `|z| ≤ R ≤ |a|`, with `w = z/a`, `d = c_a − a⁻¹`:
`|genusOneFactor a c_a z − 1| ≤ e^{R|d|} (3R²/|a|² + R|d|).`
*Proof.* `(1 − w)e^w − 1 = (e^w − 1 − w) − w(e^w − 1)`, so for `|w| ≤ 1`, `|(1 − w)e^w − 1| ≤ |w|² + 2|w|² = 3|w|²` (`Complex.norm_exp_sub_one_sub_id_le`, `Complex.norm_exp_sub_one_le`). Then `(1 − w)e^{w}e^{zd} − 1 = ((1 − w)e^w − 1)e^{zd} + (e^{zd} − 1)` and `|e^{zd} − 1| ≤ |zd| e^{|zd|}`. ∎

### 1.2 Convergence, holomorphy, zeros (`Canonical.lean`)

**Lemma 1.3** (`hasProdLocallyUniformlyOn_canonicalProd`, `multipliable_genusOneFactor`, `differentiable_canonicalProd`). The product converges locally uniformly on `ℂ`; `P_{Z,c}` is entire.

*Proof.* By `hasProdLocallyUniformlyOn_of_forall_compact` it suffices to treat a compact `K ⊆ B̄(0, R)`. All but finitely many `a ∈ Z` have `|a| ≥ R` (Lemma 1.1), and for those Lemma 1.2 gives `sup_K |f_a − 1| ≤ u_a := e^{RD}(3R²|a|^{−2} + R|d_a|)` with `D = sup_a |d_a| < ∞`; `u` is summable. Apply `Summable.hasProdUniformlyOn_one_add` (with `f_a − 1` continuous). Holomorphy: `TendstoLocallyUniformlyOn.differentiableOn` with the finite products entire (as in `differentiableOn_tprod_one_sub_pow`). ∎

**Lemma 1.4** (`canonicalProd_eq_zero_iff`). `P(z) = 0 ⟺ z ∈ Z`.

*Proof.* If `z = a ∈ Z`, the factor `f_a(z) = 0` and `tprod_of_exists_eq_zero`. If `z ∉ Z`, every factor is nonzero (`z ≠ a`, `a ≠ 0`) and `Σ|f_a(z) − 1| < ∞` (Lemma 1.2), so `tprod_one_add_ne_zero_of_summable`. ∎

**Lemma 1.5** (`canonicalProd_eq_mul`, `hasDerivAt_canonicalProd_of_mem`, `deriv_canonicalProd_ne_zero`). For `a ∈ Z`, `P_Z = f_a · P_{Z∖{a}}` (`Multipliable.tprod_eq_mul_tprod_ite` and reindexing `↥(Z∖{a})`), and `P'(a) = −a⁻¹ e^{a c_a} P_{Z∖{a}}(a) ≠ 0` (product rule; `f_a(a) = 0`, `f_a'(a) = −a⁻¹e^{a c_a}`; `P_{Z∖{a}}(a) ≠ 0` by Lemma 1.4). So all zeros are simple. ∎

**Lemma 1.6** (`hasSum_log_norm_canonicalProd`). For `z ∉ Z`, `log|P(z)| = Σ_{a ∈ Z} (log|1 − z/a| + Re(z c_a))` (as a `HasSum`).

*Proof.* `|P(z)| = ∏ |f_a(z)|` (`Multipliable.norm_tprod`); `Σ log|f_a(z)|` converges (`Summable.summable_log_norm_one_add`, Lemma 1.2), so `Real.rexp_tsum_eq_tprod`; `log|f_a(z)| = log|1 − z/a| + Re(z c_a)` (`Complex.norm_exp`, `Real.log_mul`). ∎

### 1.3 Algebra (`Canonical.lean`)

**Lemma 1.7** (`canonicalProd_congr_factor`). If `c, c'` both carry genus-one data on `Z`, then `P_{Z,c'}(z) = e^{z Σ_a (c'_a − c_a)} P_{Z,c}(z)` for all `z`.
*Proof.* `f'_a = f_a · e^{z(c'_a − c_a)}`, both products multipliable, `Multipliable.tprod_mul`, and `∏ e^{z d_a} = e^{zΣ d_a}` (`HasSum.cexp`). ∎

This is the tool for **multiplication by `e^{αz}`**: changing the convergence factors `c_a ↦ c_a + d_a` multiplies `P` by `e^{z Σ d_a}`. With `log_norm_exp_mul` (`log|e^{αz+β}w| = Re(αz + β) + log|w|`) it covers all normalisations used in M07 (`F = e^{−κz+β}P`) and the README §4 fix of `F_A` (`F_A e^{−κz}`).

**Lemma 1.8** (`canonicalProd_union`). For disjoint `Z, W` with data, `P_{Z∪W} = P_Z P_W` (`Multipliable.tprod_union_disjoint`). Used for `G = F F_A`-type products if one prefers a single product.

**Lemma 1.9** (`canonicalProd_conj`). If `conj Z = Z` and `c(ā) = conj c(a)` on `Z`, then `P(z̄) = conj P(z)`. *Proof.* `f_{ā}(z̄) = conj f_a(z)`; reindex by the involution `a ↦ ā` of `↥Z` (`Equiv.tprod_eq`); `conj` is a continuous ring hom (`HasProd.map`). ∎

### 1.4 An explicit logarithm (`Canonical.lean`)

`canonicalLog Z c z = Σ'_{a∈Z} (Log(1 − z/a) + z c_a)` (principal `Log`).

**Lemma 1.10** (`one_sub_div_mem_slitPlane`). `Im a = 0`, `Im z ≠ 0` ⟹ `1 − z/a ∈ slitPlane` (for `a = 0`, `z/0 = 0` and `1 ∈ slitPlane`; for real `a ≠ 0`, `Im(1 − z/a) = −Im z/a ≠ 0`).

**Lemma 1.11** (`hasSum_canonicalLog`, `differentiableOn_canonicalLog`, `exp_canonicalLog`, `canonicalLog_conj`).
1. For every `z` the series converges absolutely: for `|a| ≥ 2|z|`, `|Log(1 − z/a) + z/a| ≤ |z/a|²` (`Complex.norm_log_one_add_sub_self_le`), so `|Log(1 − z/a) + z c_a| ≤ |z|²|a|^{−2} + |z||d_a|`.
2. On an open `Ω` with `1 − z/a ∈ slitPlane` for all `z ∈ Ω`, `a ∈ Z`, the sum is holomorphic: each term is holomorphic on `Ω` (`Complex.differentiableAt_log`); on a closed ball `B̄ ⊆ Ω` the terms are bounded by a summable sequence (the estimate in 1 for all but finitely many `a`, continuity on the compact ball for the rest); apply `Complex.differentiableOn_tsum_of_summable_norm` on the open ball.
3. If all `1 − z/a ∈ slitPlane` (hence `≠ 0`), `exp(canonicalLog) = P`: `HasSum.cexp` gives `HasProd (exp ∘ term) (exp L)`, and `exp(Log(1 − z/a) + z c_a) = (1 − z/a)e^{z c_a}` (`Complex.exp_log`).
4. Under the symmetry hypotheses of Lemma 1.9, `canonicalLog(z̄) = conj canonicalLog(z)` (`Complex.log_conj`: `arg(1 − z/a) ≠ π` on the slit plane; `Complex.conj_tsum`; reindex). ∎

M07 applies this with `Z = Γ ⊆ ℝ`, `Ω = {Im ≠ 0}`: an explicit holomorphic branch of `log F` on `ℂ ∖ ℝ` (the paper's "suitably defined analytic branch"), avoiding logarithms on simply connected domains.

### 1.5 The pseudo-hyperbolic distance (`Blaschke.lean`)

`ρ(z, w) = |z − w|/|z − w̄|` (`pseudoHyp`; `= 0` at `z = w̄` by `x/0 = 0`).

**Lemma 1.12.**
1. `pseudoHyp_comm`: `ρ(z, w) = ρ(w, z)` (`|z − w̄| = |conj(z − w̄)| = |w − z̄|`). `pseudoHyp_nonneg`.
2. `one_sub_pseudoHyp_sq`: for `z, w ∈ ℂ⁺`, `1 − ρ² = 4 Im z Im w/|z − w̄|²` (`|z − w̄|² − |z − w|² = 4 Im z Im w`); hence `pseudoHyp_lt_one`.
3. `one_le_pseudoHyp`: if `Im z · Im w ≤ 0`, `z ≠ w`, `z ≠ w̄`, then `ρ ≥ 1` (same identity with the sign reversed).
4. `pseudoHyp_triangle`: `ρ(z, v) ≤ ρ(z, w) + ρ(w, v)` in `ℂ⁺`. *Proof.* Map `ℂ⁺ → 𝔻` by `φ(z) = (z − i)/(z + i)`; then `ρ(z, w) = |φ(z) − φ(w)|/|1 − conj φ(w) φ(z)|` (direct computation), and for the disc metric `d(a, b) = |a − b|/|1 − b̄a|` the strong triangle inequality `d(a,c) ≤ (d(a,b) + d(b,c))/(1 + d(a,b)d(b,c))` follows from `1 − d(a,c)² = (1 − |a|²)(1 − |c|²)/|1 − c̄a|²` and the Möbius invariance of `d` (move `b` to `0` by `ψ_b(z) = (z − b)/(1 − b̄z)`; then `d(a, c) = d(ψ_b a, ψ_b c) ≤ (|ψ_b a| + |ψ_b c|)/(1 + |ψ_b a||ψ_b c|)` since for `|α|, |γ| < 1`, `|α − γ|/|1 − γ̄α| ≤ (|α| + |γ|)/(1 + |α||γ|)`). Alternatively prove it directly in `ℂ⁺` by the same steps with `ψ_w(z) = (z − w)/(z − w̄)`.
5. `neg_log_le_one_sub_sq_div`: for `0 < δ ≤ ρ ≤ 1`, `−log ρ ≤ (1 − ρ²)/(2δ²)`. *Proof.* With `x = 1 − ρ² ∈ [0, 1)`: `−log ρ = −½ log(1 − x) ≤ ½ · x/(1 − x) = x/(2ρ²) ≤ x/(2δ²)` (`Real.one_sub_inv_le_log_of_pos` applied to `1 − x`). ∎
6. `pseudoHyp_ge_of_norm_sub_ge`: if `|z − w| ≥ d > 0`, `z ≠ w̄`, `|Im w| ≤ A`, then `ρ(z, w) ≥ d/(d + 2A)` (`|z − w̄| ≤ |z − w| + 2|Im w|`, and `t ↦ t/(t + 2A)` is increasing).

### 1.6 Blaschke factors and products (`Blaschke.lean`)

`b_w(z) = (w̄/w)·(z − w)/(z − w̄)` (`blaschkeFactor`), normalised by `b_w(0) = 1` as on p. 411; `|w̄/w| = 1`. The same formula serves both half-planes: for `w ∈ ℂ^±`, `|b_w| < 1` on `ℂ^±` and `|b_w| = 1` on `ℝ`.

**Lemma 1.13.** `norm_blaschkeFactor`: `|b_w(z)| = ρ(z, w)` (`w ≠ 0`; also at the junk point `z = w̄`). `blaschkeFactor_eq_zero_iff`: for `Im w ≠ 0`, `z ≠ w̄`: `b_w(z) = 0 ⟺ z = w`. `norm_one_sub_blaschkeFactor`: `1 − b_w(z) = z(w − w̄)/(w(z − w̄))`, so `|1 − b_w(z)| = 2|Im w||z|/(|w||z − w̄|)`. `hasDerivAt_blaschkeFactor_self`: `b_w'(w) = (w̄/w)/(w − w̄)`, `|b_w'(w)| = 1/(2|Im w|)`. `blaschkeFactor_conj`: `b_{w̄}(z) = conj b_w(z̄)` for all `w, z` (both sides are `0` at the junk points).

**Convergence condition** (`IsBlaschkeSeq Λ`): `Λ ∩ ℝ = ∅` and `Σ_{w∈Λ} |Im w|/|w|² < ∞`. For `Λ` without accumulation at `0` (e.g. separated `Λ`), this is equivalent to the usual Blaschke condition `Σ |Im w|/(1 + |w|²) < ∞`. The task description asked for the latter with general unimodular normalisers; we keep the paper's normaliser `w̄/w`, which needs the slightly stronger condition at `0`. All applications have separated `Λ` (M12–M14) or finite `Λ` (M10). (D-type divergence, NOTEBOOK P-4.)

**Lemma 1.14** (`multipliable_blaschkeFactor`, `hasProdLocallyUniformlyOn_blaschkeProd`, `differentiableOn_blaschkeProd`). For `Λ ⊆ ℂ⁺` with `IsBlaschkeSeq Λ`, the product converges locally uniformly on `ℂ⁺` and `B = blaschkeProd Λ` is holomorphic there.

*Proof.* Let `K ⊆ ℂ⁺` be compact, `Im z ≥ η > 0`, `|z| ≤ R` on `K`. For `w ∈ Λ` and `z ∈ K`: `|z − w̄| ≥ Im z + Im w ≥ η`, and `|z − w̄| ≥ |w| − R ≥ |w|/2` if `|w| ≥ 2R`. By Lemma 1.13, `|1 − b_w(z)| ≤ 4R Im w/|w|²` if `|w| ≥ 2R`, and `≤ 2R Im w/(|w|η) ≤ 4R² Im w/(η|w|²)` if `|w| < 2R`. Summable uniform bound; `Summable.hasProdUniformlyOn_one_add`, `hasProdLocallyUniformlyOn_of_forall_compact`, `TendstoLocallyUniformlyOn.differentiableOn`. ∎

**Remark (real axis).** If `Λ` accumulates at a real point `x₀` (allowed by `IsBlaschkeSeq`), the factors at `z = x₀` tend to `−1` and the product does not converge there. Hence the statements on `ℂ⁺` use `0 < Im z`. On `ℝ` every factor is unimodular, so `norm_blaschkeProd_ofReal` (`|B(x)| = 1`) holds in all cases (`tprod = 1` when not multipliable).

**Lemma 1.15** (`hasProd_pseudoHyp`, `norm_blaschkeProd_le_one`, `norm_blaschkeProd_ofReal`, `norm_blaschkeProd_le_pseudoHyp`, `blaschkeProd_eq_zero_iff`, `hasSum_log_pseudoHyp`). In `ℂ⁺`: `|B(z)| = ∏_{w} ρ(z, w)` (`Multipliable.norm_tprod`), `|B| ≤ 1`, `|B(z)| ≤ ρ(z, w)` for each `w ∈ Λ` (all other factors `≤ 1`), `B(z) = 0 ⟺ z ∈ Λ` (as in Lemma 1.4), and for `z ∉ Λ`, `log|B(z)| = Σ_w log ρ(z, w)` (as in Lemma 1.6).

**Lemma 1.16** (`blaschkeProd_eq_mul`, `hasDerivAt_blaschkeProd_of_mem`, `two_mul_im_mul_norm_deriv_blaschkeProd`). For `w ∈ Λ`: `B = b_w B_{Λ∖{w}}` on `ℂ⁺`, `B'(w) = (w̄/w)/(w − w̄) · B_{Λ∖{w}}(w)`, hence `2 Im w |B'(w)| = |B_{Λ∖{w}}(w)| = ∏_{μ≠w} ρ(w, μ)`.

**Lemma 1.17** (`blaschkeProd_image_conj`, `differentiableOn_blaschkeProd_lower`, `norm_blaschkeProd_le_one_lower`, `blaschkeProd_eq_zero_iff_lower`). `B_{Λ̄}(z) = conj B_Λ(z̄)` for **all** `Λ, z` (Lemma 1.13 termwise, reindex along `conj : Λ ≃ Λ̄`, `Multipliable` is preserved by the ring isomorphism `conj`; if not multipliable both sides are `1`). The lower half-plane statements follow by applying the upper ones to `conj '' Λ`.

### 1.7 Finite Blaschke products (`Blaschke.lean`)

`finBlaschke s = ∏_{w∈s} b_w` for a `Finset s ⊆ ℂ⁺`.

**Lemma 1.18** (`differentiableOn_finBlaschke`, `norm_finBlaschke`, `norm_finBlaschke_le_one`, `finBlaschke_eq_zero_iff`). Holomorphic on `{Im ≥ 0}` (poles at `w̄ ∈ ℂ⁻`), `|B_s(z)| = ∏_{w∈s} ρ(z, w)` for all `z`, `≤ 1` on `{Im ≥ 0}`, zeros exactly `s` there.

**Lemma 1.19** (`norm_le_mul_norm_finBlaschke`, the division lemma for M10). If `f` is holomorphic on `ℂ⁺`, `|f| ≤ M` there and `f = 0` on `s`, then `|f(z)| ≤ M|B_s(z)|` on `ℂ⁺`.

*Proof.* `g = f/B_s` extends holomorphically across each `w ∈ s` (simple zeros of `B_s`, `f(w) = 0`; use `dslope` or `Complex.differentiableOn_compl_singleton_and_continuousAt_iff`-type removable-singularity lemmas, `Analysis/Complex/RemovableSingularity.lean`). Fix `z₀ ∈ ℂ⁺` and `η > 0`. Since `|B_s(z)| → 1` as `Im z → 0⁺` or `|z| → ∞` uniformly (finite product of `ρ(z, w) → 1`), there are `0 < ε < Im z₀` and `R > |z₀|` with `|B_s| ≥ 1 − η` on the boundary of `Q = {ε < Im z < R, |Re z| < R}`. Maximum modulus on the bounded `Q` (`Complex.norm_le_of_forall_mem_frontier_norm_le`): `|g(z₀)| ≤ M/(1 − η)`. Let `η → 0`. ∎

M10 uses it with `f` = an interpolating function vanishing on `s ⊆ Λ ∖ {λ}`, `f(λ) = 1`: `1 ≤ K ∏_{μ∈s} ρ(λ, μ)`, i.e. uniform separation; and for Schwarz–Pick with `s = {w}`.

### 1.8 Carleson sequences (`BlaschkeCarleson.lean`)

Notation: `Λ ⊆ ℂ⁺`, two-sided Carleson with constant `C`: `Σ_{w ∈ Λ ∩ D(x, r)} |Im w| ≤ C r` for `x ∈ ℝ`, `r > 0`.

**Lemma 1.20** (`sum_poisson_le_of_carleson`). For `z = x + iy ∈ ℂ⁺`: `Σ_{w∈Λ} y Im w/|z − w̄|² ≤ 5C` (in `ℝ≥0∞`).

*Proof.* For `w = u + iv ∈ ℂ⁺`: `|z − w̄|² = (x − u)² + (y + v)² ≥ max(y², |w − x|²)`. Let `D_k = D(x, 2^k y)`, `A_0 = D_0`, `A_k = D_k ∖ D_{k−1}` (`k ≥ 1`); they partition `ℂ`. On `A_0`, `y v/|z − w̄|² ≤ v/y` and `Σ_{A_0} v ≤ Cy`: contribution `≤ C`. On `A_k`, `|z − w̄| ≥ |w − x| ≥ 2^{k−1}y` and `Σ_{A_k} v ≤ Σ_{D_k} v ≤ C2^k y`: contribution `≤ C 2^k/4^{k−1} = 4C/2^k`. Total `≤ C + 4C = 5C` (`ENNReal.tsum` over the countable cover `Λ = ⋃_k (Λ ∩ A_k)`: `ENNReal.tsum_iUnion_le_tsum`, then the bound per annulus via `Λ ∩ A_k ⊆ Λ ∩ D_k`). ∎

Consequently `Σ_w (1 − ρ(z, w)²) = 4 Σ_w y Im w/|z − w̄|² ≤ 20C`.

**Lemma 1.21** (`isBlaschkeSeq_of_carleson`). `IsSeparated Λ`, two-sided Carleson, `Λ ∩ ℝ = ∅` ⟹ `IsBlaschkeSeq Λ`.
*Proof.* Separation (`σ ≥ δ` ⟹ `|w − w'| ≥ δ`) gives finitely many points in `D(0, 1)`. For `|w| ≥ 1`, split dyadically `2^k ≤ |w| < 2^{k+1}`: `Σ |Im w| ≤ C 2^{k+1}` (disc `D(0, 2^{k+1})`), so `Σ_{|w|≥1} |Im w|/|w|² ≤ Σ_k C 2^{k+1}/4^k = 4C`. ∎

**Lemma 1.22** (`isGenusOneData_re_inv_of_carleson`). `IsSeparated Λ`, two-sided Carleson, `0 ∉ Λ` ⟹ `IsGenusOneData Λ (λ ↦ Re(1/λ))`, i.e. the paper's `F_A` converges.
*Proof.* `Σ|Re(1/λ) − 1/λ| = Σ |Im λ|/|λ|²` as in Lemma 1.21 (points on `ℝ` contribute `0`). `Σ |λ|^{−2}`: points with `|Im λ| ≥ 1` are bounded by `Σ |Im λ|/|λ|²`; points with `|Im λ| < 1` form a separated set in a strip, so `#{|Re λ| ≤ R} ≤ c(δ)(R + 1)` (disjoint discs of radius `δ/2` in a rectangle of area `≲ R`), whence `Σ |λ|^{−2} < ∞` by summation by parts / dyadic blocks. ∎

**Lemma 1.23** (`exists_norm_blaschkeProd_ge`). For `δ > 0` there is `c > 0` with `|B(z)| ≥ c` whenever `z ∈ ℂ⁺` and `ρ(z, w) ≥ δ` for all `w ∈ Λ`. Explicitly `c = exp(−10C/δ₁²)`, `δ₁ = min(δ, 1)`.
*Proof.* If `Λ = ∅`, `B = 1`. Otherwise `δ ≤ ρ < 1` forces `δ < 1`. By Lemma 1.15, `−log|B(z)| = Σ_w −log ρ(z, w) ≤ Σ_w (1 − ρ²)/(2δ²) ≤ 20C/(2δ²)` (Lemma 1.12(5), Lemma 1.20). ∎

**Lemma 1.24** (`exists_uniformSep`, `exists_two_mul_im_mul_norm_deriv_ge`). If moreover `Λ` is pseudo-hyperbolically separated (`IsHypSeparated Λ`, constant `δ_h`), then `∏_{μ≠w} ρ(w, μ) = |B_{Λ∖{w}}(w)| ≥ δ := exp(−10C/δ_h²)` for all `w ∈ Λ`, and `2 Im w |B'(w)| ≥ δ`.
*Proof.* Lemma 1.23 for `Λ ∖ {w}` (same Carleson constant, `isTwoSidedCarlesonSeq_mono`) at `z = w`, where `ρ(w, μ) ≥ δ_h`; Lemma 1.16. ∎

**Lemma 1.25** (`exists_norm_blaschkeProd_ge_mul_iInf`). Under the hypotheses of Lemma 1.24, `|B(z)| ≥ c inf_{w∈Λ} ρ(z, w)` on `ℂ⁺`.
*Proof.* Let `c₀ = exp(−10C·9/δ_h²)` (Lemma 1.23 with `δ_h/3`). If `ρ(z, w) ≥ δ_h/3` for all `w`, then `|B(z)| ≥ c₀ ≥ c₀ inf ρ` (`inf ρ ≤ 1`). Otherwise pick `w*` with `ρ(z, w*) < δ_h/3`; for `w ≠ w*`, `ρ(z, w) ≥ ρ(w, w*) − ρ(z, w*) ≥ 2δ_h/3` (triangle inequality, Lemma 1.12(4)); so `|B(z)| = ρ(z, w*)|B_{Λ∖{w*}}(z)| ≥ c₀ ρ(z, w*) ≥ c₀ inf ρ`. ∎

**Lemma 1.26** (`IsSeparated.isHypSeparated`, `isHypSeparated_of_isSeparated_of_abs_im_le`; reflection lemmas `isSeparated_image_conj`, `isTwoSidedCarlesonSeq_image_conj`, `isBlaschkeSeq_image_conj`, `isHypSeparated_image_conj`, `isTwoSidedCarlesonSeq_mono`, `IsHypSeparated.mono`).
1. **`IsSeparated.isHypSeparated`** (same `δ`). Let `σ(a, b) ≥ δ` for distinct `a, b ∈ Λ`, where `σ(a, b) = |a − b|/(1 + |a − b̄|)`. Then `|a − b| ≥ δ(1 + |a − b̄|) ≥ δ|a − b̄|`. If moreover `a.im · b.im > 0`, then `a ≠ b̄` (their imaginary parts have the same sign), so `|a − b̄| > 0`. Hence `ρ(a, b) = |a − b|/|a − b̄| ≥ δ`; the Lean junk value `ρ = 0` (at `a = b̄`) cannot occur. ∎
2. **`isHypSeparated_of_isSeparated_of_abs_im_le`** is now a trivial corollary of item 1 (`hA` is unused): prove it as `hsep.isHypSeparated`. The strip constant `δ/(δ + 2A)` through Lemma 1.12(6) (`pseudoHyp_ge_of_norm_sub_ge`) is weaker than the direct `δ` and is **superseded**; do not prove the weaker bound the long way. The lemma was written for the misread Euclidean `σ`; it is kept because keeping it is harmless.
3. The conditions are invariant under `conj` and monotone (the reflection lemmas, `isTwoSidedCarlesonSeq_mono`, `IsHypSeparated.mono`).

### 1.9 What M10 and M12–M14 need

- **M10** (necessity of separation + Carleson): `finBlaschke`, `norm_finBlaschke`, `norm_le_mul_norm_finBlaschke`, `pseudoHyp`, `one_sub_pseudoHyp_sq`. Uniform separation ⇒ Carleson is M10's own (it is the converse direction of Carleson's theorem, not needed here).
- **M12** (`Φ = log|F_A/B^±|`): `F_A := canonicalProd Λ (λ ↦ Re(1/λ))` with `isGenusOneData_re_inv_of_carleson` (after the vertical shift making `0 ∉ Λ` and `Λ ∩ ℝ = ∅`); `B^+ := blaschkeProd (Λ ∩ {Im > 0})`, `B^− := blaschkeProd (Λ ∩ {Im < 0})`, with `isBlaschkeSeq_of_carleson`; `log|F_A|` and `log|B^±|` as series (`hasSum_log_norm_canonicalProd`, `hasSum_log_pseudoHyp`). The README §4 fix (`h = κ Re z + const`, replace `e^{z Re(1/λ)}` by `e^{z c_λ}`) is `canonicalProd_congr_factor`.
- **M13** (`H_A = F̃ F_A`): `multF` and its estimates (M07); the perturbed product (see NOTEBOOK P-3) as `canonicalProd` over `Γ̃ = {γ_k + iδ_k}` with factors `Re(1/γ̃_k)` or as the absolutely convergent quotient; `|B^±(z)| ≳ inf ρ(z, Λ^±)` (`exists_norm_blaschkeProd_ge_mul_iInf`) and `2|Im λ||(B^±)'(λ)| ≥ δ` (`exists_two_mul_im_mul_norm_deriv_ge`). These two, and `exists_uniformSep`, need `IsHypSeparated (Λ ∩ ℂ^±)`. It follows from the hypotheses of Theorem 1: `IsSeparated.isHypSeparated` gives `IsHypSeparated Λ` with the same `δ` (Lemma 1.26), and `IsHypSeparated.mono` restricts it to `Λ ∩ ℂ^±`. (P-1 is retracted, §3.)
- **M14**: via M13.

---

## 2. Lean statements

Generated verbatim from the scaffold (proofs `sorry` removed). Namespace `OCS`; `open MeasureTheory Metric Set Complex Filter Topology`, `open scoped ENNReal NNReal ComplexConjugate`.

### 2.1 `Products/Canonical.lean` (imports `OrtegaCerdaSeip.Defs`)

```lean
/-- The genus-one factor `(1 − z/a) e^{z c}`. -/
def genusOneFactor (a c z : ℂ) : ℂ :=
  (1 - z / a) * Complex.exp (z * c)

/-- The data of a genus-one canonical product: `0 ∉ Z`, `∑_{a ∈ Z} |a|⁻² < ∞` and
`∑_{a ∈ Z} |c_a − a⁻¹| < ∞`.  (`Z` is then countable and locally finite.) -/
structure IsGenusOneData (Z : Set ℂ) (c : ℂ → ℂ) : Prop where
  zero_notMem : (0 : ℂ) ∉ Z
  summable_inv_sq : Summable fun a : Z ↦ ‖(a : ℂ)‖⁻¹ ^ 2
  summable_sub_inv : Summable fun a : Z ↦ ‖c a - (a : ℂ)⁻¹‖

/-- The canonical product `P_{Z,c}(z) = ∏_{a ∈ Z} (1 − z/a) e^{z c_a}`. -/
def canonicalProd (Z : Set ℂ) (c : ℂ → ℂ) (z : ℂ) : ℂ :=
  ∏' a : Z, genusOneFactor a (c a) z

/-- An explicit logarithm of `P_{Z,c}`: `∑_{a ∈ Z} (Log(1 − z/a) + z c_a)` (principal `Log`).
It is a logarithm of `P` wherever every `1 − z/a` lies in the slit plane. -/
def canonicalLog (Z : Set ℂ) (c : ℂ → ℂ) (z : ℂ) : ℂ :=
  ∑' a : Z, (Complex.log (1 - z / a) + z * c a)

theorem IsGenusOneData.mono {Z W : Set ℂ} {c : ℂ → ℂ} (h : IsGenusOneData Z c) (hW : W ⊆ Z) :
    IsGenusOneData W c

/-- `Z ∪ W` carries genus-one data if `Z` and `W` do. -/
theorem IsGenusOneData.union {Z W : Set ℂ} {c : ℂ → ℂ} (hZ : IsGenusOneData Z c)
    (hW : IsGenusOneData W c) : IsGenusOneData (Z ∪ W) c

/-- Changing the convergence factors by a summable amount. -/
theorem IsGenusOneData.of_summable_sub {Z : Set ℂ} {c c' : ℂ → ℂ} (h : IsGenusOneData Z c)
    (hc : Summable fun a : Z ↦ ‖c' a - c a‖) : IsGenusOneData Z c'

/-- A set carrying genus-one data has finitely many points in every ball. -/
theorem IsGenusOneData.finite_inter_ball {Z : Set ℂ} {c : ℂ → ℂ} (h : IsGenusOneData Z c)
    (R : ℝ) : (Z ∩ ball (0 : ℂ) R).Finite

theorem IsGenusOneData.countable {Z : Set ℂ} {c : ℂ → ℂ} (h : IsGenusOneData Z c) :
    Z.Countable

/-- The product converges locally uniformly on `ℂ`. -/
theorem hasProdLocallyUniformlyOn_canonicalProd {Z : Set ℂ} {c : ℂ → ℂ}
    (h : IsGenusOneData Z c) :
    HasProdLocallyUniformlyOn (fun (a : Z) (z : ℂ) ↦ genusOneFactor a (c a) z)
      (canonicalProd Z c) univ

theorem multipliable_genusOneFactor {Z : Set ℂ} {c : ℂ → ℂ} (h : IsGenusOneData Z c) (z : ℂ) :
    Multipliable fun a : Z ↦ genusOneFactor a (c a) z

/-- `P_{Z,c}` is entire. -/
theorem differentiable_canonicalProd {Z : Set ℂ} {c : ℂ → ℂ} (h : IsGenusOneData Z c) :
    Differentiable ℂ (canonicalProd Z c)

/-- The zero set of `P_{Z,c}` is exactly `Z`. -/
theorem canonicalProd_eq_zero_iff {Z : Set ℂ} {c : ℂ → ℂ} (h : IsGenusOneData Z c) {z : ℂ} :
    canonicalProd Z c z = 0 ↔ z ∈ Z

/-- Splitting off one factor. -/
theorem canonicalProd_eq_mul {Z : Set ℂ} {c : ℂ → ℂ} (h : IsGenusOneData Z c) {a : ℂ}
    (ha : a ∈ Z) (z : ℂ) :
    canonicalProd Z c z = genusOneFactor a (c a) z * canonicalProd (Z \ {a}) c z

/-- The zeros are simple: `P'(a) = −a⁻¹ e^{a c_a} P_{Z∖{a}}(a) ≠ 0`. -/
theorem hasDerivAt_canonicalProd_of_mem {Z : Set ℂ} {c : ℂ → ℂ} (h : IsGenusOneData Z c) {a : ℂ}
    (ha : a ∈ Z) :
    HasDerivAt (canonicalProd Z c) (-a⁻¹ * Complex.exp (a * c a) * canonicalProd (Z \ {a}) c a)
      a

theorem deriv_canonicalProd_ne_zero {Z : Set ℂ} {c : ℂ → ℂ} (h : IsGenusOneData Z c) {a : ℂ}
    (ha : a ∈ Z) : deriv (canonicalProd Z c) a ≠ 0

/-- `log|P(z)| = ∑_{a ∈ Z} (log|1 − z/a| + Re(z c_a))` for `z ∉ Z`. -/
theorem hasSum_log_norm_canonicalProd {Z : Set ℂ} {c : ℂ → ℂ} (h : IsGenusOneData Z c) {z : ℂ}
    (hz : z ∉ Z) :
    HasSum (fun a : Z ↦ Real.log ‖1 - z / a‖ + (z * c a).re)
      (Real.log ‖canonicalProd Z c z‖)

/-- Changing the convergence factors multiplies `P` by `e^{z ∑ (c'_a − c_a)}`. -/
theorem canonicalProd_congr_factor {Z : Set ℂ} {c c' : ℂ → ℂ} (h : IsGenusOneData Z c)
    (h' : IsGenusOneData Z c') (z : ℂ) :
    canonicalProd Z c' z = Complex.exp (z * ∑' a : Z, (c' a - c a)) * canonicalProd Z c z

/-- The product over a disjoint union is the product of the products. -/
theorem canonicalProd_union {Z W : Set ℂ} {c : ℂ → ℂ} (hZ : IsGenusOneData Z c)
    (hW : IsGenusOneData W c) (hd : Disjoint Z W) (z : ℂ) :
    canonicalProd (Z ∪ W) c z = canonicalProd Z c z * canonicalProd W c z

/-- Conjugation symmetry: `P(z̄) = conj P(z)` if `Z` and `c` are symmetric.  For `Z ⊆ ℝ` and real
`c` (Lemma 3) the hypotheses are trivial. -/
theorem canonicalProd_conj {Z : Set ℂ} {c : ℂ → ℂ} (h : IsGenusOneData Z c)
    (hZ : ∀ a ∈ Z, conj a ∈ Z) (hc : ∀ a ∈ Z, c (conj a) = conj (c a)) (z : ℂ) :
    canonicalProd Z c (conj z) = conj (canonicalProd Z c z)

/-- Multiplication by `e^{αz+β}` adds `Re(αz+β)` to `log|·|`. -/
theorem log_norm_exp_mul (α β z w : ℂ) (hw : w ≠ 0) :
    Real.log ‖Complex.exp (α * z + β) * w‖ = (α * z + β).re + Real.log ‖w‖

/-- If `a ∈ ℝ` and `z ∉ ℝ`, then `1 − z/a` lies in the slit plane (also for `a = 0`, where
`z/0 = 0`). -/
theorem one_sub_div_mem_slitPlane {a z : ℂ} (ha : a.im = 0) (hz : z.im ≠ 0) :
    1 - z / a ∈ slitPlane

/-- The series defining `canonicalLog` converges locally uniformly on any open set where all
`1 − z/a` lie in the slit plane, and its sum is holomorphic there. -/
theorem differentiableOn_canonicalLog {Z : Set ℂ} {c : ℂ → ℂ} (h : IsGenusOneData Z c)
    {Ω : Set ℂ} (hΩ : IsOpen Ω) (hslit : ∀ z ∈ Ω, ∀ a ∈ Z, 1 - z / a ∈ slitPlane) :
    DifferentiableOn ℂ (canonicalLog Z c) Ω

theorem hasSum_canonicalLog {Z : Set ℂ} {c : ℂ → ℂ} (h : IsGenusOneData Z c) (z : ℂ) :
    HasSum (fun a : Z ↦ Complex.log (1 - z / a) + z * c a) (canonicalLog Z c z)

/-- `exp (canonicalLog Z c z) = P_{Z,c}(z)` whenever every `1 − z/a` lies in the slit plane. -/
theorem exp_canonicalLog {Z : Set ℂ} {c : ℂ → ℂ} (h : IsGenusOneData Z c) {z : ℂ}
    (hslit : ∀ a ∈ Z, 1 - z / a ∈ slitPlane) :
    Complex.exp (canonicalLog Z c z) = canonicalProd Z c z

/-- Conjugation symmetry of the explicit logarithm. -/
theorem canonicalLog_conj {Z : Set ℂ} {c : ℂ → ℂ} (hZ : ∀ a ∈ Z, conj a ∈ Z)
    (hc : ∀ a ∈ Z, c (conj a) = conj (c a)) {z : ℂ} (hslit : ∀ a ∈ Z, 1 - z / a ∈ slitPlane) :
    canonicalLog Z c (conj z) = conj (canonicalLog Z c z)
```

### 2.2 `Products/Blaschke.lean` (imports `OrtegaCerdaSeip.Defs`)

```lean
/-- The pseudo-hyperbolic distance `ρ(z, w) = |z − w|/|z − w̄|` (`= 0` at `z = w̄` by the Lean
convention `x/0 = 0`). -/
def pseudoHyp (z w : ℂ) : ℝ :=
  ‖z - w‖ / ‖z - conj w‖

theorem pseudoHyp_comm (z w : ℂ) : pseudoHyp z w = pseudoHyp w z

theorem pseudoHyp_nonneg (z w : ℂ) : 0 ≤ pseudoHyp z w

/-- `ρ < 1` for two points of the upper half-plane. -/
theorem pseudoHyp_lt_one {z w : ℂ} (hz : 0 < z.im) (hw : 0 < w.im) : pseudoHyp z w < 1

/-- `ρ ≥ 1` for points in opposite closed half-planes (`z ≠ w`, `z ≠ w̄`). -/
theorem one_le_pseudoHyp {z w : ℂ} (hzw : z.im * w.im ≤ 0) (hne' : z ≠ conj w) :
    1 ≤ pseudoHyp z w

/-- `1 − ρ(z,w)² = 4 Im z Im w / |z − w̄|²` in the upper half-plane. -/
theorem one_sub_pseudoHyp_sq {z w : ℂ} (hz : 0 < z.im) (hw : 0 < w.im) :
    1 - pseudoHyp z w ^ 2 = 4 * z.im * w.im / ‖z - conj w‖ ^ 2

/-- The triangle inequality for `ρ` in the upper half-plane. -/
theorem pseudoHyp_triangle {z w v : ℂ} (hz : 0 < z.im) (hw : 0 < w.im) (hv : 0 < v.im) :
    pseudoHyp z v ≤ pseudoHyp z w + pseudoHyp w v

/-- `log(1/ρ) ≤ (1 − ρ²)/(2δ²)` for `δ ≤ ρ ≤ 1`. -/
theorem neg_log_le_one_sub_sq_div {ρ δ : ℝ} (hδ : 0 < δ) (hρ : δ ≤ ρ) (hρ1 : ρ ≤ 1) :
    -Real.log ρ ≤ (1 - ρ ^ 2) / (2 * δ ^ 2)

/-- Euclidean separation gives `ρ`-separation in a horizontal strip. -/
theorem pseudoHyp_ge_of_norm_sub_ge {z w : ℂ} {d A : ℝ} (hd : 0 < d) (hzw : d ≤ ‖z - w‖)
    (hne : z ≠ conj w) (hA : |w.im| ≤ A) (hA0 : 0 ≤ A) : d / (d + 2 * A) ≤ pseudoHyp z w

/-- The Blaschke factor `b_w(z) = (w̄/w)·(z − w)/(z − w̄)`, with `b_w(0) = 1` (p. 411). -/
def blaschkeFactor (w z : ℂ) : ℂ :=
  conj w / w * ((z - w) / (z - conj w))

theorem norm_blaschkeFactor {w : ℂ} (hw : w ≠ 0) (z : ℂ) :
    ‖blaschkeFactor w z‖ = pseudoHyp z w

theorem blaschkeFactor_eq_zero_iff {w z : ℂ} (hw : w.im ≠ 0) (hz : z ≠ conj w) :
    blaschkeFactor w z = 0 ↔ z = w

/-- `|1 − b_w(z)| = 2|Im w||z| / (|w||z − w̄|)`: the convergence estimate. -/
theorem norm_one_sub_blaschkeFactor {w z : ℂ} (hw : w ≠ 0) (hz : z ≠ conj w) :
    ‖1 - blaschkeFactor w z‖ = 2 * |w.im| * ‖z‖ / (‖w‖ * ‖z - conj w‖)

theorem hasDerivAt_blaschkeFactor_self {w : ℂ} (hw : w.im ≠ 0) :
    HasDerivAt (blaschkeFactor w) (conj w / w / (w - conj w)) w

/-- Reflection: `b_{w̄}(z) = conj (b_w(z̄))` (for all `w, z`, junk values included). -/
theorem blaschkeFactor_conj (w z : ℂ) :
    blaschkeFactor (conj w) z = conj (blaschkeFactor w (conj z))

/-- The convergence condition: no real points, and `∑_{w ∈ Λ} |Im w|/|w|² < ∞`.  (For `Λ`
without accumulation at `0`, e.g. separated `Λ`, this is the Blaschke condition
`∑ |Im w|/(1 + |w|²) < ∞`.) -/
def IsBlaschkeSeq (Λ : Set ℂ) : Prop :=
  (∀ w ∈ Λ, w.im ≠ 0) ∧ Summable fun w : Λ ↦ |(w : ℂ).im| / ‖(w : ℂ)‖ ^ 2

theorem IsBlaschkeSeq.mono {Λ Λ' : Set ℂ} (h : IsBlaschkeSeq Λ) (hΛ' : Λ' ⊆ Λ) :
    IsBlaschkeSeq Λ'

/-- The Blaschke product `B_Λ(z) = ∏_{w ∈ Λ} b_w(z)`. -/
def blaschkeProd (Λ : Set ℂ) (z : ℂ) : ℂ :=
  ∏' w : Λ, blaschkeFactor w z

/-- Reflection: `B_{Λ̄}(z) = conj B_Λ(z̄)`.  This transfers every statement below to the lower
half-plane. -/
theorem blaschkeProd_image_conj (Λ : Set ℂ) (z : ℂ) :
    blaschkeProd (conj '' Λ) z = conj (blaschkeProd Λ (conj z))

theorem multipliable_blaschkeFactor {Λ : Set ℂ} (hup : ∀ w ∈ Λ, 0 < w.im) (hB : IsBlaschkeSeq Λ)
    {z : ℂ} (hz : 0 < z.im) : Multipliable fun w : Λ ↦ blaschkeFactor w z

/-- Locally uniform convergence in the upper half-plane. -/
theorem hasProdLocallyUniformlyOn_blaschkeProd {Λ : Set ℂ} (hup : ∀ w ∈ Λ, 0 < w.im)
    (hB : IsBlaschkeSeq Λ) :
    HasProdLocallyUniformlyOn (fun (w : Λ) (z : ℂ) ↦ blaschkeFactor w z) (blaschkeProd Λ)
      {z | 0 < z.im}

theorem differentiableOn_blaschkeProd {Λ : Set ℂ} (hup : ∀ w ∈ Λ, 0 < w.im)
    (hB : IsBlaschkeSeq Λ) : DifferentiableOn ℂ (blaschkeProd Λ) {z | 0 < z.im}

/-- `|B(z)| = ∏_{w ∈ Λ} ρ(z, w)` in the upper half-plane. -/
theorem hasProd_pseudoHyp {Λ : Set ℂ} (hup : ∀ w ∈ Λ, 0 < w.im) (hB : IsBlaschkeSeq Λ) {z : ℂ}
    (hz : 0 < z.im) : HasProd (fun w : Λ ↦ pseudoHyp z w) ‖blaschkeProd Λ z‖

theorem norm_blaschkeProd_le_one {Λ : Set ℂ} (hup : ∀ w ∈ Λ, 0 < w.im) (hB : IsBlaschkeSeq Λ)
    {z : ℂ} (hz : 0 < z.im) : ‖blaschkeProd Λ z‖ ≤ 1

/-- `|B| = 1` on `ℝ`.  (If `Λ` accumulates at a real point `x`, the product need not converge at
`x`; then `tprod = 1` by convention and the statement still holds.) -/
theorem norm_blaschkeProd_ofReal {Λ : Set ℂ} (hup : ∀ w ∈ Λ, 0 < w.im) (x : ℝ) :
    ‖blaschkeProd Λ x‖ = 1

/-- `|B(z)| ≤ ρ(z, w)` for each zero `w`. -/
theorem norm_blaschkeProd_le_pseudoHyp {Λ : Set ℂ} (hup : ∀ w ∈ Λ, 0 < w.im)
    (hB : IsBlaschkeSeq Λ) {z w : ℂ} (hz : 0 < z.im) (hw : w ∈ Λ) :
    ‖blaschkeProd Λ z‖ ≤ pseudoHyp z w

theorem blaschkeProd_eq_zero_iff {Λ : Set ℂ} (hup : ∀ w ∈ Λ, 0 < w.im) (hB : IsBlaschkeSeq Λ)
    {z : ℂ} (hz : 0 < z.im) : blaschkeProd Λ z = 0 ↔ z ∈ Λ

/-- `log|B(z)| = ∑ log ρ(z, w)` off the zeros. -/
theorem hasSum_log_pseudoHyp {Λ : Set ℂ} (hup : ∀ w ∈ Λ, 0 < w.im) (hB : IsBlaschkeSeq Λ)
    {z : ℂ} (hz : 0 < z.im) (hzΛ : z ∉ Λ) :
    HasSum (fun w : Λ ↦ Real.log (pseudoHyp z w)) (Real.log ‖blaschkeProd Λ z‖)

/-- Splitting off one factor. -/
theorem blaschkeProd_eq_mul {Λ : Set ℂ} (hup : ∀ w ∈ Λ, 0 < w.im) (hB : IsBlaschkeSeq Λ)
    {w z : ℂ} (hw : w ∈ Λ) (hz : 0 < z.im) :
    blaschkeProd Λ z = blaschkeFactor w z * blaschkeProd (Λ \ {w}) z

/-- The derivative at a zero: `B'(w) = (w̄/w)/(w − w̄) · B_{Λ∖{w}}(w)`. -/
theorem hasDerivAt_blaschkeProd_of_mem {Λ : Set ℂ} (hup : ∀ w ∈ Λ, 0 < w.im)
    (hB : IsBlaschkeSeq Λ) {w : ℂ} (hw : w ∈ Λ) :
    HasDerivAt (blaschkeProd Λ) (conj w / w / (w - conj w) * blaschkeProd (Λ \ {w}) w) w

/-- `2 Im w |B'(w)| = |B_{Λ∖{w}}(w)| = ∏_{μ ≠ w} ρ(w, μ)`. -/
theorem two_mul_im_mul_norm_deriv_blaschkeProd {Λ : Set ℂ} (hup : ∀ w ∈ Λ, 0 < w.im)
    (hB : IsBlaschkeSeq Λ) {w : ℂ} (hw : w ∈ Λ) :
    2 * w.im * ‖deriv (blaschkeProd Λ) w‖ = ‖blaschkeProd (Λ \ {w}) w‖

/-- The lower half-plane version of holomorphy (by `blaschkeProd_image_conj`). -/
theorem differentiableOn_blaschkeProd_lower {Λ : Set ℂ} (hlow : ∀ w ∈ Λ, w.im < 0)
    (hB : IsBlaschkeSeq Λ) : DifferentiableOn ℂ (blaschkeProd Λ) {z | z.im < 0}

theorem norm_blaschkeProd_le_one_lower {Λ : Set ℂ} (hlow : ∀ w ∈ Λ, w.im < 0)
    (hB : IsBlaschkeSeq Λ) {z : ℂ} (hz : z.im < 0) : ‖blaschkeProd Λ z‖ ≤ 1

theorem blaschkeProd_eq_zero_iff_lower {Λ : Set ℂ} (hlow : ∀ w ∈ Λ, w.im < 0)
    (hB : IsBlaschkeSeq Λ) {z : ℂ} (hz : z.im < 0) : blaschkeProd Λ z = 0 ↔ z ∈ Λ

/-- The finite Blaschke product `∏_{w ∈ s} b_w`. -/
def finBlaschke (s : Finset ℂ) (z : ℂ) : ℂ :=
  ∏ w ∈ s, blaschkeFactor w z

theorem differentiableOn_finBlaschke {s : Finset ℂ} (hs : ∀ w ∈ s, 0 < w.im) :
    DifferentiableOn ℂ (finBlaschke s) {z | 0 ≤ z.im}

theorem norm_finBlaschke {s : Finset ℂ} (hs : ∀ w ∈ s, 0 < w.im) (z : ℂ) :
    ‖finBlaschke s z‖ = ∏ w ∈ s, pseudoHyp z w

theorem norm_finBlaschke_le_one {s : Finset ℂ} (hs : ∀ w ∈ s, 0 < w.im) {z : ℂ}
    (hz : 0 ≤ z.im) : ‖finBlaschke s z‖ ≤ 1

theorem finBlaschke_eq_zero_iff {s : Finset ℂ} (hs : ∀ w ∈ s, 0 < w.im) {z : ℂ}
    (hz : 0 ≤ z.im) : finBlaschke s z = 0 ↔ z ∈ s

/-- **Division by a finite Blaschke product.**  If `f` is holomorphic and bounded by `M` in `ℂ⁺`
and vanishes on the finite set `s ⊆ ℂ⁺`, then `|f(z)| ≤ M |B_s(z)|` in `ℂ⁺`. -/
theorem norm_le_mul_norm_finBlaschke {f : ℂ → ℂ} {M : ℝ} {s : Finset ℂ}
    (hs : ∀ w ∈ s, 0 < w.im) (hf : DifferentiableOn ℂ f {z | 0 < z.im})
    (hM : ∀ z : ℂ, 0 < z.im → ‖f z‖ ≤ M) (h0 : ∀ w ∈ s, f w = 0) {z : ℂ} (hz : 0 < z.im) :
    ‖f z‖ ≤ M * ‖finBlaschke s z‖
```

### 2.3 `Products/BlaschkeCarleson.lean` (imports `OrtegaCerdaSeip.Products.Blaschke`, `OrtegaCerdaSeip.Products.Canonical`)

```lean
/-- Pseudo-hyperbolic separation: `ρ(w, w') ≥ δ` for distinct points of `Λ` in the same open
half-plane.  (Points in opposite half-planes have `ρ ≥ 1` anyway, except for the Lean junk value
`ρ(w, w̄) = 0`, which is why they are excluded.) -/
def IsHypSeparated (Λ : Set ℂ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ w ∈ Λ, ∀ w' ∈ Λ, w ≠ w' → 0 < w.im * w'.im → δ ≤ pseudoHyp w w'

theorem IsHypSeparated.mono {Λ Λ' : Set ℂ} (h : IsHypSeparated Λ) (hΛ' : Λ' ⊆ Λ) :
    IsHypSeparated Λ'

/-- `σ`-separation (with `σ(z, w) = |z − w|/(1 + |z − w̄|)`, p. 401) implies pseudo-hyperbolic
separation: `σ(z, w) ≥ δ` gives `|z − w| ≥ δ(1 + |z − w̄|) ≥ δ |z − w̄|`. -/
theorem IsSeparated.isHypSeparated {Λ : Set ℂ} (h : IsSeparated Λ) : IsHypSeparated Λ

/-- Separation implies pseudo-hyperbolic separation in a horizontal strip.  Now a trivial corollary of
`IsSeparated.isHypSeparated` (`hA` is unused); prove it as `hsep.isHypSeparated`. -/
theorem isHypSeparated_of_isSeparated_of_abs_im_le {Λ : Set ℂ} (hsep : IsSeparated Λ) :
    IsHypSeparated Λ

theorem isSeparated_image_conj {Λ : Set ℂ} (h : IsSeparated Λ) : IsSeparated (conj '' Λ)

theorem isTwoSidedCarlesonSeq_image_conj {Λ : Set ℂ} (h : IsTwoSidedCarlesonSeq Λ) :
    IsTwoSidedCarlesonSeq (conj '' Λ)

theorem isBlaschkeSeq_image_conj {Λ : Set ℂ} (h : IsBlaschkeSeq Λ) :
    IsBlaschkeSeq (conj '' Λ)

theorem isHypSeparated_image_conj {Λ : Set ℂ} (h : IsHypSeparated Λ) :
    IsHypSeparated (conj '' Λ)

theorem isTwoSidedCarlesonSeq_mono {Λ Λ' : Set ℂ} (h : IsTwoSidedCarlesonSeq Λ) (hΛ' : Λ' ⊆ Λ) :
    IsTwoSidedCarlesonSeq Λ'

/-- **Poisson bound for Carleson sequences.**  If `∑_{w ∈ Λ ∩ D(x,r)} |Im w| ≤ C r` for all discs
centred on `ℝ`, then `∑_{w ∈ Λ} Im z · Im w / |z − w̄|² ≤ 5C` for every `z ∈ ℂ⁺`. -/
theorem sum_poisson_le_of_carleson {Λ : Set ℂ} (hup : ∀ w ∈ Λ, 0 < w.im) {C : ℝ≥0}
    (hC : ∀ x : ℝ, ∀ r : ℝ, 0 < r →
      (∑' w : ↥(Λ ∩ ball (x : ℂ) r), ENNReal.ofReal |(w : ℂ).im|) ≤ C * ENNReal.ofReal r)
    {z : ℂ} (hz : 0 < z.im) :
    ∑' w : Λ, ENNReal.ofReal (z.im * (w : ℂ).im / ‖z - conj (w : ℂ)‖ ^ 2) ≤ 5 * C

/-- Separation and the two-sided Carleson condition give the convergence condition of
`blaschkeProd` (for `Λ ∩ ℝ = ∅`). -/
theorem isBlaschkeSeq_of_carleson {Λ : Set ℂ} (hsep : IsSeparated Λ)
    (hC : IsTwoSidedCarlesonSeq Λ) (hreal : ∀ w ∈ Λ, w.im ≠ 0) : IsBlaschkeSeq Λ

/-- Separation and the two-sided Carleson condition make `F_A = ∏_{λ ∈ Λ} (1 − z/λ) e^{z Re(1/λ)}`
(p. 407) a convergent genus-one product: `∑ |λ|⁻² < ∞` and `∑ |Re(1/λ) − 1/λ| = ∑ |Im λ|/|λ|² < ∞`.
-/
theorem isGenusOneData_re_inv_of_carleson {Λ : Set ℂ} (hsep : IsSeparated Λ)
    (hC : IsTwoSidedCarlesonSeq Λ) (h0 : (0 : ℂ) ∉ Λ) :
    IsGenusOneData Λ (fun w ↦ ((w⁻¹).re : ℂ))

/-- **`|B|` is bounded below away from its zeros.**  For `Λ ⊆ ℂ⁺` Carleson and `δ > 0` there is
`c > 0` with `|B(z)| ≥ c` whenever `ρ(z, w) ≥ δ` for all `w ∈ Λ`. -/
theorem exists_norm_blaschkeProd_ge {Λ : Set ℂ} (hup : ∀ w ∈ Λ, 0 < w.im) (hB : IsBlaschkeSeq Λ)
    (hC : IsTwoSidedCarlesonSeq Λ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ c : ℝ, 0 < c ∧ ∀ z : ℂ, 0 < z.im → (∀ w ∈ Λ, δ ≤ pseudoHyp z w) →
      c ≤ ‖blaschkeProd Λ z‖

/-- **Uniform separation** (Carleson): `∏_{μ ∈ Λ, μ ≠ w} ρ(w, μ) ≥ δ` for all `w ∈ Λ`. -/
theorem exists_uniformSep {Λ : Set ℂ} (hup : ∀ w ∈ Λ, 0 < w.im) (hB : IsBlaschkeSeq Λ)
    (hC : IsTwoSidedCarlesonSeq Λ) (hhyp : IsHypSeparated Λ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ w ∈ Λ, δ ≤ ‖blaschkeProd (Λ \ {w}) w‖

/-- `2 Im w |B'(w)| ≥ δ` on `Λ`. -/
theorem exists_two_mul_im_mul_norm_deriv_ge {Λ : Set ℂ} (hup : ∀ w ∈ Λ, 0 < w.im)
    (hB : IsBlaschkeSeq Λ) (hC : IsTwoSidedCarlesonSeq Λ) (hhyp : IsHypSeparated Λ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ w ∈ Λ, δ ≤ 2 * w.im * ‖deriv (blaschkeProd Λ) w‖

/-- `|B(z)| ≥ c · inf_{w ∈ Λ} ρ(z, w)` in `ℂ⁺` (the infimum is `0` for empty `Λ`). -/
theorem exists_norm_blaschkeProd_ge_mul_iInf {Λ : Set ℂ} (hup : ∀ w ∈ Λ, 0 < w.im)
    (hB : IsBlaschkeSeq Λ) (hC : IsTwoSidedCarlesonSeq Λ) (hhyp : IsHypSeparated Λ) :
    ∃ c : ℝ, 0 < c ∧ ∀ z : ℂ, 0 < z.im → c * (⨅ w : Λ, pseudoHyp z w) ≤ ‖blaschkeProd Λ z‖
```


---

## 3. Notes for NOTEBOOK

| # | Page | Type | Item |
|---|---|---|---|
| P-1 | p. 401 (Thm 1), p. 403, p. 408 | **retracted** | *Retracted by the project lead: the paper's `σ` already is `σ̃(z,ζ) = |z−ζ|/(1+|z−ζ̄|)` (400-dpi render of p. 401); the original reading was wrong. `Defs.sigmaDist` is fixed, and `IsSeparated.isHypSeparated` gives the hyperbolic separation needed on p. 408. The counterexample below remains a useful remark: with Euclidean separation the theorem would be false.* ~~Theorem 1 is false as stated; the sufficiency proof breaks at "`B^±` are interpolating Blaschke products".** The paper's separation is Euclidean (`σ(z,ζ) = |z−ζ|/(1+|z−ζ|)`). Separation + two-sided Carleson does **not** imply that `Λ ∩ ℂ^±` is pseudo-hyperbolically separated, contrary to p. 403 ("This statement is equivalent to the separation and two-sided Carleson condition"). Counterexample: `Λ = {i·4^k, 1 + i·4^k : k ≥ 1}`. It is separated (`σ ≥ 1/2`), two-sided Carleson (`Σ_{Λ∩D(x,r)} |Im λ| ≤ Σ_{4^k<r} 2·4^k ≤ (8/3)r`), and `D⁺(Λ) = 0` (finitely many points in each strip). It is **not** interpolating for any `𝓑_τ`: take `a(i4^k) = e^{τ4^k}`, `a(1 + i4^k) = 0` (admissible, `sup |a|e^{−τ|Im|} = 1`); an interpolating `f ∈ 𝓑_τ` gives `g = f e^{iτz}` with `|g| ≤ ‖f‖_∞` on `ℂ⁺` (Phragmén–Lindelöf, p. 401), `g(i4^k) = 1`, `g(1 + i4^k) = 0`, and Schwarz–Pick yields `1 ≤ 2‖f‖_∞ ρ(i4^k, 1 + i4^k) = 2‖f‖_∞/√(1 + 4·16^k) → 0`. **Consequence for the project:** `theorem1` and `theorem1_sufficiency` in `comparator/statements.lean` are false. **Suggested fix:** replace `σ` by `σ̃(z, ζ) = |z − ζ|/(1 + |z − ζ̄|)` in the definition of separation (equivalently: Euclidean separation and `IsHypSeparated`). `σ̃ ≥ δ` gives both Euclidean and pseudo-hyperbolic separation (`|z − ζ̄| ≤ |z − ζ| + 2|Im ζ|`, and `|z − ζ̄| ≤ |z − ζ|` across `ℝ`), and conversely Euclidean `δ₀` + hyperbolic `δ₁` give `σ̃ ≥ min(δ₀, δ₁)/2`. With `σ̃` the necessity proof of p. 403 works (`Λ ∩ ℂ⁺` is interpolating for `H^∞(ℂ⁺)` by the same argument with `a = 0`, hence pseudo-hyperbolically separated by Schwarz–Pick), and the sufficiency proof gets uniform separation of `Λ ∩ ℂ^±` from Lemma 1.24. To be confirmed by the project lead before changing `Defs.lean`. |
| P-2 | p. 407 | G | "The Carleson condition implies `Σ|Im λ_k/λ_k²| < ∞`": true for separated `Λ ∌ 0` (dyadic shells + finitely many points near `0`), not from Carleson alone (`λ_n = 2^{−n}i` satisfies Carleson with `Σ Im λ/|λ|² = ∞`). The genus-one product `F_A` also needs `Σ|λ|^{−2} < ∞`, which uses separation in the strip `|Im λ| < 1` (Lemma 1.22). `λ = 0` must be excluded (vertical shift). |
| P-3 | p. 408, `F̃` | C | **Refutes the first half of README §4's item on `F̃`.** The printed product `∏_k (1 − z/(γ_k + iδ_k))/(1 − z/γ_k)` converges absolutely and locally uniformly off `Γ`: each factor is `1 + iδ_k z/((γ_k + iδ_k)(γ_k − z)) = 1 + O(|z|/γ_k²)`, and `Σ γ_k^{−2} < ∞`. No convergence factors are needed for the *quotient* (they would be needed for numerator and denominator separately). Moreover `log|F̃/F| = Σ_k [log|γ̃_k − z| − log|γ_k − z|] − ½Σ_k log(1 + δ_k²/γ_k²)`, and `log|γ̃_k − z| − log|γ_k − z| = −δ_k Im z/|γ_k − z|² + O(δ_k²/|γ_k − z|²)`, whose sum is `O(1)` uniformly away from `Γ ∪ Γ̃` (`Σ_k |y|/((γ_k − x)² + y²) ≲ 1` for a separated real sequence). So no compensating exponential is needed either. The second half of that README item (`σ(z, Γ)` in `|H_A| ≃ …` should be the distance to the zero set `Λ ∪ Γ̃` of `H_A`) is plausible and left to M13. |
| P-4 | p. 411 | D | Normalisation of Blaschke factors: we use the paper's `b_w(0) = 1` (`w̄/w`), which needs `Σ |Im w|/|w|² < ∞` rather than the Blaschke condition `Σ|Im w|/(1 + |w|²) < ∞`; equivalent for sequences not accumulating at `0`, in particular for separated ones. |
| P-5 | p. 407 | C | README §4 item "`h` is not bounded on `ℝ` for `F_A` as printed": consistent with a one-point computation. For `Λ = {λ}` ⊆ `ℂ⁺`, `Φ − U_{w_A} = κ Re z + const` in `ℂ⁺` with `κ = Re(1/λ) − ∫ (1 − χ_{[−1,1]}(t)) P_λ(t) dt/t = PV∫_{−1}^{1} P_λ(t) dt/t`, which is `> 0` for `λ = 1 + i` (`P_λ(t) > P_λ(−t)` for `t > 0`). The fix (change of convergence factors) is `canonicalProd_congr_factor`. Full verification belongs to M12. |
| P-6 | p. 406 | C | The Weierstrass product of Lemma 3 is never written down; M07 L3-3. |

---

## 4. Implementation notes

**Mathlib API.** See the header. Mathlib (v4.35) has `HasProdLocallyUniformlyOn`, `Summable.hasProdUniformlyOn_one_add`, `multipliable_one_add_of_summable` and their use for the eta function, but **no** Weierstrass products, no Blaschke products in a half-plane, and no Carleson measures. The disc-normalised `canonicalFactor` of `Analysis/Complex/CanonicalDecomposition.lean` is unrelated (finite, disc).

**Index types.** All products are over subtypes `↥Z` (`Z : Set ℂ`); reindexing to `ℤ` (M07) uses `Equiv.ofInjective`. `tprod` uses the unconditional summation filter (default), so absolute convergence is the right notion.

**Estimated size.**

| Lemma(s) | Lines |
|---|---|
| 1.1–1.2 (data, factor estimate) | 120 |
| 1.3–1.6 (convergence, holomorphy, zeros, log) | 250 |
| 1.7–1.9 (algebra, conj) | 150 |
| 1.10–1.11 (`canonicalLog`) | 200 |
| 1.12 (`ρ`: identities, triangle inequality) | 250 |
| 1.13–1.17 (Blaschke factors and products, reflection) | 350 |
| 1.18–1.19 (finite products, division lemma) | 200 |
| 1.20–1.22 (Poisson bound, Blaschke condition, `F_A`) | 300 |
| 1.23–1.26 (lower bounds, uniform separation) | 200 |
| **Total** | **≈ 2000** |

**Risks.**
1. **P-1: resolved (retracted).** Lemmas 1.24–1.25 carry the extra hypothesis `IsHypSeparated`. With the paper's `σ(z, ζ) = |z − ζ|/(1 + |z − ζ̄|)`, the sufficiency modules discharge it from `IsSeparated` by `IsSeparated.isHypSeparated` (same `δ`, Lemma 1.26) and `IsHypSeparated.mono` to `Λ ∩ ℂ^±`. No revision of `theorem1`, `theorem1_sufficiency` or `IsSeparated` is needed.
2. The triangle inequality for `ρ` (Lemma 1.12(4)) is elementary but computational; it is used only in Lemma 1.25. If too costly, Lemma 1.25 can be replaced by the weaker `|B(z)| ≥ c ρ(z, w*)` for `w*` a point of `Λ` with `ρ(z, w*) < δ_h/3`, given separately that all other `ρ(z, w) ≥ δ_h/3` — but M13 will need the triangle inequality anyway.
3. ENNReal bookkeeping in Lemma 1.20 (partition of `Λ` into dyadic annuli; `ENNReal.tsum` over `↥(Λ ∩ ball)` versus `↥Λ`).
4. Lemma 1.22's counting in a strip needs a packing argument (disjoint discs), not yet in the project (M03 should provide "counting for separated sequences").

## Implementation notes (canonical products)

**Status (2026-11-02):** `Products/Canonical.lean` is complete: 0 `sorry`, all 22 frozen statements proved unchanged, axioms `propext`, `Classical.choice`, `Quot.sound` only; 489 lines (≈ 330 of proof, against the 470 estimated for §1.1–§1.4).

**Helper declarations** (all in `Canonical.lean`): `IsGenusOneData.ne_zero`, `genusOneFactor_eq_zero_iff`, `differentiable_genusOneFactor`, `norm_genusOneFactor_sub_one_le`, `norm_log_one_sub_add_le`, `summable_subtype_union`, `genusOneBound`, `IsGenusOneData.summable_genusOneBound`, `.eventually_small`, `.eventually_norm_sub_one_le`, `.eventually_norm_log_le`, `.summable_norm_sub_one`, `.summable_log`, `exp_canonicalLog_of_notMem`, `conjEquivOfSymm` (+ `_apply`), `tendstoLocallyUniformlyOn_canonicalLog`.

**Deviations from §1.**
- *Lemma 1.2.* Proved in the pointwise form `|f − 1| ≤ 9|w|² + 2|e|` for `w = z/a`, `e = z(c_a − a⁻¹)`, `|w| ≤ 1`, `|e| ≤ 1` (`|e^e| ≤ e < 3`), instead of the factor `e^{R|d|}`. On `closedBall 0 R` this gives the majorant `genusOneBound Z c R a = 9R²|a|⁻² + 2R|c_a − a⁻¹|` for all but finitely many `a` (both smallness conditions hold cofinitely since the two series converge). Everything (local uniform convergence, multipliability, nonvanishing off `Z`) is fed by `∀ᶠ a in cofinite` bounds; no `sup_a |d_a|` is needed.
- *Lemma 1.6.* `hasSum_log_norm_canonicalProd` goes through the logarithm: `exp_canonicalLog_of_notMem` (`exp(canonicalLog) = P` for every `z ∉ Z`, no slit-plane hypothesis, from `HasSum.cexp` and `Complex.exp_log`), then real parts (`Complex.hasSum_re`, `Complex.log_re`, `Complex.norm_exp`). No `Real.rexp_tsum_eq_tprod`.
- *Lemma 1.11(2).* `differentiableOn_tsum_of_summable_norm` needs a bound for *every* term; instead the partial sums of `canonicalLog` converge locally uniformly on all of `ℂ` (`tendstoUniformlyOn_tsum_of_cofinite_eventually`, which accepts cofinite bounds), and `TendstoLocallyUniformlyOn.differentiableOn` on `Ω` uses the slit-plane hypothesis only for holomorphy of the finite partial sums (`DifferentiableAt.clog`).
- *Lemma 1.5.* `canonicalProd_eq_mul` uses `Multipliable.tprod_union_disjoint` for `Z = {a} ∪ (Z ∖ {a})`, not `tprod_eq_mul_tprod_ite`.
- `canonicalLog_conj` does not use its hypothesis `h` (`Complex.conj_tsum` holds unconditionally); at first silenced with `have _ := h` (I-02), deleted in the lint pass of 2026-11-04 (and with it the then unused `hw` of `multL_conj` and `multV_conj`, M07).

## Implementation notes (Blaschke products)

**Status (2026-11-02):** `Products/Blaschke.lean` and `Products/BlaschkeCarleson.lean` are sorry-free and axiom-clean (`propext`, `Classical.choice`, `Quot.sound`); no frozen statement changed. Helper file `Products/BlaschkeAux.lean` (Carleson tools on top of M03). Size: `Blaschke.lean` 767 lines, `BlaschkeCarleson.lean` 320, `BlaschkeAux.lean` 144 (≈ 1230 in total, against the 1000 estimated for §1.5–§1.9).

**Deviations from §1.5–§1.9.**
1. **Triangle inequality (Lemma 1.12(4)).** Proved directly in `ℂ⁺`: with `α = (z − w)/(z − w̄)`, `γ = (v − w)/(v − w̄)` one has `|α| = ρ(z, w)`, `|γ| = ρ(w, v)` and `|α − γ|/|1 − γ̄α| = ρ(z, v)` (two `field_simp` identities). The disc inequality `|α − γ| ≤ (|α| + |γ|)|1 − γ̄α|` (`norm_sub_le_mul_norm_one_sub`) follows from `D − N = (1 − |α|²)(1 − |γ|²)` with `N = |α − γ|²`, `D = |1 − γ̄α|²`, and `(a + b)²D − N = (D − N)((a + b)² − N) + N((1 + ab)² − 1) ≥ 0`.
2. **Division lemma (Lemma 1.19).** No maximum principle on rectangles. Instead: (a) the Schwarz lemma in `ℂ⁺` (`norm_le_mul_pseudoHyp_of_eq_zero`: `|f(z)| ≤ M ρ(z, w)` if `f(w) = 0`), by composing `f` with the Möbius map `moebiusUpper w ζ = (w − w̄ζ)/(1 − ζ)` from the disc onto `ℂ⁺` and applying Mathlib's `Complex.dist_le_div_mul_dist_of_mapsTo_ball`; (b) division by one factor (`exists_eq_blaschkeFactor_mul`): `g = (w/w̄)(z − w̄)·dslope f w z` is holomorphic on `ℂ⁺` (`Complex.differentiableOn_dslope`), `f = b_w g`, and `|g| ≤ M` by (a) off `w` and by continuity at `w`; (c) induction on the `Finset` (`Finset.induction_on`, generalising `f`).
3. **Locally uniform convergence (Lemma 1.14).** One uniform bound `|1 − b_w(z)| ≤ 2R(R + η)/η · Im w/|w|²` for `Im z ≥ η`, `|z| ≤ R` (`norm_one_sub_blaschkeFactor_le`, from `|z − w̄|(R + η) ≥ η|w|`), then `Summable.hasProdUniformlyOn_one_add` on each compact set and `hasProdLocallyUniformlyOn_of_forall_compact`.
4. **Poisson bound (Lemma 1.20).** No dyadic annuli. `BlaschkeAux.lean` proves the full-scale version of M03's layer-cake bound (`IsCarlesonWith.lintegral_poisson_le_two`: `∫ t/(|w − s|² + t²) dν ≤ 2K` for all `t > 0` when `ν(D(x, r)) ≤ Kr` for all `r > 0`), applies it to `ν = Σ |Im λ| δ_λ` (`tsum_abs_im_mul_poisson_le`), and uses `|z − w̄|² ≥ |w − Re z|² + (Im z)²` for `Im w > 0`. This gives `2C`; the frozen statement keeps `5C`.
5. **Blaschke condition and `F_A` (Lemmas 1.21–1.22).** No dyadic shells and no separate strip counting: M03's `isCarlesonLarge_diracSum` (weights `1 + |Im λ|`) and M03's Poisson bound at `i` give `Σ_λ (1 + |Im λ|)/(|λ|² + 1) < ∞` (`summable_one_add_abs_im_div`). Since `Λ ∩ D(0, 1)` is finite (separation), each of `|Im λ|/|λ|²`, `|λ|⁻²`, `|Re(1/λ) − 1/λ| = |Im λ|/|λ|²` is bounded by `2(1 + |Im λ|)/(|λ|² + 1)` off a finite set (`summable_of_norm_le_of_one_le_norm`).
6. **Lower bounds (Lemmas 1.23–1.25).** One helper with an explicit constant, `norm_blaschkeProd_ge_of_carleson`: `|B(z)| ≥ exp(−10C/δ²)` if `ρ(z, ·) ≥ δ` on `Λ` and `Λ` is Carleson with constant `C`. Since the constant only depends on `C` and `δ`, it applies uniformly to all `Λ ∖ {w}` (`carleson_mono`), which is what `exists_uniformSep` needs.
7. **Order of declarations.** `multipliable_blaschkeFactor` now follows `hasProdLocallyUniformlyOn_blaschkeProd`, and `norm_blaschkeProd_le_pseudoHyp` follows `blaschkeProd_eq_mul` (statements unchanged).
8. **Unused hypotheses in frozen statements.** `hne` in `one_le_pseudoHyp` (implied by `hne'`), `hB` in `norm_blaschkeProd_ofReal` and `hA` in `isHypSeparated_of_isSeparated_of_abs_im_le` are not used; the linter was at first silenced with `have _ := h` (NOTEBOOK I-02); the lint pass of 2026-11-04 deleted them. `pseudoHyp_ge_of_norm_sub_ge` is proved (short), though superseded by `IsSeparated.isHypSeparated`.

**Helper declarations** (namespace `OCS`). `Blaschke.lean`: `sq_norm_sub_conj_sub_sq_norm_sub`, `sub_conj_ne_zero_of_im_pos(')`, `one_sub_pseudoHyp_sq_aux`, `norm_sub_le_mul_norm_one_sub`, `differentiableAt_blaschkeFactor`, `ne_conj_of_im_pos`, `ne_zero_of_im_pos`, `isOpen_upperHalf`, `norm_one_sub_blaschkeFactor_le`, `tprod_conj`, `image_conj_image_conj`, `IsBlaschkeSeq.image_conj`, `summable_norm_blaschkeFactor_sub_one`, `pseudoHyp_le_one`, `moebiusUpper` (+ `im_moebiusUpper`, `moebiusUpper_pos`, `moebiusUpper_inv`), `norm_le_mul_pseudoHyp_of_eq_zero`, `exists_eq_blaschkeFactor_mul`. `BlaschkeAux.lean`: `lintegral_diracSum`, `IsCarlesonWith.lintegral_poisson_le_two`, `tsum_abs_im_mul_poisson_le`, `summable_one_add_abs_im_div`, `div_sq_le_two_mul_div`, `IsSeparated.finite_inter_ball`, `summable_of_norm_le_of_one_le_norm`. `BlaschkeCarleson.lean`: `pseudoHyp_conj_conj`, `norm_ofReal_re_sub`, `carleson_mono`, `norm_blaschkeProd_ge_of_carleson`.
