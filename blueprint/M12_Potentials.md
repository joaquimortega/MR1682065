# M12 — Potentials: Poisson identities, `U_1 = π|Im z|`, and `Φ + U_m`

**Lean file:** `OrtegaCerdaSeip/Sufficiency/Potentials.lean`.

**Paper:** §3, pp. 407–408, from "For a given `A > 0`, set `δ_A(x) = …`" to "… and `h` is bounded on the real axis".

**Depends on:**
- M00 (`Defs.lean`): `multU`, `IsSeparated`, `IsTwoSidedCarlesonSeq`.
- M03 (`Carleson/*.lean`): `diracSum`, `diracSum_apply`, `isTwoSidedCarlesonSeq_iff`, `IsCarlesonWith.isCarlesonLarge`, `IsCarlesonLarge.lintegral_abs_im_ge_le`, `IsCarlesonLarge.lintegral_tail_le`, `IsSeparated.exists_pos_le_norm_sub`, `IsSeparated.countable`, `encard_inter_rect_le`, `encard_inter_ball_le`.
- M06 (`Products/*.lean`): `IsGenusOneData`, `IsGenusOneData.of_summable_sub`, `IsGenusOneData.mono`, `IsGenusOneData.finite_inter_ball`, `canonicalProd`, `hasSum_log_norm_canonicalProd`, `hasDerivAt_canonicalProd_of_mem`, `deriv_canonicalProd_ne_zero`, `isGenusOneData_re_inv_of_carleson`, `pseudoHyp`.
- M07 (`Lemma3/Potential.lean`): `multUIntegrand`, `multU_eq`, `integrable_multUIntegrand` (with `m ≡ 1`, `IsMultWeight (fun _ ↦ 1) 1 1`).
- Mathlib:
  - integrals on `ℝ`: `integral_univ_inv_one_add_sq`, `integrable_inv_one_add_sq`, `MeasureTheory.integral_comp_mul_left`, `MeasureTheory.integral_sub_right_eq_self`, `MeasureTheory.integral_of_hasDerivAt_of_tendsto`, `intervalIntegral.integral_eq_sub_of_hasDerivAt`, `Real.tendsto_arctan_atTop`, `Real.tendsto_arctan_atBot`, `MeromorphicOn.intervalIntegrable_log_norm` (log singularities);
  - exchange of sums and integrals: `MeasureTheory.integral_tsum`, `MeasureTheory.lintegral_tsum`, `MeasureTheory.integral_integral_swap`, `MeasureTheory.lintegral_lintegral_swap`, `MeasureTheory.tendsto_integral_of_dominated_convergence`;
  - complex logarithm (route (i) of Lemma 1.2): `Complex.hasDerivAt_log`, `Complex.arg_of_re_neg_of_im_nonneg`, `Complex.arg_of_re_neg_of_im_neg`, `Complex.norm_log_one_add_sub_self_le`;
  - sums: `HasSum.sub`, `HasSum.add`, `hasSum_le`, `tsum_nonneg`, `Summable.tsum_subtype_add_tsum_subtype_compl`, `hasSum_subtype_iff_indicator`, `ENNReal.summable_toReal`;
  - elementary: `Real.log_div`, `Real.log_le_log`, `Real.log_le_sub_one_of_pos`, `Real.add_pow_le_pow_mul_pow_of_sq_le_sq` (not needed), `Complex.norm_def`, `Complex.sq_norm`.

**Used by:** M13 (all of §1.6–§1.8: `suffWeight`, `suffConv`, `isGenusOneData_suffConv`, `log_norm_canonicalProd_le_suffPhi`, `log_norm_deriv_canonicalProd`, `suffPsi_le`, `suffPsi_ge`, `exists_tsum_poissonKer_liftHeight_le`).

---

## 0. The paper

**p. 407.** "We make now a first step towards solving the interpolation problem by using the multiplier lemma to construct a function vanishing on the sequence `Λ = {λ_k = ξ_k + iη_k}` and enjoying appropriate estimates. For a given `A > 0`, set
`δ_A(x) = (1/π) Σ_{|η_k| ≥ A} |η_k|/((x − ξ_k)² + η_k²)`.
By the separation of `Λ`, it is clear that `‖δ_A‖_∞ → 0` when `A → ∞`. Set `4ε = τ − πD⁺(Λ)`. We fix `A` big enough such that `‖δ_A‖_∞ < ε/π`.

We may assume for convenience that `η_k ≠ 0` for all `k` because `Λ` may be shifted vertically: `Λ` is interpolating if and only if `Λ + ia` is interpolating, and the density and separation conditions of Theorem 1 are also stable under vertical shifts. The Carleson condition implies `Σ |Im λ_k/λ_k²| < ∞`, and we may therefore define
`F_Λ(z) = ∏_{λ_k ∈ Λ} (1 − z/λ_k) e^{z Re(1/λ_k)}`.
We denote by `B^±` the two Blaschke products of the sequences `Λ ∩ ℂ_0^±` in the upper and lower half-planes `ℂ_0^±`. Put
`w_A(x) = (1/π) Σ_{|η_k| < A} |η_k|/((x − ξ_k)² + η_k²)`,
and observe that `2π(w_A(x) + δ_A(x)) dx` is the Riesz measure of the subharmonic function `Φ(z)` defined as `log|F_Λ/B^±|` in the respective half-planes `ℂ_0^±`. Set
`w_{A,R}(x) = (1/R) ∫_{−R}^{R} w_A(x + t) dt`,  `δ_{A,R}(x) = (1/R) ∫_{−R}^{R} δ_A(x + t) dt`"

**p. 408.** "for `R > 0`, and `4ε = τ − πD⁺(Λ)`, and recall that `ε > 0` by assumption. By the definition of `D⁺(Λ)`, it is clear that for each `A > 0` we can find an `R > 0` so that `w_{A,R}(x) ≤ (τ − 3ε)/π` for all `x`, and moreover `δ_{A,R}(x) ≤ ε/π` because of our choice of `A`. Now put `m = τ − ε − πw_A − πδ_A`, `m_R = τ − ε − πw_{A,R} − πδ_{A,R}`, and
`U_{m_R}(z) = ∫_{−∞}^{∞} [log|1 − z/t| + (1 − χ_{[−1,1]}(t)) Re z/t] m_R(t) dt`,
and analogously `U_m(z) = ∫_{−∞}^{∞} [log|1 − z/t| + (1 − χ_{[−1,1]}(t)) Re z/t] m(t) dt`. Then
`|Φ(z) + U_{m_R}(z) − (τ − ε)|Im z|| ≲ 1`.
Indeed, observe first that `|U_m − U_{m_R}| ≲ 1`, due to the relation between `w_A + δ_A` and `w_{A,R} + δ_{A,R}`. Moreover, `h(z) = Φ(z) + U_m(z) − (τ − ε)|Im z| = constant`, because `h` is a harmonic function such that `h(z) ≲ |z|^{1+ε}` for all `ε > 0`, `h(z) = h(z̄)`, and `h` is bounded on the real axis."

(The subscript of `F_Λ` prints like an `A`; it is the sequence `Λ`, while `w_A`, `δ_A` refer to the height `A`. The rest of p. 408 — Lemma 3, (5), `F̃`, `H_Λ` — is quoted in M13 §0.)

---

## 1. Detailed proof

**Notation.** `z = x + iy`; `λ = ξ + iη ∈ Λ`, `s = |η|`; `P_s(u) = s/(π(u² + s²))` and `poissonKer s ξ t = P_s(t − ξ)`; `k(z, t) = log|1 − z/t| + (1 − χ_{[−1,1]}(t)) Re(z/t)` (the kernel of `multU`), so `multU m 0 z = ∫ k(z,t) m(t) dt` (`multU_eq`); `χ = χ_{[−1,1]}`; `‖a + ib‖ = √(a² + b²)` for real `a, b`. For a weight `q` we write `U_q = multU q 0`.

**Design.** The paper argues with Riesz measures and a Liouville-type theorem. We replace this by *exact per-point identities*: each point `λ` contributes to `Φ` the function `log|x − ξ + i(|y| + s)| − log|λ| + x c_λ` and to `U_{P_s(·−ξ)}` the same expression at a different height (Poisson identity). Choosing the convergence factors `c_λ` equal to the coefficient of `x` in the potential (NOTEBOOK N-04) makes all linear terms cancel termwise. For the smoothing of `w_A` we use the Poisson kernel instead of the box average (§3, D1): lifting `λ` to height `|η| + R` is exactly the convolution `P_s * P_R = P_{s+R}` (Lemma 1.2), and the resulting one-point terms `T_λ` have a sign, which gives the upper bound for free.

### 1.1 The Poisson kernel

**Lemma 1.1** (`poissonKer_nonneg`, `poissonKer_le`, `integrable_poissonKer`, `integral_poissonKer`). For `s > 0`: `0 ≤ P_s(t − ξ) ≤ 1/(πs)`, `P_s(· − ξ) ∈ L¹(ℝ)` and `∫ P_s(t − ξ) dt = 1`.

*Proof.* `P_s(t − ξ) = (πs)⁻¹ (1 + ((t − ξ)/s)²)⁻¹`. Translate (`integral_sub_right_eq_self`), scale (`integral_comp_mul_left`) and use `integral_univ_inv_one_add_sq` (`= π`). Integrability likewise from `integrable_inv_one_add_sq`. ∎

### 1.2 The semigroup law

**Lemma 1.2** (`integral_poissonKer_mul_poissonKer`). For `b, s > 0`, `a, ξ ∈ ℝ`: `∫ P_b(t − a) P_s(t − ξ) dt = P_{b+s}(a − ξ)`.

*Proof (route (i), complex partial fractions).* For non-real `α ≠ β` let `σ(α) = sign Im α`.

*Claim:* `J(α, β) := ∫_ℝ dt/((t − α)(t − β)) = iπ(σ(α) − σ(β))/(α − β)`. The integrand is `O(1/(1 + t²))`. On `ℝ`, `t − α` and `t − β` never meet `(−∞, 0]`, so `Φ(t) = (Log(t − α) − Log(t − β))/(α − β)` (principal `Log`) has `Φ'(t) = 1/((t − α)(t − β))` (`Complex.hasDerivAt_log`). As `t → +∞`, `Log(t − α) − Log(t − β) = log(|t − α|/|t − β|) + i(arg(t − α) − arg(t − β)) → 0`. As `t → −∞`, `arg(t − α) = arctan(Im(t − α)/Re(t − α)) − πσ(α)` for `Re(t − α) < 0` (`Complex.arg_of_re_neg_of_im_nonneg`, `Complex.arg_of_re_neg_of_im_neg`), which tends to `−πσ(α)`; so `Φ(t) → iπ(σ(β) − σ(α))/(α − β)`. `integral_of_hasDerivAt_of_tendsto` gives the claim.

Now `P_s(u) = (1/(2πi))(1/(u − is) − 1/(u + is))`. With `α₁ = a + ib`, `β₁ = a − ib`, `α₂ = ξ + is`, `β₂ = ξ − is`,
`P_b(t − a)P_s(t − ξ) = −(1/(4π²)) [1/((t−α₁)(t−α₂)) − 1/((t−α₁)(t−β₂)) − 1/((t−β₁)(t−α₂)) + 1/((t−β₁)(t−β₂))]`.
By the claim the first and last integrals vanish, `J(α₁, β₂) = 2πi/(α₁ − β₂)` and `J(β₁, α₂) = −2πi/(β₁ − α₂)`. Hence, with `u = a − ξ`, `B = b + s`:
`∫ = (i/(2π)) [1/(u + iB) + 1/(−u + iB)] = (i/(2π)) · (−2iB)/(u² + B²) = B/(π(u² + B²)) = P_B(u)`. ∎

*Route (ii), real.* Partial fractions `1/(((t−a)² + b²)(t² + s²)) = (At + B')/(t² + s²) + (C(t − a) + D)/((t − a)² + b²)` with `A + C = 0`; the logarithmic primitives cancel at `±∞` and the arctangents give `π(B'/s + D/b)`; solving for `B', D` (`field_simp`, `ring`) gives the same result. Either route is ≈ 120 lines.

### 1.3 The Poisson identity

**Lemma 1.3** (`integrable_log_norm_sub_mul_poissonKer`). For `s > 0`, `ξ ∈ ℝ`, `z ∈ ℂ`, `t ↦ log|z − t| · P_s(t − ξ)` is integrable.

*Proof.* On `[x − 1, x + 1]`, `|log|z − t|| ≤ |log|t − x|| + log(2 + |y|)` (for `|z − t| ≤ 1`, `log|z − t| ≥ log|t − x|`; otherwise `0 ≤ log|z − t| ≤ log(1 + |y|)`), integrable (`MeromorphicOn.intervalIntegrable_log_norm`), times `P_s ≤ 1/(πs)`. Elsewhere `|log|z − t|| ≤ log(1 + |z| + |t|)` and `log(1 + |z| + |t|) P_s(t − ξ) = O(log|t|/t²)`. ∎

**Lemma 1.4** (`integral_log_norm_sub_mul_poissonKer`; the Poisson identity). For `s > 0`, every `z ∈ ℂ` (also real `z`):
`∫ log|z − t| P_s(t − ξ) dt = log|x − ξ + i(|y| + s)|`.

*Proof.* Translating `t ↦ t + ξ` and putting `a = x − ξ`, `b = |y|`, it suffices to show `G(b) := ∫ ½ log((t − a)² + b²) P_s(t) dt = ½ log(a² + (b + s)²)` for `b ≥ 0` (note `|z − t|² = (t − x)² + y²` depends on `|y|` only).

*Step 1 (the difference is independent of `b`).* For `0 ≤ c < b` and `t ≠ a`, `½ log((t − a)² + b²) − ½ log((t − a)² + c²) = ∫_c^b β/((t − a)² + β²) dβ = π ∫_c^b P_β(t − a) dβ` (FTC; at `t = a`, `c = 0` the identity fails only on a null set). Multiply by `P_s(t)`, integrate in `t` and swap (Tonelli: nonnegative integrand, `lintegral_lintegral_swap`); Lemma 1.2 gives `G(b) − G(c) = π ∫_c^b P_{β+s}(a) dβ = ∫_c^b (β + s)/(a² + (β + s)²) dβ = ½ log(a² + (b + s)²) − ½ log(a² + (c + s)²)`. (`G(c)` is finite by Lemma 1.3.)

*Step 2 (the limit `b → ∞`).* By Lemma 1.1, `G(b) − log b = ∫ ½ log(1 + (t − a)²/b²) P_s(t) dt`. For `b ≥ 1` the integrand is dominated by `½ log(1 + (t − a)²) P_s(t)`, integrable, and tends to `0` pointwise; so `G(b) − log b → 0` (`tendsto_integral_of_dominated_convergence`). Also `½ log(a² + (b + s)²) − log b → 0`. By Step 1, `G(c) − ½ log(a² + (c + s)²) = lim_{b→∞} (G(b) − ½ log(a² + (b + s)²)) = 0`. ∎

### 1.4 The principal value and the convergence factor

`poissonConv s ξ = c(s, ξ) = ∫ (1 − χ(t)) P_s(t − ξ) dt/t` (absolutely convergent: `|P_s/t| ≤ P_s` on `|t| > 1`).

**Lemma 1.5** (`poissonConv_eq`). For `s > 0`, with `ρ² = ξ² + s²`:
`c(s, ξ) = ξ/ρ² − ∫_0^1 (P_s(t − ξ) − P_s(−t − ξ)) dt/t`.
The last integral is `PV ∫_{−1}^{1} P_s(t − ξ) dt/t`; the integrand is bounded (mean value theorem), so it is an ordinary integral. Equivalently `PV ∫_ℝ P_s(t − ξ) dt/t = ξ/ρ² = Re(1/(ξ + is))`.

*Proof.* For `t ≠ 0`, `P_s(t − ξ)/t = (s/(πρ²)) [g(t) + h(t)]` with `g(t) = 1/t − (t − ξ)/((t − ξ)² + s²)`, `h(t) = ξ/((t − ξ)² + s²)` (check: `(t − ξ)² + s² − t(t − 2ξ) = ρ²`). `g = O(1/t²)` at `±∞` with primitive `log|t| − ½ log((t − ξ)² + s²)` on each half-line (it tends to `0` at `±∞`); `h` has primitive `(ξ/s) arctan((t − ξ)/s)`. For `0 < η ≤ 1`:
`I(η) := ∫_{|t| ≥ η} P_s(t − ξ) dt/t = (s/(πρ²)) [½ log(((η − ξ)² + s²)/((η + ξ)² + s²)) + (ξ/s)(π − arctan((η − ξ)/s) − arctan((η + ξ)/s))]`.
`I(1) = c(s, ξ)` (the endpoints `±1` are null). As `η → 0⁺`, `I(η) → (s/(πρ²))(ξ/s)π = ξ/ρ²`. Finally `I(η) − I(1) = ∫_η^1 (P_s(t − ξ) − P_s(−t − ξ)) dt/t → ∫_0^1 (…)` (bounded integrand). ∎

**Lemma 1.6** (`abs_poissonConv_sub_le`). If `ρ² = ξ² + s² ≥ 4`: `|c(s, ξ) − ξ/ρ²| ≤ 11 s/ρ³`.

*Proof.* `|∂_u P_s(u − ξ)| = 2|u − ξ| s/(π((u − ξ)² + s²)²) ≤ 2s/(π((u − ξ)² + s²)^{3/2})`. For `|u| ≤ 1`, `(u − ξ)² + s² ≥ (|ξ| − 1)² + s² ≥ ρ² − 2ρ + 1 = (ρ − 1)² ≥ ρ²/4` (as `ρ ≥ 2`). So `|P_s(t − ξ) − P_s(−t − ξ)| ≤ 2t · 16 s/(πρ³)` for `t ∈ [0, 1]`, and the integral in Lemma 1.5 is `≤ 32 s/(πρ³) ≤ 11 s/ρ³`. ∎

### 1.5 Potentials

**Lemma 1.7** (`multU_poissonKer`). For `s > 0`:
`U_{P_s(·−ξ)}(z) = log|x − ξ + i(|y| + s)| − log|ξ + is| + x c(s, ξ)`.

*Proof.* For `t ∉ {0, x}`: `|1 − z/t| = |t − z|/|t|` and `Re(z/t) = x/t`, so `multUIntegrand (P) z t = [log|z − t| − log|t| + (1 − χ(t)) x/t] P_s(t − ξ)` (`Real.log_div`; the exceptional set is null). The three terms are integrable (Lemma 1.3, Lemma 1.3 at `z = 0`, and `|(1 − χ)/t| ≤ 1`). Integrate: Lemma 1.4 at `z` and at `0` (`∫ log|t| P_s(t − ξ) dt = log|−ξ + is| = log|ξ + is|`) and the definition of `c`. ∎

**Lemma 1.8** (`multU_one`; NOTEBOOK N-02). `U_1(z) = π|y|`.

*Proof.* For `S > 0` let `φ_S(t) = πS P_S(t) = S²/(t² + S²) ∈ (0, 1]`, `φ_S → 1` pointwise as `S → ∞`. By linearity and Lemma 1.7 (with `ξ = 0`; `c(S, 0) = 0` by Lemma 1.5, the kernel being even),
`U_{φ_S}(z) = πS (log|x + i(|y| + S)| − log S) = (πS/2) log(1 + (2|y|S + |z|²)/S²) → π|y|` (`S u_S → 2|y|` with `u_S = 2|y|/S + |z|²/S²`, and `log(1 + u)/u → 1`).
On the other hand `U_{φ_S}(z) = ∫ k(z, t) φ_S(t) dt → ∫ k(z, t) dt = U_1(z)` by dominated convergence with the integrable majorant `|k(z, ·)|` (`integrable_multUIntegrand` for `m ≡ 1`). ∎

(Direct alternative: symmetric truncation `∫_{−L}^{L}` with the primitive `u·½ log(u² + y²) − u + |y| arctan(u/|y|)` of `½ log(u² + y²)`; the odd term `(1 − χ)x/t` integrates to `0` and the remaining terms give `π|y| + O(1/L)`.)

### 1.6 Lifted heights and the density `m`

For `A, R > 0` set `h_λ = |η| + R` if `|η| < A` ("low" points) and `h_λ = |η|` otherwise ("high" points) (`liftHeight`); `0 < h_λ` (`liftHeight_pos`), `|η| ≤ h_λ ≤ |η| + R` (`abs_im_le_liftHeight`). The density is
`m(t) = (τ − ε)/π − Σ_{λ ∈ Λ} P_{h_λ}(t − ξ)`  (`suffWeight τ ε A R Λ`).
By Lemma 1.2, `Σ_{low} P_{|η|+R}(· − ξ) = P_R * w_A`: the paper's box average of `w_A` is replaced by the Poisson average, and `δ_A` is not averaged (it is already small). `m ≤ (τ − ε)/π` (`suffWeight_le`, `tsum_nonneg`). The lower bound `m ≥ ε/π` for suitable `ε, A, R` is M13 Lemma 1.3.

**Lemma 1.9** (`exists_tsum_poissonKer_liftHeight_le`). For `Λ` separated and two-sided Carleson, `A, R > 0`, the family `(P_{h_λ}(t − ξ))_λ` is summable for every `t` and `Σ_λ P_{h_λ}(t − ξ) ≤ B` with `B` independent of `t`.

*Proof.* Let `δ_E > 0` be a Euclidean separation constant (`IsSeparated.exists_pos_le_norm_sub`) and `N'_a = sup_t #(Λ ∩ rect t 2 a) ≤ 4(2 + δ_E)(2a + δ_E)/(πδ_E²)` (`encard_inter_rect_le`). Group the points by `ξ ∈ [t + k, t + k + 1)`, `k ∈ ℤ`: then `|t − ξ| ≥ max(0, |k| − 1)`.
- *Low points:* `P_{|η|+R}(u) ≤ (A + R)/(π(u² + R²))`, so `Σ_{low} ≤ N'_A (A + R)/π · (3/R² + 2Σ_{j ≥ 1} (j² + R²)⁻¹) ≤ N'_A (A + R)(3/R² + π²/3)/π`.
- *High points with `|η| ≥ max(A, 1)`:* `P_{|η|}(t − ξ) = |η|/(π|t − λ|²)`; with `ν = diracSum Λ |Im|` (Carleson with constant `K`, `isTwoSidedCarlesonSeq_iff`, `IsCarlesonWith.isCarlesonLarge`), M03 `IsCarlesonLarge.lintegral_abs_im_ge_le` gives `Σ ≤ 6K/(π max(A, 1))`.
- *High points with `A ≤ |η| < 1`* (only if `A < 1`): `P_{|η|}(u) ≤ min(1/(πA), 1/(πu²))`, so `Σ ≤ N'_1 (3/(πA) + π/3)`.
The `ℝ≥0∞`-sum is finite, hence the real family is summable (`ENNReal.summable_toReal`). ∎

**Lemma 1.10** (`hasSum_multU_poissonKer`; superposition). For `Λ` separated two-sided Carleson, `A, R > 0`, any `τ, ε`, and `z ∈ ℂ`:
`Σ_λ U_{P_{h_λ}(·−ξ)}(z) = (τ − ε)|y| − U_m(z)` (as a `HasSum`).

*Proof.* Let `Q = Σ_λ q_λ`, `q_λ = P_{h_λ}(· − ξ)`, so `m = κ − Q` with `κ = (τ − ε)/π`, `0 ≤ Q ≤ B` (Lemma 1.9), `Q` measurable (`Λ` is countable). `k(z, ·) ∈ L¹` (`integrable_multUIntegrand`, `m ≡ 1`), hence `k(z, ·) Q ∈ L¹` and `U_m(z) = κ U_1(z) − ∫ k(z, t) Q(t) dt = (τ − ε)|y| − ∫ k Q` (Lemma 1.8). `Σ_λ ∫ |k(z, t)| q_λ(t) dt = ∫ |k(z, t)| Q(t) dt < ∞` (`lintegral_tsum`), so `integral_tsum` gives `∫ k Q = Σ_λ ∫ k q_λ = Σ_λ U_{q_λ}(z)`, with absolute summability. ∎

### 1.7 `Φ` and `F_Λ` with corrected convergence factors

For real convergence factors `c : ℂ → ℝ` put
`Φ_c(z) = Σ_{λ ∈ Λ} φ_λ(z)`, `φ_λ(z) = log|x − ξ + i(|y| + |η|)| − log|λ| + x c_λ`  (`suffPhi Λ c z`).
*Relation to the paper.* For `z ∈ ℂ⁺ ∖ Λ`: `|x − ξ + i(y + |η|)| = |z − λ̄|` if `η > 0` and `= |z − λ|` if `η < 0`; since `log|1 − z/λ| − log|b_λ(z)| = log|z − λ̄| − log|λ|` for `λ ∈ ℂ⁺` (`|λ̄/λ| = 1`), `Φ_c = log|P_{Λ,c}/B⁺|` on `ℂ⁺ ∖ Λ` (similarly in `ℂ⁻`), `P_{Λ,c} = canonicalProd Λ c`. So `Φ_c` is the paper's `Φ` for the factors `c`, extended continuously to `ℝ`. Each `φ_λ` is even in `y`, harmonic off `ℝ`, and its distributional Laplacian is `2π P_{|η|}(x − ξ) dx ⊗ δ_0(y)` (the jump of `∂_y` across `ℝ` is `2|η|/((x − ξ)² + η²)`): this confirms "the Riesz measure of `Φ` is `2π(w_A + δ_A) dx`". It is not needed below.

The corrected factors are `c_λ = c(h_λ, ξ)` (`suffConv A R λ`): the coefficient of `x` in `U_{P_{h_λ}(·−ξ)}` (Lemma 1.7).

**Lemma 1.11** (`isGenusOneData_suffConv`). `Λ` separated, two-sided Carleson, `Λ ∩ ℝ = ∅`, `A, R > 0` ⟹ `IsGenusOneData Λ (c(h_λ, ξ))`.

*Proof.* `0 ∉ Λ`. `Σ|λ|⁻² < ∞` and `Σ |Re(1/λ) − 1/λ| = Σ |η|/|λ|² < ∞` are M06 `isGenusOneData_re_inv_of_carleson`. By `IsGenusOneData.of_summable_sub` it remains to show `Σ |c(h_λ, ξ) − Re(1/λ)| < ∞`. All but finitely many `λ` have `|λ| ≥ 2` (`IsGenusOneData.finite_inter_ball`). For those, `ρ_λ² = ξ² + h_λ² ≥ |λ|² ≥ 4`, so by Lemma 1.6 `|c(h_λ, ξ) − ξ/ρ_λ²| ≤ 11 h_λ/ρ_λ³ ≤ 11(|η| + R)/|λ|³`, and `|ξ/ρ_λ² − ξ/|λ|²| = |ξ|(h_λ² − η²)/(ρ_λ²|λ|²) ≤ (2|η|R + R²)/|λ|³`. The sum is `≤ (11 + 2R) Σ |η|/|λ|² + (11R + R²) Σ |λ|⁻² < ∞`. ∎

**Lemma 1.12** (`summable_suffPhi`). If `IsGenusOneData Λ c` (real `c`) and `Λ ∩ ℝ = ∅`, then `(φ_λ(z))_λ` is summable for every `z`.

*Proof.* Put `z' = x + i|y|`, `λ̃ = ξ − i|η|`; then `φ_λ(z) = log|1 − z'/λ̃| + x c_λ` (`|λ̃| = |λ|`). For `|λ| ≥ 2|z|`: `|log|1 − w| + Re w| ≤ |w|²` for `|w| ≤ ½` (`Complex.norm_log_one_add_sub_self_le`), and `Re(z'/λ̃) = xξ/|λ|² − |y||η|/|λ|²`. Hence `|φ_λ(z)| ≤ |z|²/|λ|² + |x||c_λ − Re(1/λ)| + |y||Im(1/λ)| ≤ |z|²|λ|⁻² + 2|z||c_λ − 1/λ|` (`c_λ` real: `|Re(c_λ − 1/λ)|, |Im(c_λ − 1/λ)| ≤ |c_λ − 1/λ|`). Summable. ∎

**Lemma 1.13** (`log_norm_canonicalProd_le_suffPhi`). Under the hypotheses of Lemma 1.12, `log|P_{Λ,c}(z)| ≤ Φ_c(z)` for `z ∉ Λ`.

*Proof.* `hasSum_log_norm_canonicalProd`: `log|P(z)| = Σ (log|1 − z/λ| + x c_λ)`. Termwise `log|1 − z/λ| = log|λ − z| − log|λ|` and `|λ − z|² = (x − ξ)² + (y − η)² ≤ (x − ξ)² + (|y| + |η|)²` with `|λ − z| > 0`; `hasSum_le`. ∎

**Lemma 1.14** (`log_norm_deriv_canonicalProd`). Under the hypotheses of Lemma 1.12, for `λ₀ = ξ₀ + iη₀ ∈ Λ`, `s₀ = |η₀|`:
`log|P'_{Λ,c}(λ₀)| = Φ_c(λ₀) − log(2s₀) + Σ_{λ ∈ S(λ₀)} log ρ(λ₀, λ)`,
where `S(λ₀) = (Λ ∩ {Im λ · Im λ₀ > 0}) ∖ {λ₀}` (`sameSide Λ λ₀`) and `ρ = pseudoHyp`. (The last sum is `log|B^±_{Λ∖{λ₀}}(λ₀)|`.)

*Proof.* By `hasDerivAt_canonicalProd_of_mem`, `|P'(λ₀)| = |λ₀|⁻¹ e^{ξ₀ c_{λ₀}} |P_{Λ∖{λ₀}}(λ₀)|` (`c` real), and by `hasSum_log_norm_canonicalProd` (for `Λ ∖ {λ₀}`, `IsGenusOneData.mono`, at `λ₀ ∉ Λ ∖ {λ₀}`)
`log|P'(λ₀)| = −log|λ₀| + ξ₀ c_{λ₀} + Σ_{λ ≠ λ₀} (log|1 − λ₀/λ| + ξ₀ c_λ)`.
Split `Φ_c(λ₀) = φ_{λ₀}(λ₀) + Σ_{λ ≠ λ₀} φ_λ(λ₀)` with `φ_{λ₀}(λ₀) = log(2s₀) − log|λ₀| + ξ₀ c_{λ₀}`. For `λ ≠ λ₀`, `φ_λ(λ₀) − (log|1 − λ₀/λ| + ξ₀ c_λ) = log|ξ₀ − ξ + i(s₀ + s)| − log|λ₀ − λ|`, which is `0` if `η₀η < 0` (then `|η₀ − η| = s₀ + s`) and `log(|λ₀ − λ̄|/|λ₀ − λ|) = −log ρ(λ₀, λ)` if `η₀η > 0`. The family of differences is summable (difference of two summable families), and its sum is `−Σ_{S(λ₀)} log ρ(λ₀, λ)` (`hasSum_subtype_iff_indicator`). Rearranging gives the formula. ∎

### 1.8 `Ψ = Φ + U_m − (τ − ε)|Im z|`

With `c_λ = c(h_λ, ξ)`: `Ψ(z) = Φ_c(z) + U_m(z) − (τ − ε)|y|` (`suffPsi τ ε A R Λ z`), and
`T_λ(z) = log|x − ξ + i(|y| + |η|)| − log|x − ξ + i(|y| + h_λ)|` (`liftTerm A R λ z`).
For high points `T_λ ≡ 0`; for low points `T_λ(z) = −½ log(1 + R(R + 2|η| + 2|y|)/((x − ξ)² + (|y| + |η|)²))`.

**Lemma 1.15** (`liftTerm_nonpos`). If `η ≠ 0` and `R ≥ 0`, `T_λ(z) ≤ 0`. (`|y| + |η| ≤ |y| + h_λ`, both norms positive; `Real.log_le_log`. For `η = 0` and `z = λ` the Lean junk value `log 0 = 0` would break it.) ∎

**Lemma 1.16** (`hasSum_suffPsi`; the corrected "`h` = constant"). For `Λ` separated, two-sided Carleson, `Λ ∩ ℝ = ∅`, `A, R > 0`, any `τ, ε`:
`Ψ(z) = Σ_λ (T_λ(z) − T_λ(0))`.

*Proof.* By Lemma 1.7 (`h_λ > 0`), `u_λ(z) := U_{P_{h_λ}(·−ξ)}(z) = log|x − ξ + i(|y| + h_λ)| − log|ξ + ih_λ| + x c_λ`. Hence
`φ_λ(z) − u_λ(z) = [log|x − ξ + i(|y| + |η|)| − log|x − ξ + i(|y| + h_λ)|] − [log|λ| − log|ξ + ih_λ|] = T_λ(z) − T_λ(0)`
(`|−ξ + i|η|| = |λ|`, `|−ξ + ih_λ| = |ξ + ih_λ|`): **the coefficients of `x` cancel termwise.** `HasSum φ (Φ_c(z))` (Lemmas 1.11, 1.12) and `HasSum u ((τ − ε)|y| − U_m(z))` (Lemma 1.10); subtract (`HasSum.sub`). ∎

**Lemma 1.17** (`suffPsi_le`). `Ψ(z) ≤ C₀ := Σ_{low λ} ½ log(1 + (2|η|R + R²)/|λ|²)` for all `z`.

*Proof.* `−T_λ(0) = ½ log(1 + (2|η|R + R²)/|λ|²) ∈ [0, (2|η|R + R²)/(2|λ|²)]`, summable (`Σ|η|/|λ|²`, `Σ|λ|⁻²`, M06). Then `T_λ(z) = (T_λ(z) − T_λ(0)) + T_λ(0)` is summable and `≤ 0` (Lemma 1.15), so `Ψ(z) = Σ T_λ(z) − Σ T_λ(0) ≤ C₀`. ∎

**Lemma 1.18** (`suffPsi_ge`). There is `C₁` with `Ψ(λ₀) ≥ log min(1, 2|η₀|) − C₁` for all `λ₀ ∈ Λ`.

*Proof.* `Ψ(λ₀) = Σ T_λ(λ₀) − Σ T_λ(0) ≥ Σ T_λ(λ₀)` (`−Σ T_λ(0) ≥ 0`). Let `s₀ = |η₀|`.
- *Self-term:* `T_{λ₀}(λ₀) = log(2s₀) − log(s₀ + h_{λ₀})`, which is `0` (high) or `log(2s₀/(2s₀ + R)) ≥ log min(1, 2s₀) − log(1 + R)` (low; check the cases `2s₀ ≤ 1`, `2s₀ ≥ 1`).
- *Other low points:* with `D_λ = (ξ₀ − ξ)² + (s₀ + s)²`, `T_λ(λ₀) = −½ log(1 + R(R + 2s + 2s₀)/D_λ) ≥ −R(R + 2A + 2s₀)/(2D_λ)`. Now `D_λ ≥ |λ₀ − λ|² ≥ δ_E²` (because `(s₀ + s)² ≥ (η₀ − η)²`) and `D_λ ≥ (ξ₀ − ξ)² + s₀²`. Grouping by `ξ ∈ [ξ₀ + k, ξ₀ + k + 1)` as in Lemma 1.9: `Σ_{low λ ≠ λ₀} D_λ⁻¹ ≤ N'_A (3/max(δ_E², s₀²) + 2Σ_{j≥1} (j² + s₀²)⁻¹)` and `Σ_{j ≥ 1}(j² + s₀²)⁻¹ ≤ min(π²/6, π/(2s₀))`. Multiplying by `R(R + 2A + 2s₀)/2` gives a bound uniform in `s₀` (treat `s₀ ≤ 1` and `s₀ ≥ 1`): `≤ (R/2) N'_A [(R + 2A + 2)(3/δ_E² + π²/3) + (R + 2A + 2)(3 + π)]`.
So `C₁ = log(1 + R) + (R/2)N'_A(R + 2A + 2)(3/δ_E² + π²/3 + 3 + π)`. ∎

Uses of separation in M12: counting in boxes (`N'_a`, Lemmas 1.9, 1.18), `δ_E` (Lemma 1.18), `Σ|λ|⁻²` (Lemma 1.11, via M06). Uses of the Carleson condition: Lemma 1.9 (high points), `Σ |η|/|λ|²` (Lemmas 1.11, 1.17). Uniform separation of `Λ ∩ ℂ^±` is *not* used in M12 (it enters in M13 through Lemma 1.14's last sum).

### 1.9 The paper's claims (NOTEBOOK N-02, N-03, N-04, and two new items)

**(a) N-02 — confirmed.** By Lemma 1.8 `U_1 = π|Im z|`, and by Lemma 1.7 each `P_λ` contributes `log|x − ξ + i(|y| + |η|)| + affine` to `U`, exactly the term `φ_λ` of `Φ` up to an affine function. Hence `Φ + U_m − (τ − ε)|Im z|` is (affine in `x`) iff the coefficient of `U_1` in `U_m` is `(τ − ε)/π` and that of each `U_{P_λ}` is `−1`: `m = (τ − ε)/π − w_A − δ_A`. With the printed `m = τ − ε − πw_A − πδ_A` one gets `h = (τ − ε)(π − 1)|Im z| + Σ_λ(φ_λ − πU_{P_λ}) + …`, which is not harmonic across `ℝ`. Consistent with §5 (`m = ε/π − m_{Λ'}`) and with the bounds `w_{A,R} ≤ (τ − 3ε)/π`, `δ_{A,R} ≤ ε/π`, which give `m_R ≥ ε/π`.

**(b) N-03 — confirmed.** `(1/R)∫_{−R}^{R} w_A(x + t) dt = (1/R) Σ_{low} ω(λ, [x − R, x + R])` (`ω` the harmonic measure, `≤ 1`), which is about `2 ×` (number of points per unit length). For `Λ = ℤ + i` (`D⁺ = 1`) and `π < τ < 2π`, `ε = (τ − π)/4`, it tends to `2 > (τ − 3ε)/π`. With `1/(2R)` it tends to `D⁺ ≤ (τ − 4ε)/π`. (Our formalization uses the Poisson average instead, §3 D1; the normalisation issue then does not arise.)

**(c) N-04 — confirmed, with the exact formula.** For the printed factors `Re(1/λ)` and the unaveraged `m = (τ − ε)/π − w_A − δ_A` (N-02 normalisation), Lemma 1.7 and Lemma 1.5 give for each `λ`:
`φ^{paper}_λ(z) − U_{P_{|η|}(·−ξ)}(z) = x (Re(1/λ) − c(|η|, ξ)) = x κ_λ`, `κ_λ = PV ∫_{−1}^{1} P_{|η|}(t − ξ) dt/t` (`paperTerm_sub_multU_poissonKer`).
The constants cancel exactly, so `h(z) = κ x` with `κ = Σ_λ κ_λ` (absolutely convergent: `|κ_λ| ≤ 11|η|/|λ|³` for `|λ| ≥ 2`, Lemma 1.6). For `Λ = {1 + i}`, `κ = κ_{1+i} > 0` (`integral_poissonKer_sub_pos`: `P(t) > P(−t)` for `t > 0` when `ξ > 0`), so `h(x) = κx` is unbounded on `ℝ`. (Each step of the paper's Liouville argument is correct except "bounded on the real axis".) **Fix:** the factors `c(|η|, ξ) = ∫ (1 − χ)P_{|η|}(t − ξ) dt/t` (equivalently, multiply `F_Λ` by `e^{−κz}`, `canonicalProd_congr_factor`); then `h ≡ 0`. With the paper's averaged `m_R` the analogous linear coefficient of `Φ + U_{m_R} − (τ − ε)|Im z|` is `Σ_λ (Re(1/λ) − c̄_λ)`, `c̄_λ = (1/2R)∫_{−R}^{R} c(|η|, ξ + r) dr`, also nonzero in general. In our version the factors are `c(h_λ, ξ)` and the linear terms cancel termwise (Lemma 1.16).

**(d) New (E): "`|U_m − U_{m_R}| ≲ 1`" is false in general.** By Lemma 1.7, `U_m − U_{m_R} = Σ_λ (U_{(P_λ)_R} − U_{P_λ})`, `(P_λ)_R` the box average. Two problems:
1. a linear term `x Σ_λ (c̄_λ − c(|η|, ξ))`, nonzero in general (already for one point, e.g. `λ = 3/2 + is`, `s → 0`, `R = 1`: `c ≈ 2/3`, `c̄ ≈ ½ log 2.5 ≈ 0.46`);
2. at `x = ξ_k`, `U_{P_{λ_k}}(ξ_k) = log|η_k| − log|λ_k| + ξ_k c(|η_k|, ξ_k)`, while `U_{(P_{λ_k})_R}(ξ_k)` stays bounded as `η_k → 0`; the other terms are bounded uniformly (separation, Carleson). So `U_m − U_{m_R}` is unbounded above whenever `inf_k |η_k| = 0`.
`U_m` is not needed: the formalization never introduces it.

**(e) New (E): "`|Φ + U_{m_R} − (τ − ε)|Im z|| ≲ 1`" is false when `inf_k |η_k| = 0`, and a vertical shift cannot always prevent this.** Even with corrected factors (no linear term), at `z = ξ_k` the self-term of `Ψ` is `D(0, |η_k|) = log|η_k| − (1/2R)∫_{−R}^{R} log|r + i|η_k|| dr ≤ log|η_k| − log R + 1 → −∞`, while all other terms are bounded above (`D ≤ 1 + log 2` near, `O(R²/|z − λ*|²)` far). In our version the same happens: `T_{λ_k}(ξ_k) = log(|η_k|/(|η_k| + R))`. Geometrically: for `z ∈ ℂ⁺` just above `ξ_k` with `λ_k ∈ ℂ⁻` close to `ℝ`, `F_Λ` has a zero at distance `≈ |η_k|` from `z` that `B⁺` does not cancel. **A shift does not help:** `Λ = {10^k + i r_k : k ≥ 1}` with `(r_k)` an enumeration of `ℚ` such that `|r_k| ≤ k` is separated (`σ ≥ 1/2`), two-sided Carleson (a disc `D(x, r)` contains `O(log r)` points, each with `|r_k| < r` and `|r_k| ≤ log₁₀(3r) + 1`), and `D⁺(Λ) = 0`; but for every `b ∈ ℝ`, `inf_k |r_k + b| = 0`. So (5) as printed fails for this `Λ` and every `τ > 0`.
**What holds and suffices:** `Ψ ≤ C₀` everywhere (Lemma 1.17) and `Ψ(λ₀) ≥ log min(1, 2|η₀|) − C₁` on `Λ` (Lemma 1.18). In M13 the factor `min(1, 2|η₀|)` cancels against `1/(2|η₀|)` from `log|F'_Λ(λ₀)|` (Lemma 1.14), giving `|H'_Λ(λ₀)| ≳ e^{(τ−ε)|η₀|}/(1 + |η₀|)`.

### 1.10 Remark: the paper's box average

With `(P_λ)_R = (1/2R)∫_{−R}^{R} P_{|η|}(· − ξ − r) dr`, factors `c̄_λ` as in (c), and `D(a, b) = log|a + ib| − (1/2R)∫_{−R}^{R} log|a − r + ib| dr`, the same computation gives `Ψ(z) = Σ_λ (D(x − ξ, |y| + |η|) − D(−ξ, |η|))` (Lemma 1.4 and Fubini). Then `D ≤ 1 + log 2` (since `(1/2R)∫ log|a − r| dr ≥ log R − 1`), `|D(a, b)| ≤ 2R²/(3(a² + b²))` for `a² + b² ≥ 4R²` (second-order Taylor; the first-order term averages out), and `D(a, b) ≥ log min(1, |a + ib|) − log(1 + R)`. The far sums are controlled by `Σ (1 + |η|)/|x − λ|²` (M03 `lintegral_tail_le`). This proves the analogues of Lemmas 1.17–1.18, but needs these extra estimates and a Fubini step; the Poisson average avoids them (`T_λ ≤ 0` is free).

---

## 2. Lean statements

Generated from the scaffold (proofs `sorry` removed). Imports: `OrtegaCerdaSeip.Lemma3.Potential`, `OrtegaCerdaSeip.Products.BlaschkeCarleson`, `OrtegaCerdaSeip.Carleson.Poisson`, `OrtegaCerdaSeip.Carleson.Sequences`. Namespace `OCS`; `open MeasureTheory Metric Set Complex Filter Topology`, `open scoped ENNReal NNReal ComplexConjugate`.

```lean
/-- The Poisson kernel of the upper half-plane at the point `ξ + i s`, as a function of `t ∈ ℝ`:
`P_s(t − ξ) = s/(π((t − ξ)² + s²))`.  (Junk value `0` for `s = 0`.) -/
def poissonKer (s ξ t : ℝ) : ℝ :=
  s / (Real.pi * ((t - ξ) ^ 2 + s ^ 2))

/-- `c(s, ξ) = ∫ (1 − χ_{[−1,1]}(t)) P_s(t − ξ) dt / t`: the coefficient of `Re z` in the
potential `U_{P_s(·−ξ)}` of Lemma 3's form, and the corrected convergence factor of `F_A`
(NOTEBOOK N-04). -/
def poissonConv (s ξ : ℝ) : ℝ :=
  ∫ t : ℝ, (1 - (Icc (-1 : ℝ) 1).indicator 1 t) * (t⁻¹ * poissonKer s ξ t)

/-- The lifted height `h_λ = |Im λ| + R` if `|Im λ| < A`, and `h_λ = |Im λ|` otherwise. -/
def liftHeight (A R : ℝ) (w : ℂ) : ℝ :=
  |w.im| + if |w.im| < A then R else 0

/-- The density `m(t) = (τ − ε)/π − Σ_{λ ∈ Λ} P_{h_λ}(t − Re λ)` (the paper's
`m_R = τ − ε − πw_{A,R} − πδ_{A,R}`, normalised as in NOTEBOOK N-02, with the box average replaced
by the lift `h_λ`). -/
def suffWeight (τ ε A R : ℝ) (Λ : Set ℂ) (t : ℝ) : ℝ :=
  (τ - ε) / Real.pi - ∑' w : Λ, poissonKer (liftHeight A R w) (w : ℂ).re t

/-- The corrected convergence factors `c_λ = c(h_λ, Re λ)`. -/
def suffConv (A R : ℝ) (w : ℂ) : ℝ :=
  poissonConv (liftHeight A R w) w.re

/-- The regularised `Φ`:
`Φ_c(z) = Σ_{λ ∈ Λ} (log|Re z − Re λ + i(|Im z| + |Im λ|)| − log|λ| + Re z · c_λ)`.
For `z ∈ ℂ^± ∖ Λ` it is `log|P_{Λ,c}(z)/B^±(z)|` (paper, p. 407), `P_{Λ,c}` the canonical product
with real convergence factors `c`. -/
def suffPhi (Λ : Set ℂ) (c : ℂ → ℝ) (z : ℂ) : ℝ :=
  ∑' w : Λ, (Real.log ‖((z.re - (w : ℂ).re : ℝ) : ℂ) + ((|z.im| + |(w : ℂ).im| : ℝ) : ℂ) * I‖ -
    Real.log ‖(w : ℂ)‖ + z.re * c w)

/-- The points of `Λ ∖ {λ₀}` in the open half-plane of `λ₀`: the zeros of `B^±_{Λ∖{λ₀}}`. -/
def sameSide (Λ : Set ℂ) (w₀ : ℂ) : Set ℂ :=
  (Λ ∩ {v : ℂ | 0 < v.im * w₀.im}) \ {w₀}

/-- `Ψ = Φ + U_m − (τ − ε)|Im z|`, with the corrected factors and the density `m = suffWeight`
(the paper's `Φ + U_{m_R} − (τ − ε)|Im z|`, p. 408). -/
def suffPsi (τ ε A R : ℝ) (Λ : Set ℂ) (z : ℂ) : ℝ :=
  suffPhi Λ (suffConv A R) z + multU (suffWeight τ ε A R Λ) 0 z - (τ - ε) * |z.im|

/-- The one-point term `T_λ(z) = log|Re z − ξ + i(|Im z| + |η|)| − log|Re z − ξ + i(|Im z| + h_λ)|`;
`Ψ(z) = Σ_λ (T_λ(z) − T_λ(0))`. -/
def liftTerm (A R : ℝ) (w z : ℂ) : ℝ :=
  Real.log ‖((z.re - w.re : ℝ) : ℂ) + ((|z.im| + |w.im| : ℝ) : ℂ) * I‖ -
    Real.log ‖((z.re - w.re : ℝ) : ℂ) + ((|z.im| + liftHeight A R w : ℝ) : ℂ) * I‖

theorem poissonKer_nonneg {s : ℝ} (hs : 0 ≤ s) (ξ t : ℝ) : 0 ≤ poissonKer s ξ t

theorem poissonKer_le {s : ℝ} (hs : 0 < s) (ξ t : ℝ) : poissonKer s ξ t ≤ 1 / (Real.pi * s)

theorem integrable_poissonKer {s : ℝ} (hs : 0 < s) (ξ : ℝ) : Integrable (poissonKer s ξ)

/-- `∫ P_s(t − ξ) dt = 1`. -/
theorem integral_poissonKer {s : ℝ} (hs : 0 < s) (ξ : ℝ) : ∫ t, poissonKer s ξ t = 1

/-- **The semigroup law** `P_b * P_s = P_{b+s}`:
`∫ P_b(t − a) P_s(t − ξ) dt = P_{b+s}(a − ξ)`. -/
theorem integral_poissonKer_mul_poissonKer {b s : ℝ} (hb : 0 < b) (hs : 0 < s) (a ξ : ℝ) :
    ∫ t, poissonKer b a t * poissonKer s ξ t = poissonKer (b + s) ξ a

theorem integrable_log_norm_sub_mul_poissonKer {s : ℝ} (hs : 0 < s) (ξ : ℝ) (z : ℂ) :
    Integrable fun t : ℝ ↦ Real.log ‖z - t‖ * poissonKer s ξ t

/-- **Poisson identity** (p. 408, used implicitly):
`∫ log|z − t| P_s(t − ξ) dt = log|Re z − ξ + i(|Im z| + s)|` for every `z ∈ ℂ` (including real
`z`, where the integrand has a logarithmic singularity). -/
theorem integral_log_norm_sub_mul_poissonKer {s : ℝ} (hs : 0 < s) (ξ : ℝ) (z : ℂ) :
    ∫ t : ℝ, Real.log ‖z - t‖ * poissonKer s ξ t =
      Real.log ‖((z.re - ξ : ℝ) : ℂ) + ((|z.im| + s : ℝ) : ℂ) * I‖

/-- **The principal value** `PV ∫ P_s(t − ξ) dt/t = ξ/(ξ² + s²) = Re(1/(ξ + is))`, written as
`c(s, ξ) = ξ/(ξ² + s²) − ∫_0^1 (P_s(t − ξ) − P_s(−t − ξ)) dt/t`; the last integral is
`PV ∫_{−1}^{1} P_s(t − ξ) dt/t`, the paper's `κ_λ` of NOTEBOOK N-04. -/
theorem poissonConv_eq {s : ℝ} (hs : 0 < s) (ξ : ℝ) :
    poissonConv s ξ = ξ / (ξ ^ 2 + s ^ 2) -
      ∫ t in (0 : ℝ)..1, (poissonKer s ξ t - poissonKer s ξ (-t)) / t

/-- `|c(s, ξ) − ξ/(ξ² + s²)| ≤ 11 s/|ξ + is|³` once `|ξ + is| ≥ 2` (mean value theorem on
`[−1, 1]`). -/
theorem abs_poissonConv_sub_le {s : ℝ} (hs : 0 < s) {ξ : ℝ} (hρ : 4 ≤ ξ ^ 2 + s ^ 2) :
    |poissonConv s ξ - ξ / (ξ ^ 2 + s ^ 2)| ≤ 11 * s / Real.sqrt (ξ ^ 2 + s ^ 2) ^ 3

/-- **`U_1(z) = π|Im z|`** (p. 408; NOTEBOOK N-02). -/
theorem multU_one (z : ℂ) : multU (fun _ ↦ 1) 0 z = Real.pi * |z.im|

/-- **The potential of one Poisson kernel**:
`U_{P_s(·−ξ)}(z) = log|Re z − ξ + i(|Im z| + s)| − log|ξ + is| + Re z · c(s, ξ)`. -/
theorem multU_poissonKer {s : ℝ} (hs : 0 < s) (ξ : ℝ) (z : ℂ) :
    multU (poissonKer s ξ) 0 z =
      Real.log ‖((z.re - ξ : ℝ) : ℂ) + ((|z.im| + s : ℝ) : ℂ) * I‖ -
        Real.log ‖(ξ : ℂ) + (s : ℂ) * I‖ + z.re * poissonConv s ξ

/-- `0 ≤ h_λ` and `|Im λ| ≤ h_λ ≤ |Im λ| + R`. -/
theorem abs_im_le_liftHeight (A : ℝ) {R : ℝ} (hR : 0 ≤ R) (w : ℂ) :
    |w.im| ≤ liftHeight A R w ∧ liftHeight A R w ≤ |w.im| + R

theorem liftHeight_pos {A R : ℝ} (hA : 0 < A) (hR : 0 < R) (w : ℂ) : 0 < liftHeight A R w

/-- `m ≤ (τ − ε)/π`. -/
theorem suffWeight_le (τ ε A : ℝ) {R : ℝ} (hR : 0 ≤ R) (Λ : Set ℂ) (t : ℝ) :
    suffWeight τ ε A R Λ t ≤ (τ - ε) / Real.pi

/-- `Σ_λ P_{h_λ}(t − ξ)` is bounded on `ℝ` for separated two-sided Carleson `Λ`: points with
`|η| < A` are counted in unit boxes (separation), the others are controlled by the Carleson
condition (M03 `IsCarlesonLarge.lintegral_abs_im_ge_le`). -/
theorem exists_tsum_poissonKer_liftHeight_le {Λ : Set ℂ} (hsep : IsSeparated Λ)
    (hC : IsTwoSidedCarlesonSeq Λ) {A R : ℝ} (hA : 0 < A) (hR : 0 < R) :
    ∃ B : ℝ, ∀ t : ℝ, Summable (fun w : Λ ↦ poissonKer (liftHeight A R w) (w : ℂ).re t) ∧
      ∑' w : Λ, poissonKer (liftHeight A R w) (w : ℂ).re t ≤ B

/-- **Superposition**: `(τ − ε)|Im z| − U_m(z) = Σ_λ U_{P_{h_λ}(·−ξ)}(z)` (from `multU_one`,
linearity, and `integral_tsum`). -/
theorem hasSum_multU_poissonKer {Λ : Set ℂ} (hsep : IsSeparated Λ) (hC : IsTwoSidedCarlesonSeq Λ)
    {A R : ℝ} (hA : 0 < A) (hR : 0 < R) (τ ε : ℝ) (z : ℂ) :
    HasSum (fun w : Λ ↦ multU (poissonKer (liftHeight A R w) (w : ℂ).re) 0 z)
      ((τ - ε) * |z.im| - multU (suffWeight τ ε A R Λ) 0 z)

/-- The corrected convergence factors define a genus-one product
(`Σ |λ|⁻² < ∞` by M06, and `|c(h_λ, ξ) − 1/λ| ≲ (|η| + R + 1)/|λ|³ + |η|/|λ|²` by
`abs_poissonConv_sub_le`). -/
theorem isGenusOneData_suffConv {Λ : Set ℂ} (hsep : IsSeparated Λ) (hC : IsTwoSidedCarlesonSeq Λ)
    (hreal : ∀ w ∈ Λ, w.im ≠ 0) (A : ℝ) {R : ℝ} (hR : 0 < R) :
    IsGenusOneData Λ (fun w ↦ (suffConv A R w : ℂ))

/-- The series defining `Φ_c` converges absolutely for genus-one data with real factors. -/
theorem summable_suffPhi {Λ : Set ℂ} {c : ℂ → ℝ} (h : IsGenusOneData Λ (fun w ↦ (c w : ℂ)))
    (z : ℂ) :
    Summable fun w : Λ ↦ Real.log ‖((z.re - (w : ℂ).re : ℝ) : ℂ) +
        ((|z.im| + |(w : ℂ).im| : ℝ) : ℂ) * I‖ - Real.log ‖(w : ℂ)‖ + z.re * c w

/-- `log|P_{Λ,c}(z)| ≤ Φ_c(z)` off `Λ`: termwise, `|z − λ| ≤ |Re z − ξ + i(|Im z| + |η|)|`.
(In `ℂ^±` the difference is `log|B^±(z)| ≤ 0`, the paper's `Φ = log|F_A/B^±|`.) -/
theorem log_norm_canonicalProd_le_suffPhi {Λ : Set ℂ} {c : ℂ → ℝ}
    (h : IsGenusOneData Λ (fun w ↦ (c w : ℂ))) {z : ℂ} (hz : z ∉ Λ) :
    Real.log ‖canonicalProd Λ (fun w ↦ (c w : ℂ)) z‖ ≤ suffPhi Λ c z

/-- **`|P'(λ₀)|` in terms of `Φ`**: for `λ₀ ∈ Λ`,
`log|P'_{Λ,c}(λ₀)| = Φ_c(λ₀) − log(2|Im λ₀|) + Σ_{λ ≠ λ₀ on the side of λ₀} log ρ(λ₀, λ)`,
the last sum being `log|B^±_{Λ∖{λ₀}}(λ₀)|`. -/
theorem log_norm_deriv_canonicalProd {Λ : Set ℂ} {c : ℂ → ℝ}
    (h : IsGenusOneData Λ (fun w ↦ (c w : ℂ))) (hreal : ∀ w ∈ Λ, w.im ≠ 0) {w₀ : ℂ}
    (hw₀ : w₀ ∈ Λ) :
    Real.log ‖deriv (canonicalProd Λ (fun w ↦ (c w : ℂ))) w₀‖ =
      suffPhi Λ c w₀ - Real.log (2 * |w₀.im|) +
        ∑' w : sameSide Λ w₀, Real.log (pseudoHyp w₀ w)

/-- `T_λ ≤ 0` (the lift only increases the height). -/
theorem liftTerm_nonpos (A : ℝ) {R : ℝ} (hR : 0 ≤ R) {w : ℂ} (hw : w.im ≠ 0) (z : ℂ) :
    liftTerm A R w z ≤ 0

/-- **The main identity** (the corrected form of "`h = constant`", p. 408):
`Ψ(z) = Σ_λ (T_λ(z) − T_λ(0))`, for any `τ, ε`.  The coefficients of `Re z` cancel termwise
because the convergence factors are `c(h_λ, ξ)`, and `(τ − ε)|Im z|` cancels against
`(τ − ε)/π · U_1`. -/
theorem hasSum_suffPsi {Λ : Set ℂ} (hsep : IsSeparated Λ) (hC : IsTwoSidedCarlesonSeq Λ)
    (hreal : ∀ w ∈ Λ, w.im ≠ 0) {A R : ℝ} (hA : 0 < A) (hR : 0 < R) (τ ε : ℝ) (z : ℂ) :
    HasSum (fun w : Λ ↦ liftTerm A R w z - liftTerm A R w 0) (suffPsi τ ε A R Λ z)

/-- **Upper bound** `Ψ ≤ C` on `ℂ` (`C = −Σ_λ T_λ(0) = Σ_{|η| < A} log(|ξ + i(|η| + R)|/|λ|)`). -/
theorem suffPsi_le {Λ : Set ℂ} (hsep : IsSeparated Λ) (hC : IsTwoSidedCarlesonSeq Λ)
    (hreal : ∀ w ∈ Λ, w.im ≠ 0) {A R : ℝ} (hA : 0 < A) (hR : 0 < R) (τ ε : ℝ) :
    ∃ C : ℝ, ∀ z : ℂ, suffPsi τ ε A R Λ z ≤ C

/-- **Lower bound on `Λ`**: `Ψ(λ₀) ≥ log min(1, 2|Im λ₀|) − C`.  The self-term gives
`log(2|η₀|/(2|η₀| + R))`; the other terms are summed using `|λ₀ − λ*| ≥ |λ₀ − λ|` (Euclidean
separation) and the count of points with `|η| < A` in unit boxes.  (No uniform two-sided bound
`|Ψ| ≲ 1` holds when `inf |Im λ| = 0`.) -/
theorem suffPsi_ge {Λ : Set ℂ} (hsep : IsSeparated Λ) (hC : IsTwoSidedCarlesonSeq Λ)
    (hreal : ∀ w ∈ Λ, w.im ≠ 0) {A R : ℝ} (hA : 0 < A) (hR : 0 < R) (τ ε : ℝ) :
    ∃ C : ℝ, ∀ w₀ ∈ Λ, Real.log (min 1 (2 * |w₀.im|)) - C ≤ suffPsi τ ε A R Λ w₀

/-- For the paper's factor `Re(1/λ)` and the unlifted kernel `P_{|η|}`, the one-point contribution
to `h = Φ + U_m − (τ − ε)|Im z|` is `Re z · κ_λ`, `κ_λ = PV ∫_{−1}^{1} P_{|η|}(t − ξ) dt/t`. -/
theorem paperTerm_sub_multU_poissonKer {w : ℂ} (hw : w.im ≠ 0) (z : ℂ) :
    (Real.log ‖((z.re - w.re : ℝ) : ℂ) + ((|z.im| + |w.im| : ℝ) : ℂ) * I‖ - Real.log ‖w‖ +
        z.re * (w⁻¹).re) - multU (poissonKer |w.im| w.re) 0 z =
      z.re * ∫ t in (0 : ℝ)..1, (poissonKer |w.im| w.re t - poissonKer |w.im| w.re (-t)) / t

/-- `κ_λ > 0` for `Re λ > 0` (e.g. `λ = 1 + i`): so for `Λ = {1 + i}` the paper's
`h(x) = κ_λ x` is unbounded on `ℝ` (NOTEBOOK N-04 confirmed). -/
theorem integral_poissonKer_sub_pos {s ξ : ℝ} (hs : 0 < s) (hξ : 0 < ξ) :
    0 < ∫ t in (0 : ℝ)..1, (poissonKer s ξ t - poissonKer s ξ (-t)) / t
```

---

## 3. Notes for NOTEBOOK

| # | Page | Type | Item |
|---|---|---|---|
| P12-1 | p. 408 | T | **Confirms N-02.** `m = (τ − ε)/π − w_A − δ_A` (Lemma 1.8 `U_1 = π|Im z|`, Lemma 1.7, §1.9(a)). |
| P12-2 | p. 407 | T | **Confirms N-03.** The averages need `1/(2R)`; with `1/R`, `w_{A,R} → 2D` for `Λ = ℤ + i` (§1.9(b)). |
| P12-3 | p. 408 | E | **Confirms N-04**, sharpened: for the printed `F_Λ`, `h(z) = κ Re z` exactly (no constant), `κ = Σ_λ PV ∫_{−1}^{1} P_{|η|}(t − ξ) dt/t`, `κ_{1+i} > 0` (`paperTerm_sub_multU_poissonKer`, `integral_poissonKer_sub_pos`). Fix: factors `c(|η|, ξ) = ∫(1 − χ_{[−1,1]})P_{|η|}(t − ξ) dt/t`; then `h ≡ 0`, proved by a direct per-point computation (no Liouville). |
| P12-4 | p. 408 | E | **New.** "`|U_m − U_{m_R}| ≲ 1`" is false in general: a linear term `Re z · Σ(c̄_λ − c_λ)`, and unboundedness at `ξ_k` when `inf_k |η_k| = 0` (§1.9(d)). Not needed. |
| P12-5 | p. 408 | E | **New.** "`|Φ + U_{m_R} − (τ − ε)|Im z|| ≲ 1`" and hence (5) fail when `inf_k |η_k| = 0` (self-term `≈ log|η_k|` at `z = ξ_k`); a vertical shift cannot prevent this (`Λ = {10^k + i r_k}`, `r_k` an enumeration of `ℚ`, `|r_k| ≤ k`). What holds: `Ψ ≤ C₀` on `ℂ` and `Ψ(λ₀) ≥ log min(1, 2|Im λ₀|) − C₁` on `Λ`; these suffice (M13). |
| P12-6 | p. 407 | C | "`2π(w_A + δ_A) dx` is the Riesz measure of `Φ`": correct (each `φ_λ` has Laplacian `2πP_{|η|}(x − ξ) dx ⊗ δ_0(y)`). The formalization uses exact potentials instead of Riesz measures (S). |
| P12-7 | pp. 407–408 | D | The box averages `w_{A,R}, δ_{A,R}` are replaced by lifting the low points to height `|η| + R` (`w_A ↦ P_R * w_A`, Lemma 1.2) and leaving `δ_A` unaveraged; this makes the one-point terms `T_λ ≤ 0`. The paper's choice also works (§1.10) but needs second-order estimates. |
| P12-8 | p. 407 | G | **Confirms N-21**: `‖δ_A‖_∞ ≤ 6K/(πA)` from the Carleson condition (M03 `lintegral_abs_im_ge_le`), not from separation. |
| P12-9 | p. 407 | G | **Confirms N-25**: `Σ|Im λ_k/λ_k²| < ∞` and `Σ|λ_k|⁻² < ∞` need separation (M06). With the corrected factors one also needs `Σ(|η| + R)/|λ|³ < ∞` (Lemma 1.11). |
| P12-10 | p. 408 | G | The Poisson identity `∫ log|z − t| P_s(t − ξ) dt = log|Re z − ξ + i(|Im z| + s)|` and `U_1 = π|Im z|` are used implicitly; proofs in Lemmas 1.2–1.4, 1.8 (semigroup law + FTC in the height). |
| P12-11 | p. 407 | T | Reading note: the subscript of `F_Λ`, `H_Λ` prints like `A`; it is the sequence `Λ`. |

---

## 4. Implementation notes

**Mathlib API.** See the header. Points of attention:
- `poissonKer s ξ t = s/(π((t − ξ)² + s²))` with real arguments; `‖(a : ℂ) + (b : ℂ) * I‖ = √(a² + b²)` via `Complex.norm_def`/`Complex.sq_norm`, `Complex.normSq_apply`.
- The `x/0 = 0` and `log 0 = 0` conventions: in `multUIntegrand` the points `t = 0` and `t = Re z` (real `z`) are null sets; use `integral_congr_ae` with `Set.Finite.measure_zero` / `Set.Countable.measure_zero`.
- Lemma 1.2: route (i) needs the limits of `Complex.arg` along horizontal lines (explicit `arctan` formulas); route (ii) is purely real. Choose (ii) if `arg` lemmas are inconvenient.
- Lemma 1.4: Tonelli in `(t, β)` on `ℝ × [c, b]` with a nonnegative integrand (`lintegral_lintegral_swap`), then convert back with `ofReal_integral_eq_lintegral_ofReal`.
- Lemma 1.10: `integral_tsum` needs `[Countable ι]` (`IsSeparated.countable`) and `∑' ∫⁻ ‖f_i‖ ≠ ∞`.
- Lemma 1.14: index bookkeeping between `↥Λ`, `↥(Λ ∖ {λ₀})` and `↥(sameSide Λ λ₀)`: extend by zero (`hasSum_subtype_iff_indicator`) and split off one term (`hasSum_subtype_iff_indicator`, `HasSum.add_compl` or `Summable.tsum_eq_add_tsum_ite`).

**Estimated size.**

| Lemma(s) | Lines |
|---|---|
| 1.1 (Poisson kernel basics) | 60 |
| 1.2 (semigroup law) | 150 |
| 1.3–1.4 (integrability, Poisson identity) | 220 |
| 1.5–1.6 (principal value, bound) | 180 |
| 1.7–1.8 (`multU_poissonKer`, `multU_one`) | 150 |
| 1.9–1.10 (bounded sum, superposition) | 200 |
| 1.11–1.14 (convergence factors, `Φ`, `log|P|`, `log|P'|`) | 300 |
| 1.15–1.18 (`Ψ`: identity and bounds) | 250 |
| N-04 documentation lemmas | 60 |
| **Total** | **≈ 1570** |

**Risks.**
1. *Lemma 1.2 / 1.4* are the analytic core; both are classical but need careful improper-integral bookkeeping (limits at `±∞`, null sets).
2. *Lemma 1.14* is index-heavy (three subtypes); the mathematics is a two-line computation.
3. *Lemma 1.18*: the uniform-in-`s₀` bound needs the box counting for `|η| < A` (M03 `encard_inter_rect_le`) and the case split `s₀ ≤ 1`/`s₀ ≥ 1`; constants are explicit.
4. The statements depend on sorry'd M06/M07 lemmas (`hasSum_log_norm_canonicalProd`, `integrable_multUIntegrand`, `isGenusOneData_re_inv_of_carleson`).

### 4.1 Implementation record (branch `impl/impl-m12`, 2026-11-02)

**Status.** `Sufficiency/Potentials.lean` is sorry-free; all 26 frozen statements are proved unchanged (`check_statements.py reviewed-m12-m14`: OK). New helper file `Sufficiency/PoissonIntegrals.lean` (imports only Mathlib; added to the root file). Sizes: `Potentials.lean` 1090 lines (264 in the scaffold), `PoissonIntegrals.lean` 931 lines; ≈ 1760 new lines against the 1570 estimated. Axioms: `propext`, `Classical.choice`, `Quot.sound` only, now that M07 (`integrable_multUIntegrand`) is merged; before that merge, `multU_one`, `hasSum_multU_poissonKer`, `hasSum_suffPsi`, `suffPsi_le`, `suffPsi_ge` carried `sorryAx` through M07's `integrable_multUIntegrand` only (all other lemmas were already axiom-clean).

**Helper file `PoissonIntegrals.lean`.** Everything is stated for `pker s ξ t = s/(π((t − ξ)² + s²))`, definitionally `poissonKer` (`poissonKer_eq_pker : poissonKer = pker := rfl`); likewise `pconv` is `poissonConv`. Contents: elementary limits (`tendsto_log_sub_log_atTop/atBot`, `tendsto_arctan_sub_div_atTop/atBot`), kernel basics (`integrable_pker`, `integral_pker`, via Mathlib's `ProbabilityTheory.cauchyPDFReal`), the semigroup law (`integral_pker_mul_pker`), Lemma 1.3 (`integrable_log_norm_sub_mul_pker`), Lemma 1.4 (`logPot`, `logPot_sub`, `tendsto_logPot_sub_log`, `logPot_eq`, `integral_log_norm_sub_mul_pker`), Lemmas 1.5–1.6 (`pvPrim`, `pvSym`, `pvKer`, `pconv_eq`, `abs_pconv_sub_le`, `integral_pker_sub_div_pos`), Lemma 1.7 (`integral_multU_pker`) and the limit for `U_1` (`tendsto_mul_log_sub_log`).

**Deviations from §1.**
1. *Kernel basics (1.1).* `integrable_pker`, `integral_pker` are Mathlib's `integrable_cauchyPDFReal`, `integral_cauchyPDFReal_eq_one` (`pker s ξ = cauchyPDFReal ξ s.toNNReal`).
2. *Semigroup law (1.2).* Real route (ii), but with one explicit primitive `G = K(−u(log Q₁ − log Q₂) + K₁ arctan((t−a)/b) + K₂ arctan((t−ξ)/s))`, `u = a − ξ`, `K = bs/(π²MN)`, `M = u² + (b − s)²`, `N = u² + (b + s)²` (coefficients from sympy; `G' = P_b P_s` is the polynomial identity `semigroup_poly`). The partial fractions degenerate for `a = ξ, b = s` (`M = 0`), so the identity is first proved for `a ≠ ξ` and extended to all `a` by continuity (`continuous_of_dominated` with majorant `P_s/(πb)`, `Continuous.ext_on` on the dense set `{ξ}ᶜ`).
3. *Lemma 1.3.* Majorant `χ_{[x−1,x+1]}|log|t − x||/(πs) + (log(1 + |t − x|) + log(1 + |y|)) P_s(t − ξ)` a.e., from `log|t − x| ≤ log|z − t| ≤ log(1 + |t − x|) + log(1 + |y|)`; the tail uses `log(1 + |v|) ≤ 2(1 + |v|)^{1/2}` (`Real.log_le_rpow_div`) and `integrable_one_add_norm` with exponent `3/2`; the local part `intervalIntegral.intervalIntegrable_log'`.
4. *Lemma 1.4.* As in §1: Fubini (`intervalIntegral_integral_swap`, integrability via `integrable_prod_iff`) in `(β, t) ∈ (c, b] × ℝ` with the semigroup law, then dominated convergence (`tendsto_integral_filter_of_dominated_convergence`, majorant `½ log((t − a)² + 1) P_s`, i.e. Lemma 1.3 at `a + i`) for `b → ∞`. `c = 0` is included, so no separate continuity at `b = 0` is needed.
5. *Lemmas 1.5–1.6: no `η → 0` limit and no mean value theorem.* With the primitive `Q` of `t⁻¹P_s(t − ξ)` on `t ≠ 0` (`pvPrim`, written with `log((t − 0)² + 0²)/2` for `log|t|`), `c(s, ξ) = ∫_{Iic(−1)} + ∫_{Ioi 1} = ξ/ρ² − (Q(1) − Q(−1))` (`integral_Iic/Ioi_of_hasDerivAt_of_tendsto'`, `Q(±∞) = ±ξ/(2ρ²)`). On `(0, 1]` the integrand is exactly `pvKer = 4sξ/(π((t − ξ)² + s²)((t + ξ)² + s²))` (the `t` cancels), whose smooth primitive `pvSym` satisfies `pvSym(1) = Q(1) − Q(−1)`, `pvSym(0) = 0`. Positivity (`integral_poissonKer_sub_pos`) is then immediate, and `abs_poissonConv_sub_le` follows from `((t−ξ)² + s²)((t+ξ)² + s²) = (t² + ρ²)² − 4t²ξ² ≥ ρ⁴/2` for `t ∈ [0, 1]`, `ρ ≥ 2`: the constant is `8/π < 11`.
6. *Lemma 1.8.* As in §1 (dominated convergence for `φ_S = πS P_S → 1` with majorant `|k(z, ·)|`, M07 `integrable_multUIntegrand`); the limit `S(log(x² + (|y| + S)²) − log S²) → 2|y|` by squeezing `S(1 − v⁻¹) ≤ S log v ≤ S(v − 1)`.
7. *Lemma 1.9: no box counting.* A single Carleson measure, `ν = Σ_λ (1 + |Im λ|) δ_λ` (M03 `isCarlesonLarge_diracSum`), and M03's Poisson bound give `Σ_λ (1 + |η|) T/(|λ − x|² + T²) ≤ 3K` for every `T ≥ 1` (`exists_tsum_poisson_le`). Pointwise `P_{h_λ}(t − ξ) ≤ C (1 + |η|)/(|λ − t|² + 1)` with `C = 1 + A⁻² + (A + R)(1 + (A² + 1)/R²)` for both low and high points (`poissonKer_liftHeight_le`). Real summability from the `ℝ≥0∞` bound: `summable_and_tsum_le_of_ofReal`.
8. *Lemma 1.10.* `hasSum_integral_of_dominated_convergence` (termwise integration of the series with majorant `|k| q_λ`); measurability of `Q = Σ q_λ` by the generic `Measurable.tsum`.
9. *Lemma 1.11.* Summability from `summable_one_add_abs_im_div` (M06b) with the bound `|c(h_λ, ξ) − Re(1/λ)| ≤ (11(|η| + R) + R(2|η| + R))/|λ|³` for `|λ| ≥ 2` (`abs_suffConv_sub_re_inv_le`).
10. *Lemmas 1.12–1.14: no reflected point `λ̃`.* Each term splits as `φ_λ(z) = (log|1 − z/λ| + Re(zc_λ)) + D_λ(z)` (`phiTerm_eq`) with the defect `D_λ(z) = log|x − ξ + i(|y| + |η|)| − log|z − λ| ∈ [0, 2|y||η|/|z − λ|²]` (`phiDefect_nonneg`, `phiDefect_le`). Lemma 1.12 bounds the first bracket by M06's `genusOneBound` and `D_λ` by `8|y| |c_λ − 1/λ|` (`|η|/|λ|² = |Im(c_λ − 1/λ)|`); Lemma 1.13 is `D_λ ≥ 0`; in Lemma 1.14 `D_λ(λ₀) = −log ρ(λ₀, λ)` on the same side and `0` on the opposite side (`phiDefect_sameSide`, `phiDefect_opposite`), and the bookkeeping is done with indicator functions on `ℂ` (`hasSum_subtype_iff_indicator`, `tsum_subtype`, `hasSum_ite_eq`).
11. *Lemma 1.18: no box counting either.* For `λ ≠ λ₀`, `−T_λ(λ₀) ≤ C₂ (1 + |η|) T/(|λ − ξ₀|² + T²)` with `T = |η₀| + 1`, `C₂ = R(R + 2A + 2) M/2`, `M = 2(2 + (A² + 2)/δ²)` (`neg_liftTerm_le_poisson`, from `|λ − ξ₀|² + T² ≤ M D_λ`, `aux_QD`), so the other terms sum to at most `C₂ · 3K` by `exists_tsum_poisson_le` at height `T`, uniformly in `λ₀`. Final constant `C = log(1 + R) + 3C₂K`.
12. *Unused hypotheses in frozen statements.* `hA` in `isGenusOneData_suffConv` and `hreal` in `summable_suffPhi` are not needed (at first silenced with `have _ := h`, NOTEBOOK I-02; the lint pass of 2026-11-04 deleted them, `A` becoming explicit in `isGenusOneData_suffConv`).

**Lean pitfalls met (NOTEBOOK candidates).**
- `linarith` fails on goals whose atoms contain `1 ^ 2` (e.g. `log((t − a)² + 1²)`) although the same atom occurs in a hypothesis; `simp only [one_pow] at h ⊢` first.
- `if_pos`/`if_neg` are deprecated (v4.35); use `simp only [h, ↓reduceIte]`.
- `Measurable.ennreal_tsum` is deprecated; the generic `Measurable.tsum` covers real-valued `tsum`s (no summability needed).
- `intervalIntegrable_log'` is `intervalIntegral.intervalIntegrable_log'`.
- `HasDerivAt.pow` produces the Pi power `(fun x ↦ x − a) ^ 2`: `simp only [Pi.pow_apply]` before `field_simp`; use `hasDerivAt_id'` (not `hasDerivAt_id`) to avoid `id`, and `HasDerivAt.congr_deriv` instead of `convert`.
- `gcongr` decomposes `a + b ≤ (a + b) + c` as `a ≤ a + b`, `b ≤ c`; use an explicit lemma (`div_le_div_of_nonneg_right`).
- Heavy `field_simp`/`nlinarith`/`ring` steps under many `set` variables time out or fail (the let-values are unfolded); `clear_value` them first, or move the real inequality into a lemma with plain variables (`aux_QD`).
- Two helper names had to be renamed after M07/M13 were merged (`ae_ne_real`, `norm_sub_ofReal_sq` exist there; the second is `private` in `HAPerturb.lean`).
