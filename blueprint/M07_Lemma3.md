# M07 — Lemma 3, the multiplier lemma

**Lean files:**
- `OrtegaCerdaSeip/Lemma3/Partition.lean` — weight hypotheses, partition `x_j`, barycentres `γ_j`, `Γ`, Peano kernel `H`, the Peano identity (the paper's (4) on one interval);
- `OrtegaCerdaSeip/Lemma3/Potential.lean` — integrability and decomposition of `U = multU m C`, the coefficients `c_j`, `κ`, the constant `∑ E_j(log|·|)`, and `G(z) = ∫ H(t)/(z − t)² dt`;
- `OrtegaCerdaSeip/Lemma3/Main.lean` — the multiplier `F`, the main identity, estimates (2) and (3), `L`, `V`, and `lemma3` (statement verbatim from `comparator/statements.lean`).

**Paper:** §3, Lemma 3, p. 405 (statement), pp. 406–407 (proof).

**Depends on:**
- M00 (`Defs.lean`): `multU`, `IsSeparated`, `sigmaDist`.
- M06 (`Products/Canonical.lean`): `genusOneFactor`, `IsGenusOneData`, `canonicalProd`, `canonicalLog`, `differentiable_canonicalProd`, `canonicalProd_eq_zero_iff`, `hasSum_log_norm_canonicalProd`, `canonicalProd_conj`, `one_sub_div_mem_slitPlane`, `differentiableOn_canonicalLog`, `exp_canonicalLog`, `canonicalLog_conj`, `hasSum_canonicalLog`.
- M01 is not needed.
- Mathlib:
  - FTC / integration by parts: `intervalIntegral.integral_eq_sub_of_hasDerivAt`, `intervalIntegral.integral_mul_deriv_eq_deriv_mul`, `intervalIntegral.integral_hasDerivAt_right`, `intervalIntegral.integral_of_le`, `MeasureTheory.integral_integral_swap` (Fubini on a triangle, alternative route);
  - partitions: `MeasureTheory.hasSum_integral_iUnion`, `MeasureTheory.integral_iUnion`, `Int.floor_le`, `Int.lt_floor_add_one`, `Continuous.surjective` (for `M : ℝ → ℝ`), `csInf_mem` / `IsClosed.csInf_mem`;
  - `integral_univ_inv_one_add_mul_sq` (`∫ (1 + (b x)²)⁻¹ = π/|b|`), `integrable_inv_one_add_mul_sq`;
  - differentiation under the integral: `hasDerivAt_integral_of_dominated_loc_of_deriv_le`;
  - `integral_conj` (`∫ conj f = conj ∫ f`), `Complex.div_ofReal_re`;
  - `MeromorphicOn.intervalIntegrable_log_norm`, `MeromorphicOn.intervalIntegrable_log` (local integrability of log singularities);
  - complex log: `Complex.exp_log`, `Complex.log_conj`, `Complex.norm_log_one_add_sub_self_le` (`‖log(1+z) − z‖ ≤ ‖z‖²/(2(1−‖z‖))`), `Real.one_sub_inv_le_log_of_pos`;
  - `Metric.infDist_le_dist_of_mem`, `Metric.le_infDist`;
  - `Real.add_pow_le_pow_mul_pow_of_sq_le_sq` is *not* needed; elementary `Real.log_le_log`, `Real.log_nonneg`.

**Used by:** M13 (`G = F F_A`, estimate (5); M13 should use the explicit `multF`, `multF_estimate_two` and `log_norm_multF_sub_multU` because it perturbs the zeros of `F`), M14 via M13, and §5 of the paper (not formalized).

---

## 0. The paper

**Lemma 3 (p. 405).** *Suppose `U` is a subharmonic function of the form*
`U(z) = ∫_{−∞}^{∞} [log|1 − z/t| + (1 − χ_{[−1,1]}(t)) Re z/t] m(t) dt + C,`
*`m(t) ≃ 1` and `C` is any real constant. Then there exists an entire function `F` with a separated and real zero set `Γ = {γ_k} ∌ 0` such that*
`|F(z)| e^{−U(z)} ≃ dist(z, Γ)`  (2)
*when `|Im z| ≤ 1`, and otherwise*
`|log F(z) − U(z) − iV(z)| ≤ π‖1/m‖_∞ / |Im z|`  (3)
*for a suitably defined analytic branch of `log F` in respectively `ℂ_0^±`, where `V` is a harmonic conjugate of `U` in `ℂ∖ℝ` such that `V(z) = −V(z̄)` for all `z ∈ ℂ∖ℝ`.*

**Proof (pp. 406–407), as printed.** Partition the real line into disjoint intervals `I_j = [x_j, x_{j+1})`, `j ∈ ℤ`, with `x_0 = 0`, such that `∫_{I_j} m(t) dt = 1` for all `j`, and choose `γ_j ∈ I_j` so that `γ_j = ∫_{I_j} t m(t) dt`. The condition `m ≃ 1` ensures `|I_j| ≃ 1` and that `Γ = {γ_j}` is separated. Let `δ_{γ_j}` be the point mass at `γ_j`, `ν = Σ_j δ_{γ_j}`, `dμ = dν − m dt`. We choose `F` such that
`log|F(z)| = U(z) + Σ_j ∫_{x_j}^{x_{j+1}} log|1 − z/t| dμ(t)`,
where the last sum is convergent, as will become clear shortly. Set `h(x) = ∫_0^x dμ(t)` and `H(x) = ∫_0^x h(t) dt`. Then `h(x_j) = H(x_j) = 0` for all `j`, by the construction of `Γ`, so `h` and `H` are bounded: `‖h‖_∞ ≤ 1`, `‖H‖_∞ ≤ max_j |I_j| ≤ ‖1/m‖_∞`. Integrating twice by parts,
`∫_{x_j}^{x_{j+1}} log|1 − z/t| dμ(t) = Re ∫_{x_j}^{x_{j+1}} H(t)/(z − t)² dt − ∫_{x_j}^{x_{j+1}} H(t)/t² dt`,  (4)
"which immediately implies (2)". (4) also implies (3): `F` is entire with real zeros and `log|F(z)| = log|F(z̄)|`, so `Im log F` can be defined in `ℂ_0^±` with `Im log F(z) = −Im log F(z̄)`. Therefore, since `V(z) = −V(z̄)` (such a `V` exists because `U(z) = U(z̄)`), `log F` may be defined such that
`log F(z) − U(z) − iV(z) = ∫_{−∞}^{∞} H(t)/(z − t)² dt − ∫_{−∞}^{∞} H(t)/t² dt.`
"This identity implies (3)." ∎

**Use of (3) (p. 412).** With `m = ε/π − m_{Λ'}`, (3) gives `|b_{k,1}/b_{k,0}| ≤ exp(π²/(A(ε − π‖m_{Λ'}‖_∞))) − 1` at points with `|Im λ_k| ≥ A`. This uses exactly `|log F − U − iV| ≤ π‖1/m‖_∞/|Im z|` with `‖1/m‖_∞ ≤ π/(ε − π‖m_{Λ'}‖_∞)`; the constant `C` in `U` is irrelevant there.

---

## 1. Detailed proof

Throughout, `m : ℝ → ℝ` is measurable with `0 < a ≤ m ≤ b` (`IsMultWeight m a b`); in particular `a ≤ b`. All constants depend only on `a, b`. Notation: `M(x) = ∫_0^x m`, `I_j = [x_j, x_{j+1})`, `|I_j| = x_{j+1} − x_j`, `γ_j` the barycentre, `Γ = {γ_j}`, `j(x) = ⌊M(x)⌋`. For a function `g` near `Ī_j` set

`E_j(g) := g(γ_j) − ∫_{I_j} g(t) m(t) dt`  (`multErr m g j`),

which is the paper's `∫_{I_j} g dμ` (`μ = Σδ_{γ_j} − m dt`). Two functions recur: `ℓ(t) = log|t|` and `g_z(t) = log|t − z|`.

### 1.1 The primitive and the partition (`Partition.lean`)

**Lemma 1.1** (`IsMultWeight.intervalIntegrable`, `multPrim_sub_bounds`, `continuous_multPrim`, `strictMono_multPrim`). `m` is locally integrable; for `x ≤ y`, `a(y − x) ≤ M(y) − M(x) ≤ b(y − x)`. Hence `M` is continuous, strictly increasing, `M(x) → ±∞` as `x → ±∞`, so `M : ℝ → ℝ` is a bijection (`Continuous.surjective`).

*Proof.* `m` is bounded and measurable. `M(y) − M(x) = ∫_x^y m` and `a ≤ m ≤ b`. ∎

**Lemma 1.2** (`multPrim_multPt`, `multPt_zero`, `strictMono_multPt`, `integral_multPt`, `multPt_succ_sub_bounds`, `abs_multPt_ge`). Define `x_j := sInf {x : j ≤ M(x)}`. Then `M(x_j) = j`, `x_0 = 0`, `x_j` is strictly increasing, `∫_{I_j} m = 1`, `1/b ≤ |I_j| ≤ 1/a`, and `|x_j| ≥ |j|/b`.

*Proof.* The set `{x : j ≤ M(x)}` is `[M⁻¹(j), ∞)` (closed, nonempty, bounded below), so its infimum is `M⁻¹(j)`. `M(0) = 0` gives `x_0 = 0`. `1 = M(x_{j+1}) − M(x_j) ∈ [a|I_j|, b|I_j|]`. `|j| = |M(x_j) − M(0)| ≤ b|x_j|`. ∎

**Lemma 1.3** (`multIdx_mem`, `multIdx_eq_iff`). With `j(x) = ⌊M(x)⌋`: `x ∈ [x_{j(x)}, x_{j(x)+1})`, and `j(x) = j ⟺ x ∈ I_j`. In particular the `I_j` are pairwise disjoint and cover `ℝ`.

*Proof.* `j ≤ M(x) < j + 1 ⟺ M(x_j) ≤ M(x) < M(x_{j+1})`, and `M` is strictly increasing. ∎

### 1.2 The barycentres (`Partition.lean`)

**Lemma 1.4** (`multBary_mem`). `x_j + a/(2b²) ≤ γ_j ≤ x_{j+1} − a/(2b²)`.

*Proof.* Since `∫_{I_j} m = 1`, `γ_j − x_j = ∫_{I_j} (t − x_j) m(t) dt ≥ a ∫_{I_j} (t − x_j) dt = a|I_j|²/2 ≥ a/(2b²)`, and symmetrically `x_{j+1} − γ_j = ∫_{I_j} (x_{j+1} − t) m ≥ a|I_j|²/2`. ∎

So the barycentre lies at distance `≥ (a/2)|I_j|² ≥ (a/(2b))|I_j|` from the endpoints: the `c(a,b)|I_j|` of the task description, with `c = a/(2b)`.

**Lemma 1.5** (`multBary_sub_ge`, `strictMono_multBary`, `zero_notMem_multGamma`, `isSeparated_multGamma`, `summable_multBary_inv_sq`).
1. For `j < k`, `γ_k − γ_j ≥ (x_{j+1} − γ_j) + (γ_k − x_k) ≥ a/b²` (since `x_{j+1} ≤ x_k`).
2. `0 ∉ Γ`: for `j ≥ 0`, `γ_j > x_j ≥ x_0 = 0`; for `j ≤ −1`, `γ_j < x_{j+1} ≤ x_0 = 0`.
3. `Γ ⊆ ℂ` is separated for `σ`: `σ(γ_j, γ_k) ≥ (a/b²)/(1 + a/b²)`.
4. `Σ_j γ_j^{−2} < ∞`: `|γ_j| ≥ min(|x_j|, |x_{j+1}|) ≥ (|j| − 1)/b` and `γ_j ≠ 0`.

**Lemma 1.6** (`norm_sub_multBary_far`). Let `z ∈ ℂ`, `k = j(Re z)`. If `j ≥ k + 2` then `|z − γ_{k+1}| ≤ |z − γ_j|`; if `j ≤ k − 2` then `|z − γ_{k−1}| ≤ |z − γ_j|`. Hence the nearest point of `Γ` to `z` is one of `γ_{k−1}, γ_k, γ_{k+1}`.

*Proof.* `x = Re z < x_{k+1} < γ_{k+1} < γ_j`, so `|x − γ_{k+1}| < |x − γ_j|`, and the imaginary parts of `z − γ` agree. Symmetric for `j ≤ k − 2`. ∎

### 1.3 The Peano kernel (`Partition.lean`)

On `Ī_j` define

`H_j(x) := (x − γ_j)⁺ − ∫_{x_j}^x (x − t) m(t) dt`  (`multPeanoLoc m j x`),

and globally `H(x) := H_{j(x)}(x)` (`multPeanoH`). This is the paper's `H = ∫_0^x h` with `h = ∫_0^x dμ`: on `I_j`, `h(x) = 1_{x > γ_j} − ∫_{x_j}^x m` (because `h(x_j) = 0`), and integrating from `x_j`, `∫_{x_j}^x h = (x − γ_j)⁺ − ∫_{x_j}^x (x − t) m(t) dt` (Fubini, `∫_{x_j}^x ∫_{x_j}^s m(t) dt ds = ∫_{x_j}^x (x − t) m(t) dt`). The global identity `H(x) = ∫_0^x h` then follows from `H_j(x_j) = 0`; Lean never needs `h` or `μ`.

**Lemma 1.7** (`multPeanoLoc_endpoints`). `H_j(x_j) = 0` and `H_j(x_{j+1}) = 0`.

*Proof.* `x_j < γ_j` gives `H_j(x_j) = 0 − 0`. `H_j(x_{j+1}) = (x_{j+1} − γ_j) − x_{j+1}∫_{I_j} m + ∫_{I_j} t m = x_{j+1} − γ_j − x_{j+1} + γ_j = 0`. This is the only place where the choice of `γ_j` as barycentre is used. ∎

**Lemma 1.8** (`abs_multPeanoLoc_le`, `abs_multPeanoH_le`, `multPeanoH_eq`, `measurable_multPeanoH`). For `x ∈ Ī_j`: `|H_j(x)| ≤ min(x − x_j, x_{j+1} − x) ≤ |I_j|/2 ≤ 1/(2a)`. Hence `‖H‖_∞ ≤ 1/(2a)`. On `Ī_j`, `H = H_j` (at `x = x_{j+1}` both vanish). `H` is measurable.

*Proof.* Let `h_j(s) = 1_{s > γ_j} − ∫_{x_j}^s m ∈ [−1, 1]`. A direct computation (Fubini on `{x_j ≤ t ≤ s ≤ x}`) gives `H_j(x) = ∫_{x_j}^x h_j`, and by Lemma 1.7 also `H_j(x) = −∫_x^{x_{j+1}} h_j`. Hence `|H_j(x)| ≤ x − x_j` and `|H_j(x)| ≤ x_{j+1} − x`. Explicitly: for `x ≤ γ_j`, `H_j(x) = −∫_{x_j}^x (x − t) m(t) dt ≤ 0`; for `x ≥ γ_j`, `H_j(x) = −∫_x^{x_{j+1}} (t − x) m(t) dt ≤ 0`. Lean may prove the two bounds from these two closed forms directly (`(x − t) ≤ x − x_j` and `∫ m ≤ 1`, resp. `(t − x) ≤ x_{j+1} − x`), plus the cross bounds from `H_j(x) = ∫_{x_j}^x h_j = −∫_x^{x_{j+1}} h_j`. Measurability: `H` is a countable piecewise combination of continuous functions over the measurable pieces `I_j`. ∎

(The paper's `‖H‖_∞ ≤ max|I_j| ≤ ‖1/m‖_∞` is a factor 2 weaker. Also `H ≤ 0` everywhere, so `c₀ := ∫ H/t² < 0`; e.g. `m ≡ 1`: `H(j + s) = −min(s, 1−s)²/2`.)

**Lemma 1.9** (`multErr_eq_integral_peano`, the paper's (4) on `I_j`). If `g` has derivative `g'` on `Ī_j`, `g'` has derivative `g''` on `Ī_j`, and `g''` is integrable on `I_j`, then

`E_j(g) = g(γ_j) − ∫_{I_j} g m = ∫_{I_j} H_j(t) g''(t) dt.`

*Proof.* Two routes.
(a) *Integration by parts twice* (the paper's route). Split `Ī_j` at `γ_j`. On `[x_j, γ_j]`, `H_j' = −∫_{x_j}^t m =: −m_j(t)` and on `[γ_j, x_{j+1}]`, `H_j' = 1 − m_j(t)` (FTC: `intervalIntegral.integral_hasDerivAt_right` needs continuity of `m`; since `m` is only measurable, use instead `H_j(x) = ∫_{x_j}^x h` with `h ∈ L^∞` and the a.e. version, or route (b)). `∫ H_j g'' = [H_j g']_{x_j}^{x_{j+1}} − ∫ h g' = −∫ h g'` by Lemma 1.7, and `∫_{I_j} h g' = ∫_{γ_j}^{x_{j+1}} g' − ∫_{I_j} m_j g' = g(x_{j+1}) − g(γ_j) − [m_j g]_{x_j}^{x_{j+1}} + ∫_{I_j} m g = −g(γ_j) + ∫ m g`, using `m_j(x_{j+1}) = 1`, `m_j(x_j) = 0`.
(b) *Fubini on a triangle* (recommended in Lean, no derivative of `H` needed). Write `ξ = x_{j+1}`. Taylor with integral remainder at the right endpoint: `g(s) = g(ξ) − g'(ξ)(ξ − s) + ∫_s^ξ (t − s) g''(t) dt` (two applications of `intervalIntegral.integral_eq_sub_of_hasDerivAt` and one integration by parts with the smooth factor `t − s`). Then
`∫_{I_j} H_j g'' = ∫_{γ_j}^{ξ} (t − γ_j) g''(t) dt − ∫_{I_j} ∫_{x_j}^t (t − s) m(s) ds g''(t) dt.`
The first term is `g(γ_j) − g(ξ) + g'(ξ)(ξ − γ_j)` (Taylor at `s = γ_j`). The second, by Fubini on `{x_j ≤ s ≤ t ≤ ξ}`, is `∫_{I_j} m(s) ∫_s^ξ (t − s) g''(t) dt ds = ∫_{I_j} m(s) [g(s) − g(ξ) + g'(ξ)(ξ − s)] ds = ∫ g m − g(ξ) + g'(ξ)(ξ − γ_j)` (using `∫ m = 1`, `∫ s m = γ_j`). The difference is `g(γ_j) − ∫ g m`. ∎

**Corollary 1.10** (`abs_multErr_le`). Under the same hypotheses, `|E_j(g)| ≤ (1/(2a)) ∫_{I_j} |g''|`.

### 1.4 The potential `U` (`Potential.lean`)

Write `U = multU m C`, `u_z(t) := [log|1 − z/t| + (1 − χ_{[−1,1]}(t)) Re(z/t)] m(t)` (`multUIntegrand`), so `U(z) = ∫ u_z + C` (`multU_eq`, `rfl`). Lean junk: at `t = 0`, `z/0 = 0` and `u_z(0) = 0`; at `t = z ∈ ℝ`, `log 0 = 0`. Both are single points.

**Lemma 1.11** (`integrable_multUIntegrand`). For every `z ∈ ℂ`, `u_z ∈ L¹(ℝ)`.

*Proof.* Measurability is clear. Let `R = 2|z| + 2`.
- `|t| ≥ R`: here `χ = 0` and `w = z/t` has `|w| ≤ 1/2`, and `log|1 − w| + Re w = Re(Log(1 − w) + w)`, so by `Complex.norm_log_one_add_sub_self_le` (applied to `−w`) `|log|1 − w| + Re w| ≤ |w|²/(2(1 − |w|)) ≤ |w|²`. Thus `|u_z(t)| ≤ b|z|²/t²`.
- `|t| ≤ R`: for `t ∉ {0, z}`, `log|1 − z/t| = log|t − z| − log|t|`; `log|t| ≤ log R`, `log|t − z| ∈ [log|t − Re z|, log(R + |z|)]`; `t ↦ log|t − c|` is integrable on bounded intervals; `|(1 − χ) Re(z/t)| ≤ |z|`. ∎

**Lemma 1.12** (`multU_conj`). `U(z̄) = U(z)` for every `z` (no hypothesis): `|1 − z̄/t| = |conj(1 − z/t)|` and `Re(z̄/t) = Re(z/t)` for real `t`.

**Lemma 1.13** (`hasSum_multU`). `Σ_j ∫_{I_j} u_z = U(z) − C`.

*Proof.* `hasSum_integral_iUnion` for the pairwise disjoint measurable sets `I_j` covering `ℝ` (Lemma 1.3), with `u_z` integrable; then `∫_{Ico} = ∫_{x_j}^{x_{j+1}}` (`intervalIntegral.integral_of_le`, endpoints are null). ∎

**Definitions.** `c_j := 1/γ_j − ∫_{I_j} (1 − χ_{[−1,1]}(t)) t⁻¹ m(t) dt` (`multLinCoeff`), `κ := Σ_j c_j` (`multKappa`), `Σ_j E_j(ℓ)` (`multLogConst`).

**Lemma 1.14** (`summable_multLinCoeff`). `Σ_j |c_j| < ∞`.

*Proof.* Only finitely many `I_j` meet `[−1, 1]` (`|I_j| ≥ 1/b`, Lemma 1.2); their `c_j` are finite (`γ_j ≠ 0`, `|t⁻¹(1 − χ)| ≤ 1`). For the others, `χ = 0` on `I_j`, and with `∫ m = 1`, `∫ (t − γ_j) m = 0`:
`c_j = ∫_{I_j} (1/γ_j − 1/t) m = ∫ (t − γ_j)/(γ_j t) m − ∫ (t − γ_j)/γ_j² m = −∫_{I_j} (t − γ_j)² m(t)/(γ_j² t) dt,`
so `|c_j| ≤ b|I_j|³/(γ_j² min_{I_j}|t|) ≤ (b/a³)/(γ_j² min_{I_j}|t|) = O(|j|^{−3})` by Lemma 1.5(4) and `|x_j| ≥ |j|/b`. ∎

**Lemma 1.15** (`summable_multErr_log`, `summable_multErr_logDist`).
1. `Σ_j |E_j(ℓ)| < ∞`: for `j ∉ {−1, 0}`, `I_j ⊆ {|t| ≥ 1/b}` (since `x_1 ≥ 1/b`, `x_{−1} ≤ −1/b`), `ℓ'' = −t^{−2}` there, and Corollary 1.10 gives `Σ_{j ∉ {−1,0}} |E_j(ℓ)| ≤ (1/(2a)) ∫_{|t| ≥ 1/b} t^{−2} dt = b/a`.
2. For every `z`, `Σ_j |E_j(g_z)| < ∞`: with `k = j(Re z)`, for `|j − k| ≥ 2` the interval `I_j` lies in `{|t − Re z| ≥ 1/b}` (a whole interval `I_{k±1}` separates them), `g_z'' = −Re (t − z)^{−2}`, `|g_z''(t)| ≤ (t − Re z)^{−2}`, so `Σ_{|j−k|≥2} |E_j(g_z)| ≤ (1/(2a)) · 2b = b/a`; the three remaining terms are finite. ∎

**Lemma 1.16** (`multErr_decomp`). For `z ≠ γ_j`:
`log|1 − z/γ_j| + Re z/γ_j − ∫_{I_j} u_z = E_j(g_z) − E_j(ℓ) + c_j Re z.`

*Proof.* `log|1 − z/γ_j| = g_z(γ_j) − ℓ(γ_j)` (`γ_j ≠ 0`, `z ≠ γ_j`); `log|1 − z/t| = g_z(t) − ℓ(t)` for `t ∉ {0, z}` (a null set); `Re(z/t) = Re z/t` (`Complex.div_ofReal_re`); each piece is integrable on `I_j`. ∎

### 1.5 The function `G` (`Potential.lean`)

`G(z) := ∫_ℝ H(t)/(z − t)² dt` (`multG`).

**Lemma 1.17** (`norm_multG_le`). For `Im z = y ≠ 0`: `|G(z)| ≤ π/(2a|y|)`.

*Proof.* `|G(z)| ≤ (1/(2a)) ∫ dt/((t − x)² + y²) = (1/(2a)) · π/|y|` (`integral_univ_inv_one_add_mul_sq` after translation and scaling: `∫ dt/((t−x)² + y²) = y^{−2} ∫ (1 + (s/y)²)^{−1} ds = π/|y|`). ∎

**Lemma 1.18** (`differentiableOn_multG`, `multG_conj`). `G` is holomorphic on `ℂ ∖ ℝ`; `G(z̄) = conj G(z)` for all `z` (`H` real, `integral_conj`; no hypothesis needed since `integral_conj` holds for non-integrable functions too).

*Proof of holomorphy.* `hasDerivAt_integral_of_dominated_loc_of_deriv_le` on the ball `B(z₀, |y₀|/2)`: the `z`-derivative `−2H(t)(z − t)^{−3}` is bounded by `(1/a)·8/((t − x₀)² + y₀²/4)^{3/2}`, integrable in `t`; measurability from `measurable_multPeanoH`. ∎

**Lemma 1.19** (`hasSum_multErr_logDist`, the paper's (4) summed, **sign corrected**). For `Im z ≠ 0`: `Σ_j E_j(g_z) = −Re G(z)`.

*Proof.* `g_z(t) = ½ log((t − x)² + y²)` is `C^∞` on `ℝ` with `g_z' = Re (t − z)^{−1} = (t − x)/((t − x)² + y²)` and `g_z'' = −Re (t − z)^{−2} = −Re (z − t)^{−2}`. By Lemma 1.9 and `H = H_j` on `I_j` (Lemma 1.8), `E_j(g_z) = −Re ∫_{I_j} H(t)/(z − t)² dt`. Sum with `hasSum_integral_iUnion` (`t ↦ H(t)/(z − t)²` is integrable). ∎

The same computation with `ℓ'' = −t^{−2}` would give `E_j(ℓ) = −∫_{I_j} H/t²` for `j ∉ {−1, 0}`, and also for `j ∈ {−1, 0}` by a limiting argument (`|H(t)| ≤ b t²/2` near `0`); this is `multLogConst_eq : Σ_j E_j(ℓ) = −∫ H/t² = −c₀`. It is **documentation only** (README §4); the proof of Lemma 3 never needs to identify the constant.

**Sign of (4).** The paper's (4) reads `∫_{I_j} log|1 − z/t| dμ = Re ∫ H/(z−t)² − ∫ H/t²`. Two integrations by parts give `∫ f dμ = ∫ f'' H` (two minus signs), and `f'' = ∂_t² (log|t − z| − log|t|) = −Re (z − t)^{−2} + t^{−2}`, so the correct identity is
`∫_{I_j} log|1 − z/t| dμ(t) = ∫_{I_j} H(t)/t² dt − Re ∫_{I_j} H(t)/(z − t)² dt.`
Numerical check (`m ≡ 1`, `I_3 = [3, 4)`, `γ = 3.5`, `z = 1 + i`): left side `7.4156·10⁻⁴`, `∫H/t² − Re∫H/(z−t)² = 7.4156·10⁻⁴`, the printed right side `−7.4156·10⁻⁴`. The sign is immaterial for (2) and (3), which only use absolute values.

### 1.6 The multiplier `F` and the main identity (`Main.lean`)

Let `Γ_ℂ = ofReal '' Γ` (`multGammaC`), `β := C + Σ_j E_j(ℓ)` (`multBeta`), and

`F(z) := e^{−κz + β} P(z)`, `P := canonicalProd Γ_ℂ (w ↦ w⁻¹) = ∏_j (1 − z/γ_j) e^{z/γ_j}`  (`multF`).

**Lemma 1.20** (`isGenusOneData_multGammaC`, `differentiable_multF`, `multF_eq_zero_iff`, `multF_conj`). `IsGenusOneData Γ_ℂ (·⁻¹)` (Lemma 1.5: `0 ∉ Γ`, `Σ γ_j^{−2} < ∞` reindexed along the injective `j ↦ γ_j`, and `c_a − a⁻¹ = 0`). Hence `F` is entire, `F(z) = 0 ⟺ z ∈ Γ`, and `F(z̄) = conj F(z)` (`canonicalProd_conj`; `κ, β` real).

**Lemma 1.21** (`log_norm_multF_sub_multU`, **main identity**). For `z ∉ Γ`:
`log|F(z)| − U(z) = Σ_j E_j(g_z).`

*Proof.* By `hasSum_log_norm_canonicalProd` (reindexed to `ℤ`), `log|F(z)| = −κ Re z + β + Σ_j [log|1 − z/γ_j| + Re z/γ_j]`. By Lemma 1.13, `U(z) − C = Σ_j ∫_{I_j} u_z`. Subtract termwise (all series converge) and use Lemma 1.16:
`log|F| − U = −κ Re z + β − C + Σ_j [E_j(g_z) − E_j(ℓ) + c_j Re z] = Σ_j E_j(g_z) + (β − C − Σ_j E_j(ℓ)) + (Σ_j c_j − κ) Re z = Σ_j E_j(g_z).` ∎

This realises both normalisations:
- the **linear factor** `e^{−κz}`: the paper's choice `log|F| = U + Σ_j ∫_{I_j} log|1 − z/t| dμ` is `log|F| = C + Σ_j [log|1 − z/γ_j| + Re z/γ_j] − κ Re z`, i.e. `F = e^{C − κz} P`; the paper never mentions `κ`, which is finite by Lemma 1.14;
- the **constant** `c₀`: the paper's `F` is `e^{C − κz}P`, for which `log|F| − U = Σ_j E_j(g_z) − Σ_j E_j(ℓ) = −Re G + c₀` off `ℝ`. Our `F` has the extra factor `e^{Σ_j E_j(ℓ)} = e^{−c₀}`.

**Corollary 1.22** (`log_norm_multF_sub_multU_eq_multG`). For `Im z ≠ 0`: `log|F(z)| − U(z) = −Re G(z)` (Lemmas 1.19, 1.21).

### 1.7 Estimate (2) (`Main.lean`)

**Lemma 1.23** (`exists_abs_sum_multErr_sub_log_infDist_le`). There is `K = K(a, b)` with
`|Σ_j E_j(g_z) − log dist(z, Γ)| ≤ K` for `|Im z| ≤ 1`, `z ∉ Γ`.

*Proof.* Let `z = x + iy`, `k = j(x)`, `N = {k−1, k, k+1}`.
1. *Far terms.* As in Lemma 1.15(2), `|Σ_{j ∉ N} E_j(g_z)| ≤ b/a`.
2. *Near integrals.* For `j ∈ N` and `t ∈ I_j`: `|t − z| ≤ |t − x| + 1 ≤ 3/a + 1`, so `∫_{I_j} g_z m ≤ log(1 + 3/a)` (`∫ m = 1`). And `g_z(t) ≥ log|t − x| ≥ −log⁻|t − x|`, so `∫_{I_j} g_z m ≥ −b ∫_ℝ log⁻|s| ds = −2b`. Hence `|∫_{I_j} g_z m| ≤ K₁ := log(1 + 3/a) + 2b`.
3. *Near point values.* Let `j* ∈ N` minimise `|γ_j − z|` over `N`. By Lemma 1.6, `|γ_{j*} − z| ≤ |γ − z|` for all `γ ∈ Γ`, so `dist(z, Γ) = |γ_{j*} − z|` (`Metric.infDist_le_dist_of_mem` and `Metric.le_infDist`). For `j ∈ N ∖ {j*}`: `2|γ_j − z| ≥ |γ_j − z| + |γ_{j*} − z| ≥ |γ_j − γ_{j*}| ≥ a/b²` and `|γ_j − z| ≤ 3/a + 1`, so `|log|γ_j − z|| ≤ K₂ := max(|log(a/(2b²))|, log(1 + 3/a))`.
Total: `Σ_j E_j(g_z) = log dist(z, Γ) + R` with `|R| ≤ K := b/a + 3K₁ + 2K₂`. ∎

**Theorem 1.24** (`multF_estimate_two`). With `c₁ = e^{−K}`, `c₂ = e^{K}`: `c₁ dist(z, Γ) ≤ |F(z)| e^{−U(z)} ≤ c₂ dist(z, Γ)` for `|Im z| ≤ 1`.

*Proof.* For `z ∈ Γ` both sides vanish (`F(z) = 0`, `dist = 0`). Otherwise `|F|e^{−U} = exp(log|F| − U) = exp(Σ_j E_j(g_z))` (Lemma 1.21) and Lemma 1.23. ∎

The constants depend on `a, b` only, not on `C` (as the paper's `≃` suggests).

### 1.8 The branch `L`, the conjugate `V`, estimate (3) (`Main.lean`)

`L(z) := −κz + β + canonicalLog Γ_ℂ (·⁻¹) z = −κz + β + Σ_j [Log(1 − z/γ_j) + z/γ_j]` (`multL`, principal `Log`), and `V(z) := Im(L(z) + G(z))` for `Im z ≠ 0`, `V(x) := 0` on `ℝ` (`multV`).

**Lemma 1.25** (`differentiableOn_multL`, `exp_multL`, `multL_conj`). On `ℂ ∖ ℝ`: `L` is holomorphic, `e^L = F`, `L(z̄) = conj L(z)`.

*Proof.* For real `γ ≠ 0` and `Im z ≠ 0`, `Im(1 − z/γ) = −Im z/γ ≠ 0`, so `1 − z/γ ∈ slitPlane` (`one_sub_div_mem_slitPlane`). Apply `differentiableOn_canonicalLog` (open set `{Im ≠ 0}`), `exp_canonicalLog`, `canonicalLog_conj`; `κ, β` real. ∎

This replaces the paper's "Im log F can be defined in `ℂ_0^±` with `Im log F(z) = −Im log F(z̄)`" by an explicit branch, avoiding logarithms on simply connected domains (which Mathlib lacks in usable form).

**Lemma 1.26** (`multU_add_I_mul_multV`, `multV_conj`, `differentiableOn_multU_add_I_mul_multV`). On `ℂ ∖ ℝ`, `U + iV = L + G`; hence `U + iV` is holomorphic there and `V` is a harmonic conjugate of `U`. `V(z̄) = −V(z)` for **all** `z` (on `ℝ` both sides are `0`).

*Proof.* `Re L = log|e^L| = log|F|` (`F ≠ 0` off `ℝ`), and `log|F| + Re G = U` (Corollary 1.22). So `Re(L + G) = U` and `Im(L + G) = V` by definition. Symmetry: `L(z̄) + G(z̄) = conj(L(z) + G(z))` (Lemmas 1.18, 1.25). ∎

In particular **harmonicity of `U` off `ℝ` is never proved separately**: it is a consequence of `U = Re(L + G)`.

**Theorem 1.27** (`multF_estimate_three`). For `Im z ≠ 0`: `|L(z) − U(z) − iV(z)| = |G(z)| ≤ π/(2a|Im z|)`.

**Theorem 1.28** (`lemma3`). Take `F = multF m C`, `Γ = multGamma m`, `V = multV m C`, `L = multL m C`; use `IsMultWeight m a b` from the hypotheses; `π/(2a|y|) ≤ π/(a|y|)`. ∎

---

## 2. Lean statements

Generated verbatim from the scaffold (proofs `sorry` removed; `IsMultWeight.le_b` and `multU_eq` are proved). Namespace `OCS`; `open MeasureTheory Metric Set Complex Filter Topology`, `open scoped ENNReal NNReal ComplexConjugate`.

### 2.1 `Lemma3/Partition.lean` (imports `OrtegaCerdaSeip.Defs`)

```lean
/-- The hypotheses of Lemma 3 on the weight: `m` measurable and `0 < a ≤ m ≤ b`. -/
structure IsMultWeight (m : ℝ → ℝ) (a b : ℝ) : Prop where
  measurable : Measurable m
  pos : 0 < a
  le : ∀ t, a ≤ m t
  ge : ∀ t, m t ≤ b

/-- `M(x) = ∫_0^x m`. -/
def multPrim (m : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..x, m t

/-- The partition points `x_j = M⁻¹(j)`. -/
def multPt (m : ℝ → ℝ) (j : ℤ) : ℝ :=
  sInf {x : ℝ | (j : ℝ) ≤ multPrim m x}

/-- The index of the interval containing `x`: `j(x) = ⌊M(x)⌋`, so `x ∈ I_{j(x)}`. -/
def multIdx (m : ℝ → ℝ) (x : ℝ) : ℤ :=
  ⌊multPrim m x⌋

/-- The barycentre `γ_j = ∫_{I_j} t m(t) dt`. -/
def multBary (m : ℝ → ℝ) (j : ℤ) : ℝ :=
  ∫ t in multPt m j..multPt m (j + 1), t * m t

/-- The zero set `Γ = {γ_j : j ∈ ℤ}`. -/
def multGamma (m : ℝ → ℝ) : Set ℝ :=
  range (multBary m)

/-- The Peano kernel on `I_j`: `H_j(x) = (x − γ_j)⁺ − ∫_{x_j}^x (x − t) m(t) dt`. -/
def multPeanoLoc (m : ℝ → ℝ) (j : ℤ) (x : ℝ) : ℝ :=
  max (x - multBary m j) 0 - ∫ t in multPt m j..x, (x - t) * m t

/-- The global Peano kernel `H(x) = H_{j(x)}(x)`, the paper's `H = ∫_0^x h`. -/
def multPeanoH (m : ℝ → ℝ) (x : ℝ) : ℝ :=
  multPeanoLoc m (multIdx m x) x

/-- The local error functional `E_j(g) = g(γ_j) − ∫_{I_j} g m`; the paper's
`∫_{I_j} g dμ` with `μ = ∑ δ_{γ_j} − m dt`. -/
def multErr (m : ℝ → ℝ) (g : ℝ → ℝ) (j : ℤ) : ℝ :=
  g (multBary m j) - ∫ t in multPt m j..multPt m (j + 1), g t * m t

theorem IsMultWeight.le_b {m : ℝ → ℝ} {a b : ℝ} (hw : IsMultWeight m a b) : a ≤ b :=
  (hw.le 0).trans (hw.ge 0)

theorem IsMultWeight.intervalIntegrable {m : ℝ → ℝ} {a b : ℝ} (hw : IsMultWeight m a b)
    (x y : ℝ) : IntervalIntegrable m volume x y

theorem multPrim_sub_bounds {m : ℝ → ℝ} {a b : ℝ} (hw : IsMultWeight m a b) {x y : ℝ}
    (hxy : x ≤ y) :
    a * (y - x) ≤ multPrim m y - multPrim m x ∧ multPrim m y - multPrim m x ≤ b * (y - x)

theorem continuous_multPrim {m : ℝ → ℝ} {a b : ℝ} (hw : IsMultWeight m a b) :
    Continuous (multPrim m)

theorem strictMono_multPrim {m : ℝ → ℝ} {a b : ℝ} (hw : IsMultWeight m a b) :
    StrictMono (multPrim m)

theorem multPrim_multPt {m : ℝ → ℝ} {a b : ℝ} (hw : IsMultWeight m a b) (j : ℤ) :
    multPrim m (multPt m j) = j

theorem multPt_zero {m : ℝ → ℝ} {a b : ℝ} (hw : IsMultWeight m a b) : multPt m 0 = 0

theorem strictMono_multPt {m : ℝ → ℝ} {a b : ℝ} (hw : IsMultWeight m a b) :
    StrictMono (multPt m)

/-- `∫_{I_j} m = 1`. -/
theorem integral_multPt {m : ℝ → ℝ} {a b : ℝ} (hw : IsMultWeight m a b) (j : ℤ) :
    ∫ t in multPt m j..multPt m (j + 1), m t = 1

/-- `1/b ≤ |I_j| ≤ 1/a`. -/
theorem multPt_succ_sub_bounds {m : ℝ → ℝ} {a b : ℝ} (hw : IsMultWeight m a b) (j : ℤ) :
    1 / b ≤ multPt m (j + 1) - multPt m j ∧ multPt m (j + 1) - multPt m j ≤ 1 / a

/-- `|x_j| ≥ |j|/b`. -/
theorem abs_multPt_ge {m : ℝ → ℝ} {a b : ℝ} (hw : IsMultWeight m a b) (j : ℤ) :
    |(j : ℝ)| / b ≤ |multPt m j|

/-- `x ∈ I_{j(x)} = [x_{j(x)}, x_{j(x)+1})`. -/
theorem multIdx_mem {m : ℝ → ℝ} {a b : ℝ} (hw : IsMultWeight m a b) (x : ℝ) :
    multPt m (multIdx m x) ≤ x ∧ x < multPt m (multIdx m x + 1)

theorem multIdx_eq_iff {m : ℝ → ℝ} {a b : ℝ} (hw : IsMultWeight m a b) {x : ℝ} {j : ℤ} :
    multIdx m x = j ↔ x ∈ Ico (multPt m j) (multPt m (j + 1))

/-- `γ_j` is at distance `≥ a/(2b²)` from both endpoints of `I_j`. -/
theorem multBary_mem {m : ℝ → ℝ} {a b : ℝ} (hw : IsMultWeight m a b) (j : ℤ) :
    multPt m j + a / (2 * b ^ 2) ≤ multBary m j ∧
      multBary m j + a / (2 * b ^ 2) ≤ multPt m (j + 1)

/-- `γ_k − γ_j ≥ a/b²` for `j < k`. -/
theorem multBary_sub_ge {m : ℝ → ℝ} {a b : ℝ} (hw : IsMultWeight m a b) {j k : ℤ} (hjk : j < k) :
    a / b ^ 2 ≤ multBary m k - multBary m j

theorem strictMono_multBary {m : ℝ → ℝ} {a b : ℝ} (hw : IsMultWeight m a b) :
    StrictMono (multBary m)

/-- `0 ∉ Γ` (`0 = x_0` is an endpoint, `γ_j` is interior). -/
theorem zero_notMem_multGamma {m : ℝ → ℝ} {a b : ℝ} (hw : IsMultWeight m a b) :
    (0 : ℝ) ∉ multGamma m

/-- `Γ` is separated (for the paper's `σ`). -/
theorem isSeparated_multGamma {m : ℝ → ℝ} {a b : ℝ} (hw : IsMultWeight m a b) :
    IsSeparated ((fun t : ℝ ↦ (t : ℂ)) '' multGamma m)

/-- `∑_j γ_j⁻² < ∞`. -/
theorem summable_multBary_inv_sq {m : ℝ → ℝ} {a b : ℝ} (hw : IsMultWeight m a b) :
    Summable fun j : ℤ ↦ (multBary m j)⁻¹ ^ 2

/-- The nearest points of `Γ` to `z` with `Re z ∈ I_k` are among `γ_{k−1}, γ_k, γ_{k+1}`:
every `γ_j` with `|j − k| ≥ 2` is farther than one of them. -/
theorem norm_sub_multBary_far {m : ℝ → ℝ} {a b : ℝ} (hw : IsMultWeight m a b) (z : ℂ) {j : ℤ}
    (hj : 2 ≤ |j - multIdx m z.re|) :
    (‖z - multBary m (multIdx m z.re + 1)‖ ≤ ‖z - multBary m j‖ ∧ multIdx m z.re < j) ∨
      (‖z - multBary m (multIdx m z.re - 1)‖ ≤ ‖z - multBary m j‖ ∧ j < multIdx m z.re)

/-- `H(x_j) = 0` on `I_j` (trivial) and `H(x_{j+1}) = 0` (the choice of `γ_j`). -/
theorem multPeanoLoc_endpoints {m : ℝ → ℝ} {a b : ℝ} (hw : IsMultWeight m a b) (j : ℤ) :
    multPeanoLoc m j (multPt m j) = 0 ∧ multPeanoLoc m j (multPt m (j + 1)) = 0

/-- `|H| ≤ min(x − x_j, x_{j+1} − x) ≤ |I_j|/2 ≤ 1/(2a)` on `I_j`. -/
theorem abs_multPeanoLoc_le {m : ℝ → ℝ} {a b : ℝ} (hw : IsMultWeight m a b) (j : ℤ) {x : ℝ}
    (hx : x ∈ Icc (multPt m j) (multPt m (j + 1))) : |multPeanoLoc m j x| ≤ 1 / (2 * a)

theorem abs_multPeanoH_le {m : ℝ → ℝ} {a b : ℝ} (hw : IsMultWeight m a b) (x : ℝ) :
    |multPeanoH m x| ≤ 1 / (2 * a)

theorem measurable_multPeanoH {m : ℝ → ℝ} {a b : ℝ} (hw : IsMultWeight m a b) :
    Measurable (multPeanoH m)

/-- On `I_j` the global and the local kernels agree. -/
theorem multPeanoH_eq {m : ℝ → ℝ} {a b : ℝ} (hw : IsMultWeight m a b) {j : ℤ} {x : ℝ}
    (hx : x ∈ Icc (multPt m j) (multPt m (j + 1))) : multPeanoH m x = multPeanoLoc m j x

/-- **The Peano-kernel identity** (the paper's (4) on one interval, "integrating by parts
twice"): `E_j(g) = g(γ_j) − ∫_{I_j} g m = ∫_{I_j} H g''` for `g ∈ C²` near `I_j`. -/
theorem multErr_eq_integral_peano {m : ℝ → ℝ} {a b : ℝ} (hw : IsMultWeight m a b) (j : ℤ)
    {g g' g'' : ℝ → ℝ}
    (hg : ∀ t ∈ Icc (multPt m j) (multPt m (j + 1)), HasDerivAt g (g' t) t)
    (hg' : ∀ t ∈ Icc (multPt m j) (multPt m (j + 1)), HasDerivAt g' (g'' t) t)
    (hg'' : IntervalIntegrable g'' volume (multPt m j) (multPt m (j + 1))) :
    multErr m g j = ∫ t in multPt m j..multPt m (j + 1), multPeanoLoc m j t * g'' t

/-- The Peano bound: `|E_j(g)| ≤ (1/(2a)) ∫_{I_j} |g''|`. -/
theorem abs_multErr_le {m : ℝ → ℝ} {a b : ℝ} (hw : IsMultWeight m a b) (j : ℤ)
    {g g' g'' : ℝ → ℝ}
    (hg : ∀ t ∈ Icc (multPt m j) (multPt m (j + 1)), HasDerivAt g (g' t) t)
    (hg' : ∀ t ∈ Icc (multPt m j) (multPt m (j + 1)), HasDerivAt g' (g'' t) t)
    (hg'' : IntervalIntegrable g'' volume (multPt m j) (multPt m (j + 1))) :
    |multErr m g j| ≤ 1 / (2 * a) * ∫ t in multPt m j..multPt m (j + 1), |g'' t|
```

### 2.2 `Lemma3/Potential.lean` (imports `OrtegaCerdaSeip.Lemma3.Partition`)

```lean
/-- The integrand of `multU`: `[log|1 − z/t| + (1 − χ_{[−1,1]}(t)) Re(z/t)] m(t)`. -/
def multUIntegrand (m : ℝ → ℝ) (z : ℂ) (t : ℝ) : ℝ :=
  (Real.log ‖1 - z / t‖ + (1 - (Icc (-1 : ℝ) 1).indicator 1 t) * (z / t).re) * m t

theorem multU_eq (m : ℝ → ℝ) (C : ℝ) (z : ℂ) :
    multU m C z = (∫ t : ℝ, multUIntegrand m z t) + C := rfl

/-- The linear coefficient `c_j = γ_j⁻¹ − ∫_{I_j} (1 − χ_{[−1,1]}(t)) t⁻¹ m(t) dt`. -/
def multLinCoeff (m : ℝ → ℝ) (j : ℤ) : ℝ :=
  (multBary m j)⁻¹ -
    ∫ t in multPt m j..multPt m (j + 1), (1 - (Icc (-1 : ℝ) 1).indicator 1 t) * t⁻¹ * m t

/-- `κ = ∑_j c_j`. -/
def multKappa (m : ℝ → ℝ) : ℝ :=
  ∑' j : ℤ, multLinCoeff m j

/-- `∑_j E_j(log|·|) = ∑_j (log|γ_j| − ∫_{I_j} log|t| m(t) dt)`; it equals `−c₀ = −∫ H/t²`. -/
def multLogConst (m : ℝ → ℝ) : ℝ :=
  ∑' j : ℤ, multErr m (fun t ↦ Real.log |t|) j

/-- `G(z) = ∫_ℝ H(t)/(z − t)² dt`. -/
def multG (m : ℝ → ℝ) (z : ℂ) : ℂ :=
  ∫ t : ℝ, (multPeanoH m t : ℂ) / (z - t) ^ 2

theorem integrable_multUIntegrand {m : ℝ → ℝ} {a b : ℝ} (hw : IsMultWeight m a b) (z : ℂ) :
    Integrable (multUIntegrand m z)

/-- `U(z̄) = U(z)` (no hypothesis: the integrands agree pointwise). -/
theorem multU_conj (m : ℝ → ℝ) (C : ℝ) (z : ℂ) : multU m C (conj z) = multU m C z

/-- `U(z) − C = ∑_j ∫_{I_j} (…)`. -/
theorem hasSum_multU {m : ℝ → ℝ} {a b : ℝ} (hw : IsMultWeight m a b) (C : ℝ) (z : ℂ) :
    HasSum (fun j : ℤ ↦ ∫ t in multPt m j..multPt m (j + 1), multUIntegrand m z t)
      (multU m C z - C)

/-- `∑ |c_j| < ∞` (`c_j = −∫_{I_j} (t − γ_j)² m/(γ_j² t) = O(|j|⁻³)` once `I_j ∩ [−1,1] = ∅`). -/
theorem summable_multLinCoeff {m : ℝ → ℝ} {a b : ℝ} (hw : IsMultWeight m a b) :
    Summable fun j : ℤ ↦ |multLinCoeff m j|

/-- `∑ |E_j(log|·|)| < ∞` (Peano bound for `|j| ≥ 2`). -/
theorem summable_multErr_log {m : ℝ → ℝ} {a b : ℝ} (hw : IsMultWeight m a b) :
    Summable fun j : ℤ ↦ |multErr m (fun t ↦ Real.log |t|) j|

/-- For every `z`, `∑_j |E_j(log|· − z|)| < ∞`. -/
theorem summable_multErr_logDist {m : ℝ → ℝ} {a b : ℝ} (hw : IsMultWeight m a b) (z : ℂ) :
    Summable fun j : ℤ ↦ |multErr m (fun t ↦ Real.log ‖(t : ℂ) - z‖) j|

/-- The decomposition of the summand of `hasSum_multU`: for every `j` and `z ∉ Γ`,
`log|1 − z/γ_j| + Re z/γ_j − ∫_{I_j}(…) = E_j(log|· − z|) − E_j(log|·|) + c_j Re z`. -/
theorem multErr_decomp {m : ℝ → ℝ} {a b : ℝ} (hw : IsMultWeight m a b) (j : ℤ) (z : ℂ)
    (hz : z ≠ multBary m j) :
    Real.log ‖1 - z / multBary m j‖ + z.re / multBary m j -
        ∫ t in multPt m j..multPt m (j + 1), multUIntegrand m z t =
      multErr m (fun t ↦ Real.log ‖(t : ℂ) - z‖) j - multErr m (fun t ↦ Real.log |t|) j +
        multLinCoeff m j * z.re

theorem differentiableOn_multG {m : ℝ → ℝ} {a b : ℝ} (hw : IsMultWeight m a b) :
    DifferentiableOn ℂ (multG m) {z | z.im ≠ 0}

/-- `|G(z)| ≤ ‖H‖_∞ ∫ dt/|z − t|² ≤ π/(2a|Im z|)`. -/
theorem norm_multG_le {m : ℝ → ℝ} {a b : ℝ} (hw : IsMultWeight m a b) {z : ℂ} (hz : z.im ≠ 0) :
    ‖multG m z‖ ≤ Real.pi / (2 * a) / |z.im|

/-- `G(z̄) = conj G(z)` (no hypothesis: `H` is real and `integral_conj`). -/
theorem multG_conj (m : ℝ → ℝ) (z : ℂ) : multG m (conj z) = conj (multG m z)

/-- **The paper's (4), summed** (sign corrected): for `z ∉ ℝ`,
`∑_j E_j(log|· − z|) = −Re ∫ H(t)/(z − t)² dt`. -/
theorem hasSum_multErr_logDist {m : ℝ → ℝ} {a b : ℝ} (hw : IsMultWeight m a b) {z : ℂ}
    (hz : z.im ≠ 0) :
    HasSum (fun j : ℤ ↦ multErr m (fun t ↦ Real.log ‖(t : ℂ) - z‖) j) (-(multG m z).re)

/-- The constant: `∑_j E_j(log|·|) = −∫ H(t)/t² dt` (documentation of README §4; not needed for
`lemma3`). -/
theorem multLogConst_eq {m : ℝ → ℝ} {a b : ℝ} (hw : IsMultWeight m a b) :
    multLogConst m = -∫ t : ℝ, multPeanoH m t / t ^ 2
```

### 2.3 `Lemma3/Main.lean` (imports `OrtegaCerdaSeip.Products.Canonical`, `OrtegaCerdaSeip.Lemma3.Potential`)

```lean
/-- The zero set `Γ` as a subset of `ℂ`. -/
def multGammaC (m : ℝ → ℝ) : Set ℂ :=
  (fun t : ℝ ↦ (t : ℂ)) '' multGamma m

/-- The additive constant `β = C + ∑_j E_j(log|·|)` (`= C − ∫ H/t²`). -/
def multBeta (m : ℝ → ℝ) (C : ℝ) : ℝ :=
  C + multLogConst m

/-- The multiplier `F(z) = e^{−κz + β} ∏_{γ ∈ Γ} (1 − z/γ) e^{z/γ}`. -/
def multF (m : ℝ → ℝ) (C : ℝ) (z : ℂ) : ℂ :=
  Complex.exp (-(multKappa m : ℂ) * z + multBeta m C) *
    canonicalProd (multGammaC m) (fun w ↦ w⁻¹) z

/-- The logarithm `L(z) = −κz + β + ∑_{γ ∈ Γ} (Log(1 − z/γ) + z/γ)` of `F` on `ℂ ∖ ℝ`. -/
def multL (m : ℝ → ℝ) (C : ℝ) (z : ℂ) : ℂ :=
  -(multKappa m : ℂ) * z + multBeta m C + canonicalLog (multGammaC m) (fun w ↦ w⁻¹) z

/-- The harmonic conjugate `V = Im(L + G)` off `ℝ`, `V = 0` on `ℝ`. -/
def multV (m : ℝ → ℝ) (C : ℝ) (z : ℂ) : ℝ :=
  if z.im = 0 then 0 else (multL m C z + multG m z).im

theorem isGenusOneData_multGammaC {m : ℝ → ℝ} {a b : ℝ} (hw : IsMultWeight m a b) :
    IsGenusOneData (multGammaC m) (fun w ↦ w⁻¹)

theorem differentiable_multF {m : ℝ → ℝ} {a b : ℝ} (hw : IsMultWeight m a b) (C : ℝ) :
    Differentiable ℂ (multF m C)

theorem multF_eq_zero_iff {m : ℝ → ℝ} {a b : ℝ} (hw : IsMultWeight m a b) (C : ℝ) (z : ℂ) :
    multF m C z = 0 ↔ ∃ γ ∈ multGamma m, z = γ

theorem multF_conj {m : ℝ → ℝ} {a b : ℝ} (hw : IsMultWeight m a b) (C : ℝ) (z : ℂ) :
    multF m C (conj z) = conj (multF m C z)

/-- **Main identity.**  For `z ∉ Γ`: `log|F(z)| − U(z) = ∑_j E_j(log|· − z|)`. -/
theorem log_norm_multF_sub_multU {m : ℝ → ℝ} {a b : ℝ} (hw : IsMultWeight m a b) (C : ℝ)
    {z : ℂ} (hz : z ∉ multGammaC m) :
    Real.log ‖multF m C z‖ - multU m C z =
      ∑' j : ℤ, multErr m (fun t ↦ Real.log ‖(t : ℂ) - z‖) j

/-- Off `ℝ`: `log|F(z)| − U(z) = −Re G(z)`. -/
theorem log_norm_multF_sub_multU_eq_multG {m : ℝ → ℝ} {a b : ℝ} (hw : IsMultWeight m a b)
    (C : ℝ) {z : ℂ} (hz : z.im ≠ 0) :
    Real.log ‖multF m C z‖ - multU m C z = -(multG m z).re

/-- Near the real axis: `|∑_j E_j(log|· − z|) − log dist(z, Γ)| ≤ K` (`K = K(a, b)`). -/
theorem exists_abs_sum_multErr_sub_log_infDist_le {m : ℝ → ℝ} {a b : ℝ}
    (hw : IsMultWeight m a b) :
    ∃ K : ℝ, ∀ z : ℂ, |z.im| ≤ 1 → z ∉ multGammaC m →
      |(∑' j : ℤ, multErr m (fun t ↦ Real.log ‖(t : ℂ) - z‖) j) -
          Real.log (infDist z (multGammaC m))| ≤ K

/-- **Estimate (2)**: `|F(z)| e^{−U(z)} ≃ dist(z, Γ)` for `|Im z| ≤ 1`. -/
theorem multF_estimate_two {m : ℝ → ℝ} {a b : ℝ} (hw : IsMultWeight m a b) (C : ℝ) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ z : ℂ, |z.im| ≤ 1 →
      c₁ * infDist z (multGammaC m) ≤ ‖multF m C z‖ * Real.exp (-multU m C z) ∧
      ‖multF m C z‖ * Real.exp (-multU m C z) ≤ c₂ * infDist z (multGammaC m)

theorem differentiableOn_multL {m : ℝ → ℝ} {a b : ℝ} (hw : IsMultWeight m a b) (C : ℝ) :
    DifferentiableOn ℂ (multL m C) {z | z.im ≠ 0}

theorem exp_multL {m : ℝ → ℝ} {a b : ℝ} (hw : IsMultWeight m a b) (C : ℝ) {z : ℂ}
    (hz : z.im ≠ 0) : Complex.exp (multL m C z) = multF m C z

theorem multL_conj {m : ℝ → ℝ} {a b : ℝ} (hw : IsMultWeight m a b) (C : ℝ) {z : ℂ}
    (hz : z.im ≠ 0) : multL m C (conj z) = conj (multL m C z)

/-- `U + iV = L + G` off `ℝ`. -/
theorem multU_add_I_mul_multV {m : ℝ → ℝ} {a b : ℝ} (hw : IsMultWeight m a b) (C : ℝ) {z : ℂ}
    (hz : z.im ≠ 0) :
    (multU m C z : ℂ) + Complex.I * multV m C z = multL m C z + multG m z

theorem multV_conj {m : ℝ → ℝ} {a b : ℝ} (hw : IsMultWeight m a b) (C : ℝ) (z : ℂ) :
    multV m C (conj z) = -multV m C z

theorem differentiableOn_multU_add_I_mul_multV {m : ℝ → ℝ} {a b : ℝ} (hw : IsMultWeight m a b)
    (C : ℝ) :
    DifferentiableOn ℂ (fun z ↦ (multU m C z : ℂ) + Complex.I * multV m C z) {z | z.im ≠ 0}

/-- **Estimate (3)**, with the sharper constant `π/(2a)`: `L − U − iV = −G`. -/
theorem multF_estimate_three {m : ℝ → ℝ} {a b : ℝ} (hw : IsMultWeight m a b) (C : ℝ) {z : ℂ}
    (hz : z.im ≠ 0) :
    ‖multL m C z - multU m C z - Complex.I * multV m C z‖ ≤ Real.pi / (2 * a) / |z.im|

/-- **Lemma 3** (the multiplier lemma, p. 405).  `m ≃ 1` is written `a ≤ m ≤ b` with `a > 0`;
`π ‖1/m‖_∞` is replaced by the (larger or equal) `π / a`. -/
theorem lemma3 {m : ℝ → ℝ} (hm : Measurable m) {a b : ℝ} (ha : 0 < a) (hlow : ∀ t, a ≤ m t)
    (hup : ∀ t, m t ≤ b) (C : ℝ) :
    ∃ (F : ℂ → ℂ) (Γ : Set ℝ), Differentiable ℂ F ∧ (∀ z, F z = 0 ↔ ∃ γ ∈ Γ, z = γ) ∧
      IsSeparated ((fun t : ℝ ↦ (t : ℂ)) '' Γ) ∧ (0 : ℝ) ∉ Γ ∧
      (∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ z : ℂ, |z.im| ≤ 1 →
        c₁ * Metric.infDist z ((fun t : ℝ ↦ (t : ℂ)) '' Γ) ≤ ‖F z‖ * Real.exp (-multU m C z) ∧
        ‖F z‖ * Real.exp (-multU m C z) ≤ c₂ * Metric.infDist z ((fun t : ℝ ↦ (t : ℂ)) '' Γ)) ∧
      ∃ (V : ℂ → ℝ) (L : ℂ → ℂ),
        DifferentiableOn ℂ (fun z ↦ (multU m C z : ℂ) + Complex.I * V z) {z | z.im ≠ 0} ∧
        (∀ z, V ((starRingEnd ℂ) z) = -V z) ∧
        DifferentiableOn ℂ L {z | z.im ≠ 0} ∧ (∀ z, z.im ≠ 0 → Complex.exp (L z) = F z) ∧
        ∀ z, z.im ≠ 0 → ‖L z - multU m C z - Complex.I * V z‖ ≤ Real.pi / a / |z.im|
```

`lemma3` is textually identical (docstring included) to `comparator/statements.lean`; checked by script.

**Fidelity of `lemma3`.** (i) `m ≃ 1` ↦ `a ≤ m ≤ b`, `a > 0`, `m` measurable; `π‖1/m‖_∞` ↦ `π/a` (≥, so weaker; with `a = ess inf m` equal). (ii) Pointwise bounds `a ≤ m t` for *all* `t` instead of a.e.: harmless for the applications (M13 builds `m` explicitly), but a user with an a.e. bound must modify `m` on a null set (which does not change `multU`). (iii) The branch `L` and the conjugate `V` are existential; `V(z̄) = −V(z)` is required for all `z` (forcing `V = 0` on `ℝ`), which our `multV` satisfies. (iv) `exp L = F` only off `ℝ`; nothing is claimed for `L` on `ℝ`. (v) (2) is required for `|Im z| ≤ 1`, including real `z` and `z ∈ Γ` (where both sides are `0`). (vi) (3) is required for all `z ∉ ℝ`, not only `|Im z| > 1` ("otherwise"); it holds there.

---

## 3. Notes for NOTEBOOK

| # | Page | Type | Item |
|---|---|---|---|
| L3-1 | p. 406, (4) | T | Sign reversed. Correct: `∫_{I_j} log|1−z/t| dμ = ∫_{I_j} H/t² − Re ∫_{I_j} H/(z−t)²` (two integrations by parts give `∫ f dμ = ∫ f'' H`, and `f'' = t^{−2} − Re(z−t)^{−2}`). Numerically confirmed (§1.5). Consequently the identity on p. 407 reads `log F − U − iV = ∫ H/t² − ∫ H/(z−t)²` for the paper's `F`. Immaterial for (2), (3). |
| L3-2 | p. 407 | G | **Confirms README §4 (c₀), with the sign corrected.** For the paper's `F` (normalised by `log|F| = U + Σ∫ log|1−z/t| dμ`), `log|F| − U = c₀ − Re G` with `c₀ = ∫ H/t² dt`. `c₀ ≠ 0` in general (`H ≤ 0`, e.g. `m ≡ 1`), so (3) fails for large `|Im z|`. Fix: multiply `F` by `e^{−c₀}` (with the printed sign of (4) this reads `e^{+c₀}`, as in README). Lemma 3 asserts only existence of `F`, so the statement is unaffected. In Lean, `multBeta m C = C + Σ_j E_j(log|·|) = C − c₀`; `multLogConst_eq` documents `Σ_j E_j(log|·|) = −c₀`. |
| L3-3 | p. 406, "We choose F such that…" | G | The existence of such an `F` is not discussed. It is `F = e^{C − κz} ∏_j (1 − z/γ_j)e^{z/γ_j}` with `κ = Σ_j [1/γ_j − ∫_{I_j}(1 − χ_{[−1,1]})m/t]`, an absolutely convergent series (`c_j = O(|j|^{−3})`, Lemma 1.14). The linear factor `e^{−κz}` is implicit in the paper. |
| L3-4 | p. 406, "which immediately implies (2)" | G | Requires splitting the sum: the three intervals nearest to `Re z` are handled directly (one of them produces `log dist(z, Γ)`, Lemma 1.6), the others by (4) and `∫_{|t−x|≥1/b} dt/(t−x)² = 2b`. Constants: `K = b/a + 3(log(1+3/a) + 2b) + 2 max(|log(a/(2b²))|, log(1+3/a))` (Lemma 1.23). Note (4) itself is not available on the near intervals when `z` is real (`log|t − z|` is singular). |
| L3-5 | p. 406, `‖H‖_∞ ≤ max_j |I_j|` | S | In fact `|H| ≤ min(x − x_j, x_{j+1} − x) ≤ |I_j|/2 ≤ 1/(2 ess inf m)`, so (3) holds with `π/(2 ess inf m)`, half the printed constant. |
| L3-6 | p. 406–407 | S | Harmonicity of `U` and existence of a harmonic conjugate are never needed separately: `U + iV := L + G` with `L = −κz + β + Σ_j(Log(1 − z/γ_j) + z/γ_j)` (explicit branch, principal `Log`; `1 − z/γ_j ∉ (−∞, 0]` off `ℝ`) and `G = ∫ H/(z−t)²`. `V(z̄) = −V(z)` follows from `L(z̄) = conj L(z)`, `G(z̄) = conj G(z)`. |
| L3-7 | p. 405, `Γ = {γ_k} ∌ 0` | C | Reading note, not a typo (referee rv2, F5; NOTEBOOK N-06). The printed symbol is "`∌ 0`", standard notation for "does not contain 0": `0 ∉ Γ`, because `x_0 = 0` is an endpoint and each `γ_j` is interior to `I_j` (Lemma 1.4). Confirms README §4. |
| L3-8 | p. 406, `|I_j| ≃ 1`, "Γ separated" | C | Quantitatively: `1/b ≤ |I_j| ≤ 1/a`, `γ_j` at distance `≥ a|I_j|²/2 ≥ a/(2b²)` from the endpoints, `|γ_j − γ_k| ≥ a/b²` (Lemmas 1.2, 1.4, 1.5). |
| L3-9 | p. 405 | D | Statement-level: `m ≃ 1` ↦ `a ≤ m ≤ b` pointwise; `π‖1/m‖_∞` ↦ `π/a` (M00). |
| L3-10 | p. 408 / p. 412 (use of Lemma 3) | C | README §4 item on the normalisation of `m` (`m = (τ−ε)/π − w_A − δ_A`) is **consistent** with Lemma 3 as used on p. 412: there `m = ε/π − m_{Λ'}` and the printed bound `π²/(A(ε − π‖m_{Λ'}‖))` is exactly `π‖1/m‖_∞/A`. Also `U_1(z) = π|Im z|` (even, harmonic off `ℝ`, Riesz measure `2π dt`, `U_1(iy) = |y| ∫ ½ log(1 + s^{−2}) ds = π|y|`). The lower bound `m ≥ ε/π > 0` needed for Lemma 3 follows from `w_{A,R} ≤ (τ−3ε)/π`, `δ_{A,R} ≤ ε/π`. (Belongs to M12/M13.) |

---

## 4. Implementation notes

**Mathlib API.** See the header. Points of attention:
- `multPt` via `sInf`: prove `{x | j ≤ M x} = Ici (M⁻¹ j)`; easiest via `Continuous.surjective` (needs `Tendsto M atTop atTop`, from `M(x) ≥ a x`) to get `x₀` with `M x₀ = j`, then `csInf_Ici` after rewriting the set by strict monotonicity.
- `multIdx` through `Int.floor`: `Int.floor_le`, `Int.lt_floor_add_one`, `Int.floor_eq_iff`.
- Peano identity: route (b) (Taylor at the right endpoint + Fubini on a triangle with `MeasureTheory.integral_integral_swap` or `intervalIntegral_integral_swap`-type lemmas on `uIcc × uIcc` with an indicator). Route (a) needs `H_j` differentiable a.e. with derivative `h`; since `m` is merely measurable this requires Lebesgue differentiation (`intervalIntegral.integral_hasDerivAt_right` needs continuity at the point) — avoid.
- `hasSum_integral_iUnion` needs `Pairwise (Disjoint on I)`, `MeasurableSet`, and `IntegrableOn f (⋃ I_j)`; the union is `univ` by `multIdx_mem`.
- `log|1 − z/t| = log|t − z| − log|t|`: `Real.log_div`, `norm_div`, valid off `t ∈ {0, z}` (a null set): use `ae_of_all` on `{0, z.re}ᶜ` or `integral_congr_ae` with `Set.Finite.measure_zero`.
- Integrability of `t ↦ log‖(t : ℂ) − z‖` on bounded intervals: `MeromorphicOn.intervalIntegrable_log_norm` (`Analysis/SpecialFunctions/Integrability/Log.lean`; `t ↦ (t : ℂ) − z` is analytic on `ℝ`), and `MeromorphicOn.intervalIntegrable_log` for `log|t|`.
- `exp_multL`: `exp_canonicalLog` (M06) and `Complex.exp_add`.
- Reindexing `↥(multGammaC m) ≃ ℤ`: `Equiv.ofInjective` composed with `ofReal` (injective), then `Equiv.hasSum_iff` / `Equiv.tsum_eq`.

**Estimated size.**

| Lemma(s) | Lines |
|---|---|
| 1.1–1.3 (`multPrim`, `multPt`, `multIdx`) | 150 |
| 1.4–1.6 (barycentres, separation, nearest point) | 120 |
| 1.7–1.8 (Peano kernel bounds, measurability) | 120 |
| 1.9–1.10 (Peano identity, route (b)) | 200 |
| 1.11–1.13 (integrability and decomposition of `U`) | 180 |
| 1.14–1.16 (`c_j`, summability, decomposition) | 200 |
| 1.17–1.19 (`G`: bound, holomorphy, conj, (4) summed) | 200 |
| 1.20–1.22 (`F`, main identity) | 150 |
| 1.23–1.24 (estimate (2)) | 200 |
| 1.25–1.28 (`L`, `V`, (3), `lemma3`) | 120 |
| `multLogConst_eq` (documentation, optional) | 100 |
| **Total** | **≈ 1750** |

**Risks.**
1. *The Peano identity with a merely measurable `m`* (Lemma 1.9): Fubini on a triangle with interval integrals is fiddly but standard. If it becomes too heavy, an alternative is to prove `E_j(g) = ∫ H_j g''` first for continuous `m` and pass to the limit — not recommended.
2. *Summation bookkeeping* (Lemma 1.21): four series indexed by `ℤ` and one by `↥Γ_ℂ`; use `HasSum` throughout (`HasSum.add`, `HasSum.sub`, `HasSum.mul_left`) and reindex once.
3. *Lemma 1.23 constants*: the near/far split and the identification `infDist = |z − γ_{j*}|` (Lemma 1.6) are the longest elementary part.
4. *`multLogConst_eq`* is optional documentation (it needs the singular endpoint at `0`); `lemma3` does not depend on it.
5. No risk to the statement of `lemma3`: every quantity in it is realised by an explicit definition.

### 4.1 Implementation record (branch `impl/impl-m07`, 2026-11-02)

All 54 `sorry`s of `Lemma3/{Partition,Potential,Main}.lean` are proved, including the documentation lemma `multLogConst_eq`. No frozen statement was changed (`scripts/check_statements.py reviewed-wave1 .` prints `OK`). `#print axioms OCS.lemma3`: `propext`, `Classical.choice`, `Quot.sound` (with M06a's proved `Canonical.lean` merged from `main`). Size: 2293 lines in the three files (781 + 933 + 579; 1871 inserted), against the estimate of ≈ 1750.

**Deviations from §1 / §4.**
- *Lemma 1.8* is proved from the two closed forms `H_j = (x − γ_j)⁺ − A(x) = (γ_j − x)⁺ − B(x)` (`multPeanoLoc_eq_right`), with `0 ≤ A ≤ x − x_j`, `0 ≤ B ≤ x_{j+1} − x` (`multPeanoLoc_bounds`). `h_j` is never introduced. Measurability of `H`: `continuous_multPeanoLoc` and `measurable_from_prod_countable_left` composed with `x ↦ (x, j(x))`.
- *Lemma 1.9* follows route (b). Taylor at the right endpoint is `taylor_integral_right` (one integration by parts with `u = t − s`, then FTC for `g'`). The triangle swap is `integral_triangle_swap`: the integrand `1_{s ≤ t}(t − s) m(s) g''(t)` is integrated over `Ioc × Ioc` with `integral_integral_swap`; each inner integral is identified by `setIntegral_indicator` (`Iic t`, resp. `Ici s`). Integrability: `Integrable.mul_prod` with `|g''|` and a constant.
- *Lemma 1.14* does not use the formula `c_j = −∫(t − γ_j)² m/(γ_j² t)`. Off `[−1, 1]` (cofinitely many `j`: `b < j` or `j + 1 < −b`), `c_j = E_j(t⁻¹)` exactly, and the Peano bound with `|g''| = 2|t|⁻³ ≤ 2t⁻²` gives `|c_j| ≤ (1/(2a)) ∫_{I_j} 2·1_{|t|≥1} t⁻²`. All summability statements go through one helper, `summable_abs_of_le_integral` (bound by integrals over `I_j` of an integrable majorant, plus `hasSum_integral_multPt`).
- *Lemma 1.15(1)* is the case `z = 0` of 1.15(2): `log|t| = log|t − 0|` (`multErr_log_eq`).
- *Lemma 1.11.* Near part: `MeromorphicOn.intervalIntegrable_log_norm` for `t ↦ log|t − z|` (any `z`) and the a.e. identity `log|1 − z/t| = log|t − z| − log|t|` off `{0, Re z}`. Far part (`|t| ≥ 2|z| + 2`): `|u_z(t)| ≤ 2b|z|²/(1 + t²)` from `Complex.norm_log_one_add_sub_self_le`.
- *Lemma 1.23.* Nothing is computed. `K = (1/(2a)) ∫ 1_{|s|≥1/b} s⁻² + 3K₁ + 3K₂` with `K₁ = log(1 + 3/a) + b ∫_{−3/a}^{3/a} |log|s||` and `K₂ = |log(a/(2b²))| + |log(1 + 3/a)|`. Translation invariance: `integral_sub_right_eq_self`, `intervalIntegral.integral_comp_sub_right`. The lower bound of the near integrals uses the a.e. inequality `log|t − z| ≥ log|t − Re z|` (`t ≠ Re z`). The `tsum` is split as `near + far` with `if j ∈ Finset.Icc (k−1) (k+1)`, not through subtypes. The nearest point is `Finset.exists_min_image` over the three indices (`exists_infDist_multGammaC_eq`), which also gives `dist(z, Γ) > 0` for `z ∉ Γ`.
- *`multLogConst_eq`* (§1.5, "documentation only") is proved, by the limiting argument. For **every** `j`, `E_j(log|·|) = −∫_{I_j} H/t²` (`multErr_log_eq_neg_integral`): let `z = iε → 0⁺` in `E_j(log|· − z|) = ∫_{I_j} H g_z''` (`multErr_logDist_eq_integral`), with dominated convergence on both sides (bounds `(|log|t|| + |t| + 1) b` and `|H(t)|/t²`). Integrability of `H/t²` (`integrable_multPeanoH_div_sq`) comes from the new bound `|H_j(x)| ≤ (b/2) min((x − x_j)², (x_{j+1} − x)²)` (`abs_multPeanoLoc_le_sq`), applied on `I_{−1} ∪ I_0`.
- *Lemma 1.18.* The dominating function on `ball(z₀, |y₀|/2)` is `8/(a|y₀|) · ((t − x₀)² + y₀²)⁻¹`, from `|z − t| ≥ |z₀ − t|/2` (`norm_sub_ge_half`).
- *Reindexing.* `multGammaEquiv : ℤ ≃ ↥Γ_ℂ` is `Equiv.ofInjective` followed by `Set.equivOfEq (multGammaC_eq_range m).symm`, and `(multGammaEquiv hw j : ℂ) = γ_j` holds by `rfl`. It is used once in `isGenusOneData_multGammaC` and once in the main identity (`hasSum_multErr_logDist_all`).

**Mathlib v4.35 pitfalls met.**
- `Equiv.Set.congr` is deprecated in favour of `Set.equivOfEq`. `Equiv.setCongr` is a different map (`Set α ≃ Set β` from `α ≃ β`).
- `HasDerivAt.mul`/`.pow` state the derivative of the pointwise product `f * g` (a `Pi` term): after `convert`, use `funext; simp only [Pi.mul_apply]; ring`.
- `continuous_id.intervalIntegrable` produces `id t` and then fails to match `t * m t` under `rw`. Name the function (`(g := fun t ↦ t)`) or use a helper (`IsMultWeight.intervalIntegrable_id_mul`).
- `Disjoint on f` needs `open Function`. Write `Function.onFun Disjoint f`.
- The additive names `Summable.tsum_le_tsum` and `Summable.tsum_add` exist, but `grep` finds only the multiplicative sources (`tprod_…`, `@[to_additive]`).
- `positivity [h]` accepts extra hypotheses, e.g. `0 < b` for `2 * b ^ 2 > 0`.
