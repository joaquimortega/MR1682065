# M11 — Necessity of the density condition `D⁺(Λ) < τ/π`

**Lean file** (namespace `OCS`, all statements compiled, proofs `sorry`):
- `OrtegaCerdaSeip/Necessity/Density.lean`: density bookkeeping, the Jensen kernel, Jensen's inequality on discs centred on `ℝ`, adding real points (Beurling's Lemmas 1 and 2), averaging, estimate (1), **`theorem1_necessity_density`**.

**Paper:** §2, pp. 403–405 (from "We turn to the proof of the necessity of the condition `D⁺(Λ) < τ/π`" to the end of §2), Fig. 1.

**Depends on:**
- M00 (`Defs.lean`): `rect`, `nPlus`, `upperDensity`, `MemBernstein`, `IsInterpolating`, `IsInterpolatingWithConst`, `IsSeparated`, `IsTwoSidedCarlesonSeq`, `BeurlingLemma2` (used as is).
- M02: `MemBernstein.norm_le` (Phragmén–Lindelöf), `MemBernstein.const_mul`.
- M03: `IsSeparated.exists_pos_le_norm_sub`, `encard_inter_ball_le`, `encard_inter_rect_le`, `IsTwoSidedCarlesonSeq.ofReal_mul_encard_le`.
- M09: `beurling_lemma1`, `exists_isInterpolatingWithConst`, `IsInterpolatingWithConst.nonneg`, `IsInterpolatingWithConst.subset`, `isInterpolatingWithConst_empty`.
- M10: `theorem1_necessity_separated_carleson`.
- Mathlib:
  - Jensen: `AnalyticOnNhd.circleAverage_log_norm` (`Analysis/Complex/JensenFormula.lean`: `circleAverage (log ‖f ·‖) c R = ∑ᶠ u, divisor f (closedBall c |R|) u * log (R * ‖c - u‖⁻¹) + log ‖f c‖`), `AnalyticOnNhd.divisor_apply`, `Function.locallyFinsuppWithin.finiteSupport`, `finsum_mem_*`/`finsum_le_finsum`, `Differentiable.analyticOnNhd` (entire ⇒ analytic), `AnalyticOnNhd.analyticOrderAt_ne_top_of_isPreconnected` (identity theorem: finite order), `AnalyticAt.analyticOrderAt_ne_zero`/`analyticOrderAt_pos_iff`-type lemmas (a zero has order `≥ 1`);
  - circle averages (`MeasureTheory/Integral/CircleAverage.lean`, namespace `Real`): `Real.circleAverage`, `Real.circleAverage_def`, `Real.circleAverage_mono`, `Real.circleAverage_add`, `Real.circleAverage_const`, `MeromorphicOn.circleIntegrable_log_norm`, `circleMap`, `circleMap_mem_sphere'`;
  - integrals: `integral_sin`, `integral_log`, `integral_inv`/`integral_one_div`, `intervalIntegral.integral_finsetSum`, `intervalIntegral.integral_mono_on`, `intervalIntegral.integral_const`, `intervalIntegral.integral_comp_sub_left`, `intervalIntegral.integral_add_adjacent_intervals`, `Continuous.intervalIntegrable`, `MeasureTheory.lintegral_lintegral_swap` (layer-cake route);
  - logs: `Real.log_le_log`, `Real.log_nonneg`, `Real.log_le_sub_one_of_pos`, `Real.log_div`, `Real.add_one_le_exp`, `Real.log_le_rpow_div`;
  - counting: `Set.encard_union_le`, `Set.encard_le_card`, `Set.encard_ne_top_iff`, `Set.Finite.encard_eq_coe_toFinset_card`, `Set.encard_le_one_iff`;
  - `ℝ≥0∞`: `ENNReal.ofReal_le_ofReal`, `ENNReal.ofReal_add`, `ENNReal.ofReal_div_of_pos`, `ENNReal.div_le_of_le_mul`, `ENNReal.add_div`, `ENNReal.ofReal_lt_ofReal_iff`, `ENNReal.continuous_ofReal`, `Filter.limsup_le_limsup`, `Filter.Tendsto.limsup_eq`, `Filter.eventually_lt_of_limsup_lt`, `iSup_le`, `iSup_mono`.

**Exported to:** M15 (`theorem1_necessity_density`, with **exactly** the statement of `comparator/statements.lean`; `Main.lean` must re-export it).

**Flags (general lemmas that belong elsewhere).** `ennreal_limsup_add_le` (`limsup (u + v) ≤ limsup u + limsup v` in `ℝ≥0∞` for every filter; Mathlib's `ENNReal.limsup_add_le` needs `CountableInterFilter`, and `atTop : Filter ℝ` is not one) and `limsup_div_le_of_le`, `upperDensity_union_le` belong with the densities (M00/M08 territory); they are declared here.

---

## 0. The paper

Read from the 300-dpi page images (pp. 403–405). The subscripts of `n_Λ`, `m_Λ`, `μ_Λ` are `Λ` (no crossbar), those of `S_A`, `D⁺(Λ ∩ S_A)` are `A`.

**p. 403.** "We turn to the proof of the necessity of the condition `D⁺(Λ) < τ/π`. Let `S_A` denote the strip `|Im z| < A`. We begin by noting that the two-sided Carleson condition (or even the separation) implies the following upper bound on the density outside `S_A`: `D⁺(Λ∖S_A) ≤ K/A`, with `K` a positive constant. Our plan is to show that, on the other hand, for wide strips `S_A` we have

  `D⁺(Λ ∩ S_A) ≤ τ/π − C(log A)/A`   (1)

for some positive constant `C`. The density condition `D⁺(Λ) < τ/π` will then follow by combining the two estimates for a sufficiently large `A`.

The proof of (1) will be based on two lemmas of Beurling [B, p. 353], as well as the Carleson condition. [Interpolation constant, `ρ(x, Λ)`, Lemma 1: see M09 §0.]

**Lemma 2.** *Given `δ`, `k`, and `τ`, there is a constant `C = C(δ, k, τ)` such that if `Λ` is an interpolating sequence for `𝓑_τ` with interpolating constant `K(Λ) ≤ k` and if `x ∈ ℝ` satisfies `dist(x, Λ) ≥ δ`, then `ρ(x, Λ) ≥ C`.*

Lemmas 1 and 2 imply that given an interpolating sequence `Λ`, we can add a finite number of real points to the sequence and still have an interpolating sequence. In addition, the new interpolation constant has an upper bound which is independent of the position of the new points, as

**p. 404.** long as there is a lower bound on the separating distance of the extended sequence.

Let `Q` be a positive integer such that `Q` exceeds the Carleson constant of `Λ`. For every `x ∈ ℝ` we may add `Q + 1` real points to the sequence `Λ` which are at most at distance 1 from `x`, and such that `Λ` plus the new `Q + 1` points constitute an interpolating sequence. By keeping a lower bound on the separating distance, we get an upper bound on the interpolation constant, which is independent of `x`, and we note that trivially the Carleson constant remains bounded by `Q`. Lemma 2 shows that if the distance from `x` to `Λ` exceeds 1, we may build a function `f ∈ 𝓑_τ` such that `f(x) = 1` and `f(λ) = 0` if `λ ∈ Λ` or `λ` is one of the `Q + 1` extra points added, with `‖f‖ ≤ M` and `M` independent of `x`. If the distance from `x` to `Λ` is smaller than 1, we remove the point from `Λ` closest to `x` and add instead `Q + 2` points to `Λ` in the same way, at the cost of a controlled increase of the interpolation constant, after which an `f` with the same properties can be produced. Jensen's formula applied to `f` yields in either case

  `∫_1^A n_Λ(x, s)/s ds + (Q + 1) log A ≤ (1/2π) ∫_0^{2π} log|f(x + Ae^{iθ})| dθ ≤ 2τA/π + C,`

where `n_Λ(x, s)` is the number of points from `Λ` in a disk of center `x` and radius `s`, and `C` is independent of `x` and `A`. To make the computation in what follows easier, we replace this disk by a square as shown in Fig. 1. We denote by `m_Λ(x, s)` the number of points from `Λ` in this square of side-length `√2 s`, and use the trivial inequality `m_Λ(x, s) ≤ n_Λ(x, s)` to obtain

  `∫_1^A m_Λ(x, s)/s ds + (Q + 1) log A ≤ 2τA/π + C.`

We now convolve both sides of the inequality with the normalized characteristic function `(2R + 2A)^{−1} χ_{[−R−A, R+A]}(x)`, `R > A`, so that we get

  `(1/(2R + 2A)) ∫_{−R−A}^{R+A} ∫_1^A m_Λ(x − t, s)/s ds dt ≤ 2τA/π − (Q + 1) log A + C.`

Changing the order of integration on the left-hand side, we obtain the estimate

  `(1/(2R + 2A)) ∫_{S_A(x,R)} ∫_1^A 2(1 − |Im z|/s)⁺ ds dμ_Λ(z) ≤ 2τA/π − (Q + 1) log A + C,`

**p. 405.** [Fig. 1: a disc of radius `s` centred at `x` on the real line, with the inscribed square whose diagonals lie on the axes.] where `S_A(x, R) = {z : |Re z − x| < R, |Im z| < A}` and `μ_Λ` is the counting measure of the sequence `Λ`. Therefore,

  `(1/(2R + 2A)) ∫_{S_A(x,R)} (2A − 2(log A + 1)|Im z|) dμ_Λ(z) ≤ 2τA/π − (Q + 1) log A + C + (2/(2R + 2A)) ∫_{S_1(x,R)} dμ_Λ(z).`

The last term on the right-hand side is uniformly bounded because `Λ` is separated. Since `Λ` satisfies the Carleson condition with constant `Q`, we get

  `(2A/(2R + 2A)) ∫_{S_A(x,R)} dμ_Λ(z) ≤ 2τA/π − log A + C',`

which yields the desired estimate (1) for `D⁺(Λ ∩ S_A)`."

Definition (p. 401): `n⁺_A(r)` is the maximal number of points of `Λ` in a rectangle `{t < x < t + r, |y| < A}`, and `D⁺(Λ) = lim_{A→∞} lim_{r→∞} n⁺_A(r)/r` ("Suppose `Λ` is a separated sequence").

---

## 1. Detailed proof

Standing notation: `0 < τ`, `Λ` interpolating; by M09/M10, `Λ` has an interpolation constant `K ≥ 0`, is `σ`-separated, hence `η`-separated in the Euclidean sense for some `η > 0` (M03 `IsSeparated.exists_pos_le_norm_sub`), and two-sided Carleson with constant `C_Λ`. `Q := ⌈C_Λ⌉₊`, `N := Q + 2`. `rect t r A = {t < Re z < t + r, |Im z| < A}`; `S_A = {|Im z| < A}`; `S_A(x, R) = rect (x − R) (2R) A`.

**Overview of the changes with respect to the paper.**
1. The per-point quantity `∫_1^A χ(λ ∈ square(x, s)) ds/s` is written in closed form as the **Jensen kernel** `k_A(Re λ − x, |Im λ|)`, `k_A(u, y) = log⁺(A/max(1, |u| + y))`; the square of Fig. 1 is `{|Re z − x| + |Im z| < s}`.
2. The point removal: always remove the at most one point of `Λ` in `D(x, η/2)` and always add `Q + 2` points (no case distinction). The paper's "closest point" removal also works, with a uniform `δ = η/2` by separation (referee rv3); this variant is a simplification.
3. The averaged kernel is bounded below by `2(A − 1) − 2y log A` for **all** `y ≥ 0` (§1.3); the paper's `S_1` correction term and its use of separation disappear.
4. The final combination uses subadditivity of `D⁺`; (1) is proved with the explicit constant `C = 1/4`.

### 1.1 Densities (bookkeeping)

**Lemma 1.1.1 (`ennreal_limsup_add_le`).** In `ℝ≥0∞`, for any filter, `limsup (u + v) ≤ limsup u + limsup v`.
*Proof.* If either limsup is `⊤`, trivial. Otherwise, for `a > limsup u`, `b > limsup v`: eventually `u < a` and `v < b` (`Filter.eventually_lt_of_limsup_lt`), so eventually `u + v < a + b` and `limsup (u+v) ≤ a + b` (`Filter.limsup_le_of_le`). Let `a ↓ limsup u`, `b ↓ limsup v` (`ENNReal.le_of_forall_pos_le_add`, or `le_of_forall_lt'` twice). ∎

**Lemma 1.1.2 (`limsup_div_le_of_le`).** If `u(r) ≤ ofReal(αr + β)` for `r > 0`, then `limsup_{r→∞} u(r)/ofReal r ≤ ofReal α`.
*Proof.* For `r > 0`: `u(r)/ofReal r ≤ ofReal((αr + β)/r) = ofReal(α + β/r)` (`ENNReal.div_le_of_le_mul` or `ENNReal.ofReal_div_of_pos`). The right side tends to `ofReal α` (`tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat`-type `β/r → 0`) composed with `ENNReal.continuous_ofReal`). `Filter.limsup_le_limsup` (eventually, `r > 0`) and `Filter.Tendsto.limsup_eq`. No sign condition on `α` is needed. ∎

**Lemma 1.1.3 (`upperDensity_union_le`).** `D⁺(Λ₁ ∪ Λ₂) ≤ D⁺(Λ₁) + D⁺(Λ₂)`.
*Proof.* `encard((Λ₁ ∪ Λ₂) ∩ R) ≤ encard(Λ₁ ∩ R) + encard(Λ₂ ∩ R)` (`Set.union_inter_distrib_right`, `Set.encard_union_le`), so `nPlus (Λ₁ ∪ Λ₂) A r ≤ nPlus Λ₁ A r + nPlus Λ₂ A r` (`iSup_le`, `le_iSup`). Divide (`ENNReal.add_div`), Lemma 1.1.1, then `⨆_A (f A + g A) ≤ ⨆ f + ⨆ g` (`iSup_le` and `add_le_add (le_iSup _ _) (le_iSup _ _)`). ∎

**Lemma 1.1.4 (`upperDensity_diff_strip_le`, p. 403: "`D⁺(Λ∖S_A) ≤ K/A`").** Assume the conclusion of M03 `IsTwoSidedCarlesonSeq.ofReal_mul_encard_le`: `A · #(Λ ∩ D(x, ρ) ∩ {|Im| ≥ A}) ≤ K ρ` for all `x ∈ ℝ`, `ρ > 0`, `A`. Then for `A > 0`, `D⁺(Λ ∖ S_A) ≤ K/(2A)`.
*Proof.* Fix `A'`. If `A' ≤ 0`, `rect t r A' = ∅`. Otherwise, for `r > 0` and every `t`: `(Λ ∖ S_A) ∩ rect t r A' ⊆ Λ ∩ D(t + r/2, r/2 + A') ∩ {|Im| ≥ A}` (`|z − (t + r/2)| ≤ |Re z − t − r/2| + |Im z| < r/2 + A'`, `Complex.norm_le_abs_re_add_abs_im`). Hence `nPlus (Λ ∖ S_A) A' r ≤ K(r/2 + A')/A = ofReal((K/(2A)) r + KA'/A)`, and Lemma 1.1.2 gives `limsup ≤ ofReal(K/(2A))`; take `⨆_{A'}`. ∎

(The paper's "(or even the separation)" is also true for its `σ`: hyperbolic separation alone gives `#(rect t r A' ∖ S_A) ≲ r/(Aδ²) + log(A'/A)/δ`, dyadic layer by dyadic layer, and the `log(A'/A)` term disappears after dividing by `r`. Not used.)

### 1.2 The Jensen kernel

`jensenKernel A u y := max 0 (log (A / max 1 (|u| + y)))`. For `A ≥ 1`, `y ≥ 0`:

`k_A(u, y) = ∫_1^A χ(|u| + y < s) ds/s`   (∗)

(if `|u| + y ≤ 1`: `log A`; if `1 < |u| + y < A`: `log(A/(|u| + y))`; if `≥ A`: `0`). With `u = Re λ − x`, `y = |Im λ|`, `χ(|u| + y < s)` is "`λ` lies in the square of Fig. 1 of half-diagonal `s` centred at `x`", so `Σ_λ k_A(Re λ − x, |Im λ|) = ∫_1^A m_Λ(x, s) ds/s`, the paper's quantity.

**Lemma 1.2.1 (`jensenKernel_nonneg`, proved; `jensenKernel_le_log`).** `0 ≤ k_A ≤ log A` for `A ≥ 1` (`max 1 _ ≥ 1`, `Real.log_le_log`, `Real.log_nonneg`).

**Lemma 1.2.2 (`jensenKernel_eq_zero`).** `A > 0`, `|u| + y ≥ A` ⇒ `k_A(u, y) = 0` (`A/max(1, |u|+y) ∈ (0, 1]`, `Real.log_nonpos`).

**Lemma 1.2.3 (`jensenKernel_le_log_div`, `m_Λ ≤ n_Λ`).** `A ≥ 1`, `0 < |x − z| ≤ A` ⇒ `k_A(Re z − x, |Im z|) ≤ log(A/|x − z|)`.
*Proof.* `|x − z| ≤ |Re z − x| + |Im z| ≤ max(1, …)` (`Complex.norm_le_abs_re_add_abs_im`), so `A/max(…) ≤ A/|x − z|` and `log` is monotone; also `log(A/|x − z|) ≥ 0`. ∎

**Lemma 1.2.4 (`continuous_jensenKernel`).** `u ↦ k_A(u, y)` is continuous (`max 1 _ ≥ 1 > 0`, `Real.continuousOn_log` on `(0, ∞)`, `continuous_max`).

**Lemma 1.2.5 (`integral_jensenKernel_ge`, the averaged kernel, p. 405).** `A ≥ 1`, `y ≥ 0`, `a ≤ c − A`, `c + A ≤ b`:

`∫_a^b k_A(c − x, y) dx ≥ 2(A − 1) − 2y log A.`

*Proof.* The integrand is `≥ 0` and vanishes for `|c − x| ≥ A` (1.2.2), so `∫_a^b = ∫_{c−A}^{c+A} = ∫_{−A}^{A} k_A(u, y) du` (`intervalIntegral.integral_comp_sub_left`). Two routes:
- **Layer cake (as in the paper).** By (∗) and Tonelli, `∫_ℝ k_A(u, y) du = ∫_1^A |{u : |u| < s − y}| ds/s = ∫_1^A 2(s − y)⁺ ds/s ≥ ∫_1^A (2 − 2y/s) ds = 2(A − 1) − 2y log A` (`integral_one_div`). In Lean: `lintegral_lintegral_swap` on `ofReal (χ/s)`, or prove (∗) as an interval integral and use `intervalIntegral.integral_integral_swap`.
- **Direct.** By symmetry `∫_{−A}^{A} = 2∫_0^A`. If `y ≥ A`: the right side is `≤ 2(A − 1) − 2A log A ≤ 0` (`A log A ≥ A − 1`). If `1 ≤ y < A`: `2∫_0^{A−y} (log A − log(u + y)) du = 2[A − y − y log A + y log y] ≥ 2(A − 1) − 2y log A` since `y log y ≥ y − 1`. If `0 ≤ y < 1`: `2[(1 − y) log A + ∫_1^A (log A − log v) dv] = 2[A − 1 − y log A]` (`integral_log`: `∫_1^A log v dv = A log A − A + 1`). ∎

The paper's lower bound `2A − 2(log A + 1)y`, valid for `y ≥ 1`, needs the correction `−2` for `y < 1` (the `S_1` term). The bound `2(A − 1) − 2y log A` holds for all `y ≥ 0` and is what we use.

### 1.3 Jensen's formula on discs centred on `ℝ`

**Lemma 1.3.1 (`circleAverage_abs_im`).** For `A ≥ 0`, `(1/2π)∫_0^{2π} |Im(x + Ae^{iθ})| dθ = 2A/π`.
*Proof.* `Im(circleMap x A θ) = A sin θ` (`circleMap`, `Complex.exp_mul_I`, `x` real). `∫_0^{2π} |sin θ| dθ = ∫_0^π sin + ∫_π^{2π} (−sin) = 2 + 2 = 4` (`integral_add_adjacent_intervals`, `integral_congr` with `Real.sin_nonneg_of_nonneg_of_le_pi`, `Real.sin_nonpos_of_nonpos_of_neg_pi_le` after a shift, `integral_sin`, `cos π = −1`). So the average is `A · 4/(2π) = 2A/π`. ∎

**Lemma 1.3.2 (`sum_log_div_le_circleAverage`, Jensen for a finite set of zeros).** `f` entire, `f(c) ≠ 0`, `A > 0`, `Z` finite, `f = 0` on `Z ⊆ D̄(c, A)`. Then `Σ_{u∈Z} log(A/|c − u|) ≤ circleAverage(log|f|) c A − log|f(c)|`.
*Proof.* Mathlib `AnalyticOnNhd.circleAverage_log_norm` (with `hR : A ≠ 0`, `f.analyticOnNhd`): the right side equals `∑ᶠ u, d(u) log(A/|c − u|)`, `d = divisor f (closedBall c |A|)`.
- `d(u) ≥ 0` for all `u` and `d = 0` outside the closed ball; `log(A/|c − u|) ≥ 0` inside. So every term is `≥ 0` and the finsum (finite support) dominates the sum over `Z`.
- For `u ∈ Z`: `u ≠ c` (`f(c) ≠ 0`), and `d(u) = analyticOrderNatAt f u ≥ 1` (`AnalyticOnNhd.divisor_apply`; the order is finite by the identity theorem on the connected ball, since `f(c) ≠ 0`; it is `≥ 1` since `f(u) = 0`). So `log(A/|c − u|) ≤ d(u) log(A/|c − u|)`.

`finsum_mem`/`finsum_le_finsum` on the finite support completes the comparison. ∎

**Lemma 1.3.3 (`MemBernstein.circleAverage_log_norm_le`).** `f ∈ 𝓑_τ`, `0 ≤ τ`, `1 ≤ M`, `|f| ≤ M` on `ℝ`, `A ≥ 0`: `circleAverage(log|f|) x A ≤ log M + 2τA/π`.
*Proof.* On the circle: `log|f(z)| ≤ log M + τ|Im z|` (Phragmén–Lindelöf `MemBernstein.norm_le`, `Real.log_le_log`, `Real.log_mul`, `Real.log_exp`; if `f(z) = 0` the left side is `0 ≤ log M + τ|Im z|` because `M ≥ 1`). `Real.circleAverage_mono` (integrability: `MeromorphicOn.circleIntegrable_log_norm` and continuity), `Real.circleAverage_add`, `Real.circleAverage_const`, Lemma 1.3.1. ∎

**Lemma 1.3.4 (`MemBernstein.sum_log_div_le`).** With `f(x) = 1` (so `M ≥ 1`) and `Z ⊆ D̄(x, A)` zeros of `f`: `Σ_{u∈Z} log(A/|x − u|) ≤ log M + 2τA/π`. (1.3.2 + 1.3.3, `log 1 = 0`.) ∎

This is the first display of p. 404 with `C = log M`: `(1/2π)∫ log|f(x + Ae^{iθ})| dθ ≤ log M + τA (1/2π)∫|sin θ| dθ = log M + 2τA/π`.

### 1.4 Adding real points (Beurling's Lemmas 1 and 2)

**Lemma 1.4.1 (`exists_finset_real_near`, placement).** Given `η > 0`, `N ∈ ℕ`, there is `h > 0` such that for every `η`-separated `Λ` and every `x ∈ ℝ` there is a set `P` of `N` reals with `h ≤ |p − x| ≤ 1`, `|p − w| ≥ h` for `w ∈ Λ`, and `|p − q| ≥ h` for `p ≠ q` in `P`.
*Proof.* `N₀ := ⌈(4/η + 1)²⌉₊` bounds `#(Λ ∩ D(x, 2))` (M03 `encard_inter_ball_le` with `r = 2`). Put `m := N + N₀`, candidates `c_i = x + 1/2 + i/(2m)`, `i < m`, and `h := 1/(4m) ≤ 1/4`.
- A point `w` is within `h` (strictly) of at most one candidate: two such candidates would be `< 2h = 1/(2m)` apart.
- Points `w ∉ D(x, 2)` are at distance `≥ 1 ≥ h` from every candidate (`|c_i − x| ≤ 1`).
- So at most `N₀` candidates are "bad" (an injection from bad candidates into `Λ ∩ D(x, 2)`), and at least `N` are good; let `P` be `N` of them (`Finset.exists_subset_card_eq`).
- `|p − x| ∈ [1/2, 1]`, `|p − q| ≥ 1/(2m) ≥ h`. ∎

**Lemma 1.4.2 (`exists_isInterpolatingWithConst_union`, iterated Lemma 1).** Given `hB : BeurlingLemma2`, `τ > 0`, `h > 0`, `K ≥ 0`, `N`, there is `K' ≥ 0` such that: if `IsInterpolatingWithConst τ Λ K`, `#P = N`, `|p − w| ≥ h` (`p ∈ P`, `w ∈ Λ`) and `|p − q| ≥ h` (`p ≠ q ∈ P`), then `Λ ∪ P` is interpolating with constant `K'`.
*Proof.* Induction on `N` (for all `Λ`, `P`), with `K'_0 = K` and `K'_{N+1} = (1 + 2K'_N)/C_N`, where `C_N > 0` is the constant of `hB τ hτ h hh K'_N`.
- `N = 0`: `P = ∅`.
- `N + 1`: write `P = insert p P₀` (`Finset.card_eq_succ`), `#P₀ = N`. By induction, `Λ ∪ P₀` has constant `K'_N`. Every point of `Λ ∪ P₀` is at distance `≥ h` from `p`. `hB` gives `φ ∈ 𝓑_τ`, `φ = 0` on `Λ ∪ P₀`, `|φ| ≤ 1` on `ℝ`, `|φ(p)| ≥ C_N`. `beurling_lemma1` (`0 ≤ K'_N`) gives constant `(1 + 2K'_N)/C_N` for `insert p (Λ ∪ P₀) = Λ ∪ P`. ∎

The constants `K'_N` depend on `τ, h, K, N` only: this is the paper's "the new interpolation constant has an upper bound which is independent of the position of the new points, as long as there is a lower bound on the separating distance". Exact cardinality `#P = N` avoids monotonicity in `K`, which fails for `Λ = ∅` (M09 §1.1).

**Lemma 1.4.3 (`exists_testFn`, the function `f` of p. 404).** Given `hB`, `τ > 0`, `η > 0`, `K ≥ 0`, `N`, there is `M` such that for every `η`-separated `Λ` with constant `K` and every `x ∈ ℝ` with `dist(x, Λ) ≥ η/2`, some `f ∈ 𝓑_τ` and `P` (`#P = N`) satisfy `f(x) = 1`, `|f| ≤ M` on `ℝ`, `f = 0` on `Λ` and on `P`, `|p − x| ≤ 1` and `p ∉ Λ` for `p ∈ P`.
*Proof.* `h` from 1.4.1 (for `η`, `N`); `K'` from 1.4.2 (for `h`, `K`, `N`); `δ' := min(h, η/2)`; `C > 0` from `hB τ hτ δ' _ K'`; `M := 1/C`.
- Given `Λ`, `x`: `P` from 1.4.1, so `Λ ∪ P` has constant `K'` (1.4.2) and `dist(x, Λ ∪ P) ≥ δ'`.
- `hB` gives `φ`, `φ = 0` on `Λ ∪ P`, `|φ| ≤ 1` on `ℝ`, `|φ(x)| ≥ C`. Put `f = φ/φ(x)` (`MemBernstein.const_mul`): `f(x) = 1`, `|f| ≤ 1/C` on `ℝ`.
- `p ∉ Λ` since `|p − w| ≥ h > 0`. ∎

**Lemma 1.4.4 (`exists_sum_jensenKernel_le`, the first two displays of p. 404).** For `Λ` with constant `K`, `η`-separated, and `N ∈ ℕ`, there is `M` such that for all `A ≥ 1`, `x ∈ ℝ` and finite `F ⊆ Λ`:

`Σ_{λ∈F} k_A(Re λ − x, |Im λ|) + (N − 1) log A ≤ 2τA/π + log M.`

*Proof.* Let `M₁` be given by 1.4.3 for `(K, N)` and `M₀` for `(0, N)`; `M := max(M₁, M₀)`. Fix `A, x, F`.
1. **Removal.** `Λ' := Λ ∖ D(x, η/2)`. By `η`-separation, `Λ ∩ D(x, η/2)` has at most one point (`Set.encard_le_one_iff`). If `Λ' ≠ ∅`, it has constant `K` (M09 `subset`); if `Λ' = ∅`, constant `0` (M09 `isInterpolatingWithConst_empty`). In both cases 1.4.3 gives `f`, `P` with `|f| ≤ M`.
2. **Zeros.** `Z := {λ ∈ F ∩ Λ' : |x − λ| ≤ A} ⊔ P` (disjoint since `P ∩ Λ' = ∅`; `P ⊆ D̄(x, 1) ⊆ D̄(x, A)`). 1.3.4: `Σ_{u∈Z} log(A/|x − u|) ≤ log M + 2τA/π`.
3. **The added points.** For `p ∈ P`: `0 < |x − p| ≤ 1` (`p ≠ x` since `f(p) = 0 ≠ 1 = f(x)`), so `log(A/|x − p|) ≥ log A`; total `≥ N log A`.
4. **The points of `F`.**
   - `λ ∈ F ∩ Λ'` with `|x − λ| ≤ A`: `k_A ≤ log(A/|x − λ|)` (1.2.3; `|x − λ| ≥ η/2 > 0`).
   - `λ ∈ F ∩ Λ'` with `|x − λ| > A`: `k_A = 0` (1.2.2, `|Re λ − x| + |Im λ| ≥ |x − λ|`).
   - `λ ∈ F ∖ Λ'` (at most one): `k_A ≤ log A` (1.2.1).

   Hence `Σ_F k_A ≤ Σ_{Z ∖ P} log(A/|x − ·|) + log A`.
5. Combine: `Σ_F k_A + N log A ≤ log M + 2τA/π + log A`. ∎

With `N = Q + 2` this is the paper's `∫_1^A m_Λ(x, s) ds/s + (Q + 1) log A ≤ 2τA/π + C` with `C = log M`, independent of `x` and `A`.

### 1.5 Averaging and estimate (1)

**Lemma 1.5.1 (`sum_le_of_forall_sum_jensenKernel_le`, the convolution and Fubini).** `A ≥ 1`, `r > 0`, `F ⊆ rect t r A` finite, `Σ_{λ∈F} k_A(Re λ − x, |Im λ|) ≤ B` for all `x ∈ ℝ`. Then

`Σ_{λ∈F} (2(A − 1) − 2|Im λ| log A) ≤ (r + 2A) B.`

*Proof.* Integrate over `x ∈ [t − A, t + r + A]` (length `r + 2A`): `intervalIntegral.integral_mono_on` (continuity, 1.2.4), `intervalIntegral.integral_finsetSum`, `intervalIntegral.integral_const`. For `λ ∈ F`, `c := Re λ ∈ (t, t + r)`, so `[c − A, c + A] ⊆ [t − A, t + r + A]`, and 1.2.5 (with `y = |Im λ|`) bounds each integral from below. ∎

The paper normalises by `(2R + 2A)^{−1}` with `r = 2R`; the sum over `F ⊆ S_A(x₀, R)` is its `∫_{S_A(x,R)} … dμ_Λ`.

**Lemma 1.5.2 (`exists_encard_inter_rect_le`, counting form of (1)).** `hB`, `τ > 0`, `Λ` interpolating. There is `M` such that for `A > 1`, `t ∈ ℝ`, `r > 0`:

`#(Λ ∩ rect t r A) ≤ (r + 2A) · (2τA/π + log M − log A)/(2(A − 1)).`

*Proof.* `K, η, C_Λ, Q, N = Q + 2` as in the standing notation; `M` from 1.4.4.
- `Λ ∩ rect t r A` is finite (M03 `encard_inter_rect_le`, `Set.encard_ne_top_iff`); let `F` be its `toFinset`.
- 1.4.4 and 1.5.1 with `B = 2τA/π + log M − (Q + 1) log A`:
  `2(A − 1)#F − 2 log A · Σ_F |Im λ| ≤ (r + 2A) B`.
- **Carleson.** `rect t r A ⊆ D(t + r/2, r/2 + A)`, so `Σ_F |Im λ| ≤ C_Λ (r/2 + A) ≤ Q (r/2 + A)` (`tsum` over `Λ ∩ D` dominates the finite sum; `log A ≥ 0`).
- So `2(A − 1)#F ≤ (r + 2A)(B + Q log A) = (r + 2A)(2τA/π + log M − log A)`; divide by `2(A − 1) > 0`. ∎

This is the last display of p. 405: `(2A/(2R + 2A)) #(Λ ∩ S_A(x, R)) ≤ 2τA/π − log A + C'`, with `2A` replaced by `2(A − 1)` (the price of 1.2.5) and no `S_1` term.

**Theorem 1.5.3 (`exists_upperDensity_inter_strip_le`, estimate (1) with `C = 1/4`).** There is `A₀ > 1` with `D⁺(Λ ∩ S_A) ≤ τ/π − (log A)/(4A)` for `A ≥ A₀`.
*Proof.* Let `β_A := (2τA/π + log M − log A)/(2(A − 1)) = τ/π + (c₀ − log A)/(2(A − 1))`, `c₀ := 2τ/π + log M`.
- `(Λ ∩ S_A) ∩ rect t r A' ⊆ Λ ∩ rect t r A` for every `A'` (`|Im| < A`), so by 1.5.2, `nPlus (Λ ∩ S_A) A' r ≤ ofReal(β_A r + 2Aβ_A)`; Lemma 1.1.2 and `⨆_{A'}` give `D⁺(Λ ∩ S_A) ≤ ofReal β_A`.
- `A₀ := max 2 (exp(2c₀))`. For `A ≥ A₀`: `L := log A ≥ max(log 2, 2c₀)`, so `c₀ − L ≤ −L/2` and `β_A ≤ τ/π − L/(4(A − 1)) ≤ τ/π − L/(4A)` (`L ≥ 0`). ∎

**Theorem 1.5.4 (`theorem1_necessity_density`).** `hB`, `τ > 0`, `Λ` interpolating ⇒ `D⁺(Λ) < τ/π`.
*Proof.*
1. M10: `Λ` separated and two-sided Carleson; M03 `IsTwoSidedCarlesonSeq.ofReal_mul_encard_le` gives `K_C` (the hypothesis of 1.1.4). 1.5.3 gives `A₀`.
2. Choose `A ≥ A₀` with `log A > 2K_C` and `K_C/(2A) < τ/π`.
3. `Λ = (Λ ∩ S_A) ∪ (Λ ∖ S_A)` (`Set.inter_union_sdiff`); Lemma 1.1.3, 1.5.3 and 1.1.4:
   `D⁺(Λ) ≤ ofReal(τ/π − L/(4A)) + ofReal(K_C/(2A))`.
4. If `τ/π − L/(4A) ≥ 0`: the sum is `ofReal(τ/π − (L − 2K_C)/(4A))` (`ENNReal.ofReal_add`) `< ofReal(τ/π)`. Otherwise it is `ofReal(K_C/(2A)) < ofReal(τ/π)`. (`ENNReal.ofReal_lt_ofReal_iff`, `τ/π > 0`.) ∎

---

## 2. Lean statements

Namespace `OCS`; `open MeasureTheory Metric Set Complex Filter Topology`, `open scoped ENNReal NNReal ComplexConjugate`. Proofs `sorry`, except `jensenKernel_nonneg`.

### 2.1 `Necessity/Density.lean` (imports `Necessity.SepCarleson`, `Carleson.Sequences`)

```lean
namespace OCS

/-! ## Densities -/

/-- `limsup (u + v) ≤ limsup u + limsup v` in `ℝ≥0∞`, for any filter.  (Mathlib's
`ENNReal.limsup_add_le` assumes `CountableInterFilter`, which `atTop : Filter ℝ` is not.) -/
theorem ennreal_limsup_add_le {α : Type*} (f : Filter α) (u v : α → ℝ≥0∞) :
    limsup (u + v) f ≤ limsup u f + limsup v f := by
  sorry

/-- An eventual linear bound `u(r) ≤ αr + β` gives `limsup u(r)/r ≤ α`. -/
theorem limsup_div_le_of_le {u : ℝ → ℝ≥0∞} {α β : ℝ}
    (h : ∀ r : ℝ, 0 < r → u r ≤ ENNReal.ofReal (α * r + β)) :
    limsup (fun r : ℝ ↦ u r / ENNReal.ofReal r) atTop ≤ ENNReal.ofReal α := by
  sorry

/-- Subadditivity of the upper uniform density. -/
theorem upperDensity_union_le (Λ₁ Λ₂ : Set ℂ) :
    upperDensity (Λ₁ ∪ Λ₂) ≤ upperDensity Λ₁ + upperDensity Λ₂ := by
  sorry

/-- **`D⁺(Λ ∖ S_A) ≤ K/(2A)`** (p. 403) from the Carleson condition in the form of M03
(`IsTwoSidedCarlesonSeq.ofReal_mul_encard_le`): `rect t r A' ∖ S_A` lies in the disc
`D(t + r/2, r/2 + A')`, which has at most `K(r/2 + A')/A` points with `|Im| ≥ A`. -/
theorem upperDensity_diff_strip_le {Λ : Set ℂ} {K : ℝ≥0}
    (hC : ∀ x : ℝ, ∀ ρ : ℝ, 0 < ρ → ∀ A : ℝ,
      ENNReal.ofReal A * (Λ ∩ ball (x : ℂ) ρ ∩ {w | A ≤ |w.im|}).encard ≤ K * ENNReal.ofReal ρ)
    {A : ℝ} (hA : 0 < A) :
    upperDensity (Λ \ {z : ℂ | |z.im| < A}) ≤ ENNReal.ofReal (K / (2 * A)) := by
  sorry

/-! ## The Jensen kernel -/

/-- The kernel `k_A(u, y) = log⁺(A / max(1, |u| + y))`.  For a point `λ` and a centre `x`,
`k_A(Re λ − x, |Im λ|) = ∫_1^A χ(λ ∈ square(x, s)) ds/s`, where `square(x, s) = {|Re z − x| + |Im z| < s}`
is the square of Fig. 1 (p. 405) inscribed in `D(x, s)`. -/
def jensenKernel (A u y : ℝ) : ℝ :=
  max 0 (Real.log (A / max 1 (|u| + y)))

theorem jensenKernel_nonneg (A u y : ℝ) : 0 ≤ jensenKernel A u y :=
  le_max_left _ _

theorem jensenKernel_le_log {A : ℝ} (hA : 1 ≤ A) (u y : ℝ) : jensenKernel A u y ≤ Real.log A := by
  sorry

theorem jensenKernel_eq_zero {A u y : ℝ} (hA : 0 < A) (h : A ≤ |u| + y) :
    jensenKernel A u y = 0 := by
  sorry

/-- The square is inscribed in the disc: `|x − z| ≤ |Re z − x| + |Im z|`. -/
theorem jensenKernel_le_log_div {A : ℝ} (hA : 1 ≤ A) {x : ℝ} {z : ℂ} (hz : 0 < ‖(x : ℂ) - z‖)
    (hzA : ‖(x : ℂ) - z‖ ≤ A) :
    jensenKernel A (z.re - x) |z.im| ≤ Real.log (A / ‖(x : ℂ) - z‖) := by
  sorry

theorem continuous_jensenKernel (A y : ℝ) : Continuous fun u ↦ jensenKernel A u y := by
  sorry

/-- **The averaged kernel** (p. 405): `∫ k_A(c − x, y) dx = ∫_1^A 2(s − y)⁺ ds/s ≥ 2(A − 1) − 2y log A`
over any interval containing `[c − A, c + A]`. -/
theorem integral_jensenKernel_ge {A y : ℝ} (hA : 1 ≤ A) (hy : 0 ≤ y) {a b c : ℝ}
    (ha : a ≤ c - A) (hb : c + A ≤ b) :
    2 * (A - 1) - 2 * y * Real.log A ≤ ∫ x in a..b, jensenKernel A (c - x) y := by
  sorry

/-! ## Jensen's formula -/

/-- `(1/2π) ∫_0^{2π} |Im(x + Ae^{iθ})| dθ = 2A/π`. -/
theorem circleAverage_abs_im (x : ℝ) {A : ℝ} (hA : 0 ≤ A) :
    Real.circleAverage (fun z : ℂ ↦ |z.im|) (x : ℂ) A = 2 * A / Real.pi := by
  sorry

/-- **Jensen's inequality for a finite set of zeros** (from Mathlib's
`AnalyticOnNhd.circleAverage_log_norm`; each zero has divisor `≥ 1`, all terms are `≥ 0`). -/
theorem sum_log_div_le_circleAverage {f : ℂ → ℂ} (hf : Differentiable ℂ f) {c : ℂ}
    (hfc : f c ≠ 0) {A : ℝ} (hA : 0 < A) (Z : Finset ℂ) (hZ : ∀ u ∈ Z, f u = 0 ∧ ‖c - u‖ ≤ A) :
    ∑ u ∈ Z, Real.log (A / ‖c - u‖) ≤
      Real.circleAverage (fun z ↦ Real.log ‖f z‖) c A - Real.log ‖f c‖ := by
  sorry

/-- `circleAverage log|f| ≤ log M + 2τA/π` on circles centred on `ℝ`, for `f ∈ 𝓑_τ` with
`|f| ≤ M` on `ℝ` (Phragmén–Lindelöf and `circleAverage_abs_im`). -/
theorem MemBernstein.circleAverage_log_norm_le {τ : ℝ} {f : ℂ → ℂ} (hf : MemBernstein τ f)
    (hτ : 0 ≤ τ) {M : ℝ} (hM1 : 1 ≤ M) (hM : ∀ y : ℝ, ‖f y‖ ≤ M) (x : ℝ) {A : ℝ} (hA : 0 ≤ A) :
    Real.circleAverage (fun z ↦ Real.log ‖f z‖) (x : ℂ) A ≤ Real.log M + 2 * τ * A / Real.pi := by
  sorry

/-- **Jensen's inequality for `𝓑_τ`** (p. 404): `Σ_{u ∈ Z} log(A/|x − u|) ≤ log M + 2τA/π` for a
finite set `Z ⊆ D̄(x, A)` of zeros of `f`, `f(x) = 1`. -/
theorem MemBernstein.sum_log_div_le {τ : ℝ} {f : ℂ → ℂ} (hf : MemBernstein τ f) (hτ : 0 ≤ τ)
    {M : ℝ} (hM : ∀ y : ℝ, ‖f y‖ ≤ M) {x : ℝ} (hfx : f x = 1) {A : ℝ} (hA : 0 < A)
    (Z : Finset ℂ) (hZ : ∀ u ∈ Z, f u = 0 ∧ ‖(x : ℂ) - u‖ ≤ A) :
    ∑ u ∈ Z, Real.log (A / ‖(x : ℂ) - u‖) ≤ Real.log M + 2 * τ * A / Real.pi := by
  sorry

/-! ## Adding real points: Beurling's Lemmas 1 and 2 (pp. 403–404) -/

/-- **Placing the new points** (pigeonhole): `N` real points in `[x + 1/2, x + 1]`, at distance
`≥ h` from each other, from `x` and from an `η`-separated `Λ`, with `h` depending only on `η, N`. -/
theorem exists_finset_real_near {η : ℝ} (hη : 0 < η) (N : ℕ) :
    ∃ h : ℝ, 0 < h ∧ ∀ Λ : Set ℂ, (∀ a ∈ Λ, ∀ b ∈ Λ, a ≠ b → η ≤ ‖a - b‖) → ∀ x : ℝ,
      ∃ P : Finset ℝ, P.card = N ∧ (∀ p ∈ P, h ≤ |p - x| ∧ |p - x| ≤ 1) ∧
        (∀ p ∈ P, ∀ w ∈ Λ, h ≤ ‖(p : ℂ) - w‖) ∧ ∀ p ∈ P, ∀ q ∈ P, p ≠ q → h ≤ |p - q| := by
  sorry

/-- **Iterated Lemma 1** (with Lemma 2 at each step): adding `N` real points, `h`-separated from
each other and from `Λ`, gives an interpolation constant `K'` depending only on `τ, h, K, N`. -/
theorem exists_isInterpolatingWithConst_union (hB : BeurlingLemma2) {τ : ℝ} (hτ : 0 < τ) {h : ℝ}
    (hh : 0 < h) {K : ℝ} (hK : 0 ≤ K) (N : ℕ) :
    ∃ K' : ℝ, 0 ≤ K' ∧ ∀ (Λ : Set ℂ) (P : Finset ℝ), IsInterpolatingWithConst τ Λ K →
      P.card = N → (∀ p ∈ P, ∀ w ∈ Λ, h ≤ ‖(p : ℂ) - w‖) →
      (∀ p ∈ P, ∀ q ∈ P, p ≠ q → h ≤ |p - q|) →
      IsInterpolatingWithConst τ (Λ ∪ (fun p : ℝ ↦ (p : ℂ)) '' ↑P) K' := by
  sorry

/-- **The test function** (p. 404): `f ∈ 𝓑_τ`, `f(x) = 1`, `f = 0` on `Λ` and at `N` real points
within distance `1` of `x` (not in `Λ`), `‖f‖_∞ ≤ M` with `M` independent of `Λ` and `x`. -/
theorem exists_testFn (hB : BeurlingLemma2) {τ : ℝ} (hτ : 0 < τ) {η : ℝ} (hη : 0 < η) {K : ℝ}
    (hK : 0 ≤ K) (N : ℕ) :
    ∃ M : ℝ, ∀ Λ : Set ℂ, IsInterpolatingWithConst τ Λ K →
      (∀ a ∈ Λ, ∀ b ∈ Λ, a ≠ b → η ≤ ‖a - b‖) → ∀ x : ℝ, (∀ w ∈ Λ, η / 2 ≤ ‖(x : ℂ) - w‖) →
      ∃ (f : ℂ → ℂ) (P : Finset ℝ), MemBernstein τ f ∧ f x = 1 ∧ (∀ y : ℝ, ‖f y‖ ≤ M) ∧
        (∀ w ∈ Λ, f w = 0) ∧ P.card = N ∧ ∀ p ∈ P, |p - x| ≤ 1 ∧ f p = 0 ∧ (p : ℂ) ∉ Λ := by
  sorry

/-- **Jensen's formula with the kernel** (p. 404, first two displays): for every `x ∈ ℝ` and every
finite `F ⊆ Λ`, `Σ_{λ∈F} k_A(Re λ − x, |Im λ|) + (N − 1) log A ≤ 2τA/π + log M`.  The point of `Λ`
in `D(x, η/2)` (if any) is removed before applying `exists_testFn`; it costs one `log A`. -/
theorem exists_sum_jensenKernel_le (hB : BeurlingLemma2) {τ : ℝ} (hτ : 0 < τ) {Λ : Set ℂ}
    {K : ℝ} (hK : IsInterpolatingWithConst τ Λ K) {η : ℝ} (hη : 0 < η)
    (hsep : ∀ a ∈ Λ, ∀ b ∈ Λ, a ≠ b → η ≤ ‖a - b‖) (N : ℕ) :
    ∃ M : ℝ, ∀ A : ℝ, 1 ≤ A → ∀ x : ℝ, ∀ F : Finset ℂ, ↑F ⊆ Λ →
      ∑ w ∈ F, jensenKernel A (w.re - x) |w.im| + ((N : ℝ) - 1) * Real.log A ≤
        2 * τ * A / Real.pi + Real.log M := by
  sorry

/-! ## Averaging and the estimate (1) (pp. 404–405) -/

/-- **Averaging over `x`** (the convolution with `(r + 2A)⁻¹ χ_{[t−A, t+r+A]}` and Fubini). -/
theorem sum_le_of_forall_sum_jensenKernel_le {A B t r : ℝ} (hA : 1 ≤ A) (hr : 0 < r)
    (F : Finset ℂ) (hF : ∀ w ∈ F, w ∈ rect t r A)
    (hJ : ∀ x : ℝ, ∑ w ∈ F, jensenKernel A (w.re - x) |w.im| ≤ B) :
    ∑ w ∈ F, (2 * (A - 1) - 2 * |w.im| * Real.log A) ≤ (r + 2 * A) * B := by
  sorry

/-- **The counting form of (1)**: `#(Λ ∩ rect t r A) ≤ (r + 2A)(2τA/π + log M − log A)/(2(A − 1))`,
with `M` independent of `A, t, r`. -/
theorem exists_encard_inter_rect_le (hB : BeurlingLemma2) {τ : ℝ} (hτ : 0 < τ) {Λ : Set ℂ}
    (h : IsInterpolating τ Λ) :
    ∃ M : ℝ, ∀ A : ℝ, 1 < A → ∀ t r : ℝ, 0 < r →
      (Λ ∩ rect t r A).encard ≤ ENNReal.ofReal
        ((r + 2 * A) * ((2 * τ * A / Real.pi + Real.log M - Real.log A) / (2 * (A - 1)))) := by
  sorry

/-- **Estimate (1)** (p. 403), with `C = 1/4`: `D⁺(Λ ∩ S_A) ≤ τ/π − (log A)/(4A)` for wide strips. -/
theorem exists_upperDensity_inter_strip_le (hB : BeurlingLemma2) {τ : ℝ} (hτ : 0 < τ)
    {Λ : Set ℂ} (h : IsInterpolating τ Λ) :
    ∃ A₀ : ℝ, 1 < A₀ ∧ ∀ A : ℝ, A₀ ≤ A →
      upperDensity (Λ ∩ {z : ℂ | |z.im| < A}) ≤
        ENNReal.ofReal (τ / Real.pi - Real.log A / (4 * A)) := by
  sorry

/-- **Theorem 1, necessity of the density condition** (§2, pp. 403–405), assuming Beurling's
Lemma 2. -/
theorem theorem1_necessity_density (hB : BeurlingLemma2) {τ : ℝ} (hτ : 0 < τ) (Λ : Set ℂ)
    (h : IsInterpolating τ Λ) : upperDensity Λ < ENNReal.ofReal (τ / Real.pi) := by
  sorry

end OCS
```

**Edge cases checked.**
- `limsup_div_le_of_le`: no sign condition on `α` (for `α < 0` the bound is eventually `0`).
- `upperDensity_diff_strip_le`, `upperDensity_union_le`: hold for every `Λ` (the latter needs Lemma 1.1.1 for the filter `atTop` on `ℝ`).
- `MemBernstein.circleAverage_log_norm_le` needs `1 ≤ M`: at a zero of `f` on the circle, `log 0 = 0` must be `≤ log M + τ|Im z|` pointwise (`Real.circleAverage_mono` is pointwise on the sphere).
- `sum_log_div_le_circleAverage`: `f(c) ≠ 0` excludes `c ∈ Z` and `f ≡ 0`; `log(A/0)` never occurs.
- `exists_testFn`, `exists_isInterpolatingWithConst_union`: `#P = N` exactly (no monotonicity in `K` needed; `Λ = ∅` allowed with `K = 0`).
- `exists_sum_jensenKernel_le`: the case `Λ ∖ D(x, η/2) = ∅` is handled with the junk constant `K(∅) = 0`, whence the two applications of `exists_testFn` and `M = max(M₁, M₀)`. For `N = 0` the statement is still true.
- `exists_encard_inter_rect_le`: if the bracket is negative the right side is `ofReal(…) = 0`; the proof shows `#F = 0` then (the inequality `2(A − 1)#F ≤ (r + 2A)(…)` is proved in `ℝ`).
- `theorem1_necessity_density` (comparator statement): for `Λ = ∅`, `D⁺ = 0 < τ/π`, consistent.

---

## 3. Notes for NOTEBOOK

Checked against NOTEBOOK.md (N-01–N-27): N-12 (Lemmas 1, 2 quoted; real sequences in [B]) is not repeated.

- **p. 404 (S), "we remove the point from `Λ` closest to `x`".** This works as printed: if `λ₀` is the closest point (distance `d₀`), every other point is at distance `≥ max(d₀, η − d₀) ≥ η/2` from `x` (`η` the separation constant), so Lemma 2 applies with a uniform `δ`. (An earlier version of this note claimed a gap; withdrawn after referee rv3.) The formalization removes the at most one point in `D(x, η/2)` and always adds `Q + 2` points, which avoids a case distinction.
- **p. 404 (G), the Jensen step.** `log|f(x)| = 0`; each added point, at distance `≤ 1`, contributes `≥ log A`; `(1/2π)∫ log|f(x + Ae^{iθ})| dθ ≤ log M + τA(1/2π)∫|sin θ| dθ = log M + 2τA/π` (Phragmén–Lindelöf). So `C = log M`. In the removal case, `(Q + 2) log A − log A = (Q + 1) log A`, the removed point counting at most `log A`.
- **p. 404 (T, notation).** `n_Λ(x, s)` and `m_Λ(x, s)`: the subscript is `Λ` (not `A`); `m_Λ(x, s)` counts points in the square `{|Re z − x| + |Im z| < s}` inscribed in `D(x, s)` (Fig. 1).
- **p. 405 (S), the averaged kernel.** The paper's lower bound `∫_1^A 2(1 − |Im z|/s)⁺ ds ≥ 2A − 2(log A + 1)|Im z|` holds only for `|Im z| ≥ 1`; for `|Im z| < 1` it needs `−2`, which is the `S_1(x, R)` term on the right, bounded "because `Λ` is separated". The bound `∫_1^A 2(s − y)⁺ ds/s ≥ 2(A − 1) − 2y log A` holds for all `y ≥ 0` (`(s − y)⁺ ≥ s − y`) and removes both the `S_1` term and this use of separation (Lemma 1.2.5).
- **p. 405 (G), "Since `Λ` satisfies the Carleson condition with constant `Q`".** It is applied on `S_A(x, R) ⊆ D(x, R + A)` (or `D(x, √(R² + A²))`): `Σ_{S_A(x,R)} |Im z| ≤ Q(R + A)`, so the term is `2(log A + 1)Q(R + A)/(2R + 2A) = Q(log A + 1)`. With `−(Q + 1) log A` this leaves `−log A + Q`, absorbed in `C'`. `Q ≥` the Carleson constant suffices (strict "exceeds" is not needed).
- **p. 404 (S).** "We note that trivially the Carleson constant remains bounded by `Q`": true (added points are real), but not used — the Carleson condition is only applied to `Λ` itself.
- **p. 405 (G), "which yields the desired estimate (1)".** From `(2A/(2R + 2A)) #(Λ ∩ S_A(x, R)) ≤ 2τA/π − log A + C'`: `#/(2R + 2A) ≤ τ/π − (log A − C')/(2A)`, uniformly in `x`; letting `R → ∞`, `D⁺(Λ ∩ S_A) ≤ τ/π − (log A − C')/(2A) ≤ τ/π − (log A)/(4A)` once `log A ≥ 2C'`. So (1) holds with `C = 1/4` "for wide strips". With the definition `D⁺ = lim_{A'} lim_r`, `D⁺(Λ ∩ S_A)` reduces to `limsup_r n⁺_A(r)/r` for `Λ`.
- **p. 403 (G), "will then follow by combining the two estimates".** Uses the subadditivity `D⁺(Λ) ≤ D⁺(Λ ∩ S_A) + D⁺(Λ ∖ S_A)` (Lemma 1.1.3; for the formal `⨆ limsup` definition it needs `limsup` subadditivity in `ℝ≥0∞`), and `D⁺(Λ ∖ S_A) ≤ K/(2A)` is `o((log A)/A)`.
- **p. 403 (S), "`D⁺(Λ ∖ S_A) ≤ K/A`".** With the Carleson constant `C_Λ`: `≤ C_Λ/(2A)` (Lemma 1.1.4). "(or even the separation)" is correct for the paper's `σ` (hyperbolic separation suffices, the dyadic layers above `A` give a geometric series), false for Euclidean separation alone; not used.
- **p. 403 (D).** `D⁺` is defined (p. 401) for separated `Λ`; the formal `upperDensity` is defined for every `Λ`, and the necessity proof first establishes separation (M10). The proof works directly with `⨆_A limsup_r nPlus/r`.

---

## 4. Implementation notes

### 4.1 Status of the proof skeleton

The deductions of Theorem 1.5.4 (`theorem1_necessity_density` from M10, M03 `ofReal_mul_encard_le`, 1.1.3, 1.1.4, 1.5.3) and of the density part of Theorem 1.5.3 (from 1.5.2 and 1.1.2) were **typechecked** against the compiled scaffold in a scratch file (not committed), leaving only the elementary real inequalities (choice of `A`; `β_A ≤ τ/π − (log A)/(4A)`) as `sorry`. The statements fit together as written (hypothesis forms of M03, `ℕ∞ → ℝ≥0∞` casts in `nPlus`).

### 4.2 API notes

- **`nPlus` and `upperDensity`.** `nPlus Λ A r = ⨆ t, ((Λ ∩ rect t r A).encard : ℝ≥0∞)` — note the `ℕ∞ → ℝ≥0∞` cast (`ENat.toENNReal`); `(n : ℕ∞)` casts by `simp`/`ENat.toENNReal_coe`. A bound `encard ≤ ofReal b` for all `t` gives `nPlus ≤ ofReal b` by `iSup_le`.
- **Finite sets.** `(Λ ∩ rect t r A).Finite` from `encard_inter_rect_le` (`≠ ⊤`) and `Set.encard_ne_top_iff`; then `Set.Finite.toFinset`, `Set.Finite.encard_eq_coe_toFinset_card`, `Finset.sum` over it.
- **Jensen.** `Differentiable.analyticAt` gives `AnalyticOnNhd ℂ f (closedBall c |A|)`; `abs_of_pos hA`. The finsum: restrict to the finite support `(divisor f _).finiteSupport (isCompact_closedBall _ _)`; `finsum_eq_sum_of_support_subset`, then `Finset.sum_le_sum_of_subset_of_nonneg` from `Z` to the support's `toFinset` (`Z ⊆ support` because `d(u) ≥ 1`).
- **Order of a zero.** For the divisor value use `AnalyticOnNhd.divisor_apply : divisor f U z = ((analyticOrderAt f z).map (↑)).untop₀`; finiteness of the order from the identity theorem (`AnalyticOnNhd.analyticOrderAt_ne_top_of_isPreconnected` with `isPreconnected_closedBall`/`convex_closedBall`, or `AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero`); `≥ 1` from `analyticOrderAt_eq_zero` iff `f u ≠ 0`.
- **`circleMap`.** `circleMap c R θ = c + R * exp(θ * I)`; `(circleMap (x:ℂ) A θ).im = A * Real.sin θ` by `simp [circleMap, Complex.exp_mul_I]` (or `circleMap_im`-type simp lemmas if available).
- **Placement.** Candidates as `Finset.image (fun i : ℕ ↦ x + 1/2 + i/(2m)) (Finset.range m)`; the bad set's cardinality via `Finset.card_le_card_of_injOn` into `(Λ ∩ ball x 2)` (finite by M03).
- **Induction in 1.4.2.** `induction N generalizing` nothing but `P`, `Λ`; the constant is built by `Nat.rec` or inside the `∃` of the IH (`obtain ⟨K', hK'0, hK'⟩ := ih`, then `obtain ⟨C, hC, hCφ⟩ := hB τ hτ h hh K'`).
- **Real/`ℝ≥0∞`.** Keep the analysis in `ℝ` (finite sums, interval integrals); convert only at `encard` (`ENNReal.ofReal_le_ofReal`, `Nat.cast_le`) and at the densities.

### 4.3 Estimated size

| Lemma | Lines |
|---|---|
| 1.1.1–1.1.4 densities | 120 |
| 1.2.1–1.2.4 kernel basics | 40 |
| 1.2.5 averaged kernel | 80 |
| 1.3.1 `circleAverage_abs_im` | 30 |
| 1.3.2 Jensen for finite zero sets | 55 |
| 1.3.3–1.3.4 | 40 |
| 1.4.1 placement | 70 |
| 1.4.2–1.4.3 Lemmas 1, 2 | 80 |
| 1.4.4 Jensen with the kernel | 90 |
| 1.5.1 averaging | 30 |
| 1.5.2–1.5.4 (1) and the theorem | 110 |
| **Total** | **≈ 745** |

### 4.4 Risks

Moderate.
- **Jensen (1.3.2):** the Mathlib formula is recent; the divisor/finsum API (`untop₀`, `locallyFinsuppWithin`) may need some exploration. Fallback: `AnalyticOnNhd.sum_divisor_le` does not give the weighted sum, so the formula itself must be used.
- **Averaged kernel (1.2.5):** either route (layer cake with Tonelli, or piecewise `integral_log`) is ~80 lines of calculus.
- **Placement (1.4.1):** combinatorics, easy but fiddly.
- **External hypothesis.** `BeurlingLemma2` is used as is (M00): with `δ = min(h, η/2)` for the final function and `δ = h` in the iteration, and the constants `k` produced by the iteration.
- **Doubts about the main statement.** None found. `theorem1_necessity_density (hB : BeurlingLemma2)` is exactly the comparator statement; the proof uses `BeurlingLemma2` only through Lemmas 1.4.2–1.4.3, for complex `Λ` (as the paper does; cf. N-12 on [B] treating real sequences).

### 4.5 Implementation record (branch `impl/impl-m11`, 2026-11-02)

All 21 `sorry`s of `Necessity/Density.lean` are proved, including `theorem1_necessity_density`. No frozen statement was changed: `scripts/check_statements.py reviewed-m09-m11 .` prints `OK`. After merging `main` (M09 proved), every declaration up to and including `exists_sum_jensenKernel_le` and `sum_le_of_forall_sum_jensenKernel_le` depends only on `propext`, `Classical.choice` and `Quot.sound`. `exists_encard_inter_rect_le`, `exists_upperDensity_inter_strip_le` and `theorem1_necessity_density` also depend on `sorryAx`, only through M10 `theorem1_necessity_separated_carleson` (`Necessity/SepCarleson.lean`, still being proved in parallel). Size: 907 lines (724 inserted), against the estimate of ≈ 745.

**Helpers added** (namespace `OCS`, all in `Density.lean`):
- `intervalIntegrable_jensenKernel`, `integral_jensenKernel_zero` (`∫₀^A k_A(v, 0) dv = A − 1`), `integral_jensenKernel_zero_ge` (`∫₀^A k_A(u, y) du ≥ A − 1 − y log A`);
- `circleMap_ofReal_im`, `integral_abs_sin_two_pi` (`∫₀^{2π} |sin| = 4`), `one_le_divisor_of_eq_zero` (the divisor of an entire `f ≢ 0` is `≥ 1` at a zero);
- `card_inter_ball_two_le` (an `η`-separated set has at most `⌈(4/η + 1)²⌉₊` points in a disc of radius 2; M03 `encard_inter_ball_le`), `norm_ofReal_sub_ofReal`;
- `sum_abs_im_le_of_subset_rect` (`Σ_F |Im λ| ≤ C(r/2 + A)` for a finite `F ⊆ Λ ∩ rect t r A`), `density_bound_le` (the real inequality `β_A ≤ τ/π − (log A)/(4A)` of 1.5.3).

**Deviations from §1 / §4.2.**
- 1.2.4: `continuous_jensenKernel` has no hypothesis on `A`. For `A = 0` the kernel is the constant `0`; for `A ≠ 0`, `Continuous.log`.
- 1.2.5: neither the layer-cake route nor the three-case direct route. For `u, y ≥ 0`, `k_A(u, y) = k_A(u + y, 0)`, so `∫₀^A k_A(·, y) = ∫_y^{A+y} k_A(·, 0) ≥ ∫₀^A k_A(·, 0) − y log A` (nonnegativity, `k_A ≤ log A`), and `∫₀^A k_A(v, 0) dv = log A + ∫_1^A (log A − log v) dv = A − 1` (`integral_log`). No case split on `y`. Evenness by `intervalIntegral.integral_comp_neg`; the interval `[a, b]` is handled by `intervalIntegral.integral_comp_sub_left` and `integral_mono_interval`.
- 1.3.3: the right side is computed with `Real.circleAverage_fun_add`, `Real.circleAverage_const`, `Real.circleAverage_fun_smul`; integrability by `ContinuousOn.circleIntegrable'` and `MeromorphicOn.circleIntegrable_log_norm`.
- 1.4.1: `m = N + N₀ + 1` candidates (the `+ 1` keeps `m ≥ 1` when `N = N₀ = 0`), `h = 1/(4m)`. The bad candidates inject into `Λ ∩ D(x, 2)` through a `choose`n witness (`Finset.card_le_card_of_injOn`); `Finset.le_card_sdiff`, `Finset.exists_subset_card_eq`.
- 1.4.3: `f = φ(x)⁻¹ φ`, `M = 1/C` (`inv_anti₀`).
- 1.4.4: `Λ' = Λ ∩ {w : η/2 ≤ |x − w|}` (the same set as `Λ ∖ D(x, η/2)`). The zero set is `F' ∪ P`, with `F'` the points of `F` with `η/2 ≤ |x − w| ≤ A`. The points of `F` with `|x − w| < η/2` form a filter of card `≤ 1` (`Finset.card_le_one`).
- 1.5.2: no integer `Q`: `N = ⌈C⌉₊ + 2` with `C : ℝ≥0` the Carleson constant of the definition (`IsTwoSidedCarlesonSeq` is used directly, not through `ofReal_mul_encard_le`). The Carleson sum is compared with the finite sum by `tsum_subtype` and `ENNReal.sum_le_tsum`.
- 1.5.4: `A = max A₀ (max (exp(2K_C + 1)) (K_C/(τ/π) + 1))`. The combination step is referee rv3's `T1.lean`, verbatim except `Set.inter_union_diff` → `Set.inter_union_sdiff`.

**Mathlib v4.35 pitfalls met.**
- `le_add_of_forall_lt` needs an `AddCommGroup`, so it does not apply to `ℝ≥0∞`; `ennreal_limsup_add_le` uses `ENNReal.le_of_forall_pos_le_add` and `ENNReal.lt_add_right` instead.
- The divisor lemmas are `MeromorphicOn.AnalyticOnNhd.divisor_apply` and `MeromorphicOn.AnalyticOnNhd.divisor_nonneg`. The order is finite by `AnalyticOnNhd.analyticOrderAt_ne_top_of_isPreconnected` (on `univ`).
- `ContinuousOn.circleIntegrable'` asks for continuity on `sphere c |R|` (no sign condition on `R`); the circle-average lemmas live in namespace `Real`.
- `rw [Finset.sum_filter]` rewrites the *first* filtered sum of the goal; pass the predicate explicitly.
- `Finset.card_nsmul_le_sum _ _ _ h` gets stuck on `AddLeftMono ?m`; give `s`, `f`, `n` explicitly.
- `exact_mod_cast encard_le_encard fun z hz ↦ ⟨…⟩` fails (the anonymous constructor has no expected type); state the inclusion as a `have` first.
- `Set.inter_union_diff` is deprecated in favour of `Set.inter_union_sdiff`.
