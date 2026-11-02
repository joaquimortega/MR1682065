# M10 — Necessity of separation and of the Carleson condition

**Lean file** (namespace `OCS`, all statements compiled, proofs `sorry` except the main theorem, which is a two-line composition):
- `OrtegaCerdaSeip/Necessity/SepCarleson.lean`: uniform separation from interpolation (finite Blaschke products), `σ`-separation, the easy half of Carleson's interpolation theorem (uniform separation ⇒ Carleson), **`theorem1_necessity_separated_carleson`**.

**Paper:** §2, p. 403, first paragraph (restriction to `H^∞(ℂ^±_a)`, Carleson's interpolation theorem [G, p. 287]).

**Depends on:**
- M00 (`Defs.lean`): `sigmaDist`, `IsSeparated`, `IsTwoSidedCarlesonSeq`, `IsInterpolating`, `IsInterpolatingWithConst`.
- M09 (exact names): `exists_isInterpolatingWithConst`, `IsInterpolatingWithConst.one_le`, `IsInterpolatingWithConst.image_conj`, `IsInterpolatingWithConst.exists_hInf_upper`.
- M06 (exact names): `pseudoHyp`, `pseudoHyp_comm`, `pseudoHyp_nonneg`, `pseudoHyp_lt_one`, `one_sub_pseudoHyp_sq`, `finBlaschke`, `norm_finBlaschke`, `norm_le_mul_norm_finBlaschke`.
- M08: `sigmaDist_comm` (declared in `Sampling/Lemma5.lean`; imported from there — see the flag below).
- Mathlib: `Real.log_le_sub_one_of_pos`, `Real.log_prod`, `Real.log_le_log`, `Real.log_inv`, `Finset.prod_image`, `Finset.sum_le_sum`, `Finset.sum_filter_add_sum_filter_not`, `Finset.exists_min_image`, `ENNReal.tsum_eq_iSup_sum`, `ENNReal.ofReal_sum_of_nonneg`, `ENNReal.tsum_union_le` / `ENNReal.tsum_mono_subtype`, `Equiv.tsum_eq` (reflection), `Complex.norm_le_abs_re_add_abs_im`, `Complex.abs_im_le_norm`, `exists_pow_lt_of_lt_one` / `exists_nat_gt`.

**Exported to:** M11 (`theorem1_necessity_separated_carleson`), M15 (`theorem1_necessity_separated_carleson`, with **exactly** the statement of `comparator/statements.lean`; `Main.lean` must re-export it, not redeclare it).

**Flags.**
- `sigmaDist_comm` lives in `Sampling/Lemma5.lean` (M08). This file imports `Sampling.Lemma5` only for it (a new M10 → M08 edge, not in the README dependency graph); it would be better placed in a basic file (e.g. `Bernstein/Basic.lean` or a new `Basics.lean`), together with `sigmaDist_conj_conj` (declared here).
- `IsUniformlySeparated` and the "uniform separation ⇒ Carleson" lemmas are general facts about `ℂ⁺` (Carleson's theorem, easy half); they could move to M06 (`Products/BlaschkeCarleson.lean`), next to the converse `exists_uniformSep`.
- The module docstring of M06's `Products/BlaschkeCarleson.lean` still carries the "Warning (E1)" written for the old Euclidean `σ`; with the corrected `σ` it is obsolete (`IsSeparated.isHypSeparated`).

---

## 0. The paper

Read from the 300-dpi page images (pp. 402–403).

**p. 402.** "We start by proving the necessity of separation and the Carleson condition. For any real number `a` we set `ℂ⁺_a = {z ∈ ℂ : Im z > a}`, `ℂ⁻_a = {z ∈ ℂ : Im z < a}`."

**p. 403.** "If `Λ` is an interpolating sequence for `𝓑_τ`, then `Λ ∩ ℂ⁺_a` is an interpolating sequence for the space `H^∞(ℂ⁺_a)` of bounded analytic functions in `ℂ⁺_a`. To see this, consider `Λ' = ℂ⁺_a ∩ Λ`. For any bounded sequence `{c_k}` set `a_k = c_k e^{−iτλ'_k}`. Clearly `sup_k |a_k| e^{−τ Im λ'_k} < ∞`, and therefore there is a function `g ∈ 𝓑_τ`, such that `g(λ'_k) = a_k`. The function `f = g e^{irz}` is bounded in `ℂ⁺_a` and solves `f(λ'_k) = c_k`. Likewise, it is clear that `Λ ∩ ℂ⁻_a` is an interpolating sequence for `H^∞(ℂ⁻_a)`. Therefore, by Carleson's interpolation theorem [G, p. 287], we may conclude that the sequence `Λ` is hyperbolically separated and verifies the (one-sided) Carleson condition in any half-plane `ℂ⁺_a` or `ℂ⁻_a`. This statement is equivalent to the separation and two-sided Carleson condition of Theorem 1."

Definitions (p. 401): `σ(z, ζ) = |z − ζ|/(1 + |z − ζ̄|)`; `Λ` separated if `σ(λ_j, λ_k) ≥ δ > 0` for `j ≠ k`; two-sided Carleson condition `Σ_{λ_k ∈ D ∩ Λ} |Im λ_k| ≤ C r(D)` for discs `D` centred on `ℝ`.

---

## 1. Detailed proof

Notation. `ρ(z, w) = |z − w|/|z − w̄|` (`pseudoHyp`), `ρ_a(z, w) = ρ(z − ia, w − ia) = |z − w|/|z − w̄ − 2ia|`, the pseudo-hyperbolic distance of `ℂ⁺_a`. `K` is an interpolation constant of `Λ` (M09), `0 ≤ τ`.

**Plan.** Instead of quoting Carleson's theorem we prove the half that is needed:
1. interpolation in `H^∞(ℂ⁺_a)` with constant `K e^{2τ|a|}` ⇒ **uniform separation** in `ℂ⁺_a` (Lemma 1.1, finite Blaschke products);
2. two-point uniform separation in `ℂ⁺_{−1}` and `ℂ⁻_{1}` ⇒ **`σ`-separation** (§1.2);
3. uniform separation in `ℂ⁺_0` ⇒ **Carleson** for `Λ ∩ ℂ⁺` (§1.3, stopping time), and by reflection for `Λ ∩ ℂ⁻`; real points do not contribute (§1.4).

Only the half-planes `ℂ⁺_{−1}`, `ℂ⁺_0` and their reflections are used.

### 1.1 Uniform separation from interpolation

**Lemma 1.1 (`IsInterpolatingWithConst.one_le_mul_prod_pseudoHyp`).** Let `0 ≤ τ`, `IsInterpolatingWithConst τ Λ K`, `a ∈ ℝ`, `w ∈ Λ` with `Im w > a`, and `s` a finite set of points `μ ∈ Λ`, `Im μ > a`, `μ ≠ w`. Then

`1 ≤ K e^{2τ|a|} ∏_{μ ∈ s} ρ(w − ia, μ − ia)`.

*Proof.*
1. **Data.** `c(w) = 1`, `c = 0` elsewhere; `|c| ≤ 1 =: M` on `Λ ∩ ℂ⁺_a`. M09 `exists_hInf_upper` gives an entire `g` with `g(w) = 1`, `g(μ) = 0` for `μ ∈ s`, and `|g(z)| ≤ K e^{2τ|a|}` for `Im z ≥ a`.
2. **Translate to `ℂ⁺`.** `h(z) = g(z + ia)`: entire, `|h| ≤ K e^{2τ|a|}` on `{Im z > 0}`, `h = 0` on `s' = s.image (· − ia)`, all of whose points have `Im > 0`.
3. **Division** (M06 `norm_le_mul_norm_finBlaschke` with `f = h`, `hf := h.differentiableOn`, at `z = w − ia`, `Im z = Im w − a > 0`):
   `1 = |h(w − ia)| ≤ K e^{2τ|a|} |B_{s'}(w − ia)| = K e^{2τ|a|} ∏_{μ' ∈ s'} ρ(w − ia, μ')` (M06 `norm_finBlaschke`).
4. **Reindex** with `Finset.prod_image` (`z ↦ z − ia` is injective): `∏_{μ'∈s'} = ∏_{μ∈s} ρ(w − ia, μ − ia)`. ∎

For `a = 0` this is `∏_{μ∈s} ρ(w, μ) ≥ 1/K`: `Λ ∩ ℂ⁺` is **uniformly separated** (`IsUniformlySeparated`, the definition quantifies over finite `s` only, so no infinite product is needed).

**Lemma 1.1′ (`IsInterpolatingWithConst.isUniformlySeparated`).** `Λ ∩ ℂ⁺` is uniformly separated with constant `δ = 1/max(K, 1)`.
*Proof.* Let `w ∈ Λ ∩ ℂ⁺`, `s ⊆ (Λ ∩ ℂ⁺) ∖ {w}`. Lemma 1.1 with `a = 0` (`w − 0·I = w`, `e^0 = 1`) gives `1 ≤ K ∏ρ`. With `s = ∅`, `K ≥ 1`, so `max(K,1) = K` and `∏ρ ≥ 1/K`. ∎

### 1.2 Separation (`σ`)

**Lemma 1.2.1 (`sigmaDist_conj_conj`).** `σ(z̄, w̄) = σ(z, w)` (`|z̄ − w̄| = |z − w|`, `|z̄ − w| = |z − w̄|`).

**Lemma 1.2.2 (`IsInterpolatingWithConst.le_sigmaDist_of_im_nonneg`).** `0 ≤ τ`, `w ≠ w'` in `Λ`, `Im w ≥ 0`. Then `σ(w, w') ≥ 1/(4K e^{2τ})`.
*Proof.* First, `K e^{2τ} ≥ 1` (M09 `one_le`, `e^{2τ} ≥ 1`), so `c₀ := 1/(K e^{2τ}) ∈ (0, 1]`.
- **Case `Im w' > −1`.** Lemma 1.1 with `a = −1`, `s = {w'}`: `1 ≤ K e^{2τ} ρ(w + i, w' + i)`, i.e. `|w − w'| ≥ c₀ D` with `D = |w − w̄' + 2i|`. Now `D ≥ Im(w − w̄' + 2i) = Im w + Im w' + 2 > 1`, and `|w − w̄'| ≤ D + 2`, so `1 + |w − w̄'| ≤ D + 3 ≤ 4D`. Hence `σ(w, w') ≥ c₀D/(4D) = c₀/4`.
- **Case `Im w' ≤ −1`.** `t := |w − w'| ≥ Im w − Im w' ≥ 1` (`Complex.abs_im_le_norm`). Since `Im w · Im w' ≤ 0`, `|w − w̄'|² = (Re w − Re w')² + (Im w + Im w')² ≤ |w − w'|²`. So `σ ≥ t/(1 + t) ≥ 1/2 ≥ c₀/4`. ∎

**Lemma 1.2.3 (`IsInterpolatingWithConst.le_sigmaDist`).** For all `w ≠ w'` in `Λ`: `σ(w, w') ≥ 1/(4K e^{2τ})`.
*Proof.* If `Im w ≥ 0`: Lemma 1.2.2. If `Im w' ≥ 0`: Lemma 1.2.2 with the roles exchanged and `sigmaDist_comm`. Otherwise both are in `ℂ⁻`: `w̄, w̄' ∈ conj '' Λ` (interpolating with the same `K`, M09 `image_conj`), `Im w̄ > 0`; Lemma 1.2.2 and Lemma 1.2.1. ∎

**Corollary 1.2.4 (`IsInterpolatingWithConst.isSeparated`).** `Λ = ∅` is separated trivially (`δ = 1`); otherwise `K ≥ 1` and `δ = 1/(4K e^{2τ}) > 0`. ∎

The half-planes `ℂ^±_{∓1}` are needed: in `ℂ⁺_0` and `ℂ⁻_0` separately, the pair `{iε, −iε}` is separated (one point each), but `σ(iε, −iε) = 2ε → 0`; and real points lie in neither.

### 1.3 Uniform separation ⇒ Carleson (the easy half of Carleson's theorem)

Throughout: `Λ ⊆ ℂ⁺`, `IsUniformlySeparated Λ δ` (`∏_{μ∈s} ρ(w, μ) ≥ δ` for finite `s ⊆ Λ ∖ {w}`), `0 < δ ≤ 1`, `B := 1 + 2 log(1/δ) ≥ 1`. The box `Q(t, ℓ) = carlesonBox t ℓ = {t ≤ Re z < t + ℓ, 0 < Im z ≤ ℓ}`, its top half `T(Q) = Q ∩ {Im z > ℓ/2}`, its halves `Q(t, ℓ/2)`, `Q(t + ℓ/2, ℓ/2)`; `Q = T(Q) ⊔ Q(t, ℓ/2) ⊔ Q(t + ℓ/2, ℓ/2)`.

**Lemma 1.3.1 (`IsUniformlySeparated.sum_one_sub_sq_le`).** For `w ∈ Λ` and finite `s ⊆ Λ ∖ {w}`: `Σ_{μ∈s} (1 − ρ(w, μ)²) ≤ 2 log(1/δ)`.
*Proof.* For `μ ≠ w` in `ℂ⁺`: `0 < ρ(w, μ) < 1` (`pseudoHyp_lt_one`; `> 0` since `μ ≠ w` and `|w − μ̄| ≥ Im w + Im μ > 0`). `log x ≤ x − 1` (`Real.log_le_sub_one_of_pos`) at `x = ρ²` gives `1 − ρ² ≤ −2 log ρ`. Summing: `Σ(1 − ρ²) ≤ −2 log ∏ρ ≤ −2 log δ` (`Real.log_prod`, `∏ρ ≥ δ > 0`, `Real.log_le_log`). ∎

Consequently, adding the term `μ = w` (`1 − ρ(w,w)² = 1`): for every finite `F ⊆ Λ`, `Σ_{z∈F} (1 − ρ(z, w)²) ≤ B`. (∗)

**Lemma 1.3.2 (`IsUniformlySeparated.sum_im_le_of_mem_top`).** If `w ∈ Λ ∩ T(Q(t, ℓ))`, then every finite `F ⊆ Λ ∩ Q(t, ℓ)` has `Σ_{z∈F} Im z ≤ (5/2) B ℓ`.
*Proof.* For `z ∈ Q(t, ℓ)`: `|Re z − Re w| < ℓ` and `Im z + Im w ≤ 2ℓ`, so `|z − w̄|² < 5ℓ²`; and `Im w > ℓ/2`. By M06 `one_sub_pseudoHyp_sq`,

`1 − ρ(z, w)² = 4 Im z Im w/|z − w̄|² ≥ 4 Im z (ℓ/2)/(5ℓ²) = 2 Im z/(5ℓ)`.

Sum over `F` and use (∗) (with `pseudoHyp_comm`): `(2/(5ℓ)) Σ_F Im z ≤ B`. ∎

**Lemma 1.3.3 (`IsUniformlySeparated.sum_im_le_aux`, stopping time).** For every `k ∈ ℕ`, every box `Q(t, ℓ)` and every finite `F ⊆ Λ ∩ Q(t, ℓ)` with `Im z > ℓ/2^k` on `F`: `Σ_F Im z ≤ (5/2) B ℓ`.
*Proof.* Induction on `k`, for all `t, ℓ, F`.
- `k = 0`: `Im z > ℓ ≥ Im z` is impossible, so `F = ∅` and `0 ≤ (5/2)Bℓ`.
- `k → k + 1`. If some `w ∈ Λ` lies in `T(Q(t, ℓ))`: Lemma 1.3.2. Otherwise every `z ∈ F` has `Im z ≤ ℓ/2`, so `F = F_L ⊔ F_R` with `F_L = F.filter (Re z < t + ℓ/2) ⊆ Q(t, ℓ/2)` and `F_R ⊆ Q(t + ℓ/2, ℓ/2)`, and `Im z > ℓ/2^{k+1} = (ℓ/2)/2^k`. By induction `Σ_{F_L}, Σ_{F_R} ≤ (5/2)B(ℓ/2)`; add. ∎

This is the usual stopping-time argument (maximal dyadic sub-boxes whose top half meets `Λ`), organised as an induction over the finitely many dyadic levels that a finite `F` sees; no dyadic grid is needed.

**Lemma 1.3.4 (`IsUniformlySeparated.sum_im_le`).** The same for every finite `F ⊆ Λ ∩ Q(t, ℓ)`.
*Proof.* `F` finite ⇒ `m := min_F Im z > 0` (`Finset.exists_min_image`; `F = ∅` is trivial); choose `k` with `ℓ/2^k < m` (`exists_pow_lt_of_lt_one`); Lemma 1.3.3. ∎

**Lemma 1.3.5 (`IsUniformlySeparated.tsum_im_le`).** For `x ∈ ℝ`, `r > 0`: `Σ_{w ∈ Λ ∩ D(x, r)} Im w ≤ 5Br` (in `ℝ≥0∞`).
*Proof.* `Λ ∩ D(x, r) ⊆ Q(x − r, 2r)` (`|Re w − x| < r`, `0 < Im w < r`). `ENNReal.tsum_eq_iSup_sum`: it suffices to bound finite partial sums; a finite subfamily is (the image of) a `Finset ℂ` in `Λ ∩ Q(x − r, 2r)`, and Lemma 1.3.4 with `ℓ = 2r` gives `≤ (5/2)B · 2r`. `ENNReal.ofReal_sum_of_nonneg` converts. ∎

### 1.4 The two-sided Carleson condition

**Lemma 1.4.1 (`IsInterpolatingWithConst.tsum_im_le`).** `Σ_{w ∈ Λ ∩ ℂ⁺ ∩ D(x, r)} Im w ≤ 5(1 + 2 log max(K,1)) r`: Lemma 1.3.5 for `Λ ∩ ℂ⁺` with Lemma 1.1′ (`log (1/δ) = log max(K, 1)`, `δ ≤ 1`). ∎

**Lemma 1.4.2 (`IsInterpolatingWithConst.isTwoSidedCarlesonSeq`).** Constant `C = 10(1 + 2 log max(K, 1))`.
*Proof.* Split `Λ ∩ D(x, r)` into `Im > 0`, `Im < 0`, `Im = 0`; the last contributes `0` (`ENNReal.tsum_union_le` and monotonicity, or `tsum` over the subtype bounded by the sum of the two). For `Im < 0`: `conj` is a bijection `Λ ∩ ℂ⁻ ∩ D(x, r) ≃ (conj '' Λ) ∩ ℂ⁺ ∩ D(x, r)` (discs centred on `ℝ` are `conj`-invariant), `|Im w| = Im w̄`; apply Lemma 1.4.1 to `conj '' Λ` (M09 `image_conj`, same `K`). ∎

### 1.5 The theorem

**Theorem (`theorem1_necessity_separated_carleson`, proved from the lemmas).** `0 < τ`, `IsInterpolating τ Λ` ⇒ `IsSeparated Λ ∧ IsTwoSidedCarlesonSeq Λ`: M09 `exists_isInterpolatingWithConst`, then 1.2.4 and 1.4.2. ∎

### 1.6 The claim "This statement is equivalent to the separation and two-sided Carleson condition"

Let (H) be: for every `a ∈ ℝ`, `Λ ∩ ℂ⁺_a` is hyperbolically separated (`ρ_a ≥ δ_a > 0`) and satisfies the one-sided Carleson condition in `ℂ⁺_a` (`Σ_{λ ∈ Q} (Im λ − a) ≤ C_a ℓ(Q)` for boxes `Q` on the line `Im z = a`), and likewise for `ℂ⁻_a`. The constants may depend on `a`.

- **(H) ⇒ σ-separation + two-sided Carleson.** The two-sided Carleson condition follows from (H) for `a = 0` (a disc `D(x, r)` meets `ℂ^±_0` inside boxes of side `2r`; real points contribute `0`). `σ`-separation follows from (H) for `a = ±1` exactly as in §1.2: hyperbolic separation in `ℂ⁺_{−1}` covers pairs with `Im ≥ 0` and `Im > −1`, the rest is trivial.
- **σ-separation + two-sided Carleson ⇒ (H).**
  - *Separation:* for `a ≥ 0`, `ρ_a ≥ ρ ≥ σ` on `ℂ⁺_a` (the imaginary part of `z − w̄ − 2ia` lies in `(0, Im z + Im w)`); for `a < 0`, `|z − w̄ − 2ia| ≤ |z − w̄| + 2|a|` gives `ρ_a ≥ δ min(1, 1/(2|a|))`.
  - *Carleson in `ℂ⁺_a`, `a < 0`:* the weight `Im λ − a = Im λ + |a|`; points with `Im λ ≤ 1` are counted by Euclidean separation (`≲ (1 + |a|)(ℓ + 1)`, and `≲ ℓ` for `ℓ ≤ 1` since each weight is `≤ ℓ`), the others have weight `≤ (1 + |a|) Im λ`.

So the claim is correct, with the paper's `σ` (both directions use the shifted half-planes, and `a ≠ 0` is needed for the separation near `ℝ`). It is not needed formally: M10 proves the two conditions of Theorem 1 directly.

---

## 2. Lean statements

Namespace `OCS`; `open MeasureTheory Metric Set Complex Filter Topology`, `open scoped ENNReal NNReal ComplexConjugate`. Proofs `sorry`, except `theorem1_necessity_separated_carleson` (composition).

### 2.1 `Necessity/SepCarleson.lean` (imports `Interpolation.OpenMapping`, `Products.Blaschke`, `Sampling.Lemma5`)

```lean
namespace OCS

/-! ## Helpers -/

/-- `σ` is invariant under the reflection `z ↦ z̄`. -/
theorem sigmaDist_conj_conj (z w : ℂ) : sigmaDist (conj z) (conj w) = sigmaDist z w := by
  sorry

/-- The Carleson box `Q(t, ℓ) = {t ≤ Re z < t + ℓ, 0 < Im z ≤ ℓ}` over `[t, t + ℓ)`.  Its top half is
`ℓ/2 < Im z ≤ ℓ`; its two halves are `Q(t, ℓ/2)` and `Q(t + ℓ/2, ℓ/2)`. -/
def carlesonBox (t ℓ : ℝ) : Set ℂ :=
  {z : ℂ | t ≤ z.re ∧ z.re < t + ℓ ∧ 0 < z.im ∧ z.im ≤ ℓ}

/-- `Λ` is *uniformly separated with constant `δ`* (in `ℂ⁺`): `∏_{μ ∈ s} ρ(w, μ) ≥ δ` for every
`w ∈ Λ` and every finite `s ⊆ Λ ∖ {w}`. -/
def IsUniformlySeparated (Λ : Set ℂ) (δ : ℝ) : Prop :=
  ∀ w ∈ Λ, ∀ s : Finset ℂ, (∀ μ ∈ s, μ ∈ Λ ∧ μ ≠ w) → δ ≤ ∏ μ ∈ s, pseudoHyp w μ

/-! ## Uniform separation from interpolation (finite Blaschke products) -/

section Interp

variable {τ K : ℝ} {Λ : Set ℂ}

/-- **Uniform separation in `ℂ⁺_a`.**  If `Λ` is interpolating for `𝓑_τ` with constant `K`, then
for `w ∈ Λ ∩ ℂ⁺_a` and every finite `s ⊆ (Λ ∩ ℂ⁺_a) ∖ {w}`,
`1 ≤ K e^{2τ|a|} ∏_{μ∈s} ρ(w − ia, μ − ia)`. -/
theorem IsInterpolatingWithConst.one_le_mul_prod_pseudoHyp (hτ : 0 ≤ τ)
    (h : IsInterpolatingWithConst τ Λ K) (a : ℝ) {w : ℂ} (hw : w ∈ Λ) (hwa : a < w.im)
    (s : Finset ℂ) (hs : ∀ μ ∈ s, μ ∈ Λ ∧ a < μ.im ∧ μ ≠ w) :
    1 ≤ K * Real.exp (2 * τ * |a|) * ∏ μ ∈ s, pseudoHyp (w - a * I) (μ - a * I) := by
  sorry

/-- The upper half `Λ ∩ ℂ⁺` of an interpolating sequence is uniformly separated, with constant
`1/max(K, 1)`. -/
theorem IsInterpolatingWithConst.isUniformlySeparated (hτ : 0 ≤ τ)
    (h : IsInterpolatingWithConst τ Λ K) :
    IsUniformlySeparated (Λ ∩ {z : ℂ | 0 < z.im}) (max K 1)⁻¹ := by
  sorry

/-! ## Separation -/

/-- Separation, for a point `w` of the closed upper half-plane: the half-plane `ℂ⁺_{-1}` and
`s = {w'}` if `Im w' > −1`; `|w − w'| ≥ 1` and `|w − w'| ≥ |w − w̄'|` otherwise. -/
theorem IsInterpolatingWithConst.le_sigmaDist_of_im_nonneg (hτ : 0 ≤ τ)
    (h : IsInterpolatingWithConst τ Λ K) {w w' : ℂ} (hw : w ∈ Λ) (hw' : w' ∈ Λ) (hne : w ≠ w')
    (him : 0 ≤ w.im) : 1 / (4 * K * Real.exp (2 * τ)) ≤ sigmaDist w w' := by
  sorry

/-- **Separation** with an explicit constant. -/
theorem IsInterpolatingWithConst.le_sigmaDist (hτ : 0 ≤ τ) (h : IsInterpolatingWithConst τ Λ K) :
    ∀ w ∈ Λ, ∀ w' ∈ Λ, w ≠ w' → 1 / (4 * K * Real.exp (2 * τ)) ≤ sigmaDist w w' := by
  sorry

theorem IsInterpolatingWithConst.isSeparated (hτ : 0 ≤ τ) (h : IsInterpolatingWithConst τ Λ K) :
    IsSeparated Λ := by
  sorry

end Interp

/-! ## Carleson's theorem, easy half: uniform separation ⇒ Carleson -/

section UniformSep

variable {Λ : Set ℂ} {δ : ℝ}

/-- `Σ_{μ ∈ s} (1 − ρ(w, μ)²) ≤ 2 log(1/δ)`, from `−log x ≥ 1 − x` (`x = ρ²`). -/
theorem IsUniformlySeparated.sum_one_sub_sq_le (hup : ∀ w ∈ Λ, 0 < w.im)
    (hU : IsUniformlySeparated Λ δ) (hδ : 0 < δ) {w : ℂ} (hw : w ∈ Λ) (s : Finset ℂ)
    (hs : ∀ μ ∈ s, μ ∈ Λ ∧ μ ≠ w) :
    ∑ μ ∈ s, (1 - pseudoHyp w μ ^ 2) ≤ 2 * Real.log δ⁻¹ := by
  sorry

/-- **A box whose top half contains a point of `Λ`.**  If `w ∈ Λ ∩ Q(t, ℓ)` has `Im w > ℓ/2`, then
every finite `F ⊆ Λ ∩ Q(t, ℓ)` has `Σ_F Im z ≤ (5/2)(1 + 2 log(1/δ)) ℓ`
(`1 − ρ(z, w)² = 4 Im z Im w/|z − w̄|² ≥ 2 Im z/(5ℓ)` on `Q(t, ℓ)`). -/
theorem IsUniformlySeparated.sum_im_le_of_mem_top (hup : ∀ w ∈ Λ, 0 < w.im)
    (hU : IsUniformlySeparated Λ δ) (hδ : 0 < δ) {t ℓ : ℝ} (hℓ : 0 < ℓ) {w : ℂ} (hw : w ∈ Λ)
    (hwQ : w ∈ carlesonBox t ℓ) (hwT : ℓ / 2 < w.im) (F : Finset ℂ)
    (hF : ∀ z ∈ F, z ∈ Λ ∧ z ∈ carlesonBox t ℓ) :
    ∑ z ∈ F, z.im ≤ 5 / 2 * (1 + 2 * Real.log δ⁻¹) * ℓ := by
  sorry

/-- **Stopping time**, by induction on `k`: finite sets of points of `Λ ∩ Q(t, ℓ)` with
`Im z > ℓ/2^k`. -/
theorem IsUniformlySeparated.sum_im_le_aux (hup : ∀ w ∈ Λ, 0 < w.im)
    (hU : IsUniformlySeparated Λ δ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (k : ℕ) {t ℓ : ℝ} (hℓ : 0 < ℓ)
    (F : Finset ℂ) (hF : ∀ z ∈ F, z ∈ Λ ∧ z ∈ carlesonBox t ℓ ∧ ℓ / 2 ^ k < z.im) :
    ∑ z ∈ F, z.im ≤ 5 / 2 * (1 + 2 * Real.log δ⁻¹) * ℓ := by
  sorry

/-- **Carleson boxes**: `Σ_{z ∈ F} Im z ≤ (5/2)(1 + 2 log(1/δ)) ℓ` for finite `F ⊆ Λ ∩ Q(t, ℓ)`. -/
theorem IsUniformlySeparated.sum_im_le (hup : ∀ w ∈ Λ, 0 < w.im) (hU : IsUniformlySeparated Λ δ)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) {t ℓ : ℝ} (hℓ : 0 < ℓ) (F : Finset ℂ)
    (hF : ∀ z ∈ F, z ∈ Λ ∧ z ∈ carlesonBox t ℓ) :
    ∑ z ∈ F, z.im ≤ 5 / 2 * (1 + 2 * Real.log δ⁻¹) * ℓ := by
  sorry

/-- **Uniform separation ⇒ Carleson** (discs centred on `ℝ`; `D(x, r) ∩ ℂ⁺ ⊆ Q(x − r, 2r)`). -/
theorem IsUniformlySeparated.tsum_im_le (hup : ∀ w ∈ Λ, 0 < w.im) (hU : IsUniformlySeparated Λ δ)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (x : ℝ) {r : ℝ} (hr : 0 < r) :
    ∑' w : ↥(Λ ∩ ball (x : ℂ) r), ENNReal.ofReal (w : ℂ).im ≤
      ENNReal.ofReal (5 * (1 + 2 * Real.log δ⁻¹) * r) := by
  sorry

end UniformSep

/-! ## The Carleson condition for interpolating sequences -/

section Carleson

variable {τ K : ℝ} {Λ : Set ℂ}

/-- The upper half of an interpolating sequence satisfies the one-sided Carleson condition. -/
theorem IsInterpolatingWithConst.tsum_im_le (hτ : 0 ≤ τ) (h : IsInterpolatingWithConst τ Λ K)
    (x : ℝ) {r : ℝ} (hr : 0 < r) :
    ∑' w : ↥(Λ ∩ {z : ℂ | 0 < z.im} ∩ ball (x : ℂ) r), ENNReal.ofReal (w : ℂ).im ≤
      ENNReal.ofReal (5 * (1 + 2 * Real.log (max K 1)) * r) := by
  sorry

/-- **Two-sided Carleson condition**: the upper half directly, the lower half by reflection
(`IsInterpolatingWithConst.image_conj`); real points contribute `0`.  Constant
`10(1 + 2 log max(K, 1))`. -/
theorem IsInterpolatingWithConst.isTwoSidedCarlesonSeq (hτ : 0 ≤ τ)
    (h : IsInterpolatingWithConst τ Λ K) : IsTwoSidedCarlesonSeq Λ := by
  sorry

end Carleson

/-- **Theorem 1, necessity of separation and of the Carleson condition** (§2, p. 403). -/
theorem theorem1_necessity_separated_carleson {τ : ℝ} (hτ : 0 < τ) (Λ : Set ℂ)
    (h : IsInterpolating τ Λ) : IsSeparated Λ ∧ IsTwoSidedCarlesonSeq Λ := by
  obtain ⟨K, -, hK⟩ := exists_isInterpolatingWithConst hτ.le h
  exact ⟨hK.isSeparated hτ.le, hK.isTwoSidedCarlesonSeq hτ.le⟩

end OCS
```

**Edge cases checked.**
- `le_sigmaDist` for `K = 0`: then `Λ = ∅` (`one_le`) and the statement is vacuous; `1/(4·0·e^{2τ}) = 0` anyway.
- `isUniformlySeparated` with `(max K 1)⁻¹`: positive and `≤ 1` even if `Λ ∩ ℂ⁺ = ∅`, where `K` may be `0`.
- `sum_one_sub_sq_le` with `s = ∅`: `0 ≤ 2 log(1/δ)` needs `δ ≤ 1`, which follows from `hU w hw ∅` (empty product `1`).
- `sum_im_le_aux`: the base case needs `0 ≤ B`, hence the hypothesis `δ ≤ 1`.
- `pseudoHyp` junk values (`ρ(z, z̄) = 0`) never occur: all points are in `ℂ⁺`.

---

## 3. Notes for NOTEBOOK

Checked against NOTEBOOK.md (N-01–N-27); N-17 (the factor `e^{2τ|a|}` for `a < 0`) is not repeated. The misprint `e^{irz}` and the missing `|·|` in `e^{−τ Im λ'_k}` (p. 403) are recorded in M09 §3.

- **p. 403 (G/S), Carleson's interpolation theorem.** Only the easy half is used: interpolating for `H^∞` ⇒ uniformly separated ⇒ Carleson measure. It is elementary:
  - divide the interpolating function by the **finite** Blaschke products of finite subsets (M06), giving `∏_{μ∈s} ρ(w, μ) ≥ 1/K` with `K` the interpolation constant;
  - then `Σ(1 − ρ²) ≤ 2 log K`, `1 − ρ² = 4 Im z Im w/|z − w̄|²`, and a stopping time over boxes whose top half meets `Λ` (§1.3).

  The constant of the `H^∞` problem comes from the `𝓑_τ` constant (open mapping, M09), multiplied by `e^{2τ|a|}`.
- **p. 403 (S).** Only the half-planes `ℂ⁺_0` (Carleson) and `ℂ⁺_{−1}` (separation), with their reflections `ℂ⁻_0`, `ℂ⁻_1`, are needed, and for separation only two-point products (`s = {w'}`, i.e. Schwarz–Pick).
- **p. 403 (G), "This statement is equivalent to the separation and two-sided Carleson condition of Theorem 1".** True with the paper's `σ(z, ζ) = |z − ζ|/(1 + |z − ζ̄|)`; details in §1.6.
  - It needs the shifted half-planes `a ≠ 0`: `{iε, −iε}` is hyperbolically separated in `ℂ⁺_0` and in `ℂ⁻_0` separately, but `σ(iε, −iε) = 2ε`; real points lie in neither `ℂ^±_0`.
  - The constants may depend on `a`; finitely many `a` suffice (`a ∈ {−1, 0, 1}`).
  - The converse direction (not needed) uses the Euclidean part of `σ`-separation to count the points near the line `Im z = a < 0`.
- **p. 403 (D).** Separation is proved with the explicit constant `δ = 1/(4K e^{2τ})` and the Carleson condition with `C = 10(1 + 2 log max(K,1))`, both in terms of the interpolation constant `K`.

---

## 4. Implementation notes

### 4.1 API notes

- **Lemma 1.1.** `exists_hInf_upper` with `c := fun z ↦ if z = w then 1 else 0` (`by classical`), `M := 1`. Translation: `h := fun z ↦ g (z + a * I)`; `Differentiable.comp` with `differentiable_id.add_const`. `Finset.prod_image` needs `Set.InjOn (· - a * I) s` (`sub_left_injective`). `(w - a * I).im = w.im - a` by `simp`.
- **Lemma 1.2.2.** Work with `D := ‖w - conj w' + 2 * I‖`; `pseudoHyp (w - (-1:ℝ) * I) (w' - (-1:ℝ) * I)` simplifies (`push_cast`, `map_sub`, `conj_I`, `ring_nf`) to `‖w - w'‖ / D`. Use `div_le_div_iff₀`, `norm_sub_le`, `Complex.abs_im_le_norm`, `‖2 * I‖ = 2`.
- **Lemma 1.3.1.** `Real.log_prod` needs nonvanishing factors; `Real.log_le_log (hδ) (h : δ ≤ ∏ …)`; `Real.log_inv`.
- **Lemma 1.3.2.** `Finset.sum_le_sum` with the pointwise bound, then `Finset.mul_sum`; `|z − w̄|² = (Re z − Re w)² + (Im z + Im w)²` by `Complex.sq_norm`/`Complex.normSq_apply`, `map_sub`, `conj_re`, `conj_im`.
- **Lemma 1.3.3.** `induction k generalizing t ℓ F`; split with `by_cases ∃ w ∈ Λ, w ∈ carlesonBox t ℓ ∧ ℓ/2 < w.im`; `Finset.sum_filter_add_sum_filter_not`; `pow_succ`, `div_div`.
- **Lemma 1.3.5.** `ENNReal.tsum_eq_iSup_sum` (sum over `Finset ↥(Λ ∩ ball x r)`), map the finset to `ℂ` by `Finset.map (Function.Embedding.subtype _)`, `Finset.sum_map`, then `ENNReal.ofReal_sum_of_nonneg` and `ENNReal.ofReal_le_ofReal`.
- **Lemma 1.4.2.** The two-sided sum is over `↥(Λ ∩ ball (x : ℂ) r)` with `ofReal |Im|`. Bound it by the sum over the union of the subtypes `Λ ∩ ℂ⁺ ∩ ball` and `Λ ∩ ℂ⁻ ∩ ball` (real points have `ofReal 0 = 0`; `tsum_subtype` with `Set.indicator`, or `ENNReal.tsum_union_le` after rewriting `Λ ∩ ball` up to the zero terms). The reflection: `Equiv.tsum_eq` with the equivalence induced by `conj` (`Complex.conj_conj`), `ball_conj`-type fact `conj z ∈ ball x r ↔ z ∈ ball x r` (`dist_conj_conj`, `conj_ofReal`).
- The final constant must be a `ℝ≥0`: `Real.toNNReal (10 * (1 + 2 * Real.log (max K 1)))`, with `ENNReal.ofReal_add`, `ENNReal.ofReal_coe_nnreal`/`ENNReal.ofReal_mul`.

### 4.2 Estimated size

| Lemma | Lines |
|---|---|
| 1.1 `one_le_mul_prod_pseudoHyp` | 45 |
| 1.1′ `isUniformlySeparated` | 20 |
| 1.2.1–1.2.4 separation | 100 |
| 1.3.1 `sum_one_sub_sq_le` | 30 |
| 1.3.2 top half | 40 |
| 1.3.3–1.3.4 stopping time | 70 |
| 1.3.5 `tsum_im_le` | 40 |
| 1.4.1–1.4.2 Carleson | 65 |
| main theorem | 3 (done) |
| **Total** | **≈ 410** |

### 4.3 Risks

Low to moderate.
- **Mathematics:** elementary throughout; the only analytic input is M06's division lemma `norm_le_mul_norm_finBlaschke` (maximum principle, still `sorry` in M06) and M09.
- **Bookkeeping:** the `ℝ≥0∞` `tsum` manipulations in 1.3.5 and 1.4.2 (subtypes, reflection) are the most tedious part.
- **Doubts about the main statement.** None: `theorem1_necessity_separated_carleson` holds for every `Λ` (`Λ = ∅` included) and `τ > 0`, and the proof uses no external hypothesis.

### 4.4 Implementation record (branch `impl/impl-m10`, 2026-11-02)

All 13 `sorry`s of `Necessity/SepCarleson.lean` are proved. No frozen statement was changed: `scripts/check_statements.py reviewed-m09-m11 .` prints `OK`. Size: 453 lines (299 inserted), against the estimate of ≈ 410. `#print axioms OCS.theorem1_necessity_separated_carleson`: `propext`, `Classical.choice`, `Quot.sound`, and `sorryAx` only through M06b (`Products/Blaschke.lean`, still in progress): `pseudoHyp_nonneg`, `one_sub_pseudoHyp_sq`, `norm_finBlaschke`, `norm_le_mul_norm_finBlaschke`. The M08 and M09 inputs (`sigmaDist_comm`, `exists_isInterpolatingWithConst`, `one_le`, `image_conj`, `exists_hInf_upper`) are axiom-clean on `main` (merged into the branch).

**Helpers added** (namespace `OCS`, in `SepCarleson.lean`):
- public: `mem_carlesonBox_of_mem_ball` (`D(x, r) ∩ ℂ⁺ ⊆ Q(x − r, 2r)`), and `IsInterpolatingWithConst.sum_im_le_of_mem_ball`, the finite form of Lemma 1.4.1 (`Σ_F Im z ≤ 5(1 + 2 log max(K,1)) r` for finite `F ⊆ Λ ∩ ℂ⁺ ∩ D(x, r)`);
- private, suffixed `_aux` to avoid clashes with M06b: `pseudoHyp_self_aux` (`ρ(w, w) = 0`), `norm_sub_conj_pos_aux`, `pseudoHyp_pos_aux` (`ρ > 0` for distinct points of `ℂ⁺`), `sq_norm_sub_conj_aux`, `sq_norm_sub_aux` (coordinates of `|z − w̄|²`, `|z − w|²`), `tsum_ofReal_le_of_sum_le_aux` (a bound on all finite partial sums bounds `∑' w : ↥S, ofReal (g w)`; `ENNReal.tsum_eq_iSup_sum`, `Finset.map` along `Function.Embedding.subtype`).

**Deviations from §1 / §4.1.**
- Lemma 1.1′: `0 < K` comes from `1 ≤ K ∏ρ` and `∏ρ ≥ 0`; `one_le` is not needed. `(max K 1)⁻¹ ≤ K⁻¹ ≤ ∏ρ` (`inv_anti₀`, `inv_le_iff_one_le_mul₀'`).
- Lemma 1.2.2: after `div_le_div_iff₀` both cases are closed by `nlinarith` from `D ≤ K e^{2τ}|w − w'|`, `1 ≤ D`, `|w − w̄'| ≤ D + 2` (case 1), resp. `1 ≤ |w − w'|`, `|w − w̄'| ≤ |w − w'|` (case 2, via `le_of_pow_le_pow_left₀` on the squared norms).
- Lemma 1.3.1: positivity of `ρ` is proved locally, so `pseudoHyp_lt_one` is not used.
- Lemma 1.3.2: `one_sub_pseudoHyp_sq` is applied as `ρ(w, z)`, so `pseudoHyp_comm` is not needed; `F` is split by `Finset.sum_filter_add_sum_filter_not F (· ≠ w)` (the `= w` part is `Finset.filter_eq'`, term `1`); `δ ≤ 1` comes from `hU w hw ∅`.
- Lemma 1.4.2 is done on finite sums, not with `tsum` indicators and the reflection `Equiv`: for finite `F ⊆ Λ ∩ D(x, r)`, `Σ_F |Im z| = Σ_{F, Im > 0} Im z + Σ_{conj(F_{Im < 0})} Im z` (`Finset.sum_image`, real points contribute `0`), and both pieces are bounded by `sum_im_le_of_mem_ball` (for `Λ` and for `conj '' Λ`, `image_conj`); one application of `tsum_ofReal_le_of_sum_le_aux` concludes. Lemma 1.4.1 (frozen) is proved from the same helper; 1.4.2 does not use it.

**Lean pitfalls met** (NOTEBOOK I-11).
- In `ENNReal.ofReal_sum_of_nonneg (fun w _ ↦ hg w w.2)` over a `Finset ↥S`, the binder `w` is elaborated as `ℂ` (through the coercion); annotate `fun (w : ↥S) _ ↦ …`.
- `private` does not avoid a clash with an *imported* public name (`a non-private declaration … has already been declared`); generic helpers get an `_aux` suffix.
- A parallel `lake build OrtegaCerdaSeip` once died with exit code 139 (segfault) on `Products/Canonical.lean`; a plain rerun succeeded.
