# M19 — Theorem 2, sufficiency; Theorem 2 as an equivalence

**Lean file** (namespace `OCS`): `OrtegaCerdaSeip/Sampling/Sufficiency.lean`.

**Paper.** p. 413: "Λ is a sampling sequence for `𝓑_τ` if and only if Λ contains a separated subsequence Λ' with `D⁻(Λ') > τ/π`". The paper proves the necessity and omits the sufficiency ("in essence identical to Beurling's proof [B]").

**Source for the proof.** Beurling, *Collected Works* vol. 2, Ch. IV:
- Theorem 3 (p. 345), the converse half: if every weak limit of translates is a uniqueness set, then `K < ∞`;
- Theorem 5 (p. 346), "first assume `l.u.d.(Λ) > a/π`": Jensen's formula shows that a function of type `a` vanishing on a set of lower density `> a/π` is `0`.

For complex `Λ` the argument is the same. Weak limits are taken along an ultrafilter (M16), the counting uses the rectangles of `nMinus`, and Jensen's formula on discs centred on `ℝ` is M11's `MemBernstein.sum_log_div_le`. This module does **not** need M17.

**Depends on:** M16 (`ulimSet`, Lemma 3.2 `exists_memBernstein_eq_zero_on_ulimSet`, Lemma 3.3 `exists_witness_of_not_isSamplingConst`, Corollary 5.2 / `encard_inter_rect_le_ulimSet`, translation invariance, `IsSeparated.exists_isESep`), M11 (`MemBernstein.sum_log_div_le`, `sum_log_div_le_circleAverage`), M02 (`MemBernstein.norm_le`), M08 (`IsSamplingConst`), M17 (`theorem2_necessity`, only for the equivalence in §3), M00 (`rect`, `nMinus`, `lowerDensity`). Mathlib: `Filter.liminf`, `Filter.frequently_lt_of_lt_liminf`/`Filter.eventually_lt_of_lt_liminf` (ℝ≥0∞ forms), `Real.log_le_sub_one_of_pos`, `Real.add_one_le_exp`, `Finset.sum_le_sum`, `AnalyticOnNhd.eqOn_zero_of_preconnected_of_frequently_eq_zero` (identity theorem, to find a real point with `g ≠ 0`), `Set.Finite.toFinset`.

**Exported to:** comparator (`theorem2_sufficiency`, `theorem2`).

---

## 1. Uniqueness sets of large lower density

**Theorem 1.1.** Let `τ ≥ 0`, `g ∈ 𝓑_τ`, and `Λ₀` a set of zeros of `g` such that for some `A > 0`, `d > τ/π`, `r₀`:

  `∀ t : ℝ, ∀ r ≥ r₀, d · r ≤ #(Λ₀ ∩ rect t r A)`.  (∗)

Then `g ≡ 0`.

*Proof.* Suppose `g ≢ 0`. By the identity theorem `g` does not vanish on all of `ℝ`, so there is `x ∈ ℝ` with `g(x) ≠ 0`. Replace `g` by `g/g(x)`: now `g(x) = 1` and `|g| ≤ M` on `ℝ` with `M ≥ 1`.

For every `R > 0` and every finite set `Z` of zeros in `closedBall x R`, Jensen (`MemBernstein.sum_log_div_le`) gives

  `∑_{u∈Z} log(R/|x − u|) ≤ log M + 2τR/π`.  (J)

**Lower bound for the left side (geometric layering).** Fix `q ∈ (0, 1)` and `N ∈ ℕ`. For `ρ ∈ (0, R]`,

  `log(R/ρ) ≥ log(1/q) · #{k ∈ {1, …, N} : ρ ≤ R q^k}`,

since each such `k` satisfies `R q^k ≥ ρ`, the `k` are consecutive from `1`, and `log(R/ρ) ≥ k_max log(1/q)`. Summing over `u ∈ Z := Λ₀ ∩ closedBall x R` (finite, because (∗) bounds counts from below only; finiteness comes from separation or from the zeros of `g ≢ 0` being isolated: use `Λ₀ ∩ closedBall x R ⊆` the finite zero set of `g` in the ball) and exchanging the sums:

  `∑_{u∈Z} log(R/|x−u|) ≥ log(1/q) ∑_{k=1}^{N} #(Λ₀ ∩ closedBall x (R q^k))`.

For `ρ_k := R q^k ≥ A + r₀`, the rectangle `rect (x − (ρ_k − A)) (2(ρ_k − A)) A` lies in `closedBall x ρ_k`: its points have `|Re − x| < ρ_k − A`, `|Im| < A`, hence modulus `< ρ_k`. So by (∗)

  `#(Λ₀ ∩ closedBall x ρ_k) ≥ 2d(ρ_k − A)`.

Therefore, when `R q^N ≥ A + r₀`,

  `∑_{u∈Z} log(R/|x−u|) ≥ 2d log(1/q) ( R ∑_{k=1}^{N} q^k − N A ) = 2d R · c(q, N) − 2d N A log(1/q)`,

with `c(q, N) := log(1/q) · q (1 − q^N)/(1 − q)`.

**Choice of parameters.** `c(q, N) → 1` as `q → 1` and then `N → ∞`. Choose `q` and `N` with `d · c(q, N) > τ/π + (d − τ/π)/2`; this is possible because `q log(1/q)/(1 − q) → 1` as `q → 1⁻` and `1 − q^N → 1`. Combined with (J):

  `(2d c(q,N) − 2τ/π) R ≤ log M + 2d N A log(1/q)`

for all `R ≥ (A + r₀) q^{−N}`. The left side tends to `+∞` as `R → ∞`, a contradiction. ∎

Lean hints:
- avoid limits in `q`: pick explicit rationals. For example, with `ε := (d − τ/π)/(2d)`, take `q := 1 − ε'` and use `log(1/q) ≥ 1 − q` and `q^N ≤ ε'` for `N ≥ log(1/ε')/ε'`. Then `log(1/q) · q(1−q^N)/(1−q) ≥ q (1 − q^N) ≥ (1 − ε')²`, and `ε'` with `(1 − ε')² > (τ/π + (d − τ/π)/2)/d` works;
- `log(R/ρ) ≥ log(1/q) · #{…}` is cleanest as `∑_{k=1}^N log(1/q) · 1[ρ ≤ R q^k] ≤ log(R/ρ)`, by induction or directly via `k_max`;
- the exchange of sums is `Finset.sum_comm` over `Z × range N` with indicator terms.

```lean
theorem eq_zero_of_dense_zeros {τ : ℝ} (hτ : 0 ≤ τ) {g : ℂ → ℂ} (hg : MemBernstein τ g)
    {Λ₀ : Set ℂ} (h0 : ∀ w ∈ Λ₀, g w = 0) {A d r₀ : ℝ} (hA : 0 < A) (hd : τ / Real.pi < d)
    (hcount : ∀ t : ℝ, ∀ r ≥ r₀, ENNReal.ofReal (d * r) ≤ (Λ₀ ∩ rect t r A).encard) :
    ∀ z, g z = 0
```

## 2. Sufficiency

**Lemma 2.1 (from `D⁻ > τ/π` to (∗)).** If `ENNReal.ofReal (τ/π) < lowerDensity Λ'` then there are `A > 0`, `d > τ/π`, `r₀` with `∀ t, ∀ r ≥ r₀, d r ≤ #(Λ' ∩ rect t r A)`.

*Proof.* `lowerDensity = ⨆_A liminf_r nMinus Λ' A r / r`, so for some `A` (wlog `A > 0`: for `A ≤ 0` the rectangles are empty and the liminf is `0`) `ofReal(τ/π) < liminf_r (nMinus Λ' A r / ofReal r)`. Pick `d` (rational, or `(τ/π + min(…))/2`) with `ofReal(τ/π) < ofReal d < liminf`. Eventually in `r`, `ofReal d < nMinus Λ' A r / ofReal r ≤ #(Λ' ∩ rect t r A)/ofReal r` for every `t`. Then `ENNReal.lt_div_iff_mul_lt` (`r > 0`). ∎

**Theorem 2.2 (Theorem 2, sufficiency).** If `Λ' ⊆ Λ` is separated and `D⁻(Λ') > τ/π`, then `IsSampling τ Λ`.

*Proof.* Since `sup_{Λ'} ≤ sup_Λ`, it suffices to show `IsSampling τ Λ'`. Suppose not. Then for every `m` the constant `m + 1` fails. By M16 Lemma 3.3 there are `f_m ∈ 𝓑_τ`, `x_m ∈ ℝ` with `sup_ℝ |f_m| ≤ 1`, `|f_m(x_m)| ≥ 1/2` and `sup_{Λ'} |f_m| e^{-τ|Im|} ≤ 2/(m+1)`.

Translate: `F_m = f_m(· + x_m)`, `Λ_m = Λ' − x_m`. Let `𝒰` be a free ultrafilter on `ℕ`. M16 Lemma 3.2 (constant type `τ_m = τ`) gives `g ∈ 𝓑_τ`, `|g(0)| ≥ 1/2`, `g = 0` on `Λ* = ulimSet 𝒰 Λ_m`.

By Lemma 2.1, (∗) holds for `Λ'` with `(A, d₁, r₁)`, hence for every translate `Λ_m` with the same constants (`rect` translates). By M16 Corollary 5.2, `Λ*` satisfies (∗) with `(A + 1, d, r₀)` for any `d ∈ (τ/π, d₁)` and `r₀` large: `d₁(r − 1) ≥ d r` once `r ≥ d₁/(d₁ − d)`.

Theorem 1.1 then gives `g ≡ 0`. Contradiction. ∎

```lean
theorem theorem2_sufficiency {τ : ℝ} (hτ : 0 < τ) (Λ : Set ℂ) {Λ' : Set ℂ} (hsub : Λ' ⊆ Λ)
    (hsep : IsSeparated Λ') (hd : ENNReal.ofReal (τ / Real.pi) < lowerDensity Λ') :
    IsSampling τ Λ
```

## 3. Theorem 2

```lean
/-- **Theorem 2** (p. 413). `Λ` is sampling for `𝓑_τ` iff it contains a separated subsequence
`Λ'` with `D⁻(Λ') > τ/π`. -/
theorem theorem2 {τ : ℝ} (hτ : 0 < τ) (Λ : Set ℂ) :
    IsSampling τ Λ ↔ ∃ Λ' ⊆ Λ, IsSeparated Λ' ∧ ENNReal.ofReal (τ / Real.pi) < lowerDensity Λ' :=
  ⟨theorem2_necessity hτ Λ, fun ⟨_, hs, hsep, hd⟩ ↦ theorem2_sufficiency hτ Λ hs hsep hd⟩
```

`theorem2` needs M17 (`theorem2_necessity`), so put it in `Main.lean` or in a file importing both `Stability.lean` and `Sufficiency.lean`.

## 4. Implementation notes

(To be filled in by the implementer.)
