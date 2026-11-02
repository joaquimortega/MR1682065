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

### Implementation notes (§2, Theorem 2.2)

File `OrtegaCerdaSeip/Sampling/Sufficiency.lean`, which now imports `OrtegaCerdaSeip.Necessity.Density` (M11) **and** `OrtegaCerdaSeip.Beurling.WeakLimits` (M16). There is no import cycle: `WeakLimits` imports only `Necessity/SepCarleson`, `Bernstein/NormalFamily` and `Carleson/Sequences`. `blueprint/IMPORTS.md` is regenerated (`M19 ← M11, M16`). The module does not use M17. No `sorry`; `#print axioms theorem2_sufficiency` gives `propext`, `Classical.choice`, `Quot.sound`.

**Public declaration** (the blueprint signature, verbatim):

```lean
theorem theorem2_sufficiency {τ : ℝ} (hτ : 0 < τ) (Λ : Set ℂ) {Λ' : Set ℂ} (hsub : Λ' ⊆ Λ)
    (hsep : IsSeparated Λ') (hd : ENNReal.ofReal (τ / Real.pi) < lowerDensity Λ') :
    IsSampling τ Λ
```

No auxiliary declarations were added. `theorem2` (§3) is not in this file: it needs M17's `theorem2_necessity`.

**Proof, as formalized.**
1. *Monotonicity, inlined.* From `IsSampling τ Λ'` with constant `C`, the same `C` works for `Λ`: `gcongr` reduces to `⨆ (_ : w ∈ Λ'), a ≤ ⨆ (_ : w ∈ Λ), a`, closed by `iSup_const_mono (@hsub _)`. No `IsSampling.mono` lemma exists in the project, and none is exported, to avoid a name clash with modules written concurrently.
2. *Witnesses.* `by_contra`; `IsSampling` is `∃ C, IsSamplingConst τ Λ' C` by `Iff.rfl`. Then `choose F x hF hF1 hF0 hFs` on `exists_witness_zero_of_not_isSamplingConst hτ.le (C := (m : ℝ≥0) + 1)`. This gives `|F m| ≤ 1` on `ℝ`, `‖F m 0‖ ≥ 1/2` and `‖F m w‖ e^{-τ|Im w|} ≤ 2/(m+1)` on `Λ_m := (· - (x m : ℂ)) '' Λ'`.
3. *Ultrafilter.* `𝒰 := hyperfilter ℕ`. Smallness along `𝒰` comes from `2/(m+1) ≤ η` for `m ≥ m₀ > 2/η` (`exists_nat_gt`), transferred by `Nat.hyperfilter_le_atTop`. The smallness hypothesis is stated with `Real.exp (-τ * |w.im|)`, which `exists_memBernstein_eq_zero_on_ulimSet` accepts for `τi := fun _ ↦ τ` up to β-reduction.
4. *Limit function.* `exists_memBernstein_eq_zero_on_ulimSet (𝒰 := 𝒰) (Λ := fun m ↦ (· - (x m : ℂ)) '' Λ') hτ.le (τi := fun _ ↦ τ) (T := τ) (fun _ ↦ ⟨le_rfl, le_rfl⟩) tendsto_const_nhds hF hF1 hF0 hsmall` gives `g ∈ 𝓑_τ` with `‖g 0‖ ≥ 1/2` and `g = 0` on `ulimSet 𝒰 Λ_m`.
5. *Counting.* Lemma 2.1 on `hd` gives `A₁ > 0`, `d₁ > τ/π` and `r₁`. `encard_translate_inter_rect` turns it into (∗) for every `Λ_m`, with the same constants (`t ↦ t + x m`). Separation: `hsep.exists_isESep` and `IsESep.translate`.
6. *Limit set.* M16's packaged Corollary 5.2, `ofReal_mul_le_encard_inter_rect_ulimSet` (hypothesis `0 ≤ d₁`), gives `ofReal (d₁ (r − 1)) ≤ #(Λ* ∩ rect t r (A₁ + 1))` for `r ≥ r₁ + 1`. Then `exists_ofReal_mul_le_encard_of_sub` with `w = 1` and `d = (τ/π + d₁)/2` gives (∗) for `Λ*` at height `A₁ + 1`.
7. `eq_zero_of_dense_zeros hτ.le hg h0 _ _ hr₀ 0` gives `g 0 = 0`, which contradicts `‖g 0‖ ≥ 1/2`.

**Deviations from the recipe below.**
- The recipe applies Lemma 5.1 (`encard_inter_rect_le_ulimSet`) by hand with `η = min(s/2, 1/2)`. M16 as merged packages this as Corollary 5.2, `ofReal_mul_le_encard_inter_rect_ulimSet`, with width loss `1` and height `A₁ + 1`, so the formal proof uses it directly (`w = 1` instead of `w = 2η`).
- The free ultrafilter is Mathlib's `hyperfilter ℕ`, not `Ultrafilter.exists_le atTop`.
- `scripts/make_imports.py` already lists `Sampling/Sufficiency` as M19 (point 7 of the §1 notes is now done).

### Implementation notes (§1, Lemma 2.1)

File `OrtegaCerdaSeip/Sampling/Sufficiency.lean`. §1 and Lemma 2.1 use only `OrtegaCerdaSeip.Necessity.Density` (M11); the file now also imports M16 for Theorem 2.2 (see the §2 notes above). It is imported in `OrtegaCerdaSeip.lean` right after `Necessity.Density`. It does not depend on M17. No `sorry`; axioms `propext`, `Classical.choice`, `Quot.sound`.

**Counting property (∗).** It is used in exactly this form throughout, with the cast written out as in `nMinus`:

```lean
∀ t : ℝ, ∀ r ≥ r₀, ENNReal.ofReal (d * r) ≤ ((Λ ∩ rect t r A).encard : ℝ≥0∞)
```

**Public declarations.**

```lean
theorem eq_zero_of_dense_zeros {τ : ℝ} (hτ : 0 ≤ τ) {g : ℂ → ℂ} (hg : MemBernstein τ g)
    {Λ₀ : Set ℂ} (h0 : ∀ w ∈ Λ₀, g w = 0) {A d r₀ : ℝ} (hA : 0 < A) (hd : τ / Real.pi < d)
    (hcount : ∀ t : ℝ, ∀ r ≥ r₀, ENNReal.ofReal (d * r) ≤ ((Λ₀ ∩ rect t r A).encard : ℝ≥0∞)) :
    ∀ z, g z = 0

theorem exists_ofReal_mul_le_encard_of_lt_lowerDensity {θ : ℝ} {Λ : Set ℂ}
    (h : ENNReal.ofReal θ < lowerDensity Λ) :
    ∃ A d r₀ : ℝ, 0 < A ∧ θ < d ∧
      ∀ t : ℝ, ∀ r ≥ r₀, ENNReal.ofReal (d * r) ≤ ((Λ ∩ rect t r A).encard : ℝ≥0∞)

theorem exists_ofReal_mul_le_encard_of_sub {Λ : Set ℂ} {A d₁ r₁ w : ℝ}
    (h : ∀ t : ℝ, ∀ r ≥ r₁, ENNReal.ofReal (d₁ * (r - w)) ≤ ((Λ ∩ rect t r A).encard : ℝ≥0∞))
    {d : ℝ} (hd : d < d₁) :
    ∃ r₀ : ℝ, ∀ t : ℝ, ∀ r ≥ r₀, ENNReal.ofReal (d * r) ≤ ((Λ ∩ rect t r A).encard : ℝ≥0∞)
```

Auxiliary lemmas, in the order of the proof:
- `eq_zero_of_forall_real_eq_zero`: an entire function vanishing on `ℝ` is `0`. This is the identity theorem at `0`, using `Tendsto ofReal (𝓝[≠] 0) (𝓝[≠] 0)`.
- `finite_inter_closedBall_of_eq_zero`: `Λ₀ ∩ closedBall z R` is finite when `Λ₀` consists of zeros of an entire `f ≢ 0`. It lies inside the support of `MeromorphicOn.divisor f (closedBall z R)`, by M11's `one_le_divisor_of_eq_zero`. No separation is needed.
- `rect_subset_closedBall`: `rect (x - (ρ - A)) (2 * (ρ - A)) A ⊆ closedBall (x : ℂ) ρ`.
- `le_natCast_of_ofReal_le`: `ofReal a ≤ ((n : ℕ∞) : ℝ≥0∞) → a ≤ n`.
- `card_filter_mul_neg_log_le`: for `0 < ρ ≤ R`, `#{k < N : ρ ≤ R q^(k+1)} · (−log q) ≤ log(R/ρ)`. The filter lies inside `range ⌊log(R/ρ)/(−log q)⌋₊`.
- `mul_sum_card_filter_le_sum_log`: the exchange of sums, `(−log q) ∑_{k<N} #{u ∈ Z : ‖c−u‖ ≤ R q^(k+1)} ≤ ∑_{u∈Z} log(R/‖c−u‖)`.
- `le_card_filter_of_count`: (∗) on the rectangle inscribed in `D̄(x, ρ)` gives `2d(ρ − A) ≤ #{u ∈ Z : ‖x−u‖ ≤ ρ}` for a finite `Z ⊇ Λ₀ ∩ D̄(x, ρ)`, provided `r₀ ≤ 2(ρ − A)`.

**Deviations and arithmetic corrections.**
1. *Lemma 2.1 is stated for an arbitrary real `θ`*, with no sign hypothesis, instead of `τ/π`. It applies to `hd : ENNReal.ofReal (τ / Real.pi) < lowerDensity Λ'` directly by unification. Its conclusion matches `hcount` of Theorem 1.1 syntactically, so `obtain ⟨A, d, r₀, hA, hd, hc⟩ := exists_ofReal_mul_le_encard_of_lt_lowerDensity hd; exact eq_zero_of_dense_zeros hτ hg h0 hA hd hc` typechecks (tested). For `A ≤ 0` the rectangles are empty, so the liminf is `0`, a contradiction.
2. *Threshold for `R` (correction).* The blueprint asks for `ρ_k = R q^k ≥ A + r₀` and then applies (∗) with width `2(ρ_k − A)`. This only gives `2(ρ_k − A) ≥ 2r₀`, which is not `≥ r₀` when `r₀ < 0`. The formal proof uses `R q^N ≥ A + |r₀|`, i.e. `R ≥ (A + |r₀|)/q^N`.
3. *Indexing.* The layers are `k ∈ range N` with radii `ρ_k = R q^(k+1)`, which is the blueprint's `k = 1, …, N`.
4. *Parameters (verified).* Let `θ = τ/π`, `ε = (d − θ)/(4d) ∈ (0, 1/4]`, `q = 1 − ε`, and pick `N` with `q^N < ε` (`exists_pow_lt_of_lt_one`, so no explicit `N`). Put `L = −log q ≥ 1 − q = ε` (`Real.log_le_sub_one_of_pos`) and `S = ∑_{k<N} q^(k+1)`. Then:
   - `ε S = q(1 − q^N)`, from `geom_sum_mul_neg`;
   - `q(1 − q^N) ≥ (1 − ε)² ≥ 1 − 2ε`;
   - hence `d L S ≥ d(1 − 2ε) = (d + θ)/2`.

   Combining Jensen (`MemBernstein.sum_log_div_le`) with the layering gives `L(2dRS − 2dAN) ≤ log M + 2θR`. Hence `(d − θ) R ≤ log M + 2dANL` for all `R ≥ (A + |r₀|)/q^N`, which is contradicted by `R = max((A + |r₀|)/q^N, B/(d − θ) + 1)`. The blueprint's hint asks for `(1 − ε')² > (d + θ)/(2d)` strictly. The non-strict bound `≥` suffices, because the final slack `d − θ > 0` comes from `2 · (d+θ)/2 − 2θ`.
5. *Finiteness* of the zero set in the disc comes from the divisor, as in M11, not from separation.
6. *Extra lemma* `exists_ofReal_mul_le_encard_of_sub` (not in the blueprint). It turns a count with a width loss `d₁ (r − w)` into (∗) for any `d < d₁`, with `r₀ = max r₁ (d₁ w/(d₁ − d))`. This is the step after M16's Corollary 5.2 in Theorem 2.2.
7. `scripts/make_imports.py` was unchanged at the time of §1. Its first-match `MODULES` table put `Sampling/Sufficiency` under M08 (prefix `Sampling/`). The entry `("M19", "Theorem 2, sufficiency", ["Sampling/Sufficiency"])` before the M08 entry has since been added on `main`.

**Recipe for Theorem 2.2** (M16 names as in the `impl-m16` worktree at the time of writing; superseded by the §2 notes above, which use M16's Corollary 5.2 directly):
- Lemma 2.1 on `Λ'` gives `A₁ > 0`, `d₁ > τ/π` and `r₁`.
- For the translates `Λ i = (· - (x_i : ℂ)) '' Λ'`, `encard_translate_inter_rect` turns (∗) for `Λ'` into (∗) for every `Λ i`, with the same constants (`t ↦ t + x_i`).
- Take `η := min (s/2) (1/2)` (or any `0 < η ≤ s/2`). Apply `encard_inter_rect_le_ulimSet` with `A := A₁ + η`, so that `A₁ + η - η` rewrites to `A₁` by `add_sub_cancel_right`. Take one `i` from the `𝒰`-eventually statement (`.exists`). This gives `ofReal (d₁ * (r - 2 * η)) ≤ (ulimSet 𝒰 Λ ∩ rect t r (A₁ + η)).encard` for `r ≥ r₁ + 2 * η`, using (∗) for `Λ i` at `(t + η, r - 2 * η)`.
- `exists_ofReal_mul_le_encard_of_sub` with `w = 2 * η` and `d = (τ/π + d₁)/2` gives (∗) for `Λ*` with height `A₁ + η > 0`.
- `eq_zero_of_dense_zeros hτ.le hg h0 (by positivity) hd hcount` gives `g ≡ 0`, contradicting `‖g 0‖ ≥ 1/2`.
