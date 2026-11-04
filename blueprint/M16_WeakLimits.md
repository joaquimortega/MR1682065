# M16 — Weak limits of translates (Beurling's compactness method)

**Phase 2** (after v1.0): proving the two results the paper quotes from Beurling, `BeurlingLemma2` and `BeurlingStability`, for complex sequences, plus the sufficiency half of Theorem 2. Overview of the phase: `blueprint/PHASE2.md`.

**Lean file** (namespace `OCS`): `OrtegaCerdaSeip/Beurling/WeakLimits.lean`.

**Source.** A. Beurling, *Collected Works* vol. 2, Mittag-Leffler lectures (1977–78):
- Ch. IV §1, pp. 341–345: weak convergence `Λ_n ⇀ Λ`, the class `W(Λ)` of weak limits of translates, and Theorems 1–4;
- Ch. V §1, pp. 351–353: Lemma 1 (`K₀(Λ) ≤ liminf K₀(Λ_n)`, "by weak compactness").

Copy: `literature/Collected works of Arne Beurling, vol.2 …djvu`; extract the text with `djvutxt` (book pp. 341–356 are in the text layer, around line 11700 of the output).

Beurling works with real, uniformly discrete sets and subsequences. Here the sets are complex and limits are taken along an **ultrafilter** `𝒰` on an index type. Ultrafilter limits always exist in compact sets, so no subsequence is ever extracted. `Bernstein/NormalFamily.lean` already uses this style (`MemBernstein.exists_tendstoLocallyUniformly`).

**Depends on:** M00 (`Defs.lean`), M02 (`MemBernstein.norm_le`, `MemBernstein.abs_sub_le`, `MemBernstein.comp_sub_ofReal`, `memBernstein_of_norm_le`, `MemBernstein.exists_tendstoLocallyUniformly`, `exists_tendstoLocallyUniformlyOn_of_ultrafilter`), M09 (`IsInterpolatingWithConst.*`), M10 (`IsInterpolatingWithConst.le_sigmaDist`), M08 (`IsSamplingConst`). Mathlib: `IsCompact.ultrafilter_le_nhds'`, `Ultrafilter.exists_le`, `Ultrafilter.map`, `Filter.Tendsto`, `Metric.tendstoLocallyUniformly_iff`.

**Exported to:** M17, M18, M19.

---

## 1. Euclidean separation

`σ(z, ζ) = |z − ζ|/(1 + |z − ζ̄|) ≤ |z − ζ|`. Hence `IsSeparated Λ` with constant `δ` implies **Euclidean** separation `|λ − λ'| ≥ δ` for distinct `λ, λ' ∈ Λ`. Real translates `Λ − t` keep the constant.

```lean
/-- `Λ` is `s`-separated in the Euclidean metric. -/
def IsESep (Λ : Set ℂ) (s : ℝ) : Prop := ∀ a ∈ Λ, ∀ b ∈ Λ, a ≠ b → s ≤ ‖a - b‖

theorem sigmaDist_le_norm_sub (z ζ : ℂ) : sigmaDist z ζ ≤ ‖z - ζ‖
theorem IsSeparated.exists_isESep (h : IsSeparated Λ) : ∃ s > 0, IsESep Λ s
theorem IsESep.translate (h : IsESep Λ s) (t : ℝ) : IsESep ((· - (t : ℂ)) '' Λ) s
/-- An interpolating sequence with constant `K` is `1/(4K e^{2τ})`-separated (M10). -/
theorem IsInterpolatingWithConst.isESep (hτ : 0 ≤ τ) (h : IsInterpolatingWithConst τ Λ K) :
    IsESep Λ (1 / (4 * K * Real.exp (2 * τ)))
```

Note: `IsInterpolatingWithConst.isESep` needs `K > 0` to be meaningful. For `Λ` with at most one point every `s` works, so no case split is needed.

**Local finiteness.** An `s`-separated set meets every bounded set in a finite set (`card ≤ (2R/s + 1)²` for a ball of radius `R`). `card_inter_ball_two_le` in `Necessity/Density.lean` does this for radius 2; generalize it, or use a packing argument with disjoint balls `ball λ (s/2)` and a measure comparison.

```lean
theorem IsESep.finite_inter_ball (h : IsESep Λ s) (hs : 0 < s) (c : ℂ) (R : ℝ) :
    (Λ ∩ closedBall c R).Finite
theorem IsESep.countable (h : IsESep Λ s) (hs : 0 < s) : Λ.Countable
```

## 2. Ultrafilter limits of sets

Let `𝒰` be an ultrafilter on an index type `ι` and `Λ : ι → Set ℂ`. The **limit set** is

  `ulim 𝒰 Λ = {z | ∀ ε > 0, ∀ᶠ i in 𝒰, ∃ λ ∈ Λ i, ‖λ − z‖ < ε}`.

```lean
def ulimSet (𝒰 : Ultrafilter ι) (Λ : ι → Set ℂ) : Set ℂ :=
  {z | ∀ ε > 0, ∀ᶠ i in (𝒰 : Filter ι), ∃ w ∈ Λ i, ‖w - z‖ < ε}
```

**Lemma 2.1 (W1, by definition).** For `z ∈ ulim`, `ε > 0`: `∀ᶠ i, ∃ λ ∈ Λ i, ‖λ − z‖ < ε`.

**Lemma 2.2 (W2: no stray points).** For every `R` and `ε > 0`:

  `∀ᶠ i in 𝒰, ∀ λ ∈ Λ i, ‖λ‖ ≤ R → ∃ z ∈ ulim 𝒰 Λ, ‖λ − z‖ < ε`.

*Proof.* Suppose not. The complement of an ultrafilter set is in `𝒰`, so for `𝒰`-many `i` there is `λ_i ∈ Λ i ∩ closedBall 0 R` with `‖λ_i − z‖ ≥ ε` for all `z ∈ ulim`. Choose such `λ_i` (with `choose`, defined off that set arbitrarily). The ultrafilter `map λ 𝒰` lives on the compact ball, so it converges to some `z*` (`IsCompact.ultrafilter_le_nhds'`). Then `z* ∈ ulim`: for `ε' > 0`, `∀ᶠ i, ‖λ_i − z*‖ < ε'` and `λ_i ∈ Λ i`. But `∀ᶠ i, ‖λ_i − z*‖ < ε` contradicts the choice of `λ_i`. ∎

**Lemma 2.3 (separation passes to the limit).** If `∀ i, IsESep (Λ i) s` with `s > 0`, then `IsESep (ulim 𝒰 Λ) s`.

*Proof.* Let `z ≠ z'` in `ulim` with `‖z − z'‖ < s`. Choose `ε < min(‖z−z'‖, s − ‖z − z'‖)/2`. For `𝒰`-many `i` there are `λ, λ' ∈ Λ i` with `‖λ − z‖, ‖λ' − z'‖ < ε`. Then `λ ≠ λ'`, since `‖λ − λ'‖ > ‖z − z'‖ − 2ε > 0`, and `‖λ − λ'‖ < ‖z − z'‖ + 2ε < s`. This contradicts separation. ∎

**Lemma 2.4 (partners).** Under uniform `s`-separation, for `z ∈ ulim` and `0 < ε ≤ s/2`, for `𝒰`-many `i` there is **exactly one** `λ ∈ Λ i` with `‖λ − z‖ < ε`. Uniqueness: two such points would be `< 2ε ≤ s` apart. Call it the partner `p_i(z)`. For each `z` it is defined `𝒰`-eventually, and `p_i(z) → z` along `𝒰`.

**Lemma 2.5 (distance from a point).** If `∀ i, ∀ λ ∈ Λ i, δ ≤ ‖λ − c‖`, then `∀ z ∈ ulim, δ ≤ ‖z − c‖`. (For `z` closer to `c`, use W1 with `ε = δ − ‖z − c‖`.)

**Lemma 2.6 (closedness).** `ulim 𝒰 Λ` is closed. (Not needed if every use goes through W1/W2. Under separation it follows from 2.3.)

```lean
theorem eventually_exists_near_of_mem_ulimSet {z} (hz : z ∈ ulimSet 𝒰 Λ) {ε} (hε : 0 < ε) :
    ∀ᶠ i in (𝒰 : Filter ι), ∃ w ∈ Λ i, ‖w - z‖ < ε
theorem eventually_forall_exists_ulimSet (R : ℝ) {ε} (hε : 0 < ε) :
    ∀ᶠ i in (𝒰 : Filter ι), ∀ w ∈ Λ i, ‖w‖ ≤ R → ∃ z ∈ ulimSet 𝒰 Λ, ‖w - z‖ < ε
theorem isESep_ulimSet (h : ∀ i, IsESep (Λ i) s) : IsESep (ulimSet 𝒰 Λ) s
theorem le_norm_sub_of_mem_ulimSet {c : ℂ} {δ : ℝ} (h : ∀ i, ∀ w ∈ Λ i, δ ≤ ‖w - c‖) :
    ∀ z ∈ ulimSet 𝒰 Λ, δ ≤ ‖z - c‖
```

## 3. Limits of functions vanishing (or small) on the sets

**Lemma 3.1.** Let `F i ∈ 𝓑_{τ'}` with `|F i| ≤ M` on `ℝ`, and `F i → f` pointwise along `𝒰` (as from `MemBernstein.exists_tendstoLocallyUniformly`). Suppose `ε_i := sup_{λ ∈ Λ i} |F i(λ)| e^{-τ'|Im λ|} → 0` along `𝒰`, in the form `∀ η > 0, ∀ᶠ i, ∀ λ ∈ Λ i, ‖F i λ‖ e^{-τ'|Im λ|} ≤ η`. Then `f = 0` on `ulim 𝒰 Λ`.

*Proof.* Fix `z ∈ ulim` and `η > 0`. For `𝒰`-many `i`:
- there is `λ ∈ Λ i` with `‖λ − z‖ < η`;
- `|F i(λ)| e^{-τ'|Im λ|} ≤ η`;
- `|F i(z) − f(z)| < η`.

By the Lipschitz bound `MemBernstein.abs_sub_le`, `||F i(z)| e^{-τ'|Im z|} − |F i(λ)| e^{-τ'|Im λ|}| ≤ e^{2τ'} M η`. Hence `|f(z)| e^{-τ'|Im z|} ≤ (2 + e^{2τ'} M) η`. Let `η → 0`. ∎

Two uses:
- **varying type** (M17): `F_m ∈ 𝓑_{τ+δ_m}` with `δ_m → 0`. Apply the normal-family theorem at type `τ + 1`, then pass the bound `|F_m(z)| ≤ e^{(τ+δ_m)|Im z|}` to the limit pointwise, which gives `f ∈ 𝓑_τ` via `memBernstein_of_norm_le`;
- **fixed type** (M18, M19).

**Lemma 3.2 (extraction from failure of sampling).** Let `τ_i ≥ τ ≥ 0` with `τ_i → τ` along `𝒰`, `|τ_i| ≤ T`. Let `F i ∈ 𝓑_{τ_i}` with `sup_ℝ |F i| ≤ 1`, `|F i(0)| ≥ 1/2`, and `∀ η > 0, ∀ᶠ i, ∀ λ ∈ Λ i, ‖F i λ‖ e^{-τ_i|Im λ|} ≤ η`. Then there is `g ∈ 𝓑_τ` with `sup_ℝ|g| ≤ 1`, `|g(0)| ≥ 1/2` and `g = 0` on `ulim 𝒰 Λ`.

*Proof.* Normal families at type `T` (`MemBernstein.mono`). The limit satisfies `|g(z)| ≤ lim e^{τ_i|Im z|} = e^{τ|Im z|}`, so `g ∈ 𝓑_τ`. Then Lemma 3.1, with the Lipschitz bound taken at type `T` and the weights `e^{-τ_i |Im λ|}` compared with `e^{-T|Im λ|}`. Simplest: for `λ` near `z` the weights are within a factor `e^{T}` of each other, and only bounded `z` matter. ∎

```lean
theorem exists_memBernstein_eq_zero_on_ulimSet {𝒰 : Ultrafilter ι} {Λ : ι → Set ℂ}
    {τ T : ℝ} (hτ : 0 ≤ τ) {τi : ι → ℝ} (hτi : ∀ i, τ ≤ τi i ∧ τi i ≤ T)
    (hlim : Tendsto τi (𝒰 : Filter ι) (𝓝 τ)) {F : ι → ℂ → ℂ}
    (hF : ∀ i, MemBernstein (τi i) (F i)) (hF1 : ∀ i, ∀ x : ℝ, ‖F i x‖ ≤ 1)
    (hF0 : ∀ i, 1 / 2 ≤ ‖F i 0‖)
    (hsmall : ∀ η > 0, ∀ᶠ i in (𝒰 : Filter ι), ∀ w ∈ Λ i, ‖F i w‖ * Real.exp (-τi i * |w.im|) ≤ η) :
    ∃ g, MemBernstein τ g ∧ (∀ x : ℝ, ‖g x‖ ≤ 1) ∧ 1 / 2 ≤ ‖g 0‖ ∧ ∀ z ∈ ulimSet 𝒰 Λ, g z = 0
```

**Lemma 3.3 (normalising a non-sampling witness).** If `¬ IsSamplingConst τ Λ C` then there are `f ∈ 𝓑_τ` and `x₀ ∈ ℝ` with `sup_ℝ|f| ≤ 1`, `|f(x₀)| ≥ 1/2` and `sup_{λ∈Λ} |f(λ)| e^{-τ|Im λ|} ≤ 1/C`. (`IsSamplingConst` is in `Sampling/Lemma5.lean`. Use `MemBernstein.iSup_eq`. The `ℝ≥0∞` bookkeeping: the left side is finite and nonzero, then divide.) Translating by `x₀` (`MemBernstein.comp_sub_ofReal`) moves the near-maximum to `0` and replaces `Λ` by `Λ − x₀`.

```lean
theorem exists_witness_of_not_isSamplingConst (hτ : 0 ≤ τ) {C : ℝ≥0} (hC : 0 < C)
    (h : ¬ IsSamplingConst τ Λ C) :
    ∃ f x₀, MemBernstein τ f ∧ (∀ x : ℝ, ‖f x‖ ≤ 1) ∧ 1 / 2 ≤ ‖f x₀‖ ∧
      ∀ w ∈ Λ, ‖f w‖ * Real.exp (-τ * |w.im|) ≤ 2 / C
```

(The constant `2/C` instead of `1/C` leaves room for the `ℝ≥0∞` rounding. Any `c/C` works.)

**Translation invariance** (used everywhere): for `t : ℝ`,
- `IsSamplingConst τ Λ C → IsSamplingConst τ ((· - t) '' Λ) C`;
- `IsInterpolatingWithConst τ Λ K → IsInterpolatingWithConst τ ((· - t) '' Λ) K`;
- `nMinus`, `nPlus` and the densities are invariant. Only `lowerDensity` is needed in M19.

Proof: compose with `z ↦ z + t`, which leaves `|Im|` unchanged.

## 4. Lower semicontinuity of the interpolation constant (Beurling Ch. V, Lemma 1)

**Lemma 4.1.** Let `τ ≥ 0`, `K ≥ 0`, `∀ i, IsInterpolatingWithConst τ (Λ i) K`, uniform `IsESep (Λ i) s`, `s > 0`. Then every datum on `Λ* := ulim 𝒰 Λ` with `|a(z)| e^{-τ|Im z|} ≤ M` is interpolated by some `f ∈ 𝓑_τ` with `sup_ℝ|f| ≤ K M`.

Caveat: `IsInterpolatingWithConst τ ∅ K ↔ K = 0` (the `M < 0` quirk; `isInterpolatingWithConst_empty_iff`). So state the conclusion with `0 ≤ M`, or as `IsInterpolatingWithConst τ Λ* K` under `Λ*.Nonempty`. For nonempty `Λ*` the hypothesis on `a` forces `M ≥ 0`.

*Proof.* Let `M ≥ 0`. For each `i` define the datum on `Λ i`:

  `a_i(λ) = a(z) e^{τ(|Im λ| − |Im z|)}` if `z ∈ Λ*` and `‖λ − z‖ < s/2` (`z` is then unique by 2.3), and `a_i(λ) = 0` otherwise.

Then `|a_i(λ)| e^{-τ|Im λ|} ≤ M`. Let `f_i` interpolate `a_i` on `Λ i` with `sup_ℝ|f_i| ≤ KM`. By normal families, `f_i → f` along `𝒰`, with `f ∈ 𝓑_τ` and `sup_ℝ|f| ≤ KM`.

For `z ∈ Λ*`, by Lemma 2.4 take the partner `λ_i` of `z` for `𝒰`-many `i`, so `λ_i → z`. Then:
- `f_i(λ_i) = a_i(λ_i) = a(z) e^{τ(|Im λ_i| − |Im z|)} → a(z)`;
- `|f_i(λ_i) − f_i(z)| ≤ sup_{[λ_i, z]} |f_i'| · |λ_i − z| → 0`, since `|f_i'| ≤ τ K M e^{τ(|Im z|+1)}` near `z` (`MemBernstein.norm_deriv_le`), or by locally uniform convergence plus continuity of `f`;
- `f_i(z) → f(z)`.

Hence `f(z) = a(z)`. ∎

```lean
theorem isInterpolatingWithConst_ulimSet (hτ : 0 ≤ τ) {K s : ℝ} (hs : 0 < s)
    (hK : ∀ i, IsInterpolatingWithConst τ (Λ i) K) (hsep : ∀ i, IsESep (Λ i) s)
    (hne : (ulimSet 𝒰 Λ).Nonempty) : IsInterpolatingWithConst τ (ulimSet 𝒰 Λ) K
```

## 5. Counting points of the limit (for M19)

**Lemma 5.1.** Under uniform `s`-separation, for every open rectangle `rect t r A` and `0 < η < min(s/2, r/2, A)`:

  `𝒰`-eventually, `#(Λ i ∩ rect (t+η) (r−2η) (A−η)) ≤ #(Λ* ∩ rect t r A)`.

*Proof.* The left set lies in a bounded region. By W2 with `ε = η`, `𝒰`-eventually each of its points `λ` has some `z ∈ Λ*` with `‖λ − z‖ < η`. Then `z ∈ rect t r A`, and `λ ↦ z` is injective: two `λ` with the same `z` are `< 2η ≤ s` apart. ∎

**Corollary 5.2.** If `∃ A₁, d₁ > 0, r₁` with `∀ r ≥ r₁, ∀ t, d₁ r ≤ #(Λ i ∩ rect t r A₁)` for all `i`, then for all `t` and `r ≥ r₁ + 1`: `d₁ (r − 1) ≤ #(Λ* ∩ rect t r (A₁ + 1))`. (Take `η = min(s/2, 1/2)`. The `𝒰`-eventually is harmless, since the statement about `Λ*` does not depend on `i`.)

M19 applies this to `Λ i = Λ' − x_i`, all translates of one set, so the hypothesis holds uniformly in `i`.

```lean
theorem encard_inter_rect_le_ulimSet (hsep : ∀ i, IsESep (Λ i) s)
    {t r A η : ℝ} (hη : 0 < η) (hηs : η ≤ s / 2) :
    ∀ᶠ i in (𝒰 : Filter ι),
      (Λ i ∩ rect (t + η) (r - 2 * η) (A - η)).encard ≤ (ulimSet 𝒰 Λ ∩ rect t r A).encard
```

## 6. Implementation notes

File `OrtegaCerdaSeip/Beurling/WeakLimits.lean` (≈640 lines, no `sorry`; `#print axioms` gives only
`propext`, `Classical.choice`, `Quot.sound`). Imports `Necessity/SepCarleson` (M10),
`Bernstein/NormalFamily` (M02) and `Carleson/Sequences` (M03, for `encard_inter_ball_le`). Added to
`OrtegaCerdaSeip.lean`, and as module `M16` to `scripts/make_imports.py` (`blueprint/IMPORTS.md`
regenerated).

**Variables.** Throughout §§2–5: `{ι : Type*} {𝒰 : Ultrafilter ι} {Λ : ι → Set ℂ}` (implicit, in
this order, before the other arguments); §1: `{Λ : Set ℂ} {s : ℝ}`. Every signature of the
blueprint is kept **verbatim** (argument order and names), except where noted below.

### Declarations

§1 Euclidean separation
- `def IsESep (Λ : Set ℂ) (s : ℝ) : Prop := ∀ a ∈ Λ, ∀ b ∈ Λ, a ≠ b → s ≤ ‖a - b‖` — unfolds to the
  hypothesis of `encard_inter_ball_le`, `encard_inter_rect_le` (M03), `card_inter_ball_two_le` (M11).
- `sigmaDist_le_norm_sub (z ζ : ℂ) : sigmaDist z ζ ≤ ‖z - ζ‖`
- `IsSeparated.exists_isESep (h : IsSeparated Λ) : ∃ s > 0, IsESep Λ s`
- `IsESep.mono (h : IsESep Λ s) {s'} (hs' : s' ≤ s) : IsESep Λ s'` *(new)*
- `IsESep.subset (h : IsESep Λ s) {Λ'} (hsub : Λ' ⊆ Λ) : IsESep Λ' s` *(new)*
- `IsESep.eq_of_norm_sub_lt (h : IsESep Λ s) {a b z} (ha : a ∈ Λ) (hb : b ∈ Λ) (haz : ‖a - z‖ < s / 2)
  (hbz : ‖b - z‖ < s / 2) : a = b` *(new; the uniqueness step of 2.4, 4.1, 5.1; apply it to
  `ulimSet` with `isESep_ulimSet` to see that distinct limit points have distinct partners)*
- `IsESep.translate (h : IsESep Λ s) (t : ℝ) : IsESep ((· - (t : ℂ)) '' Λ) s`
- `IsInterpolatingWithConst.isESep {τ K} (hτ : 0 ≤ τ) (h : IsInterpolatingWithConst τ Λ K) :
  IsESep Λ (1 / (4 * K * Real.exp (2 * τ)))`
- `IsESep.finite_inter_ball (h : IsESep Λ s) (hs : 0 < s) (c : ℂ) (R : ℝ) : (Λ ∩ closedBall c R).Finite`
- `IsESep.countable (h : IsESep Λ s) (hs : 0 < s) : Λ.Countable`

§2 Limit sets
- `def ulimSet {ι} (𝒰 : Ultrafilter ι) (Λ : ι → Set ℂ) : Set ℂ :=
  {z | ∀ ε > 0, ∀ᶠ i in (𝒰 : Filter ι), ∃ w ∈ Λ i, ‖w - z‖ < ε}`
- W1 `eventually_exists_near_of_mem_ulimSet {z} (hz : z ∈ ulimSet 𝒰 Λ) {ε} (hε : 0 < ε) :
  ∀ᶠ i in (𝒰 : Filter ι), ∃ w ∈ Λ i, ‖w - z‖ < ε` (it is `hz ε hε`)
- W2 `eventually_forall_exists_ulimSet (R : ℝ) {ε} (hε : 0 < ε) :
  ∀ᶠ i in (𝒰 : Filter ι), ∀ w ∈ Λ i, ‖w‖ ≤ R → ∃ z ∈ ulimSet 𝒰 Λ, ‖w - z‖ < ε`
- 2.3 `isESep_ulimSet (h : ∀ i, IsESep (Λ i) s) : IsESep (ulimSet 𝒰 Λ) s`
- 2.4 `exists_partner (hs : 0 < s) (hsep : ∀ i, IsESep (Λ i) s) {z} (hz : z ∈ ulimSet 𝒰 Λ) :
  ∃ p : ι → ℂ, Tendsto p (𝒰 : Filter ι) (𝓝 z) ∧ ∀ᶠ i in (𝒰 : Filter ι), p i ∈ Λ i ∧
  ‖p i - z‖ < s / 2 ∧ ∀ w ∈ Λ i, ‖w - z‖ < s / 2 → w = p i`
- 2.4 `eventually_existsUnique_near_of_mem_ulimSet (hsep : ∀ i, IsESep (Λ i) s) {z}
  (hz : z ∈ ulimSet 𝒰 Λ) {ε} (hε : 0 < ε) (hεs : ε ≤ s / 2) :
  ∀ᶠ i in (𝒰 : Filter ι), ∃! w, w ∈ Λ i ∧ ‖w - z‖ < ε`
- 2.5 `le_norm_sub_of_mem_ulimSet {c : ℂ} {δ : ℝ} (h : ∀ i, ∀ w ∈ Λ i, δ ≤ ‖w - c‖) :
  ∀ z ∈ ulimSet 𝒰 Λ, δ ≤ ‖z - c‖`
- 2.6 (closedness) is not formalized (not needed).

§3 Limits of functions
- 3.1 `eq_zero_on_ulimSet_of_tendsto {τ M} (hτ : 0 ≤ τ) {F : ι → ℂ → ℂ} {f}
  (hF : ∀ i, MemBernstein τ (F i)) (hM : ∀ i, ∀ x : ℝ, ‖F i x‖ ≤ M)
  (hlim : ∀ z ∈ ulimSet 𝒰 Λ, Tendsto (fun i ↦ F i z) (𝒰 : Filter ι) (𝓝 (f z)))
  (hsmall : ∀ η > 0, ∀ᶠ i in (𝒰 : Filter ι), ∀ w ∈ Λ i, ‖F i w‖ * Real.exp (-τ * |w.im|) ≤ η) :
  ∀ z ∈ ulimSet 𝒰 Λ, f z = 0`
- 3.2 `exists_memBernstein_eq_zero_on_ulimSet` — verbatim as in §3. For the fixed type (M19) use
  `(τi := fun _ ↦ τ) (T := τ) (fun _ ↦ ⟨le_rfl, le_rfl⟩) tendsto_const_nhds` (checked to elaborate).
- 3.1′ *(new, for M18 §2 Step 4)* `eventually_norm_mul_exp_le_of_eq_zero_on_ulimSet {τ L}
  (hτ : 0 ≤ τ) {g} (hg : MemBernstein τ g) (hL : ∀ x : ℝ, ‖g x‖ ≤ L)
  (h0 : ∀ z ∈ ulimSet 𝒰 Λ, g z = 0) (R : ℝ) {η} (hη : 0 < η) :
  ∀ᶠ i in (𝒰 : Filter ι), ∀ w ∈ Λ i, ‖w‖ ≤ R → ‖g w‖ * Real.exp (-τ * |w.im|) ≤ η`
- 3.3 `exists_witness_of_not_isSamplingConst {τ} {Λ : Set ℂ} (hτ : 0 ≤ τ) {C : ℝ≥0} (hC : 0 < C)
  (h : ¬ IsSamplingConst τ Λ C) : ∃ (f : ℂ → ℂ) (x₀ : ℝ), MemBernstein τ f ∧ (∀ x : ℝ, ‖f x‖ ≤ 1) ∧
  1 / 2 ≤ ‖f x₀‖ ∧ ∀ w ∈ Λ, ‖f w‖ * Real.exp (-τ * |w.im|) ≤ 2 / C` (the binder types of `f`, `x₀`
  are explicit: `∃ f x₀` would make `x₀ : ℂ`; `2 / C` is `2 / (C : ℝ)`; the proof gives `1/C`).
- 3.3, translated *(new)*: `exists_witness_zero_of_not_isSamplingConst` — same hypotheses, conclusion
  `∃ (f : ℂ → ℂ) (x₀ : ℝ), MemBernstein τ f ∧ (∀ x : ℝ, ‖f x‖ ≤ 1) ∧ 1 / 2 ≤ ‖f 0‖ ∧
  ∀ w ∈ (· - (x₀ : ℂ)) '' Λ, ‖f w‖ * Real.exp (-τ * |w.im|) ≤ 2 / C`. This is the form M17 §4 and
  M19 §2 use (`F_m = f_m(· + x_m)`, `Λ_m = Λ − x_m`).
- Translation invariance (all for real `t`, with the image `(· - (t : ℂ)) '' Λ`):
  `IsSamplingConst.translate (h : IsSamplingConst τ Λ C) (t : ℝ)`,
  `IsInterpolatingWithConst.translate (h : IsInterpolatingWithConst τ Λ K) (t : ℝ)`,
  `encard_translate_inter_rect (Λ) (x t r A : ℝ) :
  ((· - (x : ℂ)) '' Λ ∩ rect t r A).encard = (Λ ∩ rect (t + x) r A).encard`,
  `nMinus_translate (Λ) (x A r : ℝ)`, `nPlus_translate`, `lowerDensity_translate (Λ) (x : ℝ)`,
  `upperDensity_translate`; helpers `rect_subset_rect (ht : t' ≤ t) (hr : t + r ≤ t' + r')
  (hA : A ≤ A') : rect t r A ⊆ rect t' r' A'` and `mem_rect_sub_ofReal_iff :
  z - (x : ℂ) ∈ rect t r A ↔ z ∈ rect (t + x) r A`.

§4 `isInterpolatingWithConst_ulimSet` — verbatim.

§5
- 5.1 `encard_inter_rect_le_ulimSet` — verbatim, without `0 < s`.
- 5.2 `ofReal_mul_le_encard_inter_rect_ulimSet (hs : 0 < s) (hsep : ∀ i, IsESep (Λ i) s)
  {A d r₀ : ℝ} (hd : 0 ≤ d)
  (hcount : ∀ i, ∀ t : ℝ, ∀ r ≥ r₀, ENNReal.ofReal (d * r) ≤ (Λ i ∩ rect t r A).encard) :
  ∀ t : ℝ, ∀ r ≥ r₀ + 1, ENNReal.ofReal (d * (r - 1)) ≤ (ulimSet 𝒰 Λ ∩ rect t r (A + 1)).encard`
  (the counting form of M19's `eq_zero_of_dense_zeros`; `d ≥ 0` instead of `d > 0`).

### Deviations from the sketch, and proof notes

- `isESep_ulimSet` and `encard_inter_rect_le_ulimSet`: the hypothesis `0 < s` is not needed (it
  follows from `η ≤ s/2`, resp. is irrelevant). It was at first kept, as `_hs`, so that positional
  calls in the style of the blueprint work; the lint pass of 2026-11-04 deleted it.
- Lemma 3.2 is proved at type `T` throughout, not with the "weights within a factor `e^T`" argument:
  `e^{-T|Im w|} ≤ e^{-τ_i|Im w|}` turns the smallness hypothesis into the one of Lemma 3.1 at type
  `T`, and the bound `|g(z)| ≤ e^{τ|Im z|}` comes from `‖F i z‖ ≤ e^{τ_i|Im z|}` in the limit.
- Lemma 3.1 asks for pointwise convergence only on the limit set.
- Lemma 4.1: the datum `a_i` of the sketch does not depend on `i`; it is one function `b` on `ℂ`
  (choice of the unique nearby limit point via `Exists.choose`). The identity `f(z) = a(z)` uses
  `TendstoLocallyUniformly.tendsto_comp` at the partners `p_i → z` (no derivative bound needed).
- Lemma 2.6 (closedness) is omitted.

