# M17 — Beurling's stability theorem for complex sequences

**Lean files** (namespace `OCS`):
- `OrtegaCerdaSeip/Beurling/Representation.lean`: decaying approximants and the Hahn–Banach representation of point evaluations (§§1–2);
- `OrtegaCerdaSeip/Beurling/Stability.lean`: the sampling constant passes to weak limits, **`beurling_stability : BeurlingStability`**, removing a point, and the unconditional `theorem2_necessity` (§§3–6).

**Source.** Beurling, *Collected Works* vol. 2, Ch. IV §1 (pp. 341–345):
- Lemma 1: weak* limits of representing measures;
- Theorem 1: `K(E, Λ) ≤ liminf K(E, Λ_n)`;
- Lemma 2: `k ≤ K ≤ k`, sampling ⟺ balayage;
- Theorem 3: `K < ∞` ⟺ every weak limit is a uniqueness set;
- **Theorem 4**: `K(E, Λ) < ∞ ⇒ K(E_ε, Λ) < ∞`, the stability theorem.

The paper (p. 413) quotes the complex-sequence form of Theorem 4 without proof. It is the `Prop` `BeurlingStability` of `Defs.lean`.

**The new idea (record in NOTEBOOK).** Beurling's duality goes through Fourier–Stieltjes transforms: balayage of measures onto `Λ`, with conditions (α) and (β) (spectral synthesis for an interval). Neither is available in Mathlib, and for complex `Λ` the "measures" would be Poisson-type kernels. What the proof of Theorem 4 actually needs is weaker:

  *a sampling sequence with constant `C` represents each point evaluation `f ↦ f(x₀)` on the **decaying** functions of `𝓑_τ` by an `ℓ¹(Λ)` vector of norm `≤ C`.*

This follows from Hahn–Banach on `ℓ^∞(Λ)`, with no Fourier analysis. Decaying functions are dense in `𝓑_τ` in the sense of bounded pointwise convergence (§1), so the representation passes to weak limits by dominated convergence (§3).

**Depends on:** M16 (all of it), M02 (`MemBernstein.norm_le`, `MemBernstein.norm_mul_exp_le`, `MemBernstein.iSup_eq`, `MemBernstein.abs_sub_le`, `IsExpTypeLE.comp_const_mul`, `MemBernstein.mul`), `Bernstein/Sinc.lean` (`csinc`, `norm_csinc_le_exp_abs_im`, `norm_csinc_le_div`, `memBernstein_csinc`, `differentiable_csinc`), M08 (`IsSamplingConst`, `IsSamplingConst.norm_mul_exp_le`, `theorem2_necessity` to be renamed, see §6). Mathlib: `exists_extension_norm_eq` (Hahn–Banach, `Analysis/Normed/Module/HahnBanach` or `Analysis/NormedSpace/HahnBanach/Extension.lean`), `lp`, `lp.single`, `ContinuousLinearMap.le_opNorm`, `LinearMap.mkContinuous`, `Summable.of_norm_bounded`, `tendsto_tsum_of_dominated_convergence`, `Finset.sum_le_sum`.

**Exported to:** M18 (`beurling_stability`, `IsSamplingConst.diff_singleton`), M19 (`theorem2_necessity`).

---

## 1. Decaying functions and approximants

`f ∈ 𝓑_τ` is **decaying** if `|f(z)| e^{-τ|Im z|} → 0` as `z → ∞`.

```lean
def IsDecaying (τ : ℝ) (f : ℂ → ℂ) : Prop :=
  Tendsto (fun z ↦ ‖f z‖ * Real.exp (-τ * |z.im|)) (cocompact ℂ) (𝓝 0)
```

**Lemma 1.1 (approximants).** Let `τ > 0`, `f ∈ 𝓑_τ`, `|f| ≤ M` on `ℝ`. For `j ≥ 1` (natural) put

  `f_j(z) = f((1 − 1/j) z) · csinc(τ z/(2j))²`.

1. `f_j ∈ 𝓑_τ`, with type `(1 − 1/j)τ + 2·τ/(2j) = τ` (`IsExpTypeLE.comp_const_mul`, `memBernstein_csinc`, `MemBernstein.mul`).
2. `|f_j(z)| e^{-τ|Im z|} ≤ M` for all `z`, by Phragmén–Lindelöf for `f` at type `(1−1/j)τ` and `|csinc w| ≤ e^{|Im w|}`.
3. `|f_j(z)| e^{-τ|Im z|} ≤ M · (2j/(τ|z|))²` for `z ≠ 0`, by `norm_csinc_le_div`. So `f_j` is decaying.
4. `f_j(z) → f(z)` for every `z` as `j → ∞` (continuity of `f` and of `csinc` at `0`, `csinc 0 = 1`).

```lean
def decayApprox (τ : ℝ) (f : ℂ → ℂ) (j : ℕ) (z : ℂ) : ℂ :=
  f ((1 - 1 / ((j : ℝ) + 1) : ℝ) * z) * csinc ((τ / (2 * ((j : ℝ) + 1)) : ℝ) * z) ^ 2
theorem memBernstein_decayApprox (hτ : 0 < τ) (hf : MemBernstein τ f) (j : ℕ) :
    MemBernstein τ (decayApprox τ f j)
theorem norm_decayApprox_mul_exp_le (hτ : 0 < τ) (hf : MemBernstein τ f) {M : ℝ}
    (hM : ∀ x : ℝ, ‖f x‖ ≤ M) (j : ℕ) (z : ℂ) :
    ‖decayApprox τ f j z‖ * Real.exp (-τ * |z.im|) ≤ M
theorem isDecaying_decayApprox (hτ : 0 < τ) (hf : MemBernstein τ f) (j : ℕ) :
    IsDecaying τ (decayApprox τ f j)
theorem tendsto_decayApprox (hf : MemBernstein τ f) (z : ℂ) :
    Tendsto (fun j ↦ decayApprox τ f j z) atTop (𝓝 (f z))
```

(Indexing by `j + 1` avoids division by zero. Any sequence of types `τ_j ↑ τ`, plus a `csinc²` factor of type `τ − τ_j`, works.)

## 2. Representation of point evaluations (Hahn–Banach)

**Lemma 2.1.** Let `τ > 0`, `Λ` with `IsESep Λ s` (`s > 0`), `IsSamplingConst τ Λ C`, and `x₀ ∈ ℂ`. There is `a : ℂ → ℂ`, zero off `Λ`, with:
- (i) `∑_{λ∈F} |a(λ)| ≤ C` for every finite `F ⊆ Λ`, so `a` is summable on `Λ` with `∑ |a| ≤ C`;
- (ii) for every **decaying** `f ∈ 𝓑_τ`: `f(x₀) e^{-τ|Im x₀|} = ∑'_{λ ∈ Λ} a(λ) f(λ) e^{-τ|Im λ|}`.

Only real `x₀` is needed (then the left weight is `1`).

*Proof.*
- **The space.** `E = ℓ^∞(Λ)` = `lp (fun _ : Λ ↦ ℂ) ∞`. For `f ∈ 𝓑_τ`, `R f := (f(λ) e^{-τ|Im λ|})_{λ∈Λ} ∈ E`, bounded by `sup_ℝ |f|` (`MemBernstein.norm_mul_exp_le`).
- **The subspace.** `V := {R f : f ∈ 𝓑_τ decaying}`, a `ℂ`-submodule. Decaying functions in `𝓑_τ` form a submodule: sums and scalar multiples; `memBernstein_zero`.
- **The functional.** `L(R f) := f(x₀)`. It is well defined and bounded: `|f(x₀)| ≤ sup_ℂ |f| e^{-τ|Im|} ≤ C ‖R f‖_∞` by `IsSamplingConst.norm_mul_exp_le` (with `B = ‖Rf‖_∞`). So `R f = R g ⇒ f(x₀) = g(x₀)`, and `‖L‖ ≤ C`. Lean construction: define `L` on `V` through `LinearMap` on the domain submodule of decaying functions, factored through `R`. Or prove the general lemma *"if `|φ x| ≤ C ‖T x‖` for linear `T : X → E`, `φ : X → ℂ`, then there is `ψ : E →L[ℂ] ℂ` with `‖ψ‖ ≤ C` and `φ = ψ ∘ T`"*: apply Hahn–Banach on `LinearMap.range T`, with `φ` descended via `LinearMap.quotKerEquivRange` or by choice of preimages (linearity from the bound, since `T x = 0 ⇒ φ x = 0`).
- **Hahn–Banach** (`exists_extension_norm_eq`) gives `ψ : E →L[ℂ] ℂ`, `‖ψ‖ ≤ C`, `ψ = L` on `V`.
- **Coefficients.** `a(λ) := ψ(e_λ)`, where `e_λ = lp.single ∞ λ 1`.
  - (i) For finite `F`, `v := ∑_{λ∈F} conj(sgn a(λ)) e_λ` has `‖v‖_∞ ≤ 1`, so `∑_F |a(λ)| = ψ(v) ≤ C`.
  - (ii) Let `f` be decaying and `ε > 0`. The set `F_ε := {λ ∈ Λ : |(R f)_λ| ≥ ε}` is finite, being bounded (decay) and separated (`IsESep.finite_inter_ball`). The truncation `v_F := ∑_{λ∈F} (Rf)_λ e_λ` satisfies `‖Rf − v_F‖_∞ ≤ ε` for every finite `F ⊇ F_ε`. So `|f(x₀) − ∑_F a(λ)(Rf)_λ| = |ψ(Rf − v_F)| ≤ C ε`. Hence the finite sums converge to `f(x₀)` along `Finset` filters, which is `HasSum`. ∎

```lean
theorem IsSamplingConst.exists_representation (hτ : 0 < τ) {Λ : Set ℂ} {s : ℝ} (hs : 0 < s)
    (hsep : IsESep Λ s) {C : ℝ≥0} (hC : IsSamplingConst τ Λ C) (x₀ : ℝ) :
    ∃ a : Λ → ℂ, (∀ F : Finset Λ, ∑ w ∈ F, ‖a w‖ ≤ C) ∧
      ∀ f, MemBernstein τ f → IsDecaying τ f →
        HasSum (fun w : Λ ↦ a w * (f w * Real.exp (-τ * |(w : ℂ).im|))) (f x₀)
```

(The weight `Real.exp (-τ * |w.im|)` is a real number cast to `ℂ`. The implementer may prefer `(f w) * ((Real.exp _ : ℝ) : ℂ)`.)

## 3. The sampling constant passes to weak limits (Beurling Ch. IV, Theorem 1 via Lemma 2)

> **Implemented by a shorter route (referee rv5).** For decaying `f` the sampling bound passes to the limit set directly, by W2 and the Lipschitz bound (`isDecayingSamplingConst_ulimSet`). Hahn–Banach is then applied once, on the limit set (`exists_coeff_of_submodule`), and Step 3 below finishes. Steps 1–2 (partners, limit coefficients) are correct but not used.

**Theorem 3.1.** Let `τ > 0`, `C ≥ 0`, `s > 0`, `Λ : ι → Set ℂ` with `IsESep (Λ i) s` and `IsSamplingConst τ (Λ i) C` for all `i`, and `𝒰` an ultrafilter on `ι`. Then `IsSamplingConst τ (ulimSet 𝒰 Λ) C`.

Only the following consequence is used, and it may be stated instead: *if `g ∈ 𝓑_τ` vanishes on `ulimSet 𝒰 Λ` then `g = 0`.*

*Proof.* Write `Λ* = ulimSet 𝒰 Λ` and `e(z) = e^{-τ|Im z|}`. Fix `x₀ ∈ ℝ`. By Lemma 2.1, for each `i` there are coefficients `a_i` on `Λ i`, with `∑|a_i| ≤ C`, representing evaluation at `x₀` on decaying functions.

**Step 1 (limit coefficients).** For `z ∈ Λ*` let `b_i(z) := a_i(p_i(z))` if `z` has a partner `p_i(z) ∈ Λ i` within `s/2` (unique, M16 Lemma 2.4), and `0` otherwise. `|b_i(z)| ≤ C`, so `b(z) := lim_𝒰 b_i(z)` exists (compact disc). For finite `F ⊆ Λ*`, `∑_F |b| ≤ C`: for `𝒰`-many `i`, all `z ∈ F` have distinct partners, so `∑_F |b_i| ≤ C`; then pass to the limit.

**Step 2 (representation on `Λ*` for decaying `f`).** Let `f ∈ 𝓑_τ` be decaying, `ε > 0`. Choose `R` with `|f(z)| e(z) ≤ ε` for `‖z‖ ≥ R − 1`. The set `F := Λ* ∩ closedBall 0 R` is finite. For `𝒰`-many `i`:
- (a) every `z ∈ F` has a partner `p_i(z)` with `‖p_i(z) − z‖ < η` (`η ≤ min(s/2, 1)` to be chosen);
- (b) every `λ ∈ Λ i` with `‖λ‖ ≤ R − 1` lies within `η` of some `z ∈ Λ*` (W2). That `z` has `‖z‖ < R`, so `z ∈ F` and `λ = p_i(z)`.

Hence

  `f(x₀) = ∑_{z∈F} b_i(z) f(p_i(z)) e(p_i(z)) + (∑ over λ ∈ Λ i that are not partners of points of F)`,

and every term of the second sum has `‖λ‖ > R − 1`. So the second sum is `≤ C ε`. Let `i → 𝒰`: `f(p_i(z)) e(p_i(z)) → f(z) e(z)` (continuity) and `b_i(z) → b(z)`. Since `F` is finite,

  `|f(x₀) − ∑_{z∈F} b(z) f(z) e(z)| ≤ C ε`.

Every finite `F' ⊇ F` adds terms with `|f e| ≤ ε` and total `|b|`-mass `≤ C`, so `|f(x₀) − ∑_{F'} b f e| ≤ 2Cε`. Hence `HasSum (b · f e) f(x₀)` over `Λ*`.

**Step 3 (all of `𝓑_τ`).** Let `f ∈ 𝓑_τ`, `|f| ≤ M` on `ℝ`, and `f_j` the approximants of Lemma 1.1. By Step 2, `f_j(x₀) = ∑_{z∈Λ*} b(z) f_j(z) e(z)`. As `j → ∞`:
- `f_j(x₀) → f(x₀)`;
- the series converges to `∑ b(z) f(z) e(z)` by dominated convergence for series (`tendsto_tsum_of_dominated_convergence`, domination `|b(z)| M`, summable).

Hence `f(x₀) = ∑_{z ∈ Λ*} b(z) f(z) e(z)` and `|f(x₀)| ≤ C · sup_{Λ*} |f| e`. This holds for every real `x₀`, and `sup_ℂ |f| e = sup_ℝ |f|` (`MemBernstein.iSup_eq`), so `IsSamplingConst τ Λ* C`. ∎

Note the order of limits: `i → 𝒰` first, with `j` fixed, then `j → ∞` *with fixed coefficients `b`*. This order is why the representation (a linear object) is needed. A direct attempt with suprema fails, because `f_j` and `f` differ on `Λ*` at distance `≈ j`. Record this in the NOTEBOOK.

```lean
theorem isSamplingConst_ulimSet (hτ : 0 < τ) {s : ℝ} (hs : 0 < s) {C : ℝ≥0}
    (hsep : ∀ i, IsESep (Λ i) s) (hS : ∀ i, IsSamplingConst τ (Λ i) C) :
    IsSamplingConst τ (ulimSet 𝒰 Λ) C
theorem IsSamplingConst.eq_zero_of_eq_zero_on (hS : IsSamplingConst τ Λ C) {g : ℂ → ℂ}
    (hg : MemBernstein τ g) (h0 : ∀ w ∈ Λ, g w = 0) : ∀ z, g z = 0
```

## 4. The stability theorem (Beurling Ch. IV, Theorem 4)

**Theorem 4.1.** `BeurlingStability`: if `τ > 0`, `Λ` is separated and `IsSampling τ Λ`, then `IsSampling (τ + δ) Λ` for some `δ > 0`.

*Proof.* Let `C` be a sampling constant (`C > 0`, since `Λ ≠ ∅`: a sampling set is nonempty because `f = 1` is in `𝓑_τ`), and `s > 0` a Euclidean separation constant (M16 §1). Suppose the theorem fails. Then for every `m ∈ ℕ`, `Λ` is not sampling for `𝓑_{τ + 1/(m+1)}` with constant `m + 1`. By M16 Lemma 3.3 there are `f_m ∈ 𝓑_{τ_m}` (`τ_m = τ + 1/(m+1)`) and `x_m ∈ ℝ` with `sup_ℝ |f_m| ≤ 1`, `|f_m(x_m)| ≥ 1/2` and `sup_Λ |f_m| e^{-τ_m|Im|} ≤ 2/(m+1)`.

Put `F_m(z) = f_m(z + x_m)` and `Λ_m = Λ − x_m`. Then `|F_m(0)| ≥ 1/2` and `sup_{Λ_m} |F_m| e^{-τ_m|Im|} ≤ 2/(m+1)`.

Take a free ultrafilter `𝒰 ≥ atTop` on `ℕ` (`Ultrafilter.exists_le`). Then `τ_m → τ` and `2/(m+1) → 0` along `𝒰`. M16 Lemma 3.2 gives `g ∈ 𝓑_τ` with `|g(0)| ≥ 1/2` and `g = 0` on `Λ* = ulimSet 𝒰 Λ_m`.

Each `Λ_m` is `s`-separated and sampling for `𝓑_τ` with constant `C` (translation invariance, M16 §3). By Theorem 3.1, `Λ*` is sampling for `𝓑_τ`, so `g ≡ 0`. This contradicts `|g(0)| ≥ 1/2`. ∎

```lean
theorem beurling_stability : BeurlingStability
```

## 5. Removing a point

> **Correction (referee rv5).** `η = 1/(4τ)` below is wrong for `τ < 1`: the project's Lipschitz constant for `|f|e^{-τ|Im|}` is `e^{2τ}S`, not Bernstein's `τS`. Use the radius `η' = e^{-2τ}/4`. In addition, `T ∈ 𝓑_δ` follows from the explicit bound `|T(z)| ≤ (1 + 1/(δη')) e^{δ|Im z|}` (`norm_csinc_mul_sub_div_le`), not from type arithmetic. The implementation notes below record the final proof.

**Lemma 5.1.** Let `τ, δ > 0`, `IsSamplingConst (τ + δ) Λ C`, `w₁ ∈ ℂ`. Then `Λ \ {w₁}` is sampling for `𝓑_τ`.

*Proof.* Let `f ∈ 𝓑_τ`, `S := sup_ℝ |f| > 0`. Choose `x₀ ∈ ℝ` with `|f(x₀)| ≥ S/2`, and put `η := 1/(4τ)`. By the Lipschitz bound (`MemBernstein.abs_sub_le` on `ℝ`, constant `e^{2τ} S`; or `MemBernstein.norm_deriv_le`), `|f(x)| ≥ S/4` for `|x − x₀| ≤ η e^{-2τ}`. One of `x₀ ± η e^{-2τ}`, call it `x₁`, has `|x₁ − Re w₁| ≥ η e^{-2τ} =: η'`, hence `|x₁ − w₁| ≥ η'`. Put

  `T(z) = csinc(δ (z − x₁)) · (z − w₁)/(x₁ − w₁)`.

Then:
- `T ∈ 𝓑_δ`: the type of `csinc(δ·)` is `δ`; multiplying by a linear polynomial keeps the type (`IsExpTypeLE.mul` with type `0` for the polynomial, via `IsExpTypeLE.of_bound` / an `ε`-argument);
- on `ℝ`, `|T(x)| ≤ |csinc(δ(x−x₁))| (|x − x₁| + |x₁ − w₁|)/|x₁ − w₁| ≤ 1/(δη') + 1`, using `|csinc(w)|·|w| = |sin w| ≤ 1` for real `w`;
- `T(x₁) = 1` and `T(w₁) = 0`.

So `h := f T ∈ 𝓑_{τ+δ}`, `h(x₁) = f(x₁)`, and `h(w₁) = 0`. By sampling for `𝓑_{τ+δ}`,

  `S/4 ≤ |h(x₁)| ≤ C sup_{λ∈Λ} |h(λ)| e^{-(τ+δ)|Im λ|} = C sup_{λ∈Λ∖{w₁}} |f(λ)| e^{-τ|Im λ|} · |T(λ)| e^{-δ|Im λ|}`,

and `|T(λ)| e^{-δ|Im λ|} ≤ sup_ℝ |T|` (`MemBernstein.norm_mul_exp_le`). Hence `IsSamplingConst τ (Λ∖{w₁}) (4 C (1 + 1/(δη')))`. ∎

```lean
theorem IsSamplingConst.diff_singleton (hτ : 0 < τ) (hδ : 0 < δ) {C : ℝ≥0}
    (h : IsSamplingConst (τ + δ) Λ C) (w₁ : ℂ) : IsSampling τ (Λ \ {w₁})
/-- With `beurling_stability`: removing one point from a separated sampling set keeps it sampling. -/
theorem IsSampling.diff_singleton (hτ : 0 < τ) (hsep : IsSeparated Λ) (h : IsSampling τ Λ)
    (w₁ : ℂ) : IsSampling τ (Λ \ {w₁})
```

## 6. Unconditional Theorem 2, necessity

Rename the conditional theorem in `Sampling/Density.lean`:
- `theorem2_necessity (hB : BeurlingStability) …` becomes **`theorem2_necessity_of_beurlingStability`** (statement otherwise unchanged; it records the paper's route).

Add in `Stability.lean`:

```lean
/-- **Theorem 2, necessity** (§6), as printed: `D⁻(Λ') > τ/π`. -/
theorem theorem2_necessity {τ : ℝ} (hτ : 0 < τ) (Λ : Set ℂ) (h : IsSampling τ Λ) :
    ∃ Λ' ⊆ Λ, IsSeparated Λ' ∧ ENNReal.ofReal (τ / Real.pi) < lowerDensity Λ' :=
  theorem2_necessity_of_beurlingStability beurling_stability hτ Λ h
```

`comparator/statements.lean` changes accordingly (see `blueprint/PHASE2.md` §4).

## 7. Implementation notes

### Implementation notes (§§1–2, Representation.lean)

Branch `impl/impl-m17a`. File `OrtegaCerdaSeip/Beurling/Representation.lean`, imports `Bernstein/Sinc`, `Interpolation/Basic`, `Sampling/Lemma5` (no M16 import). No `sorry`; the main declarations depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Declarations** (namespace `OCS`, `{f : ℂ → ℂ} {τ : ℝ}`):

```lean
def IsDecaying (τ : ℝ) (f : ℂ → ℂ) : Prop :=
  Tendsto (fun z ↦ ‖f z‖ * Real.exp (-τ * |z.im|)) (cocompact ℂ) (𝓝 0)
theorem IsDecaying.exists_norm_mul_exp_le (h : IsDecaying τ f) {ε : ℝ} (hε : 0 < ε) :
    ∃ R, ∀ z : ℂ, R < ‖z‖ → ‖f z‖ * Real.exp (-τ * |z.im|) ≤ ε
def decayApprox (τ : ℝ) (f : ℂ → ℂ) (j : ℕ) (z : ℂ) : ℂ :=
  f ((1 - 1 / ((j : ℝ) + 1) : ℝ) * z) * csinc ((τ / (2 * ((j : ℝ) + 1)) : ℝ) * z) ^ 2
theorem differentiable_decayApprox (hf : Differentiable ℂ f) (j : ℕ) :
    Differentiable ℂ (decayApprox τ f j)
theorem norm_csinc_mul_norm_le (w : ℂ) : ‖csinc w‖ * ‖w‖ ≤ Real.exp |w.im|
theorem norm_decayApprox_le (hτ : 0 ≤ τ) (hf : MemBernstein τ f) {M : ℝ}
    (hM : ∀ x : ℝ, ‖f x‖ ≤ M) (j : ℕ) (z : ℂ) :
    ‖decayApprox τ f j z‖ ≤ M * Real.exp (τ * |z.im|)
theorem norm_decayApprox_mul_exp_le (hτ : 0 ≤ τ) (hf : MemBernstein τ f) {M : ℝ}
    (hM : ∀ x : ℝ, ‖f x‖ ≤ M) (j : ℕ) (z : ℂ) :
    ‖decayApprox τ f j z‖ * Real.exp (-τ * |z.im|) ≤ M
theorem memBernstein_decayApprox (hτ : 0 ≤ τ) (hf : MemBernstein τ f) (j : ℕ) :
    MemBernstein τ (decayApprox τ f j)
theorem isDecaying_decayApprox (hτ : 0 < τ) (hf : MemBernstein τ f) (j : ℕ) :
    IsDecaying τ (decayApprox τ f j)
theorem tendsto_decayApprox (hf : MemBernstein τ f) (z : ℂ) :
    Tendsto (fun j ↦ decayApprox τ f j z) atTop (𝓝 (f z))
theorem exists_clm_comp_eq_of_norm_le {𝕜 X E : Type*} [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] (T : X →ₗ[𝕜] E) (φ : X →ₗ[𝕜] 𝕜) {C : ℝ}
    (hC : 0 ≤ C) (h : ∀ x, ‖φ x‖ ≤ C * ‖T x‖) :
    ∃ ψ : E →L[𝕜] 𝕜, ‖ψ‖ ≤ C ∧ ∀ x, ψ (T x) = φ x
def bernsteinSubmodule (τ : ℝ) : Submodule ℂ (ℂ → ℂ)   -- carrier {f | MemBernstein τ f}
theorem norm_mul_ofReal_exp (z : ℂ) (t : ℝ) : ‖z * (Real.exp t : ℂ)‖ = ‖z‖ * Real.exp t
theorem IsSamplingConst.exists_coeff (hτ : 0 ≤ τ) {Λ : Set ℂ} {C : ℝ≥0}
    (hC : IsSamplingConst τ Λ C) (x₀ : ℝ) :
    ∃ a : Λ → ℂ, (∀ F : Finset Λ, ∑ w ∈ F, ‖a w‖ ≤ C) ∧
      ∀ f, MemBernstein τ f → ∀ (F : Finset Λ) {ε : ℝ}, 0 ≤ ε →
        (∀ w : Λ, w ∉ F → ‖f w‖ * Real.exp (-τ * |(w : ℂ).im|) ≤ ε) →
        ‖f x₀ - ∑ w ∈ F, a w * (f w * Real.exp (-τ * |(w : ℂ).im|))‖ ≤ C * ε
theorem IsSamplingConst.exists_representation (hτ : 0 ≤ τ) {Λ : Set ℂ}
    (hfin : ∀ R : ℝ, (Λ ∩ closedBall 0 R).Finite) {C : ℝ≥0} (hC : IsSamplingConst τ Λ C)
    (x₀ : ℝ) :
    ∃ a : Λ → ℂ, (∀ F : Finset Λ, ∑ w ∈ F, ‖a w‖ ≤ C) ∧
      (∀ f, MemBernstein τ f → ∀ (F : Finset Λ) {ε : ℝ}, 0 ≤ ε →
        (∀ w : Λ, w ∉ F → ‖f w‖ * Real.exp (-τ * |(w : ℂ).im|) ≤ ε) →
        ‖f x₀ - ∑ w ∈ F, a w * (f w * Real.exp (-τ * |(w : ℂ).im|))‖ ≤ C * ε) ∧
      ∀ f, MemBernstein τ f → IsDecaying τ f →
        HasSum (fun w : Λ ↦ a w * (f w * Real.exp (-τ * |(w : ℂ).im|))) (f x₀)
```

Private: `samplingOp hτ Λ : bernsteinSubmodule τ →ₗ[ℂ] lp (fun _ : Λ ↦ ℂ) ∞` (the operator `R`) and its `rfl` lemma.

**Deviations from §§1–2.**
1. **Local finiteness instead of separation.** `exists_representation` takes `hfin : ∀ R, (Λ ∩ closedBall 0 R).Finite` instead of `hs : 0 < s` and `hsep : IsESep Λ s` (`IsESep` is defined in M16, which this file does not import). From M16: `fun R ↦ hsep.finite_inter_ball hs 0 R`.
2. **`0 ≤ τ`** everywhere except `isDecaying_decayApprox`, which needs `0 < τ` (for `τ = 0` the `csinc` factor is `1`).
3. **Hahn–Banach on all of `𝓑_τ`.** The domain of the functional is `bernsteinSubmodule τ` (all of `𝓑_τ`), not the decaying functions. The bound `|f(x₀)| ≤ C ‖R f‖_∞` holds on all of `𝓑_τ`, so this costs nothing, and no closure lemmas for `IsDecaying` are needed. The gain: the **truncation estimate** `|f(x₀) − ∑_{λ∈F} a(λ)(Rf)_λ| = |ψ(Rf − v_F)| ≤ C ε` holds for every `f ∈ 𝓑_τ`. It is a separate theorem without `hfin` (`IsSamplingConst.exists_coeff`) and the second conjunct of `exists_representation`. `HasSum` for decaying `f` follows from it: `F_η` is the finite set `Λ ∩ closedBall 0 R`, with `R` from `IsDecaying.exists_norm_mul_exp_le`.
4. **Lemma 1.1 (1)–(2) via Phragmén–Lindelöf, not type arithmetic.** `norm_decayApprox_le` combines `MemBernstein.norm_le` at the point `(1 − 1/(j+1)) z` with `norm_csinc_le_exp_abs_im`. Then `memBernstein_of_norm_le` gives `f_j ∈ 𝓑_τ`, and `MemBernstein.norm_mul_exp_le` the weighted bound. Lemma 1.1 (3) uses `norm_csinc_mul_norm_le` (`|csinc w| |w| ≤ e^{|Im w|}`): `|f_j(z)| e^{-τ|Im z|} ≤ M (2(j+1)/τ)² / |z|²`.
5. **The weight** is `((Real.exp (-τ * |(w : ℂ).im|) : ℝ) : ℂ)`, as in the blueprint. Caution: `simp` rewrites `↑(Real.exp t)` to `cexp ↑t` (`Complex.ofReal_exp`). To take norms use `norm_mul_ofReal_exp` (or `norm_mul`, `Complex.norm_real`, `Real.norm_of_nonneg`) rather than a bare `simp`.
6. Mathlib API: `exists_extension_norm_eq` (on `LinearMap.range T`, with `φ` descended through `(ker T).liftQ` and `T.quotKerEquivRange.symm`), `LinearMap.mkContinuous_norm_le`, `lp.single`, `lp.single_smul`, `lp.coeFn_sum`, `lp.norm_le_of_forall_le`, `lp.norm_apply_le_norm`, `memℓp_infty`. `HasSum` now carries a `SummationFilter`: `rw [HasSum, SummationFilter.unconditional_filter, Metric.tendsto_atTop]`. Coefficients `a w = ψ (lp.single ∞ w 1)`. For (i) the test vector is `∑_{w∈F} lp.single ∞ w (‖a w‖ / a w)`.

**Notes for §3** (`isSamplingConst_ulimSet`).
- Step 1: `ha : ∀ F, ∑ w ∈ F, ‖a w‖ ≤ C` gives `Summable (fun w ↦ ‖a w‖)` by `summable_of_sum_le (fun _ ↦ norm_nonneg _) ha`, and `∑' w, ‖a w‖ ≤ C` by `Real.tsum_le_of_sum_le (fun _ ↦ norm_nonneg _) ha`. The same two lemmas serve for the limit coefficients `b`.
- Step 2: use the **truncation estimate** (second conjunct) directly, with `F` the `Finset (Λ i)` of partners of the points of `Λ* ∩ closedBall 0 R` (a `Finset.image` of the partner map, which is injective) and `ε` the bound of `|f| e^{-τ|Im|}` for `‖λ‖ > R − 1` (`IsDecaying.exists_norm_mul_exp_le`). This avoids tails of `tsum`s over `Λ i`. Reindex the finite sum with `Finset.sum_image`.
- Step 3: for `f ∈ 𝓑_τ` with `|f| ≤ M` on `ℝ`, the approximants satisfy `memBernstein_decayApprox hτ.le hf j`, `isDecaying_decayApprox hτ hf j`, the uniform domination `norm_decayApprox_mul_exp_le hτ.le hf hM j z` (bound `M` for all `j`, `z`), and `tendsto_decayApprox hf z` (at `z ∈ Λ*` and at `z = x₀`). The dominating function for `tendsto_tsum_of_dominated_convergence` is `fun z ↦ ‖b z‖ * M`.
- The representation is stated for `x₀ : ℝ`; `f x₀` means `f (x₀ : ℂ)`.

### Implementation notes (§§3–6, Stability.lean)

Branch `impl/impl-m17b`. File `OrtegaCerdaSeip/Beurling/Stability.lean`, imports `Beurling/Representation`, `Beurling/WeakLimits`, `Sampling/Density`. Added to `OrtegaCerdaSeip.lean` after `Beurling.WeakLimits`; `blueprint/IMPORTS.md` regenerated. No `sorry`; `#print axioms` of `beurling_stability`, `theorem2_necessity`, `isSamplingConst_ulimSet`, `IsSampling.diff_singleton`, `IsSamplingConst.eq_zero_of_eq_zero_on` gives only `propext`, `Classical.choice`, `Quot.sound`.

**§3 follows the referee's route (rv5, finding F2), not Steps 1–2 of the body.** No partners, no limit coefficients `b_i → b`, no per-`i` Hahn–Banach:
- (A) for *decaying* `f ∈ 𝓑_τ` the sampling inequality passes to `ulimSet` by suprema: off a disc of radius `R`, `|f|e ≤ ε`; by W2 every point of `Λ i` in the disc is close to the limit set, so `|f|e ≤ B + ε` on `Λ i` (`MemBernstein.abs_sub_le`). No separation is used.
- (B) Hahn–Banach once, on the limit set, over the submodule of decaying functions (generalized `exists_coeff_of_submodule`, see below). `Λ*` is locally finite by `isESep_ulimSet` and `IsESep.finite_inter_ball`.
- (C) is the body's Step 3: `decayApprox` and `tendsto_tsum_of_dominated_convergence` with the coefficients fixed.

The NOTEBOOK entry should read: *the decaying sampling inequality passes to weak limits by suprema; Hahn–Banach is used once, on the limit set, to pass from decaying functions to all of `𝓑_τ`; the `j → ∞` limit needs the linear representation (with suprema, `f_j` and `f` differ on `Λ*` far away).*

**Change to `Representation.lean`** (no declaration removed; all previous signatures unchanged):
- the private `samplingOp` now takes a submodule `D` and `hD : ∀ f ∈ D, MemBernstein τ f`;
- new `exists_coeff_of_submodule` (the former body of `IsSamplingConst.exists_coeff`, for any `D`); `IsSamplingConst.exists_coeff` is now its case `D = bernsteinSubmodule τ`;
- new `hasSum_of_truncation` (the `HasSum` step formerly inside `exists_representation`, now shared).

```lean
theorem exists_coeff_of_submodule (hτ : 0 ≤ τ) {Λ : Set ℂ} {C : ℝ≥0}
    (D : Submodule ℂ (ℂ → ℂ)) (hD : ∀ f ∈ D, MemBernstein τ f) (x₀ : ℝ)
    (hC : ∀ f ∈ D, ∀ B : ℝ, 0 ≤ B → (∀ w ∈ Λ, ‖f w‖ * Real.exp (-τ * |w.im|) ≤ B) →
      ‖f x₀‖ ≤ C * B) :
    ∃ a : Λ → ℂ, (∀ F : Finset Λ, ∑ w ∈ F, ‖a w‖ ≤ C) ∧
      ∀ f ∈ D, ∀ (F : Finset Λ) {ε : ℝ}, 0 ≤ ε →
        (∀ w : Λ, w ∉ F → ‖f w‖ * Real.exp (-τ * |(w : ℂ).im|) ≤ ε) →
        ‖f x₀ - ∑ w ∈ F, a w * (f w * Real.exp (-τ * |(w : ℂ).im|))‖ ≤ C * ε
theorem hasSum_of_truncation {Λ : Set ℂ} (hfin : ∀ R : ℝ, (Λ ∩ closedBall 0 R).Finite)
    {C : ℝ≥0} {a : Λ → ℂ} {x₀ : ℝ} (hdec : IsDecaying τ f)
    (hest : ∀ (F : Finset Λ) {ε : ℝ}, 0 ≤ ε →
      (∀ w : Λ, w ∉ F → ‖f w‖ * Real.exp (-τ * |(w : ℂ).im|) ≤ ε) →
      ‖f x₀ - ∑ w ∈ F, a w * (f w * Real.exp (-τ * |(w : ℂ).im|))‖ ≤ C * ε) :
    HasSum (fun w : Λ ↦ a w * (f w * Real.exp (-τ * |(w : ℂ).im|))) (f x₀)
```

**Declarations of `Stability.lean`** (namespace `OCS`). Variables: §3 general part `{τ : ℝ} {Λ : Set ℂ} {C : ℝ≥0}`; §3 limits `{ι : Type*} {𝒰 : Ultrafilter ι} {Λ : ι → Set ℂ} {τ : ℝ}`; §5 `{τ δ : ℝ} {Λ : Set ℂ}`.

```lean
theorem IsSamplingConst.eq_zero_of_eq_zero_on (hS : IsSamplingConst τ Λ C) {g : ℂ → ℂ}
    (hg : MemBernstein τ g) (h0 : ∀ w ∈ Λ, g w = 0) : ∀ z, g z = 0
theorem isSamplingConst_of_norm_le (hτ : 0 ≤ τ)
    (h : ∀ f, MemBernstein τ f → ∀ B : ℝ, 0 ≤ B →
      (∀ w ∈ Λ, ‖f w‖ * Real.exp (-τ * |w.im|) ≤ B) → ∀ x : ℝ, ‖f x‖ ≤ C * B) :
    IsSamplingConst τ Λ C
def IsDecayingSamplingConst (τ : ℝ) (Λ : Set ℂ) (C : ℝ≥0) : Prop :=
  ∀ f : ℂ → ℂ, MemBernstein τ f → IsDecaying τ f → ∀ B : ℝ, 0 ≤ B →
    (∀ w ∈ Λ, ‖f w‖ * Real.exp (-τ * |w.im|) ≤ B) → ∀ x : ℝ, ‖f x‖ ≤ C * B
theorem IsSamplingConst.isDecayingSamplingConst (h : IsSamplingConst τ Λ C) :
    IsDecayingSamplingConst τ Λ C
def decayingSubmodule (τ : ℝ) : Submodule ℂ (ℂ → ℂ)   -- carrier {f | MemBernstein τ f ∧ IsDecaying τ f}
theorem IsDecayingSamplingConst.exists_representation (hτ : 0 ≤ τ)
    (hfin : ∀ R : ℝ, (Λ ∩ closedBall 0 R).Finite) (hC : IsDecayingSamplingConst τ Λ C)
    (x₀ : ℝ) :
    ∃ a : Λ → ℂ, (∀ F : Finset Λ, ∑ w ∈ F, ‖a w‖ ≤ C) ∧
      ∀ f, MemBernstein τ f → IsDecaying τ f →
        HasSum (fun w : Λ ↦ a w * (f w * Real.exp (-τ * |(w : ℂ).im|))) (f x₀)
theorem IsDecayingSamplingConst.isSamplingConst (hτ : 0 < τ)
    (hfin : ∀ R : ℝ, (Λ ∩ closedBall 0 R).Finite) (hC : IsDecayingSamplingConst τ Λ C) :
    IsSamplingConst τ Λ C
theorem isDecayingSamplingConst_ulimSet (hτ : 0 ≤ τ) {C : ℝ≥0}
    (hS : ∀ i, IsSamplingConst τ (Λ i) C) : IsDecayingSamplingConst τ (ulimSet 𝒰 Λ) C
theorem isSamplingConst_ulimSet (hτ : 0 < τ) {s : ℝ} (hs : 0 < s) {C : ℝ≥0}
    (hsep : ∀ i, IsESep (Λ i) s) (hS : ∀ i, IsSamplingConst τ (Λ i) C) :
    IsSamplingConst τ (ulimSet 𝒰 Λ) C
theorem beurling_stability : BeurlingStability
theorem norm_csinc_mul_sub_div_le (hδ : 0 < δ) (x₁ : ℝ) {w₁ : ℂ} (hd : 0 < ‖(x₁ : ℂ) - w₁‖)
    (z : ℂ) :
    ‖csinc (δ * (z - x₁)) * ((z - w₁) / (x₁ - w₁))‖ ≤
      (1 / (δ * ‖(x₁ : ℂ) - w₁‖) + 1) * Real.exp (δ * |z.im|)
theorem IsSamplingConst.diff_singleton (hτ : 0 ≤ τ) (hδ : 0 < δ) {C : ℝ≥0}
    (h : IsSamplingConst (τ + δ) Λ C) (w₁ : ℂ) : IsSampling τ (Λ \ {w₁})
theorem IsSampling.diff_singleton (hτ : 0 < τ) (hsep : IsSeparated Λ) (h : IsSampling τ Λ)
    (w₁ : ℂ) : IsSampling τ (Λ \ {w₁})
theorem theorem2_necessity {τ : ℝ} (hτ : 0 < τ) (Λ : Set ℂ) (h : IsSampling τ Λ) :
    ∃ Λ' ⊆ Λ, IsSeparated Λ' ∧ ENNReal.ofReal (τ / Real.pi) < lowerDensity Λ'
```

**Deviations and notes.**
1. **§3 route:** see above (rv5 F2). `isSamplingConst_ulimSet` keeps the blueprint signature verbatim and is `(isDecayingSamplingConst_ulimSet hτ.le hS).isSamplingConst hτ (fun R ↦ (isESep_ulimSet hs hsep).finite_inter_ball hs 0 R)`. `isDecayingSamplingConst_ulimSet` needs neither separation nor `0 < τ`.
2. **`eq_zero_of_eq_zero_on`:** `0 ≤ τ` is not needed. The hypothesis was at first kept in the blueprint position as `_hτ` (the M16 convention for unused hypotheses); the lint pass of 2026-11-04 deleted it, so the calls are `hS.eq_zero_of_eq_zero_on hg h0`.
3. **`isSamplingConst_of_norm_le`** *(new)*: the real form of the sampling inequality implies `IsSamplingConst` (`MemBernstein.iSup_eq`; the sup over `Λ` is finite, so no `⊤` case). It is used for Step (C) and is available to M18 Lemma 1.1 (`isSamplingConst_of_unique`).
4. **§4:** as in the body, with the ultrafilter `Ultrafilter.of atTop` on `ℕ`, `τi m = τ + 1/(m+1)`, `T = τ + 1`, and witness constant `(m : ℝ≥0) + 1`. As rv5 F4 says, `IsSampling` is destructured through `isSampling_iff_exists_isSamplingConst.1`, and the remark "`C > 0`" is not used.
5. **§5, the error in the body (rv5 F1):**
   - `η = 1/(4τ)` is wrong with the project's Lipschitz constant `e^{2τ}S`; the proof uses `η = e^{-2τ}/4`;
   - the witness is taken in the normalised form `exists_witness_of_not_isSamplingConst` (`|f| ≤ 1` on `ℝ`, `|f(x₀)| ≥ 1/2`, `|f|e ≤ 2/C'` on `Λ ∖ {w₁}`), and the proof is by contradiction;
   - `x₁ := x₀` if `|x₀ − Re w₁| ≥ η/2`, else `x₁ := x₀ + η`. So `|x₁ − x₀| ≤ η` and `|x₁ − w₁| ≥ η/2`;
   - the constant is `C' = 16 (C + 1) (2/(δη) + 1)`.
6. **§5, `T ∈ 𝓑_δ` (rv5 F3):** no type arithmetic. The explicit bound `norm_csinc_mul_sub_div_le` (from `norm_csinc_mul_norm_le` and `norm_csinc_le_exp_abs_im`), then `memBernstein_of_norm_le`. The weighted bound `|T| e^{-δ|Im|} ≤ K` follows directly from the bound.
7. **`IsSamplingConst.diff_singleton` takes `0 ≤ τ`** (rv5 F4); `IsSampling.diff_singleton` keeps `0 < τ`, which stability needs.
8. `comparator/statements.lean` is not changed on this branch (PHASE2 §5, step 3): it still has the old conditional `theorem2_necessity (hB : BeurlingStability) …`.

**Notes for M18.**
- `IsSampling.diff_singleton hτ hsep h w₁ : IsSampling τ (Λ \ {w₁})` with `hτ : 0 < τ`, `hsep : IsSeparated Λ` (from `IsInterpolatingWithConst.isSeparated`). To get a constant, use `isSampling_iff_exists_isSamplingConst.1`.
- `IsSamplingConst.eq_zero_of_eq_zero_on hS hτ hg h0 : ∀ z, g z = 0`, with `h0 : ∀ w ∈ Λ, g w = 0`. For `Λ \ {w₁}`, `h0` is `fun w hw ↦ …` with `hw : w ∈ Λ ∧ w ∉ {w₁}` (`Set.mem_diff`).
- `isSamplingConst_of_norm_le` is the convenient way to prove `IsSamplingConst` in M18 Lemma 1.1. Its hypothesis: for every `f ∈ 𝓑_τ` and `B ≥ 0` with `|f|e ≤ B` on `Λ`, `|f(x)| ≤ C B` at real `x`.
