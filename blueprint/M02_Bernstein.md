# M02 — The Bernstein space `𝓑_τ`

**Lean files** (namespace `OCS`, all statements compiled, proofs `sorry` unless noted):
- `OrtegaCerdaSeip/Bernstein/Basic.lean` — exponential type, closure properties of `𝓑_τ` (no Phragmén–Lindelöf);
- `OrtegaCerdaSeip/Bernstein/PhragmenLindelof.lean` — `|f(z)| ≤ ‖f‖ e^{τ|Im z|}` and consequences (sup over `ℂ` = sup over `ℝ`, half-planes, translations, derivatives, completeness);
- `OrtegaCerdaSeip/Bernstein/Estimate.lean` — the Bernstein-type (Lipschitz) estimate of Lemma 5;
- `OrtegaCerdaSeip/Bernstein/Sinc.lean` — `csinc`, `S_{δ,a}`, finite products of sines;
- `OrtegaCerdaSeip/Bernstein/NormalFamily.lean` — Montel's theorem (copied from MR1340337, **proved**) and normal families in `𝓑_τ`.

**Paper:** p. 401 (definition of `𝓑_τ`, Phragmén–Lindelöf, completeness); p. 403 (`g e^{iτz}` bounded in `ℂ⁺_a`); p. 410 (normal-family argument); p. 413 (Bernstein-type inequality, proof of Lemma 5; real translations `T_x`); p. 414 (`sinc`, products of sines, Phragmén–Lindelöf).

**Depends on:**
- M00 (`Defs.lean`): `IsExpTypeLE`, `MemBernstein`, `sigmaDist` (and `IsSampling` for the shape of `MemBernstein.iSup_eq`).
- M01: nothing (the Cauchy estimate is Mathlib's).
- Mathlib:
  - Phragmén–Lindelöf: `PhragmenLindelof.right_half_plane_of_bounded_on_real` (`Analysis/Complex/PhragmenLindelof.lean`), with `Asymptotics.IsBigO.of_bound`, `Real.rpow_one`, `Differentiable.diffContOnCl`.
  - Cauchy estimate and mean value inequality: `Complex.norm_deriv_le_of_forall_mem_sphere_norm_le` (`Analysis/Complex/Liouville.lean`), `Convex.norm_image_sub_le_of_norm_deriv_le` (`Analysis/Calculus/MeanValue.lean`), `Complex.convex_halfSpace_im_ge` (`Analysis/Complex/Convex.lean`), `abs_norm_sub_norm_le`.
  - Exponentials and sines: `Complex.norm_exp`, `Complex.sin` (definition `(exp (-z * I) - exp (z * I)) * I / 2`), `Complex.sin_add_pi`, `Complex.sin_eq_zero_iff`, `Complex.ofReal_sin`, `Real.sinc`, `Real.abs_sinc_le_one`, `dslope`, `Complex.differentiableOn_dslope` (`Analysis/Complex/RemovableSingularity.lean`).
  - Compactness/periodicity: `IsCompact.exists_isMaxOn`, `IsCompact.exists_bound_of_continuousOn`, `Function.Periodic.exists_mem_Ico`, `Set.Icc_infinite`, `Set.Infinite.sdiff`, `Finset.prod_eq_zero_iff`.
  - Normal families: `Ultrafilter.exists_le`, `IsCompact.ultrafilter_le_nhds'`, `Metric.tendstoLocallyUniformlyOn_iff`, `finite_cover_balls_of_compact`, `TendstoLocallyUniformlyOn.differentiableOn` (`Analysis/Complex/LocallyUniformLimit.lean`), `TendstoLocallyUniformlyOn.tendsto_at`, `tendstoLocallyUniformlyOn_univ`, `ContinuousMap.tendsto_iff_tendstoLocallyUniformly` and the instance `IsCountablyGenerated (𝓤 C(α, β))` (`Topology/UniformSpace/CompactConvergence.lean`), `MapClusterPt.tendsto_subseq`.
  - Limits: `le_of_tendsto`, `ge_of_tendsto`.
- Model code (not imported): MR1949832, `OrtegaCerdaMultipliers/Theorem3.lean`, `OC.norm_le_mul_exp_abs_im_of_entire` (Phragmén–Lindelöf on `ℂ` by the rotations `w ↦ ±I w` and `right_half_plane_of_tendsto_zero_on_real`) and `OC.norm_sub_le_of_norm_le_mul_exp` (Cauchy estimate + mean value theorem). Their rotation bookkeeping can be reused.

**Used by:** M08 (all of §1.3–§1.8), M09 (completeness, half-planes, vertical shifts, translations), M10 (half-planes), M11 (Phragmén–Lindelöf), M14 (normal families, `csinc`), M05 (possibly `csinc`, for the kernel `sin εw/(πεw²)`).

---


> **Correction (2026-11-01, project lead).** The paper's distance is `σ(z, ζ) = |z − ζ|/(1 + |z − ζ̄|)` (checked on a 400-dpi render of p. 401; the bar over `ζ` is invisible at 110 dpi). `Defs.sigmaDist` now uses it. `σ`-separation is Euclidean separation plus pseudo-hyperbolic separation in each half-plane (`IsSeparated.isHypSeparated`, M06). Statements below that assumed `σ = |z−ζ|/(1+|z−ζ|)` have been adjusted.

## 0. The paper

**p. 401.** "…the Bernstein space `𝓑_τ (τ > 0)`, i.e., the set of all entire functions of exponential type at most `τ` whose restrictions to the real line belong to `L^∞(ℝ)`. … This condition is natural because the Phragmén–Lindelöf principle implies

`|f(z)| ≤ ‖f‖_{L^∞(ℝ)} e^{τ|Im z|}`

for all functions `f ∈ 𝓑_τ` and `z ∈ ℂ`. (This inequality also shows that `𝓑_τ` is complete with respect to the `L^∞(ℝ)`-norm.)"

**p. 403** (necessity of separation). "…there is a function `g ∈ 𝓑_τ` such that `g(λ'_k) = a_k`. The function `f = g e^{iτz}` is bounded in `ℂ⁺_a` and solves `f(λ'_k) = c_k`."

**p. 410.** "We will now solve the problem `f(λ'_k) = a_k` for all finite subsequences `Λ' ⊂ Λ` in such a way that the bounds on `f` are independent of the number of points from `Λ'`. Then by using a normal family argument, we will obtain a solution to the original interpolation problem for the infinite sequence `Λ`."

**p. 413, proof of Lemma 5.** "The lemma is a consequence of a basic Bernstein-type inequality for functions `f ∈ 𝓑_τ`:

`||f(z)| e^{−τ|Im z|} − |f(w)| e^{−τ|Im w|}| ≲ σ(z, w) ‖f‖,   for σ(z, w) < 1.`

Suppose that `Im z ≥ 0` and that `f(z) ≠ 0`. We claim that then

`|∇(|f(z)| e^{−τ|Im z|})| ≲ |∇f e^{iτz}| ≲ ‖f‖/(1 + |Im z|),`

from which the Bernstein inequality follows. The first inequality is trivial, while the second follows by an application of Cauchy's formula to the bounded analytic function `f(z) e^{iτz}` in the half-plane `ℂ⁺_{−1}`. We argue similarly if `Im z < 0`. ∎"

"Since for any `x ∈ ℝ` the operator `T_x : 𝓑_τ → 𝓑_τ` defined as `T_x f(z) = f(z − x)` is an isometry, …"

**p. 414.** "`G(z) = ∏_{λ_k ∈ S_r(t,R)} sin(π(z − λ_k)/(R − 2r))` … `|G(x)|` is an `(R − 2r)`-periodic function. … `f(z) = (G(z)/G(x*)) · sin δ(z − x*)/(δ(z − x*))` … By the Phragmén–Lindelöf principle, `|G(z)| ≤ |G(x*)| e^{(τ−δ)|Im z|}` for all `z`" (the rest of p. 414 is in M08 §0).

The paper proves none of these facts about `𝓑_τ`; they are standard. This module supplies them.

---

## 1. Detailed proofs

Notation: `‖f‖ = sup_ℝ |f|`; we never use it as a number, but carry an explicit bound `M` with `∀ x : ℝ, ‖f x‖ ≤ M` (hypothesis `hM`). `h_f(z) := |f(z)| e^{−τ|Im z|}`. Throughout, `0 ≤ τ` is a hypothesis wherever Phragmén–Lindelöf is used (all main theorems have `0 < τ`; for `τ < 0` only `f = 0` is in `𝓑_τ`, and the rotation argument below needs `τ + ε ≥ 0` anyway). Note `hM` forces `0 ≤ M` (take `x = 0`).

### 1.1 Exponential type (`Basic.lean`)

`IsExpTypeLE τ f` is `∀ ε > 0, ∃ C, ∀ z, |f(z)| ≤ C e^{(τ+ε)|z|}`.

1. **`IsExpTypeLE.exists_nonneg`.** Any such `C` satisfies `C ≥ |f(0)| ≥ 0` (put `z = 0`). So `C` can be assumed `≥ 0`; this is used in every closure property.
2. **`IsExpTypeLE.of_bound`.** If `|f(z)| ≤ C e^{τ|z|}` for all `z`, then `C ≥ 0` and `C e^{τ|z|} ≤ C e^{(τ+ε)|z|}`.
3. **`mono`** (`σ ≤ τ`): `C e^{(σ+ε)|z|} ≤ C e^{(τ+ε)|z|}`, `C ≥ 0`.
4. **`isExpTypeLE_const`**: `C = |c|`.
5. **`add`, `neg`, `sub`, `const_mul`**: constants `C₁ + C₂`, `C`, `C₁ + C₂`, `|c| C`.
6. **`mul`** (`σ + τ`): given `ε`, use `ε/2` for both factors: `|fg| ≤ C₁C₂ e^{(σ+τ+ε)|z|}`.
7. **`prod`**: induction on the finset (`Finset.induction_on`); the empty product is `1`, of type `0 = ∑ ∅`, by item 4; the step is item 6.
8. **`comp_sub`** (translation by `c ∈ ℂ`): `|f(z − c)| ≤ C e^{(τ+ε)|z − c|} ≤ C e^{|τ+ε| |c|} e^{(τ+ε)|z|}`. If `τ + ε ≥ 0` use `|z − c| ≤ |z| + |c|`; if `τ + ε < 0` use `|z − c| ≥ |z| − |c|` (multiplying by a negative number reverses it). Valid for every real `τ`.
9. **`comp_const_mul`** (`z ↦ a z`, type `|a| τ`): for `a = 0`, `f(0)` is constant (type `0 = |0|τ`). For `a ≠ 0` and `ε > 0`, use `ε/|a|` for `f`: `|f(az)| ≤ C e^{(τ + ε/|a|)|a||z|} = C e^{(|a|τ + ε)|z|}`.
10. **`isExpTypeLE_cexp_mul`**: `|e^{cz}| = e^{Re(cz)} ≤ e^{|c||z|}` (`Complex.norm_exp`, `Complex.re_le_norm`), `C = 1`.

### 1.2 Closure properties of `𝓑_τ` (`Basic.lean`)

`MemBernstein τ f` = entire ∧ `IsExpTypeLE τ f` ∧ bounded on `ℝ`.

1. **`exists_bound`** (proved, one line): replace `M` by `max M 0`.
2. **`mono`, `add`, `neg`, `sub`, `const_mul`, `mul`, `prod`**: the type part is §1.1; holomorphy is `Differentiable.add/mul/…`, `Differentiable.fun_finsetProd` (or induction); boundedness on `ℝ`: `M₁ + M₂`, `|c|M`, `M₁M₂`, `∏ Mᵢ` (with `Mᵢ ≥ 0` from item 1).
3. **`memBernstein_const`** (`0 ≤ τ`): §1.1 items 3–4.
4. **`comp_sub_ofReal`** (real translation `T_a f = f(· − a)`): type by §1.1.8; on `ℝ`, `f(x − a)` is a value of `f` at a real point. **`norm_comp_sub_ofReal_le`** (proved, one line) records `|f(x − a)| ≤ M`. So `T_a` is an isometry of `𝓑_τ` (p. 413).
5. **`comp_neg`**: §1.1.9 with `a = −1`; on `ℝ`, `f(−x)` is a value at a real point.
6. **`mul_cexp`** (`c ∈ ℝ`): `f e^{icz} ∈ 𝓑_{τ+|c|}`: §1.1.10 with `‖I c‖ = |c|` and §1.1.6; on `ℝ`, `|e^{icx}| = 1`.

### 1.3 Phragmén–Lindelöf (`PhragmenLindelof.lean`)

**Lemma 1.3.1 (`norm_le_mul_exp_im_of_im_nonneg`).** Let `f` be entire, `IsExpTypeLE τ f`, `0 ≤ τ`, `|f| ≤ M` on `ℝ`. Then `|f(z)| ≤ M e^{τ Im z}` for `Im z ≥ 0`.

*Proof.* Fix `ε > 0` and put `τ' := τ + ε`. Define the entire function

`g(w) := f(I w) · exp(−τ' w)`.

The map `w ↦ I w` sends the right half-plane `{Re w > 0}` onto the upper half-plane, since `Im(I w) = Re w`, and `|g(w)| = |f(I w)| e^{−τ' Re w}`. We apply `PhragmenLindelof.right_half_plane_of_bounded_on_real` to `g` with the constant `C := M`. Its hypotheses:
- `hd : DiffContOnCl ℂ g {w | 0 < w.re}`: `g` is entire (`Differentiable.diffContOnCl`).
- `him : ∀ y : ℝ, ‖g (y * I)‖ ≤ M`: `I (y I) = −y ∈ ℝ` and `Re(y I) = 0`, so `|g(yI)| = |f(−y)| ≤ M`.
- `hre : IsBoundedUnder (· ≤ ·) atTop (fun x : ℝ ↦ ‖g x‖)`: by `IsExpTypeLE` with `ε/2` there is `C₁ ≥ 0` with `|f(ix)| ≤ C₁ e^{(τ+ε/2)x}` for `x ≥ 0`, so `|g(x)| ≤ C₁ e^{(τ+ε/2)x − (τ+ε)x} = C₁ e^{−εx/2} ≤ C₁`.
- `hexp : ∃ c < 2, ∃ B, g =O[cobounded ℂ ⊓ 𝓟 {w | 0 < w.re}] fun w ↦ exp (B * ‖w‖ ^ c)`: take `c = 1`, `B = 2τ'`. With `C_ε` from `IsExpTypeLE` at `ε`: `|g(w)| ≤ C_ε e^{τ'|w|} e^{τ'|w|} = C_ε e^{2τ'‖w‖}` for **all** `w` (`|I w| = |w|`, `−τ' Re w ≤ τ'|w|`). So `Asymptotics.IsBigO.of_bound C_ε` (with `Filter.Eventually.of_forall`), and `‖w‖ ^ (1:ℝ) = ‖w‖` (`Real.rpow_one`).

The conclusion is `|g(w)| ≤ M` for `Re w ≥ 0`. For `Im z ≥ 0` put `w := −I z`: then `Re w = Im z ≥ 0` and `I w = z`, so `|f(z)| e^{−τ' Im z} ≤ M`, i.e. `|f(z)| ≤ M e^{(τ+ε) Im z}`. This holds for every `ε > 0`; the right side is continuous in `ε`, so `ε → 0⁺` gives `|f(z)| ≤ M e^{τ Im z}` (`le_of_tendsto` along `𝓝[>] 0`, or `le_of_forall_pos_le_add` after rewriting). ∎

*Remark.* `right_half_plane_of_bounded_on_real` needs `hre`, boundedness along the positive real axis of the `w`-plane, i.e. along the positive imaginary axis of the `z`-plane. With `ε = 0` this would need `|f(iy)| e^{−τy}` bounded, which is what we are proving; the `ε` is essential. No quadrant lemma is needed.

**Lemma 1.3.2 (`norm_le_mul_exp_abs_im`, Phragmén–Lindelöf, p. 401).** Same hypotheses; `|f(z)| ≤ M e^{τ|Im z|}` for all `z`.

*Proof.* For `Im z ≥ 0` this is 1.3.1. For `Im z < 0` apply 1.3.1 to `f₋(z) := f(−z)` at `−z`: `f₋` is entire, `IsExpTypeLE τ f₋` (§1.1.9), `|f₋(x)| = |f(−x)| ≤ M`, and `Im(−z) = |Im z|`. ∎

**`MemBernstein.norm_le`** is 1.3.2 (proved, term). **`norm_mul_exp_le`**: multiply by `e^{−τ|Im z|}`.

### 1.4 Consequences of Phragmén–Lindelöf (`PhragmenLindelof.lean`)

1. **`MemBernstein.iSup_eq`.** In `ℝ≥0∞`, `⨆_{z∈ℂ} ofReal(h_f(z)) = ⨆_{x∈ℝ} ofReal|f(x)|`.
   - `≥`: at `z = x ∈ ℝ`, `|Im z| = 0` and `h_f(x) = |f(x)|` (`le_iSup_of_le`).
   - `≤`: `S := ⨆_x ofReal|f(x)|` is finite (`f` bounded on `ℝ`), and `|f(x)| ≤ S.toReal` for all `x` (`ENNReal.ofReal_le_iff_le_toReal`). Then 1.3.2 with `M := S.toReal` gives `h_f(z) ≤ S.toReal`, i.e. `ofReal(h_f(z)) ≤ S` (`ENNReal.ofReal_toReal`).

   This is the form in which `IsSampling` is used (M08): the left side of the sampling inequality equals `ofReal ‖f‖`.
2. **`iSup_le`**: `ofReal(h_f(z)) ≤ ofReal M` by `norm_mul_exp_le`. **`iSup_ne_top`**: from `iSup_le` with the `M` of `exists_bound`.
3. **`memBernstein_of_norm_le`** (converse). If `f` is entire and `|f(z)| ≤ M e^{τ|Im z|}`, then `M ≥ |f(0)| ≥ 0`, `|Im z| ≤ |z|` gives `|f(z)| ≤ M e^{τ|z|}` (`τ ≥ 0`), hence `IsExpTypeLE τ f` (§1.1.2), and `|f(x)| ≤ M` on `ℝ`.
4. **Half-planes** (p. 403). `|e^{iτz}| = e^{Re(iτz)} = e^{−τ Im z}`.
   - `norm_mul_cexp_le_of_im_nonneg`: for `Im z ≥ 0`, `|f(z)e^{iτz}| = h_f(z) ≤ M`.
   - `norm_mul_cexp_le_of_im_nonpos`: for `Im z ≤ 0`, `|f(z)e^{−iτz}| = |f(z)| e^{τ Im z} = h_f(z) ≤ M`.
   - `norm_mul_cexp_le_of_le_im` (`a ≤ Im z`, any real `a`): if `Im z ≥ 0` the bound is `M ≤ M e^{2τ|a|}`; if `a ≤ Im z < 0`, `|f(z)|e^{−τ Im z} ≤ M e^{τ|Im z| − τ Im z} = M e^{−2τ Im z} ≤ M e^{2τ|a|}`.
   - `norm_mul_cexp_le_of_im_le` (`Im z ≤ a`): symmetric.

   This is "`f = g e^{iτz}` is bounded in `ℂ⁺_a`" (p. 403); M09/M10 use it to restrict `𝓑_τ` to `H^∞(ℂ_a^±)`.
5. **Complex translations.** `comp_sub`: type by §1.1.8, holomorphy by composition, boundedness on `ℝ` by **`norm_comp_sub_le`**: `|f(x − c)| ≤ M e^{τ|Im(x − c)|} = M e^{τ|Im c|}` (1.3.2). **`norm_comp_sub_I_mul_le`**: the case `c = I a`, `Im(I a) = a`: vertical shifts `f(· − ia)` have `|f(x − ia)| ≤ M e^{τ|a|}`.
6. **Derivatives.** `norm_deriv_le`: Cauchy on the unit circle around `z` (`Complex.norm_deriv_le_of_forall_mem_sphere_norm_le one_pos hf.1.diffContOnCl`); on that circle `|Im ζ| ≤ |Im z| + 1`, so `|f(ζ)| ≤ M e^{τ}e^{τ|Im z|}` (1.3.2), hence `|f'(z)| ≤ M e^{τ} e^{τ|Im z|}`. `memBernstein_deriv`: `deriv f` is entire (`hf.1.analyticAt z |>.deriv`, or `Differentiable.contDiff`); `IsExpTypeLE`: the same Cauchy estimate with `|f(ζ)| ≤ C_ε e^{(τ+ε)(|z|+1)}`; bounded on `ℝ` by `M e^{τ}` (or by `memBernstein_of_norm_le` applied to the bound just proved).
7. **Completeness (p. 401), `exists_tendsto_of_cauchy`.**
   - For `m, n ≥ N`, `F_m − F_n ∈ 𝓑_τ` with `|F_m − F_n| ≤ ε` on `ℝ`, so by 1.3.2 `|F_m(z) − F_n(z)| ≤ ε e^{τ|Im z|}` on `ℂ`.
   - Hence `(F_n(z))` is Cauchy for every `z`; let `f(z)` be its limit (`cauchySeq_tendsto_of_complete`). Passing to the limit in `m` (`le_of_tendsto`): `|F_n(z) − f(z)| ≤ ε e^{τ|Im z|}` for `n ≥ N`. This is the conclusion.
   - On a compact `K`, `e^{τ|Im z|}` is bounded, so `F_n → f` uniformly on `K`; hence `TendstoLocallyUniformly` and `f` is entire (`TendstoLocallyUniformlyOn.differentiableOn` with `U = univ`).
   - `|f(z)| ≤ |F_N(z)| + e^{τ|Im z|} ≤ (M_N + 1) e^{τ|Im z|}` (ε = 1), so `f ∈ 𝓑_τ` by item 3.

   M09 needs this to make `𝓑_τ` a Banach space (open mapping theorem, p. 403).

### 1.5 The Bernstein-type estimate (`Estimate.lean`)

Let `f ∈ 𝓑_τ`, `0 ≤ τ`, `|f| ≤ M` on `ℝ`, and `g(w) := f(w) e^{iτw}` (entire).

**Lemma 1.5.1 (`norm_deriv_mul_cexp_le`).** `|g'(z)| ≤ e^{2τ} M` for `Im z ≥ 0`.

*Proof.* For `ζ` on the circle `|ζ − z| = 1` we have `Im ζ ≥ −1`. Then `|g(ζ)| = |f(ζ)| e^{−τ Im ζ} ≤ M e^{τ|Im ζ| − τ Im ζ}`. If `Im ζ ≥ 0` the exponent is `0`, and `M ≤ e^{2τ} M` since `M ≥ 0`. If `−1 ≤ Im ζ < 0` the exponent is `−2τ Im ζ ≤ 2τ`. Cauchy with radius `1` (`Complex.norm_deriv_le_of_forall_mem_sphere_norm_le`) gives `|g'(z)| ≤ e^{2τ}M/1`. ∎

(Radius `1` is enough for the Euclidean Lipschitz form, Lemmas 1.5.2–1.5.3. The paper's sharper `|g'(ζ)| ≤ e^{2τ}M/(1 + Im ζ)` comes from the radius `1 + Im ζ`. It **is** needed for the `σ`-form, Lemma 1.5.4: the decay in `Im ζ` is what turns `|z − w|` into `σ(z, w)` far from `ℝ`.)

**Lemma 1.5.2 (`abs_sub_le_of_im_nonneg`).** For `Im z, Im w ≥ 0`: `|h_f(z) − h_f(w)| ≤ e^{2τ} M |z − w|`.

*Proof.* On `H := {Im ≥ 0}`, `h_f = |g|`, because `|e^{iτz}| = e^{−τ Im z}` and `|Im z| = Im z` there. `H` is convex (`Complex.convex_halfSpace_im_ge`). `Convex.norm_image_sub_le_of_norm_deriv_le` with 1.5.1 gives `|g(z) − g(w)| ≤ e^{2τ}M|z − w|`. Finally `||g(z)| − |g(w)|| ≤ |g(z) − g(w)|` (`abs_norm_sub_norm_le`). ∎

**Lemma 1.5.3 (`abs_sub_le`, Bernstein-type inequality, Lipschitz form).** `|h_f(z) − h_f(w)| ≤ e^{2τ} M |z − w|` for all `z, w ∈ ℂ`.

*Proof.* Three cases.
- **Both in `{Im ≥ 0}`:** 1.5.2.
- **Both in `{Im ≤ 0}`:** apply 1.5.2 to `f₋ = f(−·)` (§1.2.5; same `M`) at `−z, −w`. We have `h_{f₋}(−z) = h_f(z)` and `|(−z) − (−w)| = |z − w|`.
- **`Im z > 0 > Im w`** (or symmetrically): put `s := Im z/(Im z − Im w) ∈ (0, 1)` and `p := z + s(w − z)`. Then `Im p = 0`, so `p` lies in both closed half-planes, and `|z − p| + |p − w| = s|z − w| + (1 − s)|z − w| = |z − w|`. Hence

  `|h(z) − h(w)| ≤ |h(z) − h(p)| + |h(p) − h(w)| ≤ e^{2τ}M(|z − p| + |p − w|) = e^{2τ}M|z − w|`. ∎

**Lemma 1.5.4 (`abs_sub_le_sigmaDist`, the printed form).** `|h_f(z) − h_f(w)| ≤ 8e^{2τ} M σ(z, w)` for all `z, w`, with `σ(z, w) = |z − w|/(1 + |z − w̄|)`.

The proof below gives the constant `3e^{2τ}`; since `M ≥ 0`, this implies the stated `8e^{2τ}`. It uses only Mathlib tools (referee rv2, F1, route (b)).

*Proof.* Put `B := e^{2τ}M`, `t := |z − w|`, `g(w) := f(w)e^{iτw}`. Two facts are used throughout:
- `h_f(z), h_f(w) ∈ [0, M]` (`norm_mul_exp_le`), so `|h(z) − h(w)| ≤ M ≤ B`.
- `|g(ξ)| ≤ B` whenever `Im ξ ≥ −1` (§1.4.4, `norm_mul_cexp_le_of_le_im` with `a = −1`).

**Case 1: same closed upper half-plane**, `Im z, Im w ≥ 0`. Put `m := min(Im z, Im w) ≥ 0`.
1. *Sharper Cauchy estimate.* Let `Im ζ ≥ m`. Every `ξ` on the circle `|ξ − ζ| = 1 + Im ζ` has `Im ξ ≥ Im ζ − (1 + Im ζ) = −1`, so `|g(ξ)| ≤ B`. Cauchy with radius `1 + Im ζ > 0` (`Complex.norm_deriv_le_of_forall_mem_sphere_norm_le`) gives `|g'(ζ)| ≤ B/(1 + Im ζ) ≤ B/(1 + m)`.
2. *Mean value inequality.* `s := {ζ | m ≤ Im ζ}` is convex (`Complex.convex_halfSpace_im_ge`) and contains `z, w`. `Convex.norm_image_sub_le_of_norm_deriv_le` with step 1 gives `|g(z) − g(w)| ≤ B t/(1 + m)`.
3. On `{Im ≥ 0}` we have `h_f = |g|`, so `|h(z) − h(w)| ≤ |g(z) − g(w)| ≤ B t/(1 + m)` (`abs_norm_sub_norm_le`).
4. *Geometry.* `|z − w̄| ≤ |z − w| + |w − w̄| = t + 2 Im w`, and symmetrically `|z − w̄| = |w − z̄| ≤ t + 2 Im z`. Hence `|z − w̄| ≤ t + 2m`.
5. *If `t ≤ 1 + m`:* `1 + |z − w̄| ≤ 1 + t + 2m ≤ 3(1 + m)`. So `σ(z, w) ≥ t/(3(1 + m))`, and step 3 gives `|h(z) − h(w)| ≤ 3Bσ(z, w)`.
6. *If `t > 1 + m`:* then `t > 1` and `2m < 2t − 2`, so `σ(z, w) ≥ t/(1 + t + 2m) > t/(3t − 1) > 1/3`. The trivial bound gives `|h(z) − h(w)| ≤ M ≤ 3Mσ(z, w) ≤ 3Bσ(z, w)`.

**Case 2: same closed lower half-plane.** Apply Case 1 to `f₋ := f(−·)` (§1.2.5, same `M`) at `−z, −w`. Here `h_{f₋}(−z) = h_f(z)`, and `σ(−z, −w) = σ(z, w)`, since `|−z − (−w)| = |z − w|` and `|−z − conj(−w)| = |w̄ − z| = |z − w̄|`.

**Case 3: opposite half-planes**, `Im z · Im w ≤ 0`. Then `(Im z + Im w)² ≤ (Im z − Im w)²`, so `|z − w̄| ≤ |z − w| = t` and `σ(z, w) ≥ t/(1 + t) ≥ min(1, t)/2`. Lemma 1.5.3 and the trivial bound give `|h(z) − h(w)| ≤ B min(1, t) ≤ 2Bσ(z, w)`. The `t ≥ 1` branch uses `M ≤ B`, valid since `M ≥ 0` and `τ ≥ 0`. No split at the real point is needed here (it is inside Lemma 1.5.3).

The three cases cover all `z, w`, with constant `3e^{2τ} ≤ 8e^{2τ}`. ∎

*Implementation.* The bound `|g'(ζ)| ≤ B/(1 + Im ζ)` of step 1 is a local `have` (or a private helper) inside the proof of `abs_sub_le_sigmaDist`, not a new scaffold statement.

*Remarks.*
- **Why the Euclidean bound is not enough.** The old route `min(1, t) ≤ 2t/(1 + t)` was written for the misread `σ = t/(1 + t)` and fails for the true `σ` far from `ℝ`. For `z = iy`, `w = iy + 1` we have `min(1, t) = 1`, but `σ(z, w) = 1/(1 + √(1 + 4y²)) → 0`.
- **Alternative (a), not Mathlib-ready.** Schwarz–Pick for `g` (bounded by `B` on `{Im > −1}`) in each closed half-plane, with `ρ_{−1}(z, w) = |z − w|/|z − w̄ + 2i| ≤ √2 σ(z, w)`, and a split at the real point of `[z, w]` across `ℝ`. This gives `4√2 e^{2τ} ≤ 8e^{2τ}` (the constant cited in NOTEBOOK N-10). Mathlib (`Analysis/Complex/Schwarz.lean`) has the Schwarz lemma only on balls, with no Schwarz–Pick on a half-plane, so this route needs a Möbius transport (≈ 100+ lines). Use route (b) above.
- **The printed restriction `σ < 1`** is unnecessary. It is not vacuous: `σ` can exceed 1 across `ℝ` (`σ(i, −i) = 2`). For `σ ≥ 1` the inequality is trivial anyway: `|h(z) − h(w)| ≤ M ≤ Mσ`.

### 1.6 `sinc` (`Sinc.lean`)

`csinc w := if w = 0 then 1 else sin w / w`. `S_{δ,a}(z) := csinc(δ(z − a))` (`δ, a ∈ ℝ`).

1. **`csinc_zero`, `csinc_of_ne_zero`** (proved, one line).
2. **`csinc_eq_dslope`.** `dslope sin 0 w = (w − 0)⁻¹ • (sin w − sin 0) = sin w / w` for `w ≠ 0` (`dslope_of_ne`, `slope_def_module`), and `dslope sin 0 0 = deriv sin 0 = cos 0 = 1` (`dslope_same`, `Complex.deriv_sin`). Compare `Real.sinc_eq_dslope`.
3. **`differentiable_csinc`.** `Complex.differentiableOn_dslope (univ_mem)` turns `DifferentiableOn ℂ sin univ` into `DifferentiableOn ℂ (dslope sin 0) univ`; rewrite with item 2.
4. **`csinc_ofReal`, `norm_csinc_ofReal_le_one`.** For real `x ≠ 0`: `sin x / x = ↑(Real.sin x / x)` (`Complex.ofReal_sin`, `Complex.ofReal_div`), so `csinc x = Real.sinc x`, and `|Real.sinc x| ≤ 1` (`Real.abs_sinc_le_one`).
5. **`norm_sin_le_exp_abs_im`.** `sin w = (e^{−iw} − e^{iw}) I/2` (the definition `Complex.sin`). `|e^{−iw}| = e^{Im w}` and `|e^{iw}| = e^{−Im w}` (`Complex.norm_exp`), so `|sin w| ≤ (e^{Im w} + e^{−Im w})/2 ≤ e^{|Im w|}`.
6. **`norm_csinc_le_div`** (`w ≠ 0`): item 5 divided by `|w|`.
7. **`norm_csinc_le_exp_abs_im`** (`|csinc w| ≤ e^{|Im w|}` everywhere). Recommended route:
   - `csinc` is continuous (item 3), so it is bounded by some `K` on `closedBall 0 1` (`IsCompact.exists_bound_of_continuousOn`).
   - For `|w| ≥ 1`, item 6 gives `|csinc w| ≤ e^{|Im w|} ≤ e^{|w|}`.
   - Hence `|csinc w| ≤ max(K, 1) e^{1·|w|}` everywhere, and `IsExpTypeLE 1 csinc` (§1.1.2).
   - `|csinc x| ≤ 1` on `ℝ` (item 4). Phragmén–Lindelöf (1.3.2 with `τ = 1`, `M = 1`) gives the claim.

   Alternative: `sin w = w ∫₀¹ cos(tw) dt` and `|cos(tw)| ≤ cosh(t Im w) ≤ e^{|Im w|}`.
8. **`memBernstein_csinc`** (`0 ≤ δ`, `a ∈ ℝ`).
   - Holomorphy: composition.
   - Type: `|S(z)| ≤ e^{|Im(δ(z − a))|} = e^{δ|Im z|} ≤ e^{δ|z|}` (item 7; `Im(δ(z − a)) = δ Im z` because `δ, a` are real), then §1.1.2 with `C = 1`.
   - On `ℝ`: **`norm_csinc_mul_sub_ofReal_le_one`**, since `δ(x − a)` is real (item 4).
9. **`csinc_mul_sub_self`** (proved, `simp`): `S_{δ,a}(a) = csinc 0 = 1`.
10. **`norm_csinc_mul_sub_le`** (`0 < δ`, `z ≠ a`): with `w = δ(z − a) ≠ 0`, `|Im w| = δ|Im z|` and `|w| = δ|z − a|`; item 6.

### 1.7 Finite products of sines (`Sinc.lean`)

`sineProduct s P z := ∏_{w ∈ s} sin(π(z − w)/P)` for a `Finset s ⊆ ℂ` and `P ∈ ℝ`; on p. 414, `s = Λ ∩ S_r(t,R)` and `P = R − 2r`.

1. **`differentiable_sineProduct`**: finite product of entire functions (`Differentiable.fun_finsetProd` or `Finset.induction`).
2. **`sineProduct_eq_zero`** (`w ∈ s`): the factor at `w` is `sin(π·0/P) = sin 0 = 0` (`Finset.prod_eq_zero hw`). This holds for every `P`, `P = 0` included.
3. **`norm_sineProduct_add`** (`|G(z + P)| = |G(z)|` on all of `ℂ`).
   - For `P ≠ 0`, each factor satisfies `π(z + P − w)/P = π(z − w)/P + π`, and `sin(θ + π) = −sin θ` (`Complex.sin_add_pi`). So `G(z + P) = (−1)^{|s|} G(z)`.
   - For `P = 0`, `z + ↑0 = z`.
4. **`norm_sineProduct_le`** (`0 < P`): by 1.6.5,

   `|sin(π(z − w)/P)| ≤ e^{π|Im z − Im w|/P} ≤ e^{π|Im z|/P + π|Im w|/P}`;

   multiply over `s` (`Finset.prod_le_prod`, `Real.exp_sum`).
5. **`isExpTypeLE_sineProduct`**: item 4 with `|Im z| ≤ |z|` and §1.1.2, with `C = e^{π∑|Im w|/P}` (the coefficient `π|s|/P` is `≥ 0`).
6. **`memBernstein_sineProduct`**: items 1, 5, and item 4 at real `z` (bound `e^{π∑|Im w|/P}`).
7. **`exists_max_sineProduct`** (`0 < P`, any `a`): there is `x₀ ∈ [a, a + P]` with `G(x₀) ≠ 0` and `|G(x)| ≤ |G(x₀)|` for all real `x`.
   - *Maximum on the interval:* `x ↦ |G(x)|` is continuous on the compact `Icc a (a+P)` (`IsCompact.exists_isMaxOn`), giving `x₀`.
   - *Global:* `x ↦ |G(x)|` is `P`-periodic on `ℝ` (item 3, as `Function.Periodic`). `Function.Periodic.exists_mem_Ico` writes any real `x` as `|G(x)| = |G(y)|` with `y ∈ [a, a + P) ⊆ [a, a + P]`.
   - *Non-vanishing:* it suffices to find one `x ∈ [a, a+P]` with `G(x) ≠ 0`, since then `|G(x₀)| ≥ |G(x)| > 0`.
     - A real `x` with `G(x) = 0` satisfies `sin(π(x − w)/P) = 0` for some `w ∈ s` (`Finset.prod_eq_zero_iff`), i.e. `π(x − w)/P = kπ` for some `k ∈ ℤ` (`Complex.sin_eq_zero_iff`), i.e. `x = Re w + kP` (and `Im w = 0`).
     - For each `w`, only finitely many `k` give `Re w + kP ∈ [a, a + P]` (at most two).
     - So the zeros of `G` in `[a, a + P]` form a finite set, and `Icc a (a+P)` is infinite (`Set.Icc_infinite`); `Set.Infinite.sdiff` and `.nonempty` give the required `x`.
     - Alternative: the identity theorem (`AnalyticOnNhd.eqOn_zero_of_preconnected_of_frequently_eq_zero`), with `G(z₀) ≠ 0` at any `z₀` with `Im z₀ > max_{w∈s} |Im w|`.

   The paper (p. 414) takes the maximum on the half-open `[t + r, t + R − r)`. Periodicity makes the closed and half-open versions equivalent, and the closed interval is what `IsCompact.exists_isMaxOn` needs.

### 1.8 Normal families (`NormalFamily.lean`)

1. **`exists_tendstoLocallyUniformlyOn_of_ultrafilter`** (**proved**, copied). Let `F_i` be holomorphic on an open `U` with `|F_i| ≤ M(z)`, `M` continuous on `U`. Along any ultrafilter `𝒰`, `F_i → H` locally uniformly on `U`, and `H` is holomorphic with `|H| ≤ M`.
   - Pointwise limits exist by compactness of `closedBall 0 (M z)` (`IsCompact.ultrafilter_le_nhds'`).
   - Uniform Cauchy estimates on `ball x r` (`Complex.norm_deriv_le_of_forall_mem_sphere_norm_le`) make the family equi-Lipschitz there.
   - A finite `δ`-net of `closedBall x (r/2)` turns pointwise into uniform convergence.
   - `TendstoLocallyUniformlyOn.differentiableOn` gives holomorphy.
   This is the first half of the proof of `BOC.exists_holomorphic_clusterPt` (MR1340337), split off unchanged.
2. **`exists_holomorphic_clusterPt`** (**proved**, copied statement): for a `NeBot` filter `l`, pick `𝒰 ≤ l` (`Ultrafilter.exists_le`) and apply item 1. The limit along `𝒰` is a cluster value along `l` (`Filter.Eventually.frequently`, `Filter.Frequently.filter_mono`).
3. **`MemBernstein.of_tendsto`.** If `f` is entire and `F_i(z) → f(z)` along a `NeBot` filter for every `z`, then:
   - `|F_i(z)| ≤ M e^{τ|Im z|}` (1.3.2) passes to the limit (`le_of_tendsto`, closed condition), so `|f(z)| ≤ M e^{τ|Im z|}`;
   - hence `f ∈ 𝓑_τ` and `|f| ≤ M` on `ℝ` (§1.4.3).
4. **`MemBernstein.exists_tendstoLocallyUniformly`** (ultrafilter form). Apply item 1 with `U = univ` and `M(z) := M e^{τ|Im z|}`, which is continuous, the bound being 1.3.2. Then `tendstoLocallyUniformlyOn_univ` and item 3 (pointwise limits from `TendstoLocallyUniformlyOn.tendsto_at`).
5. **`MemBernstein.exists_clusterPt`** (any `NeBot` filter): item 2 with the same `U`, `M`; the limit lies in `𝓑_τ` by item 3 applied along the ultrafilter of the proof. Simpler: obtain `𝒰 ≤ l`, apply item 4, and convert as in item 2.

   This is the form M14 uses, with `l = atTop : Filter (Finset Λ)`: if `F_S` interpolates `a` on the finite set `S`, then for `λ ∈ Λ`, eventually `λ ∈ S`, so the cluster value `f` satisfies `f(λ) = a(λ)`.
6. **`MemBernstein.exists_subseq_tendstoLocallyUniformly`** (sequences).
   - Regard `F_n` as elements `u n : C(ℂ, ℂ)` (compact-open topology).
   - The uniformity of `C(ℂ, ℂ)` is countably generated, because `ℂ` is locally compact and σ-compact (instance at `CompactConvergence.lean` l. 233). So `C(ℂ, ℂ)` is first countable (the instance `firstCountableTopology` of `Topology/UniformSpace/Cauchy.lean`, for countably generated uniformities).
   - Take a free ultrafilter `𝒰 ≥ atTop` on `ℕ` (`Ultrafilter.exists_le atTop`). Item 4 gives `f` with `u → f` along `𝒰` (`ContinuousMap.tendsto_iff_tendstoLocallyUniformly`), hence `MapClusterPt f atTop u`.
   - `MapClusterPt.tendsto_subseq` gives `φ` strictly monotone with `u ∘ φ → f`; convert back with `ContinuousMap.tendsto_iff_tendstoLocallyUniformly`.

---

## 2. Lean statements

All in namespace `OCS`, with `open MeasureTheory Metric Set Complex Filter Topology` and `open scoped ENNReal NNReal ComplexConjugate` (as in `Defs.lean`). Proofs are `sorry` except where marked.

### 2.1 `Bernstein/Basic.lean` (imports `OrtegaCerdaSeip.Defs`)

```lean
variable {f g : ℂ → ℂ} {σ τ : ℝ}

theorem IsExpTypeLE.of_bound {C : ℝ} (h : ∀ z, ‖f z‖ ≤ C * Real.exp (τ * ‖z‖)) :
    IsExpTypeLE τ f
theorem IsExpTypeLE.exists_nonneg (hf : IsExpTypeLE τ f) {ε : ℝ} (hε : 0 < ε) :
    ∃ C, 0 ≤ C ∧ ∀ z, ‖f z‖ ≤ C * Real.exp ((τ + ε) * ‖z‖)
theorem IsExpTypeLE.mono (hf : IsExpTypeLE σ f) (h : σ ≤ τ) : IsExpTypeLE τ f
theorem isExpTypeLE_const (c : ℂ) : IsExpTypeLE 0 (fun _ ↦ c)
theorem IsExpTypeLE.add (hf : IsExpTypeLE τ f) (hg : IsExpTypeLE τ g) :
    IsExpTypeLE τ (f + g)
theorem IsExpTypeLE.neg (hf : IsExpTypeLE τ f) : IsExpTypeLE τ (-f)
theorem IsExpTypeLE.sub (hf : IsExpTypeLE τ f) (hg : IsExpTypeLE τ g) :
    IsExpTypeLE τ (f - g)
theorem IsExpTypeLE.const_mul (hf : IsExpTypeLE τ f) (c : ℂ) :
    IsExpTypeLE τ (fun z ↦ c * f z)
theorem IsExpTypeLE.mul (hf : IsExpTypeLE σ f) (hg : IsExpTypeLE τ g) :
    IsExpTypeLE (σ + τ) (f * g)
theorem IsExpTypeLE.prod {ι : Type*} (s : Finset ι) {t : ι → ℝ} {F : ι → ℂ → ℂ}
    (h : ∀ i ∈ s, IsExpTypeLE (t i) (F i)) :
    IsExpTypeLE (∑ i ∈ s, t i) (fun z ↦ ∏ i ∈ s, F i z)
theorem IsExpTypeLE.comp_sub (hf : IsExpTypeLE τ f) (c : ℂ) :
    IsExpTypeLE τ (fun z ↦ f (z - c))
theorem IsExpTypeLE.comp_const_mul (hf : IsExpTypeLE τ f) (a : ℂ) :
    IsExpTypeLE (‖a‖ * τ) (fun z ↦ f (a * z))
theorem isExpTypeLE_cexp_mul (c : ℂ) : IsExpTypeLE ‖c‖ (fun z ↦ Complex.exp (c * z))

theorem MemBernstein.exists_bound (hf : MemBernstein τ f) :
    ∃ M, 0 ≤ M ∧ ∀ x : ℝ, ‖f x‖ ≤ M                                   -- proved
theorem MemBernstein.mono (hf : MemBernstein σ f) (h : σ ≤ τ) : MemBernstein τ f
theorem memBernstein_const (c : ℂ) (hτ : 0 ≤ τ) : MemBernstein τ (fun _ ↦ c)
theorem MemBernstein.add (hf : MemBernstein τ f) (hg : MemBernstein τ g) :
    MemBernstein τ (f + g)
theorem MemBernstein.neg (hf : MemBernstein τ f) : MemBernstein τ (-f)
theorem MemBernstein.sub (hf : MemBernstein τ f) (hg : MemBernstein τ g) :
    MemBernstein τ (f - g)
theorem MemBernstein.const_mul (hf : MemBernstein τ f) (c : ℂ) :
    MemBernstein τ (fun z ↦ c * f z)
theorem MemBernstein.mul (hf : MemBernstein σ f) (hg : MemBernstein τ g) :
    MemBernstein (σ + τ) (f * g)
theorem MemBernstein.prod {ι : Type*} (s : Finset ι) {t : ι → ℝ} {F : ι → ℂ → ℂ}
    (h : ∀ i ∈ s, MemBernstein (t i) (F i)) :
    MemBernstein (∑ i ∈ s, t i) (fun z ↦ ∏ i ∈ s, F i z)
theorem MemBernstein.comp_sub_ofReal (hf : MemBernstein τ f) (a : ℝ) :
    MemBernstein τ (fun z ↦ f (z - a))
theorem norm_comp_sub_ofReal_le {M : ℝ} (hM : ∀ x : ℝ, ‖f x‖ ≤ M) (a x : ℝ) :
    ‖f ((x : ℂ) - a)‖ ≤ M                                                -- proved
theorem MemBernstein.comp_neg (hf : MemBernstein τ f) : MemBernstein τ (fun z ↦ f (-z))
theorem MemBernstein.mul_cexp (hf : MemBernstein τ f) (c : ℝ) :
    MemBernstein (τ + |c|) (fun z ↦ f z * Complex.exp (I * c * z))
```

### 2.2 `Bernstein/PhragmenLindelof.lean` (imports `Bernstein.Basic`)

```lean
variable {f : ℂ → ℂ} {τ : ℝ}

theorem norm_le_mul_exp_im_of_im_nonneg (hd : Differentiable ℂ f) (he : IsExpTypeLE τ f)
    (hτ : 0 ≤ τ) {M : ℝ} (hM : ∀ x : ℝ, ‖f x‖ ≤ M) {z : ℂ} (hz : 0 ≤ z.im) :
    ‖f z‖ ≤ M * Real.exp (τ * z.im)
theorem norm_le_mul_exp_abs_im (hd : Differentiable ℂ f) (he : IsExpTypeLE τ f) (hτ : 0 ≤ τ)
    {M : ℝ} (hM : ∀ x : ℝ, ‖f x‖ ≤ M) (z : ℂ) : ‖f z‖ ≤ M * Real.exp (τ * |z.im|)
theorem MemBernstein.norm_le (hf : MemBernstein τ f) (hτ : 0 ≤ τ) {M : ℝ}
    (hM : ∀ x : ℝ, ‖f x‖ ≤ M) (z : ℂ) : ‖f z‖ ≤ M * Real.exp (τ * |z.im|)   -- proved (term)
theorem MemBernstein.norm_mul_exp_le (hf : MemBernstein τ f) (hτ : 0 ≤ τ) {M : ℝ}
    (hM : ∀ x : ℝ, ‖f x‖ ≤ M) (z : ℂ) : ‖f z‖ * Real.exp (-τ * |z.im|) ≤ M
theorem MemBernstein.iSup_eq (hf : MemBernstein τ f) (hτ : 0 ≤ τ) :
    (⨆ z : ℂ, ENNReal.ofReal (‖f z‖ * Real.exp (-τ * |z.im|))) = ⨆ x : ℝ, ENNReal.ofReal ‖f x‖
theorem MemBernstein.iSup_le (hf : MemBernstein τ f) (hτ : 0 ≤ τ) {M : ℝ}
    (hM : ∀ x : ℝ, ‖f x‖ ≤ M) :
    (⨆ z : ℂ, ENNReal.ofReal (‖f z‖ * Real.exp (-τ * |z.im|))) ≤ ENNReal.ofReal M
theorem MemBernstein.iSup_ne_top (hf : MemBernstein τ f) (hτ : 0 ≤ τ) :
    (⨆ z : ℂ, ENNReal.ofReal (‖f z‖ * Real.exp (-τ * |z.im|))) ≠ ⊤
theorem memBernstein_of_norm_le (hd : Differentiable ℂ f) (hτ : 0 ≤ τ) {M : ℝ}
    (h : ∀ z, ‖f z‖ ≤ M * Real.exp (τ * |z.im|)) : MemBernstein τ f

theorem MemBernstein.norm_mul_cexp_le_of_im_nonneg (hf : MemBernstein τ f) (hτ : 0 ≤ τ) {M : ℝ}
    (hM : ∀ x : ℝ, ‖f x‖ ≤ M) {z : ℂ} (hz : 0 ≤ z.im) :
    ‖f z * Complex.exp (I * τ * z)‖ ≤ M
theorem MemBernstein.norm_mul_cexp_le_of_im_nonpos (hf : MemBernstein τ f) (hτ : 0 ≤ τ) {M : ℝ}
    (hM : ∀ x : ℝ, ‖f x‖ ≤ M) {z : ℂ} (hz : z.im ≤ 0) :
    ‖f z * Complex.exp (-(I * τ * z))‖ ≤ M
theorem MemBernstein.norm_mul_cexp_le_of_le_im (hf : MemBernstein τ f) (hτ : 0 ≤ τ) {M : ℝ}
    (hM : ∀ x : ℝ, ‖f x‖ ≤ M) (a : ℝ) {z : ℂ} (hz : a ≤ z.im) :
    ‖f z * Complex.exp (I * τ * z)‖ ≤ M * Real.exp (2 * τ * |a|)
theorem MemBernstein.norm_mul_cexp_le_of_im_le (hf : MemBernstein τ f) (hτ : 0 ≤ τ) {M : ℝ}
    (hM : ∀ x : ℝ, ‖f x‖ ≤ M) (a : ℝ) {z : ℂ} (hz : z.im ≤ a) :
    ‖f z * Complex.exp (-(I * τ * z))‖ ≤ M * Real.exp (2 * τ * |a|)

theorem MemBernstein.comp_sub (hf : MemBernstein τ f) (hτ : 0 ≤ τ) (c : ℂ) :
    MemBernstein τ (fun z ↦ f (z - c))
theorem MemBernstein.norm_comp_sub_le (hf : MemBernstein τ f) (hτ : 0 ≤ τ) {M : ℝ}
    (hM : ∀ x : ℝ, ‖f x‖ ≤ M) (c : ℂ) (x : ℝ) : ‖f ((x : ℂ) - c)‖ ≤ M * Real.exp (τ * |c.im|)
theorem MemBernstein.norm_comp_sub_I_mul_le (hf : MemBernstein τ f) (hτ : 0 ≤ τ) {M : ℝ}
    (hM : ∀ x : ℝ, ‖f x‖ ≤ M) (a x : ℝ) : ‖f ((x : ℂ) - I * a)‖ ≤ M * Real.exp (τ * |a|)

theorem MemBernstein.norm_deriv_le (hf : MemBernstein τ f) (hτ : 0 ≤ τ) {M : ℝ}
    (hM : ∀ x : ℝ, ‖f x‖ ≤ M) (z : ℂ) :
    ‖deriv f z‖ ≤ M * Real.exp τ * Real.exp (τ * |z.im|)
theorem MemBernstein.memBernstein_deriv (hf : MemBernstein τ f) (hτ : 0 ≤ τ) :
    MemBernstein τ (deriv f)

theorem MemBernstein.exists_tendsto_of_cauchy {F : ℕ → ℂ → ℂ} (hτ : 0 ≤ τ)
    (hF : ∀ n, MemBernstein τ (F n))
    (hC : ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N, ∀ x : ℝ, ‖F m x - F n x‖ ≤ ε) :
    ∃ f, MemBernstein τ f ∧
      ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ z : ℂ, ‖F n z - f z‖ ≤ ε * Real.exp (τ * |z.im|)
```

### 2.3 `Bernstein/Estimate.lean` (imports `Bernstein.PhragmenLindelof`)

```lean
variable {f : ℂ → ℂ} {τ : ℝ}

theorem MemBernstein.norm_deriv_mul_cexp_le (hf : MemBernstein τ f) (hτ : 0 ≤ τ) {M : ℝ}
    (hM : ∀ x : ℝ, ‖f x‖ ≤ M) {z : ℂ} (hz : 0 ≤ z.im) :
    ‖deriv (fun w ↦ f w * Complex.exp (I * τ * w)) z‖ ≤ Real.exp (2 * τ) * M
theorem MemBernstein.abs_sub_le_of_im_nonneg (hf : MemBernstein τ f) (hτ : 0 ≤ τ) {M : ℝ}
    (hM : ∀ x : ℝ, ‖f x‖ ≤ M) {z w : ℂ} (hz : 0 ≤ z.im) (hw : 0 ≤ w.im) :
    |‖f z‖ * Real.exp (-τ * |z.im|) - ‖f w‖ * Real.exp (-τ * |w.im|)| ≤
      Real.exp (2 * τ) * M * ‖z - w‖
theorem MemBernstein.abs_sub_le (hf : MemBernstein τ f) (hτ : 0 ≤ τ) {M : ℝ}
    (hM : ∀ x : ℝ, ‖f x‖ ≤ M) (z w : ℂ) :
    |‖f z‖ * Real.exp (-τ * |z.im|) - ‖f w‖ * Real.exp (-τ * |w.im|)| ≤
      Real.exp (2 * τ) * M * ‖z - w‖
theorem MemBernstein.abs_sub_le_sigmaDist (hf : MemBernstein τ f) (hτ : 0 ≤ τ) {M : ℝ}
    (hM : ∀ x : ℝ, ‖f x‖ ≤ M) (z w : ℂ) :
    |‖f z‖ * Real.exp (-τ * |z.im|) - ‖f w‖ * Real.exp (-τ * |w.im|)| ≤
      8 * Real.exp (2 * τ) * M * sigmaDist z w
```

### 2.4 `Bernstein/Sinc.lean` (imports `Bernstein.PhragmenLindelof`)

```lean
def csinc (w : ℂ) : ℂ := if w = 0 then 1 else Complex.sin w / w

@[simp] theorem csinc_zero : csinc 0 = 1                                   -- proved
theorem csinc_of_ne_zero {w : ℂ} (hw : w ≠ 0) : csinc w = Complex.sin w / w   -- proved
theorem csinc_eq_dslope : csinc = dslope Complex.sin 0
theorem differentiable_csinc : Differentiable ℂ csinc
theorem csinc_ofReal (x : ℝ) : csinc x = (Real.sinc x : ℂ)
theorem norm_csinc_ofReal_le_one (x : ℝ) : ‖csinc x‖ ≤ 1
theorem norm_sin_le_exp_abs_im (w : ℂ) : ‖Complex.sin w‖ ≤ Real.exp |w.im|
theorem norm_csinc_le_exp_abs_im (w : ℂ) : ‖csinc w‖ ≤ Real.exp |w.im|
theorem norm_csinc_le_div {w : ℂ} (hw : w ≠ 0) : ‖csinc w‖ ≤ Real.exp |w.im| / ‖w‖
theorem memBernstein_csinc {δ : ℝ} (hδ : 0 ≤ δ) (a : ℝ) :
    MemBernstein δ (fun z ↦ csinc (δ * (z - a)))
theorem norm_csinc_mul_sub_ofReal_le_one (δ a x : ℝ) : ‖csinc (δ * ((x : ℂ) - a))‖ ≤ 1
theorem csinc_mul_sub_self (δ a : ℝ) : csinc (δ * ((a : ℂ) - a)) = 1        -- proved (simp)
theorem norm_csinc_mul_sub_le {δ : ℝ} (hδ : 0 < δ) (a : ℝ) {z : ℂ} (hz : z ≠ a) :
    ‖csinc (δ * (z - a))‖ ≤ Real.exp (δ * |z.im|) / (δ * ‖z - a‖)

def sineProduct (s : Finset ℂ) (P : ℝ) (z : ℂ) : ℂ :=
  ∏ w ∈ s, Complex.sin (Real.pi * (z - w) / P)

theorem differentiable_sineProduct (s : Finset ℂ) (P : ℝ) :
    Differentiable ℂ (sineProduct s P)
theorem sineProduct_eq_zero (s : Finset ℂ) (P : ℝ) {w : ℂ} (hw : w ∈ s) :
    sineProduct s P w = 0
theorem norm_sineProduct_add (s : Finset ℂ) (P : ℝ) (z : ℂ) :
    ‖sineProduct s P (z + P)‖ = ‖sineProduct s P z‖
theorem norm_sineProduct_le (s : Finset ℂ) {P : ℝ} (hP : 0 < P) (z : ℂ) :
    ‖sineProduct s P z‖ ≤
      Real.exp (Real.pi * s.card * |z.im| / P + Real.pi * (∑ w ∈ s, |w.im|) / P)
theorem isExpTypeLE_sineProduct (s : Finset ℂ) {P : ℝ} (hP : 0 < P) :
    IsExpTypeLE (Real.pi * s.card / P) (sineProduct s P)
theorem memBernstein_sineProduct (s : Finset ℂ) {P : ℝ} (hP : 0 < P) :
    MemBernstein (Real.pi * s.card / P) (sineProduct s P)
theorem exists_max_sineProduct (s : Finset ℂ) {P : ℝ} (hP : 0 < P) (a : ℝ) :
    ∃ x₀ ∈ Icc a (a + P), sineProduct s P x₀ ≠ 0 ∧
      ∀ x : ℝ, ‖sineProduct s P x‖ ≤ ‖sineProduct s P x₀‖
```

### 2.5 `Bernstein/NormalFamily.lean` (imports `Bernstein.PhragmenLindelof`)

```lean
theorem exists_tendstoLocallyUniformlyOn_of_ultrafilter {ι : Type*} (𝒰 : Ultrafilter ι)
    {U : Set ℂ} (hU : IsOpen U) {F : ι → ℂ → ℂ} (hF : ∀ i, DifferentiableOn ℂ (F i) U)
    {M : ℂ → ℝ} (hM : ContinuousOn M U) (hFM : ∀ i, ∀ z ∈ U, ‖F i z‖ ≤ M z) :
    ∃ H : ℂ → ℂ, DifferentiableOn ℂ H U ∧ (∀ z ∈ U, ‖H z‖ ≤ M z) ∧
      TendstoLocallyUniformlyOn F H (𝒰 : Filter ι) U                 -- proved (copied)
theorem exists_holomorphic_clusterPt {ι : Type*} {l : Filter ι} [l.NeBot] {U : Set ℂ}
    (hU : IsOpen U) {F : ι → ℂ → ℂ} (hF : ∀ i, DifferentiableOn ℂ (F i) U) {M : ℂ → ℝ}
    (hM : ContinuousOn M U) (hFM : ∀ i, ∀ z ∈ U, ‖F i z‖ ≤ M z) :
    ∃ H : ℂ → ℂ, DifferentiableOn ℂ H U ∧ (∀ z ∈ U, ‖H z‖ ≤ M z) ∧
      ∀ z ∈ U, ∀ ε > 0, ∃ᶠ i in l, ‖F i z - H z‖ < ε                 -- proved (copied)

variable {τ : ℝ}

theorem MemBernstein.of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot] {F : ι → ℂ → ℂ}
    {f : ℂ → ℂ} (hτ : 0 ≤ τ) (hF : ∀ i, MemBernstein τ (F i)) {M : ℝ}
    (hM : ∀ i, ∀ x : ℝ, ‖F i x‖ ≤ M) (hd : Differentiable ℂ f)
    (hlim : ∀ z, Tendsto (fun i ↦ F i z) l (𝓝 (f z))) :
    MemBernstein τ f ∧ ∀ x : ℝ, ‖f x‖ ≤ M
theorem MemBernstein.exists_tendstoLocallyUniformly {ι : Type*} (𝒰 : Ultrafilter ι)
    {F : ι → ℂ → ℂ} (hτ : 0 ≤ τ) (hF : ∀ i, MemBernstein τ (F i)) {M : ℝ}
    (hM : ∀ i, ∀ x : ℝ, ‖F i x‖ ≤ M) :
    ∃ f, MemBernstein τ f ∧ (∀ x : ℝ, ‖f x‖ ≤ M) ∧
      TendstoLocallyUniformly F f (𝒰 : Filter ι)
theorem MemBernstein.exists_clusterPt {ι : Type*} {l : Filter ι} [l.NeBot] {F : ι → ℂ → ℂ}
    (hτ : 0 ≤ τ) (hF : ∀ i, MemBernstein τ (F i)) {M : ℝ} (hM : ∀ i, ∀ x : ℝ, ‖F i x‖ ≤ M) :
    ∃ f, MemBernstein τ f ∧ (∀ x : ℝ, ‖f x‖ ≤ M) ∧
      ∀ z, ∀ ε > 0, ∃ᶠ i in l, ‖F i z - f z‖ < ε
theorem MemBernstein.exists_subseq_tendstoLocallyUniformly {F : ℕ → ℂ → ℂ} (hτ : 0 ≤ τ)
    (hF : ∀ n, MemBernstein τ (F n)) {M : ℝ} (hM : ∀ n, ∀ x : ℝ, ‖F n x‖ ≤ M) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ f, MemBernstein τ f ∧ (∀ x : ℝ, ‖f x‖ ≤ M) ∧
      TendstoLocallyUniformly (fun n ↦ F (φ n)) f atTop
```

**Count.** 2 definitions (`csinc`, `sineProduct`); 76 theorems, of which 8 are proved: `exists_bound`, `norm_comp_sub_ofReal_le`, `MemBernstein.norm_le`, `csinc_zero`, `csinc_of_ne_zero`, `csinc_mul_sub_self` (one-liners) and the two copied normal-family lemmas.

**Edge cases checked.**
- `norm_csinc_mul_sub_le` needs `z ≠ a`: at `z = a` the right side is `x/0 = 0` in Lean while the left side is `1`.
- `memBernstein_const` needs `0 ≤ τ`: a nonzero constant has no negative type.
- In `IsExpTypeLE.comp_sub`, `comp_const_mul`, `mul`, `prod` no sign condition on `τ` is needed (§1.1).
- `norm_sineProduct_add` holds for every `P` (for `P = 0`, `z + ↑0 = z`).
- `sineProduct_eq_zero` holds for every `P`.
- In the normal-family lemmas `hM` forces `M ≥ 0` whenever the index type is nonempty, and an ultrafilter or `NeBot` filter forces that.

---

## 3. Notes for NOTEBOOK

- **p. 401 (G).** "The Phragmén–Lindelöf principle implies `|f(z)| ≤ ‖f‖ e^{τ|Im z|}`". The standard derivation needs an `ε`: Phragmén–Lindelöf for `f(z) e^{i(τ+ε)z}` in the upper half-plane, then `ε → 0`. Without the `ε`, boundedness on the imaginary axis is not available a priori. Formal proof: §1.3, via `PhragmenLindelof.right_half_plane_of_bounded_on_real` after the rotation `z = I w`; the lower half-plane by `z ↦ −z`.
- **p. 401 (G).** "(This inequality also shows that `𝓑_τ` is complete…)". Besides the inequality one needs that locally uniform limits of entire functions are entire, and the converse `|f| ≤ M e^{τ|Im z|} ⇒ f ∈ 𝓑_τ`. Formalized as `MemBernstein.exists_tendsto_of_cauchy` (§1.4.7).
- **p. 403 (G, minor).** "`f = g e^{iτz}` is bounded in `ℂ⁺_a`" uses Phragmén–Lindelöf; for `a < 0` the bound is `‖g‖ e^{2τ|a|}`, not `‖g‖` (`norm_mul_cexp_le_of_le_im`).
- **p. 413 (T/E, minor; also README §4).** The Bernstein-type inequality is stated "for `σ(z, w) < 1`". The restriction is unnecessary: the inequality holds for all `z, w` with the explicit constant `8e^{2τ}` (`abs_sub_le_sigmaDist`; the proof of §1.5.4 gives `3e^{2τ}`), and in the Euclidean Lipschitz form `e^{2τ}‖f‖|z − w|` (`abs_sub_le`). The restriction is not vacuous (`σ(i, −i) = 2`), but for `σ ≥ 1` the inequality is trivial.
- **p. 413 (G).** The gradient argument "`|∇(|f(z)|e^{−τ|Im z|})| ≲ |∇f e^{iτz}|`, from which the Bernstein inequality follows" has three gaps:
  - it is stated only where `f(z) ≠ 0` and `Im z ≠ 0` (`|f|` and `|Im z|` are not differentiable elsewhere);
  - integrating it along a segment needs an argument through those points;
  - a segment from the upper to the lower half-plane must be split at its real point.

  The formal proof avoids gradients of `|f|`. It uses `||g(z)| − |g(w)|| ≤ |g(z) − g(w)|` with `g = f e^{iτz}` holomorphic, and the mean value inequality on a convex closed half-plane `{Im ≥ m}` (§1.5). For the `σ`-form, points in opposite half-planes are handled by the Euclidean form, which splits the segment at its real point (Lemma 1.5.3), together with `|z − w̄| ≤ |z − w|` there (Lemma 1.5.4, Case 3).
- **p. 413 (paper's route confirmed).** The sharper bound `‖f‖/(1 + |Im z|)` (Cauchy on the disc of radius `1 + Im z` inside `ℂ⁺_{−1}`) is **essential** for the `σ`-form: its decay in `Im z` is what produces `σ(z, w)` instead of `|z − w|` (Lemma 1.5.4, Case 1). Radius `1` only gives `|(f e^{iτz})'| ≤ e^{2τ}‖f‖`, hence only the Euclidean Lipschitz form (Lemma 1.5.3). The paper's "bounded analytic function `f(z)e^{iτz}` in `ℂ⁺_{−1}`" has bound `e^{2τ}‖f‖`, not `‖f‖` (absorbed in `≲`; attained by `f = e^{iτz}` as `Im z → −1`).
- **p. 414 (G, minor).** The `sinc` bound `|sin δ(z − x*)/(δ(z − x*))| ≤ e^{δ|Im z|}/(δ|z − x*|)` and the global bound `|sinc w| ≤ e^{|Im w|}` are used without comment (`norm_csinc_mul_sub_le`, `norm_csinc_le_exp_abs_im`).
- **p. 414 (T, minor).** "the maximum of `|G(x)|` in the interval `[t + r, t + R − r)`": a continuous function need not attain its maximum on a half-open interval. Here it does, by periodicity (`|G(t + R − r)| = |G(t + r)|`). The formal statement uses the closed interval (`exists_max_sineProduct`).
- **p. 414 (G).** `G(x*) ≠ 0`, needed to define `f = G/G(x*) · sinc`, is not stated. It holds because the real zeros of `G` are the finitely many points `Re λ_k + k(R − 2r)` of each period (§1.7.7).
- **p. 410 (G, standard).** "By using a normal family argument": Montel's theorem plus the Phragmén–Lindelöf bound, which makes the family locally bounded on `ℂ`, and the converse of Phragmén–Lindelöf to see that the limit stays in `𝓑_τ`. Formalized in the cluster-point form needed for nets indexed by finite subsets (`MemBernstein.exists_clusterPt`).

---

## 4. Implementation notes

### 4.1 Mathlib API and pitfalls

- **Phragmén–Lindelöf.** `PhragmenLindelof.right_half_plane_of_bounded_on_real` has implicit `{C : ℝ} {f : ℂ → E} {z : ℂ}`. Its growth hypothesis is an `IsBigO` along `cobounded ℂ ⊓ 𝓟 {z | 0 < z.re}`; prove it from a global bound with `Asymptotics.IsBigO.of_bound C (Filter.Eventually.of_forall …)`. The comparison function is `fun w ↦ Real.exp (B * ‖w‖ ^ (1:ℝ))`; `Real.rpow_one` and `Real.norm_of_nonneg (Real.exp_pos _).le` (`‖Real.exp _‖ = Real.exp _`) are needed. MR1949832's `OC.norm_mul_exp_neg_le_of_entire` (Theorem3.lean, ~60 lines) does the same rotation bookkeeping (`ζ * w` with `ζ = ±I`) and is a template.
- **Rotation algebra.** `Complex.I_mul_I`, `mul_re`, `I_re`, `I_im`; `(-I * z).re = z.im`; `I * (-I * z) = z` (`ring_nf; simp [Complex.I_sq]`).
- **`ε → 0`.** Prove `∀ ε > 0, ‖f z‖ ≤ M * Real.exp ((τ + ε) * z.im)`, then `le_of_tendsto` with `Tendsto (fun ε ↦ M * Real.exp ((τ + ε) * z.im)) (𝓝[>] 0) (𝓝 (M * Real.exp (τ * z.im)))` (continuity, `nhdsWithin_le_nhds`) and `eventually_mem_nhdsWithin`.
- **Cauchy estimate.** `Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (hR : 0 < R) (hd : DiffContOnCl ℂ f (ball c R)) (hC : ∀ z ∈ sphere c R, ‖f z‖ ≤ C) : ‖deriv f c‖ ≤ C / R`. Use `|Im ξ − Im ζ| ≤ ‖ξ − ζ‖ = R` (`Complex.abs_im_le_norm`, `mem_sphere`, `dist_eq_norm`), with `R = 1` in Lemma 1.5.1 and `R = 1 + Im ζ` in Lemma 1.5.4 (Case 1, step 1). In both cases the circle lies in `{Im ≥ −1}`, where `norm_mul_cexp_le_of_le_im` (with `a = −1`) bounds `g`.
- **Mean value inequality.** `Convex.norm_image_sub_le_of_norm_deriv_le (hf : ∀ x ∈ s, DifferentiableAt 𝕜 f x) (bound : ∀ x ∈ s, ‖deriv f x‖ ≤ C) (hs : Convex ℝ s) (xs : x ∈ s) (ys : y ∈ s) : ‖f y − f x‖ ≤ C * ‖y − x‖`. Take `s = {c | 0 ≤ c.im}` in Lemma 1.5.2 and `s = {c | m ≤ c.im}` in Lemma 1.5.4 (`Complex.convex_halfSpace_im_ge` takes an arbitrary real bound). MR1949832's `OC.norm_sub_le_of_norm_le_mul_exp` is the same pattern on a segment.
- **`σ`-form, case analysis (Lemma 1.5.4).** Split on `0 ≤ z.im ∧ 0 ≤ w.im`, `z.im ≤ 0 ∧ w.im ≤ 0`, and `z.im * w.im ≤ 0`. Get `0 ≤ M` from `hM 0`. For `|z − w̄| ≤ |z − w|` across `ℝ`, compare squares (`Complex.sq_norm`, `Complex.normSq_apply`) and use `nlinarith`. `sigmaDist` unfolds to `‖z - w‖ / (1 + ‖z - conj w‖)`. Clear the denominator with `le_div_iff₀` (it is `≥ 1`).
- **`|e^{iτz}|`.** `Complex.norm_exp`: `‖Complex.exp (I * τ * z)‖ = Real.exp (−τ * z.im)`; `simp [Complex.norm_exp, mul_re, …]`. Keep the factor in the form `I * τ * z`, which parses `(I * ↑τ) * z`, matching `isExpTypeLE_cexp_mul (I * τ)`.
- **`ℝ≥0∞` suprema** (`iSup_eq`). `iSup_le`, `le_iSup_of_le`, `ENNReal.ofReal_le_ofReal`, `ENNReal.ofReal_le_iff_le_toReal`, `ENNReal.ofReal_toReal`. Finiteness of `⨆_x ofReal‖f x‖`: `iSup_le` with the bound `ofReal M`, then `ne_top_of_le_ne_top ENNReal.ofReal_ne_top`.
- **`csinc` via `dslope`.** `dslope_same : dslope f a a = deriv f a`, `dslope_of_ne`, `slope_def_module`; `Complex.differentiableOn_dslope (hc : s ∈ 𝓝 c)` is an iff.
- **Products.** `Differentiable.fun_finsetProd` / `Differentiable.finsetProd` (`Analysis/Calculus/Deriv/Mul.lean`), `Finset.prod_le_prod`, `Finset.prod_eq_zero`, `Finset.prod_eq_zero_iff`, `Real.exp_sum`, `Finset.prod_const`, `Finset.card`.
- **Periodicity.** `Function.Periodic (fun x : ℝ ↦ ‖sineProduct s P x‖) P` from `norm_sineProduct_add` and `Complex.ofReal_add`; then `Function.Periodic.exists_mem_Ico (h : Periodic f c) (hc : 0 < c) (x a) : ∃ y ∈ Ico a (a + c), f x = f y`.
- **Normal families.** The copied proof compiles unchanged in this Mathlib (`v4.35.0`).
  - The `𝓑_τ` wrappers need `ContinuousOn (fun z ↦ M * Real.exp (τ * |z.im|)) univ` (`by fun_prop` or `Continuous.continuousOn`), `tendstoLocallyUniformlyOn_univ`, and `DifferentiableOn ℂ F univ ↔ Differentiable ℂ F` (`differentiableOn_univ`).
  - For the subsequence form: `ContinuousMap.tendsto_iff_tendstoLocallyUniformly` (namespace `ContinuousMap`, needs `[WeaklyLocallyCompactSpace ℂ]`), `MapClusterPt.tendsto_subseq` (needs `FirstCountableTopology C(ℂ, ℂ)`, from the instance `firstCountableTopology` of `Topology/UniformSpace/Cauchy.lean` and the `IsCountablyGenerated (𝓤 C(α, β))` instance), and `Ultrafilter.exists_le (atTop : Filter ℕ)`.

### 4.2 Estimated size

| Lemma(s) | Lines |
|---|---|
| §1.1 exponential type (13 lemmas) | 120 |
| §1.2 closure (`MemBernstein.*`) | 80 |
| §1.3 Phragmén–Lindelöf (upper half-plane + reflection) | 120 |
| §1.4 consequences (sup identity, converse, half-planes, translations) | 120 |
| §1.4.6 derivatives | 50 |
| §1.4.7 completeness | 80 |
| §1.5 Bernstein-type estimate (Lipschitz form 80, `σ`-form 80) | 160 |
| §1.6 `csinc` | 100 |
| §1.7 sine products (incl. maximum, non-vanishing) | 130 |
| §1.8 `𝓑_τ` normal-family wrappers | 80 |
| **Total** | **≈ 1040** |

### 4.3 Risks

1. **Phragmén–Lindelöf filter bookkeeping** (medium). The `IsBigO` along `cobounded ℂ ⊓ 𝓟 _` and `IsBoundedUnder (· ≤ ·) atTop` are routine but verbose. MR1949832 already did a near-identical rotation.
2. **`norm_csinc_le_exp_abs_im`** (low–medium). It needs Phragmén–Lindelöf for `csinc` (so it comes after §1.3 in the file order; `Sinc.lean` imports `PhragmenLindelof.lean`). The integral representation is an alternative.
3. **Non-vanishing of `G` on the period** (low–medium). Integer bookkeeping for the finitely many zeros. The identity-theorem alternative may be shorter.
4. **Subsequence form of normal families** (medium). Topology on `C(ℂ, ℂ)`. It is not used by M08; M14 uses the cluster-point form. If it proves costly it can be dropped (no consumer requires it).
5. **Deriv of an entire function is entire** (low): `Differentiable ℂ (deriv f)` via `AnalyticAt.deriv` and `Differentiable.analyticAt` (`Analysis/Complex/CauchyIntegral.lean`).

### 4.4 Implementation record (branch `impl/impl-m02`, 2026-11-02)

All 66 `sorry`s of `Bernstein/{Basic,PhragmenLindelof,Estimate,Sinc,NormalFamily}.lean` are proved; no frozen statement was changed (`scripts/check_statements.py reviewed-wave1 .` prints `OK`). Axioms: `propext`, `Classical.choice`, `Quot.sound` only. Size: 1311 lines in the five files (759 inserted, against the estimate of ≈ 1040 for the whole module including statements).

**Helpers added** (all in `OCS`):
- `IsExpTypeLE.comp_neg` (`Basic.lean`): reflection `z ↦ −z`, from `comp_const_mul (−1)`. Used for the lower half-plane in Phragmén–Lindelöf, in the half-plane bounds and in both Bernstein estimates.
- `norm_cexp_I_mul_ofReal_mul` (`PhragmenLindelof.lean`): `‖exp (I * τ * z)‖ = exp (−τ * z.im)`.
- `MemBernstein.abs_sub_le_sigmaDist_of_im_nonneg` (Case 1 of Lemma 1.5.4) and `MemBernstein.abs_sub_le_sigmaDist_of_im_mul_nonpos` (Case 3), both stated with the final constant `8e^{2τ}` (the proofs give `3e^{2τ}` and `2e^{2τ}`); `abs_sub_le_sigmaDist` is a four-way case split on the signs of `Im z`, `Im w`, Case 2 by `comp_neg`. Private: `sigmaDist_neg_neg`, `norm_sub_conj_le_of_im_mul_nonpos` (squares + `nlinarith`), `norm_sub_conj_le_add_two_mul_im` (triangle inequality and `Complex.sub_conj`).

**Deviations from §1 / §4.1.**
- §1.3.1, `ε → 0`: the limit step is `ge_of_tendsto` (we have `‖f z‖ ≤ bound(ε)`), not `le_of_tendsto`. The growth hypothesis uses `B = 2(τ + ε)` with the type constant at `ε`; `hre` is eventual (`eventually_ge_atTop 0`) with the type constant at `ε/2`.
- §1.4.6, `memBernstein_deriv`: `Differentiable ℂ (deriv f)` from `(hf.1.analyticAt z).deriv.differentiableAt`; membership from `norm_deriv_le` and `memBernstein_of_norm_le` (no separate type estimate).
- §1.4.7, completeness: entireness via `Metric.tendstoLocallyUniformlyOn_iff` on `ball x 1` (weight `≤ e^{τ(|Im x| + 1)}`) and `TendstoLocallyUniformlyOn.differentiableOn`.
- §1.5.4, Case 1, step 4 (`|z − w̄| ≤ t + 2m`): split on `Im z ≤ Im w`; in the first case use `|z − w̄| = |w − z̄|` (`Complex.norm_conj`).
- §1.7.7, non-vanishing: the finite-zeros route. The real zeros of `G` in `[a, a + P]` lie in `⋃_{w ∈ s} {Re w + kP : k ∈ [⌈(a − Re w)/P⌉, ⌊(a + P − Re w)/P⌋]}` (`Int.ceil_le`, `Int.le_floor`), a finite set (`Set.Finite.biUnion`, `Set.finite_Icc`); `Set.Icc_infinite` and `Set.Infinite.sdiff` give a non-zero.
- §1.8.6, subsequence form: proved as planned. `FirstCountableTopology C(ℂ, ℂ)` is found by instance search (`TopologicalSpace.PseudoMetrizableSpace.firstCountableTopology`); `MapClusterPt` from `ClusterPt.of_le_nhds` and `ClusterPt.mono`.

**Mathlib v4.35 pitfalls met.**
- `Finset.prod_le_prod` is now the ordered-monoid lemma (the old `prod_le_prod'`); the ordered-semiring version with nonnegativity hypotheses is `Finset.prod_le_prod₀`.
- `Set.Infinite.diff` is deprecated in favour of `Set.Infinite.sdiff`; `push_neg` is deprecated in favour of `push Not`.
- `TendstoLocallyUniformly.tendsto_at` does not exist; use `(tendstoLocallyUniformlyOn_univ.2 h).tendsto_at (mem_univ z)`.
- `Complex.sub_conj : z − conj z = ↑(2 * z.im) * I` (in `Mathlib/Basic/Complex/Basic.lean`); `abs_sub a b : |a − b| ≤ |a| + |b|`.
- **Self-shadowing.** Inside the proof of `MemBernstein.iSup_le` the bare name `iSup_le` resolves to the theorem being defined; write `_root_.iSup_le`. The same for `abs_sub_le` inside `MemBernstein.abs_sub_le`.
