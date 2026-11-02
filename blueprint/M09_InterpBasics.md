# M09 — Interpolation basics: the interpolation constant, Beurling's Lemma 1, shifts, half-planes

**Lean files** (namespace `OCS`, all statements compiled, proofs `sorry` except one-liners):
- `OrtegaCerdaSeip/Interpolation/Basic.lean`: elementary properties of `IsInterpolatingWithConst`, **`beurling_lemma1`**, reflection, vertical shifts, restriction to `H^∞(ℂ^±_a)`;
- `OrtegaCerdaSeip/Interpolation/OpenMapping.lean`: the weighted model `bernsteinWeighted τ` of `𝓑_τ` (a closed subspace of `ℂ →ᵇ ℂ`), **`exists_isInterpolatingWithConst`** (open mapping theorem).

**Paper:** §1, p. 401 (completeness of `𝓑_τ`), §2, p. 403 (restriction to `H^∞(ℂ^±_a)`, interpolation constant, Lemma 1), p. 407 (vertical shifts, used again in M13/M14).

**Depends on:**
- M00 (`Defs.lean`): `MemBernstein`, `IsExpTypeLE`, `IsInterpolating`, `IsInterpolatingWithConst`.
- M02 (exact names): `MemBernstein.add`, `MemBernstein.const_mul`, `MemBernstein.sub`, `MemBernstein.exists_bound`, `MemBernstein.norm_le`, `MemBernstein.norm_mul_exp_le`, `memBernstein_of_norm_le`, `MemBernstein.mul_cexp`, `MemBernstein.comp_sub`, `MemBernstein.norm_comp_sub_I_mul_le`, `MemBernstein.norm_mul_cexp_le_of_le_im`, `MemBernstein.norm_mul_cexp_le_of_im_le`, `IsExpTypeLE.of_bound` (and, alternatively to §1.6.2, `MemBernstein.exists_tendsto_of_cauchy`).
- Mathlib:
  - open mapping: `ContinuousLinearMap.exists_preimage_norm_le` (`Analysis/Normed/Operator/Banach.lean`: `(f : E →SL[σ] F) (surj : Surjective f) : ∃ C > 0, ∀ y, ∃ x, f x = y ∧ ‖x‖ ≤ C * ‖y‖`, `E`, `F` complete), `LinearMap.mkContinuous`;
  - `ℓ^∞`: `lp`, `Memℓp`, `memℓp_infty_iff`, `memℓp_infty`, `lp.norm_apply_le_norm` (`p ≠ 0`), `lp.norm_le_of_forall_le` (`0 ≤ C`), the instance `lp.completeSpace`;
  - bounded continuous functions: `BoundedContinuousFunction` (`ℂ →ᵇ ℂ`, scope `BoundedContinuousFunction`), `BoundedContinuousFunction.norm_coe_le_norm`, `BoundedContinuousFunction.norm_le`, `BoundedContinuousFunction.ofNormedAddCommGroup` / `mkOfBound`;
  - completeness of a closed subset: `IsClosed.completeSpace_coe` (`Topology/UniformSpace/UniformEmbedding.lean`, instance-implicit `[hs : IsClosed s]`);
  - holomorphic limits: `TendstoLocallyUniformlyOn.differentiableOn` (`Analysis/Complex/LocallyUniformLimit.lean`), `tendstoLocallyUniformlyOn_iff_forall_isCompact`;
  - reflection: `DifferentiableAt.conj_conj` (`Analysis/Calculus/Deriv/Star.lean`), `Complex.norm_conj`, `Complex.conj_im`;
  - exponentials: `Complex.norm_exp`, `Complex.exp_add`, `Real.exp_le_exp`.

**Exported to:** M10 (`exists_isInterpolatingWithConst`, `IsInterpolatingWithConst.one_le`, `.image_conj`, `.exists_hInf_upper`), M11 (`beurling_lemma1`, `.nonneg`, `.subset`, `isInterpolatingWithConst_empty`, `exists_isInterpolatingWithConst`), M14 (vertical shifts `IsInterpolating.image_add_ofReal_mul_I`, `isInterpolating_image_add_ofReal_mul_I_iff`), M15 (`beurling_lemma1` is a main statement: `Main.lean` must re-export it, not redeclare it).

**Flag (general lemmas that belong to M02).** `memBernstein_zero` (the zero function is in `𝓑_τ` for **every** `τ`; M02's `memBernstein_const` needs `0 ≤ τ`) and `MemBernstein.conj_comp_conj` are declared in `Interpolation/Basic.lean`; they could move to `Bernstein/Basic.lean`.

---

## 0. The paper

Read from the 300-dpi page images (pp. 401, 403).

**p. 401.** "the Phragmén–Lindelöf principle implies `|f(z)| ≤ ‖f‖_{L^∞(ℝ)} e^{τ|Im z|}` for all functions `f ∈ 𝓑_τ` and `z ∈ ℂ`. (This inequality also shows that `𝓑_τ` is complete with respect to the `L^∞(ℝ)`-norm.)"

"We say that a sequence `Λ` of distinct points in the complex plane is an *interpolating sequence for `𝓑_τ`* if the interpolation problem `f(λ_k) = a_k` has a solution `f ∈ 𝓑_τ` whenever the sequence `{a_k}` satisfies the compatibility condition `sup_k |a_k| e^{−τ|Im λ_k|} < +∞`."

**p. 403, first paragraph.** "If `Λ` is an interpolating sequence for `𝓑_τ`, then `Λ ∩ ℂ⁺_a` is an interpolating sequence for the space `H^∞(ℂ⁺_a)` of bounded analytic functions in `ℂ⁺_a`. To see this, consider `Λ' = ℂ⁺_a ∩ Λ`. For any bounded sequence `{c_k}` set `a_k = c_k e^{−iτλ'_k}`. Clearly `sup_k |a_k| e^{−τ Im λ'_k} < ∞`, and therefore there is a function `g ∈ 𝓑_τ`, such that `g(λ'_k) = a_k`. The function `f = g e^{irz}` is bounded in `ℂ⁺_a` and solves `f(λ'_k) = c_k`. Likewise, it is clear that `Λ ∩ ℂ⁻_a` is an interpolating sequence for `H^∞(ℂ⁻_a)`." (Sic: `e^{irz}` for `e^{iτz}`; `e^{−τ Im λ'_k}` without absolute value.) Here (p. 402) `ℂ⁺_a = {Im z > a}`, `ℂ⁻_a = {Im z < a}`.

**p. 403, third paragraph.** "Before stating these lemmas, we need to recall that if `Λ` is interpolating, there exists a positive constant `K` such that `f(λ_k) = a_k` can be solved with `‖f‖ ≤ K sup_k |a_k| e^{−τ|Im λ_k|}`; this follows from an argument based on the open mapping theorem. The smallest such constant `K` is called the *interpolation constant* of `Λ`, and we denote it by `K(Λ)`. Moreover, for every `x ∈ ℝ` we set `ρ(x, Λ) = sup_φ |φ(x)|`, where `φ` ranges over all functions `φ ∈ 𝓑_τ` such that `φ(λ) = 0`, `λ ∈ Λ` and `|φ(x)| ≤ 1`, `x ∈ ℝ`. Beurling's lemmas, which we state without proofs, are the following.

**Lemma 1.** *If `x ∈ ℝ∖Λ`, then `K(Λ ∪ {x}) ≤ (1 + 2K(Λ))/ρ(x, Λ)`.*"

(Lemma 2 is the hypothesis `BeurlingLemma2`, M00/M11.)

**p. 407** (used in M13/M14): "we may assume `η_k ≠ 0`" — a vertical shift of `Λ`; see NOTEBOOK N-22.

---

## 1. Detailed proof

Notation: `h_f(z) = |f(z)| e^{−τ|Im z|}`. `IsInterpolatingWithConst τ Λ K` (M00) reads: for all `a : ℂ → ℂ` and `M : ℝ` with `|a(w)| e^{−τ|Im w|} ≤ M` on `Λ`, some `f ∈ 𝓑_τ` has `f = a` on `Λ` and `|f(x)| ≤ K M` on `ℝ`.

### 1.1 Junk values and monotonicity (`Basic.lean`)

The quantifier over **all** `M` has a consequence for `Λ = ∅`: the hypothesis is vacuous, so `M = −1` forces `‖f(x)‖ ≤ −K`, i.e. `K ≤ 0`, and `M = 1` forces `K ≥ 0`. Hence `IsInterpolatingWithConst τ ∅ K ⟺ K = 0`. For non-empty `Λ`, every admissible `M` is `≥ 0` (it bounds a norm), and the predicate is monotone in `K`.

**Lemma 1.1.1 (`IsInterpolatingWithConst.isInterpolating`, proved).** Forget the constant.

**Lemma 1.1.2 (`IsInterpolatingWithConst.nonneg`, proved).** `0 ≤ K`. *Proof.* `a = 0`, `M = 1`: some `f` has `0 ≤ |f(0)| ≤ K`. ∎

**Lemma 1.1.3 (`IsInterpolatingWithConst.one_le`).** `0 ≤ τ`, `Λ ≠ ∅` ⇒ `1 ≤ K`.
*Proof.* Pick `w ∈ Λ`; let `a(w) = 1`, `a = 0` elsewhere (classical `if`), `M = e^{−τ|Im w|} > 0`. The bound holds (`0 ≤ M` off `w`). We get `f ∈ 𝓑_τ`, `f(w) = 1`, `|f| ≤ K e^{−τ|Im w|}` on `ℝ`. Phragmén–Lindelöf (M02 `MemBernstein.norm_le`): `1 = |f(w)| ≤ K e^{−τ|Im w|} e^{τ|Im w|} = K`. ∎

**Lemma 1.1.4 (`isInterpolatingWithConst_empty`, proved).** `IsInterpolatingWithConst τ ∅ 0` (with `f = 0`, `memBernstein_zero`, for every `τ`).

**Lemma 1.1.5 (`IsInterpolatingWithConst.mono`).** `Λ ≠ ∅`, `K ≤ K'` ⇒ constant `K'`. *Proof.* Given `a, M`, the hypothesis at a point of `Λ` gives `M ≥ 0`, so `KM ≤ K'M`. ∎

**Lemma 1.1.6 (`IsInterpolatingWithConst.subset`).** `Λ' ⊆ Λ`, `Λ' ≠ ∅` ⇒ `IsInterpolatingWithConst τ Λ' K`.
*Proof.* Given `a, M` admissible on `Λ'` (so `M ≥ 0`), put `a' = Λ'.indicator a`. On `Λ'` the bound is the hypothesis, on `Λ ∖ Λ'` it is `0 ≤ M`. The interpolant of `a'` on `Λ` interpolates `a` on `Λ'`. ∎ (The hypothesis `Λ' ≠ ∅` cannot be dropped: `K(∅) = 0` only.)

### 1.2 Beurling's Lemma 1 (`Basic.lean`)

**Theorem 1.2 (`beurling_lemma1`, exactly as in `comparator/statements.lean`).** Let `0 < c`, `0 ≤ K`, `IsInterpolatingWithConst τ Λ K`, `φ ∈ 𝓑_τ`, `φ = 0` on `Λ`, `|φ| ≤ 1` on `ℝ`, `c ≤ |φ(x)|` (`x ∈ ℝ`). Then `insert x Λ` is interpolating with constant `(1 + 2K)/c`.

*Proof.* Let `a, M` with `|a(w)| e^{−τ|Im w|} ≤ M` on `insert x Λ`.
1. At `w = x` (`Im x = 0`): `|a(x)| ≤ M`; in particular `M ≥ 0`.
2. The hypothesis restricts to `Λ`; `hΛ` gives `f ∈ 𝓑_τ`, `f = a` on `Λ`, `|f| ≤ KM` on `ℝ`. (If `Λ = ∅` then `K = 0` and `f = 0`; nothing changes.)
3. `φ(x) ≠ 0` (`|φ(x)| ≥ c > 0`). Put `g = f + ((a(x) − f(x))/φ(x)) φ`. Then `g ∈ 𝓑_τ` (`MemBernstein.const_mul`, `MemBernstein.add`), `g = f = a` on `Λ` (`φ = 0` there), `g(x) = a(x)`.
4. On `ℝ`: `|g(y)| ≤ KM + (|a(x)| + |f(x)|)/|φ(x)| · |φ(y)| ≤ KM + (M + KM)/c`.
5. `c ≤ |φ(x)| ≤ 1` (x real), so `KM ≤ KM/c` (`KM ≥ 0`). Hence `|g(y)| ≤ (KM + M + KM)/c = (1 + 2K)M/c`. ∎

If `x ∈ Λ`, then `φ(x) = 0 < c`, contradicting `hφx`; so the paper's `x ∉ Λ` is automatic. The paper's `ρ(x, Λ)` is a supremum; the formal statement takes a witness `φ` with `|φ(x)| ≥ c`, which is how Lemma 1 is used (M11, with `c` from `BeurlingLemma2`).

### 1.3 Reflection (`Basic.lean`)

**Lemma 1.3.1 (`MemBernstein.conj_comp_conj`).** `f ∈ 𝓑_τ ⇒ f*(z) := conj(f(z̄)) ∈ 𝓑_τ`.
*Proof.* Entire: `DifferentiableAt.conj_conj` at `z̄` (rewrite `conj (conj z) = z`). Type: `|f*(z)| = |f(z̄)| ≤ C e^{(τ+ε)|z̄|} = C e^{(τ+ε)|z|}`. On `ℝ`: `f*(x) = conj f(x)`. ∎

**Lemma 1.3.2 (`IsInterpolatingWithConst.image_conj`).** `IsInterpolatingWithConst τ (conj '' Λ) K`.
*Proof.* Given `a, M` on `conj '' Λ`, put `b(w) = conj(a(w̄))`. For `w ∈ Λ`: `|b(w)| e^{−τ|Im w|} = |a(w̄)| e^{−τ|Im w̄|} ≤ M`. Let `f` interpolate `b` on `Λ`, `|f| ≤ KM` on `ℝ`. Then `f*` interpolates `a` on `conj '' Λ` (`f*(w̄) = conj(f(w)) = conj(b(w)) = a(w̄)`) and `|f*(x)| = |f(x)| ≤ KM`. ∎

### 1.4 Vertical shifts (`Basic.lean`)

Write `Λ_a := (· + ia) '' Λ` (the form of M03's `IsTwoSidedCarlesonSeq.image_add_ofReal_mul_I`).

**Lemma 1.4.1 (`IsInterpolatingWithConst.image_add_ofReal_mul_I`).** `0 ≤ τ`: `Λ_a` is interpolating with constant `K e^{2τ|a|}`.
*Proof.* Let `d, M` be admissible on `Λ_a`. Define `b(w) = d(w + ia)` on `Λ`. Since `|Im(w + ia)| ≤ |Im w| + |a|`, i.e. `−τ|Im w| ≤ −τ|Im(w + ia)| + τ|a|`:
`|b(w)| e^{−τ|Im w|} ≤ |d(w + ia)| e^{−τ|Im(w+ia)|} e^{τ|a|} ≤ M e^{τ|a|}`.
Let `f` interpolate `b` with `|f| ≤ K M e^{τ|a|}` on `ℝ`. Put `F(z) = f(z − ia)`: `F ∈ 𝓑_τ` (M02 `MemBernstein.comp_sub`), `F(w + ia) = f(w) = d(w + ia)`, and by M02 `MemBernstein.norm_comp_sub_I_mul_le` (bound `KMe^{τ|a|}` on `ℝ`; `x − ia = x − I·a`): `|F(x)| ≤ K M e^{τ|a|} e^{τ|a|} = K e^{2τ|a|} M`. ∎

**Lemma 1.4.2 (`IsInterpolating.image_add_ofReal_mul_I`).** Same without constants: data bounded by `M` on `Λ_a` give data bounded by `Me^{τ|a|}` on `Λ`; shift the interpolant.

**Lemma 1.4.3 (`isInterpolating_image_add_ofReal_mul_I_iff`).** `(⇐)` is 1.4.2. `(⇒)`: apply 1.4.2 with `−a` to `Λ_a`; `(· + i(−a)) '' Λ_a = Λ` (`Set.image_image`, `add_neg_cancel_right`-type simp). ∎

### 1.5 Restriction to `H^∞` of half-planes (`Basic.lean`)

**Lemma 1.5.1 (`IsInterpolatingWithConst.exists_hInf_upper`).** `0 ≤ τ`, `0 ≤ M`, `|c(w)| ≤ M` for `w ∈ Λ ∩ ℂ⁺_a`. Then some entire `g` has `g = c` on `Λ ∩ ℂ⁺_a` and `|g(z)| ≤ K e^{2τ|a|} M` for `Im z ≥ a`.
*Proof.*
1. Data: `d(w) = c(w) e^{−iτw}` if `a < Im w`, `d(w) = 0` otherwise. Since `|e^{−iτw}| = e^{τ Im w}` (`Complex.norm_exp`; `Re(−iτw) = τ Im w`), `|d(w)| e^{−τ|Im w|} = |c(w)| e^{τ(Im w − |Im w|)} ≤ |c(w)| ≤ M` (`τ ≥ 0`), and `0 ≤ M` off `ℂ⁺_a`. This is the paper's `a_k = c_k e^{−iτλ'_k}`; the printed condition `sup |a_k| e^{−τ Im λ'_k} < ∞` dominates the required one since `−|y| ≤ −y`.
2. `f ∈ 𝓑_τ`, `f = d` on `Λ`, `|f| ≤ KM` on `ℝ`.
3. `g(z) = f(z) e^{iτz}` is entire; M02 `MemBernstein.norm_mul_cexp_le_of_le_im` (bound `KM` on `ℝ`) gives `|g(z)| ≤ KM e^{2τ|a|}` for `a ≤ Im z`. For `a < 0` the factor `e^{2τ|a|}` is needed (NOTEBOOK N-17).
4. `g(w) = c(w) e^{−iτw} e^{iτw} = c(w)` on `Λ ∩ ℂ⁺_a` (`Complex.exp_add`, `exp_zero`). ∎

**Lemma 1.5.2 (`IsInterpolatingWithConst.exists_hInf_lower`).** Same with `d(w) = c(w) e^{iτw}` (`|e^{iτw}| = e^{−τ Im w}`, and `−Im w − |Im w| ≤ 0`), `g = f e^{−iτz}`, M02 `MemBernstein.norm_mul_cexp_le_of_im_le`. (Alternatively: Lemma 1.5.1 for `conj '' Λ` and Lemma 1.3.2, then reflect `g`.) ∎

`0 ≤ M` is needed: if `Λ ∩ ℂ⁺_a = ∅` and `M < 0`, the hypothesis is vacuous but no `g` has `|g| ≤ K e^{2τ|a|} M < 0` (for `K > 0`).

### 1.6 The interpolation constant (`OpenMapping.lean`)

**The weighted model.** `bernsteinWeighted τ ⊆ ℂ →ᵇ ℂ` is the set of `g` with `g(z) = f(z) e^{−τ|Im z|}` for some `f ∈ 𝓑_τ` (definition with real proofs of the submodule axioms: `MemBernstein.add`, `memBernstein_zero`, `MemBernstein.const_mul`). For `g ↔ f`: `‖g‖ = sup_ℂ h_f = sup_ℝ |f|` (Phragmén–Lindelöf, M02 `MemBernstein.iSup_eq`), the paper's norm; we only need `|f(x)| = |g(x)| ≤ ‖g‖` (`norm_coe_le_norm`). The weighted model has two advantages over "restrictions to `ℝ` in `ℝ →ᵇ ℂ`": the evaluation at `λ ∉ ℝ` is just `g(λ)` (no choice of the entire extension, no identity theorem for linearity), and the norm is the supremum over `ℂ`.

**Lemma 1.6.1 (`exists_mem_bernsteinWeighted`).** `0 ≤ τ`, `f ∈ 𝓑_τ` ⇒ `z ↦ f(z) e^{−τ|Im z|}` is a bounded continuous function (bound: `M` with `|f| ≤ M` on `ℝ`, by M02 `MemBernstein.norm_mul_exp_le`; continuity: `hf.1.continuous` times `Real.continuous_exp ∘ …`), which lies in `bernsteinWeighted τ`. Construct it with `BoundedContinuousFunction.ofNormedAddCommGroup` (or `mkOfBound`). ∎

**Lemma 1.6.2 (`isClosed_bernsteinWeighted`, completeness, p. 401).** `0 ≤ τ` ⇒ `bernsteinWeighted τ` is closed.
*Proof.* `isClosed_iff_clusterPt`, or sequentially (`ℂ →ᵇ ℂ` is a metric space: `isClosed_of_closure_subset` + `mem_closure_iff_seq_limit`). Let `g_n ∈ bernsteinWeighted τ`, `g_n = f_n e^{−τ|Im|}`, `g_n → g`. Put `F(z) = g(z) e^{τ|Im z|}`.
1. `f_n → F` locally uniformly: on a compact `L ⊆ ℂ`, `|Im z| ≤ R_L`, so `|f_n(z) − F(z)| = |g_n(z) − g(z)| e^{τ|Im z|} ≤ ‖g_n − g‖ e^{τR_L}` (`BoundedContinuousFunction.dist_coe_le_dist`). Use `tendstoLocallyUniformlyOn_iff_forall_isCompact` (`U = univ`, open).
2. `F` is entire: `TendstoLocallyUniformlyOn.differentiableOn` (`f_n` entire, eventually `DifferentiableOn`).
3. `|F(z)| ≤ ‖g‖ e^{τ|Im z|}`, so `F ∈ 𝓑_τ` (M02 `memBernstein_of_norm_le`).
4. `g(z) = F(z) e^{−τ|Im z|}` (`exp` cancels), so `g ∈ bernsteinWeighted τ`. ∎

(Alternative: M02 `MemBernstein.exists_tendsto_of_cauchy`, applied to `f_n` — uniformly Cauchy on `ℝ` since `|f_n(x) − f_m(x)| = |g_n(x) − g_m(x)|`; its limit `f` satisfies `|f_n(z) − f(z)| ≤ ε e^{τ|Im z|}`, hence `g_n → f e^{−τ|Im|}` in `ℂ →ᵇ ℂ` and `g = f e^{−τ|Im|}` by uniqueness of limits.)

**Lemma 1.6.3 (`completeSpace_bernsteinWeighted`).** `(isClosed_bernsteinWeighted hτ).completeSpace_coe` — the lemma has an instance-implicit `IsClosed` argument: `haveI := isClosed_bernsteinWeighted hτ; exact IsClosed.completeSpace_coe` (possibly `inferInstanceAs` to match `↥(bernsteinWeighted τ)` with the `Set` coercion). ∎

**Theorem 1.6.4 (`exists_isInterpolatingWithConst`, p. 403).** `0 ≤ τ`, `IsInterpolating τ Λ` ⇒ `∃ K ≥ 0, IsInterpolatingWithConst τ Λ K`.
*Proof.*
1. **`Λ = ∅`:** `K = 0` (Lemma 1.1.4).
2. **The map.** `E = bernsteinWeighted τ` (complete, 1.6.3), `F = lp (fun _ : Λ ↦ ℂ) ∞` (complete, `lp.completeSpace`). `T g = (g(w))_{w ∈ Λ}`: `Memℓp` by `memℓp_infty` (`|g(w)| ≤ ‖g‖`); linear (pointwise); `‖Tg‖ ≤ ‖g‖` (`lp.norm_le_of_forall_le (norm_nonneg _)`). `T := LinearMap.mkContinuous … 1 …`.
3. **Surjective.** For `y ∈ F` define `a(z) = y⟨z, h⟩ e^{τ|Im z|}` if `h : z ∈ Λ`, `0` otherwise (`dite`). Then `|a(w)| e^{−τ|Im w|} = |y(w)| ≤ ‖y‖` (`lp.norm_apply_le_norm ENNReal.top_ne_zero`). `IsInterpolating` gives `f ∈ 𝓑_τ`, `f = a` on `Λ`. `g := f e^{−τ|Im|} ∈ E` (1.6.1) and `T g = y`.
4. **Open mapping.** `ContinuousLinearMap.exists_preimage_norm_le T surj`: `∃ C > 0, ∀ y, ∃ g, Tg = y ∧ ‖g‖ ≤ C‖y‖`. Take `K = C`.
5. **The constant.** Let `a, M` be admissible; `Λ ≠ ∅` gives `M ≥ 0`. `y(w) := a(w) e^{−τ|Im w|}` has `‖y‖ ≤ M` (`lp.norm_le_of_forall_le`). Take `g` with `Tg = y`, `‖g‖ ≤ C M`, and `f ∈ 𝓑_τ` with `g = f e^{−τ|Im|}` (membership). Then `f(w) e^{−τ|Im w|} = a(w) e^{−τ|Im w|}`, so `f(w) = a(w)` (`exp ≠ 0`), and `|f(x)| = |g(x)| ≤ ‖g‖ ≤ CM` on `ℝ`. ∎

**Corollary (`isInterpolating_iff_exists_isInterpolatingWithConst`, proved from 1.6.4 and 1.1.1).**

---

## 2. Lean statements

Namespace `OCS`; `open MeasureTheory Metric Set Complex Filter Topology`, `open scoped ENNReal NNReal ComplexConjugate` (and `BoundedContinuousFunction` in `OpenMapping.lean`, for `→ᵇ`). Proved: `memBernstein_zero`, `IsInterpolatingWithConst.isInterpolating`, `.nonneg`, `isInterpolatingWithConst_empty`, the submodule `bernsteinWeighted`, `isInterpolating_iff_exists_isInterpolatingWithConst`; everything else `sorry`.

### 2.1 `Interpolation/Basic.lean` (imports `OrtegaCerdaSeip.Bernstein.PhragmenLindelof`)

```lean
namespace OCS

/-! ## Two facts about `𝓑_τ` that belong to M02 -/

/-- The zero function lies in every `𝓑_τ`, for every real `τ` (M02's `memBernstein_const` needs
`0 ≤ τ`).  Used for the junk value `K(∅) = 0`. -/
theorem memBernstein_zero (τ : ℝ) : MemBernstein τ (fun _ ↦ (0 : ℂ)) :=
  ⟨differentiable_const _, fun _ _ ↦ ⟨0, fun _ ↦ by simp⟩, ⟨0, fun _ ↦ by simp⟩⟩

/-- Reflection: `f ∈ 𝓑_τ ⇒ f*(z) = conj (f (conj z)) ∈ 𝓑_τ` (`DifferentiableAt.conj_conj`;
`|f*(z)| = |f(z̄)|`, `|z̄| = |z|`, `f*(x) = conj (f x)` on `ℝ`). -/
theorem MemBernstein.conj_comp_conj {τ : ℝ} {f : ℂ → ℂ} (hf : MemBernstein τ f) :
    MemBernstein τ (fun z ↦ conj (f (conj z))) := by
  sorry

/-! ## Beurling's Lemma 1 (p. 403) -/

/-- **Beurling's Lemma 1** (p. 403; quoted without proof in the paper, proved here):
`K(Λ ∪ {x}) ≤ (1 + 2K(Λ)) / ρ(x, Λ)`, with `ρ(x, Λ) ≥ c` witnessed by `φ`. -/
theorem beurling_lemma1 {τ K c : ℝ} (hc : 0 < c) (hK : 0 ≤ K) {Λ : Set ℂ} {x : ℝ}
    (hΛ : IsInterpolatingWithConst τ Λ K) {φ : ℂ → ℂ} (hφ : MemBernstein τ φ)
    (hφ0 : ∀ w ∈ Λ, φ w = 0) (hφ1 : ∀ y : ℝ, ‖φ y‖ ≤ 1) (hφx : c ≤ ‖φ x‖) :
    IsInterpolatingWithConst τ (insert (x : ℂ) Λ) ((1 + 2 * K) / c) := by
  sorry

section Const

variable {τ K : ℝ} {Λ : Set ℂ}

/-! ## Elementary properties of the interpolation constant -/

theorem IsInterpolatingWithConst.isInterpolating (h : IsInterpolatingWithConst τ Λ K) :
    IsInterpolating τ Λ := fun a ⟨M, hM⟩ ↦
  let ⟨f, hf, hfa, _⟩ := h a M hM
  ⟨f, hf, hfa⟩

/-- An interpolation constant is nonnegative (apply the definition to `a = 0`, `M = 1`). -/
theorem IsInterpolatingWithConst.nonneg (h : IsInterpolatingWithConst τ Λ K) : 0 ≤ K := by
  obtain ⟨f, -, -, hf⟩ := h 0 1 (fun _ _ ↦ by simp)
  exact (norm_nonneg _).trans ((hf 0).trans (mul_one K).le)

/-- For non-empty `Λ`, `K ≥ 1`: interpolate `1` at one point `w`, with `M = e^{-τ|Im w|}`, and
apply Phragmén–Lindelöf at `w`. -/
theorem IsInterpolatingWithConst.one_le (hτ : 0 ≤ τ) (h : IsInterpolatingWithConst τ Λ K)
    (hne : Λ.Nonempty) : 1 ≤ K := by
  sorry

/-- The junk value: `∅` is interpolating with constant `0` (and only with `0`). -/
theorem isInterpolatingWithConst_empty (τ : ℝ) : IsInterpolatingWithConst τ ∅ 0 :=
  fun _ _ _ ↦ ⟨fun _ ↦ 0, memBernstein_zero τ, fun _ h ↦ h.elim, fun _ ↦ by simp⟩

/-- Monotonicity in the constant (for non-empty `Λ`, where every admissible `M` is `≥ 0`). -/
theorem IsInterpolatingWithConst.mono (h : IsInterpolatingWithConst τ Λ K) (hne : Λ.Nonempty)
    {K' : ℝ} (hKK' : K ≤ K') : IsInterpolatingWithConst τ Λ K' := by
  sorry

/-- A non-empty subset of an interpolating set is interpolating with the same constant (extend the
data by `0`). -/
theorem IsInterpolatingWithConst.subset (h : IsInterpolatingWithConst τ Λ K) {Λ' : Set ℂ}
    (hsub : Λ' ⊆ Λ) (hne : Λ'.Nonempty) : IsInterpolatingWithConst τ Λ' K := by
  sorry

/-! ## Reflection and vertical shifts (pp. 403, 407) -/

/-- Reflection: `conj '' Λ` is interpolating with the same constant (`f ↦ conj ∘ f ∘ conj`). -/
theorem IsInterpolatingWithConst.image_conj (h : IsInterpolatingWithConst τ Λ K) :
    IsInterpolatingWithConst τ (conj '' Λ) K := by
  sorry

/-- **Vertical shifts.**  `Λ + ia` is interpolating with constant `K e^{2τ|a|}`: the data on `Λ`
grow by at most `e^{τ|a|}` in the weighted norm, and `f(· − ia)` loses another `e^{τ|a|}` on `ℝ`
(M02 `MemBernstein.norm_comp_sub_I_mul_le`). -/
theorem IsInterpolatingWithConst.image_add_ofReal_mul_I (hτ : 0 ≤ τ)
    (h : IsInterpolatingWithConst τ Λ K) (a : ℝ) :
    IsInterpolatingWithConst τ ((fun w ↦ w + (a : ℂ) * I) '' Λ) (K * Real.exp (2 * τ * |a|)) := by
  sorry

theorem IsInterpolating.image_add_ofReal_mul_I (hτ : 0 ≤ τ) (h : IsInterpolating τ Λ) (a : ℝ) :
    IsInterpolating τ ((fun w ↦ w + (a : ℂ) * I) '' Λ) := by
  sorry

/-- `Λ` is interpolating iff `Λ + ia` is. -/
theorem isInterpolating_image_add_ofReal_mul_I_iff (hτ : 0 ≤ τ) (a : ℝ) :
    IsInterpolating τ ((fun w ↦ w + (a : ℂ) * I) '' Λ) ↔ IsInterpolating τ Λ := by
  sorry

/-! ## Restriction to `H^∞` of half-planes (p. 403) -/

/-- **Restriction to `H^∞(ℂ⁺_a)`** (p. 403).  Bounded data `c` on `Λ ∩ ℂ⁺_a` are interpolated by
an entire `g` (namely `g = f e^{iτz}`, `f ∈ 𝓑_τ` interpolating `c(λ) e^{-iτλ}`), bounded by
`K e^{2τ|a|} M` on the closed half-plane `Im z ≥ a`. -/
theorem IsInterpolatingWithConst.exists_hInf_upper (hτ : 0 ≤ τ)
    (h : IsInterpolatingWithConst τ Λ K) (a : ℝ) (c : ℂ → ℂ) {M : ℝ} (hM : 0 ≤ M)
    (hc : ∀ w ∈ Λ, a < w.im → ‖c w‖ ≤ M) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧
      (∀ z : ℂ, a ≤ z.im → ‖g z‖ ≤ K * Real.exp (2 * τ * |a|) * M) ∧
      ∀ w ∈ Λ, a < w.im → g w = c w := by
  sorry

/-- **Restriction to `H^∞(ℂ⁻_a)`** (p. 403): `g = f e^{-iτz}`. -/
theorem IsInterpolatingWithConst.exists_hInf_lower (hτ : 0 ≤ τ)
    (h : IsInterpolatingWithConst τ Λ K) (a : ℝ) (c : ℂ → ℂ) {M : ℝ} (hM : 0 ≤ M)
    (hc : ∀ w ∈ Λ, w.im < a → ‖c w‖ ≤ M) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧
      (∀ z : ℂ, z.im ≤ a → ‖g z‖ ≤ K * Real.exp (2 * τ * |a|) * M) ∧
      ∀ w ∈ Λ, w.im < a → g w = c w := by
  sorry

end Const

end OCS
```

### 2.2 `Interpolation/OpenMapping.lean` (imports `OrtegaCerdaSeip.Interpolation.Basic`)

```lean
namespace OCS

/-- `𝓑_τ` in the weighted model: `{g = f e^{-τ|Im z|} : f ∈ 𝓑_τ}` as a subspace of `ℂ →ᵇ ℂ`. -/
def bernsteinWeighted (τ : ℝ) : Submodule ℂ (ℂ →ᵇ ℂ) where
  carrier := {g | ∃ f : ℂ → ℂ, MemBernstein τ f ∧ ∀ z, g z = f z * Real.exp (-τ * |z.im|)}
  add_mem' := by
    rintro g₁ g₂ ⟨f₁, hf₁, h₁⟩ ⟨f₂, hf₂, h₂⟩
    exact ⟨f₁ + f₂, hf₁.add hf₂, fun z ↦ by simp [h₁, h₂, add_mul]⟩
  zero_mem' := ⟨fun _ ↦ 0, memBernstein_zero τ, fun z ↦ by simp⟩
  smul_mem' := by
    rintro c g ⟨f, hf, h⟩
    exact ⟨fun z ↦ c * f z, hf.const_mul c, fun z ↦ by simp [h, mul_assoc]⟩

variable {τ : ℝ}

/-- Every `f ∈ 𝓑_τ` gives an element of the weighted model (bounded by Phragmén–Lindelöf). -/
theorem exists_mem_bernsteinWeighted (hτ : 0 ≤ τ) {f : ℂ → ℂ} (hf : MemBernstein τ f) :
    ∃ g ∈ bernsteinWeighted τ, ∀ z, g z = f z * Real.exp (-τ * |z.im|) := by
  sorry

/-- **Completeness of `𝓑_τ`** (p. 401): the weighted model is closed in `ℂ →ᵇ ℂ`. -/
theorem isClosed_bernsteinWeighted (hτ : 0 ≤ τ) :
    IsClosed (bernsteinWeighted τ : Set (ℂ →ᵇ ℂ)) := by
  sorry

theorem completeSpace_bernsteinWeighted (hτ : 0 ≤ τ) : CompleteSpace (bernsteinWeighted τ) := by
  sorry

/-- **The interpolation constant** (p. 403, open mapping theorem). -/
theorem exists_isInterpolatingWithConst (hτ : 0 ≤ τ) {Λ : Set ℂ} (h : IsInterpolating τ Λ) :
    ∃ K : ℝ, 0 ≤ K ∧ IsInterpolatingWithConst τ Λ K := by
  sorry

theorem isInterpolating_iff_exists_isInterpolatingWithConst (hτ : 0 ≤ τ) (Λ : Set ℂ) :
    IsInterpolating τ Λ ↔ ∃ K : ℝ, IsInterpolatingWithConst τ Λ K :=
  ⟨fun h ↦ (exists_isInterpolatingWithConst hτ h).imp fun _ hK ↦ hK.2,
    fun ⟨_, hK⟩ ↦ hK.isInterpolating⟩

end OCS
```

**Edge cases checked.**
- `K(∅) = 0` only (§1.1): hence `Λ.Nonempty` in `mono`, `subset`, `one_le`; `isInterpolatingWithConst_empty` with `K = 0`.
- `beurling_lemma1` holds for `Λ = ∅` (then `K = 0`) and needs no `x ∉ Λ`.
- `exists_hInf_upper/lower` need `0 ≤ M` (§1.5) and `0 ≤ τ` (M02).
- `image_add_ofReal_mul_I` holds for every sign of `M`, every `a`; `0 ≤ τ` for M02's shift bound.
- `exists_isInterpolatingWithConst` needs `0 ≤ τ` (Phragmén–Lindelöf in 1.6.1, exponential type in 1.6.2); for `τ < 0`, `𝓑_τ = {0}`.
- `bernsteinWeighted τ` is a `Submodule ℂ (ℂ →ᵇ ℂ)` for every `τ` (no hypothesis), because `memBernstein_zero` holds for every `τ`.

---

## 3. Notes for NOTEBOOK

Checked against NOTEBOOK.md (N-01–N-27): N-12 (Lemmas 1, 2 without proof) and N-17 (completeness, the factor `e^{2τ|a|}`) already cover part of this module and are not repeated.

- **p. 403 (T).** "The function `f = g e^{irz}`": `r` is a misprint for `τ`; it is `f = g e^{iτz}` (`|e^{iτz}| = e^{−τ Im z}` cancels the growth of `g` in `ℂ⁺_a`).
- **p. 403 (T, harmless).** "Clearly `sup_k |a_k| e^{−τ Im λ'_k} < ∞`": the compatibility condition has `e^{−τ|Im λ'_k|}`. The printed quantity equals `sup |c_k|` and dominates the required one (`−|y| ≤ −y`), so the conclusion is right.
- **p. 403 (T, notation).** In the definition of `ρ(x, Λ)`, "`|φ(x)| ≤ 1`, `x ∈ ℝ`" reuses the letter `x` of the fixed point; it means `sup_ℝ |φ| ≤ 1`.
- **p. 403 (G), the interpolation constant.** "This follows from an argument based on the open mapping theorem." The argument needs:
  - a Banach space model of `𝓑_τ` (completeness, p. 401 and N-17). We use `{f e^{−τ|Im z|}}` as a closed subspace of `ℂ →ᵇ ℂ`; its norm is `sup_ℝ |f|` by Phragmén–Lindelöf;
  - the target `ℓ^∞(Λ)` via `c_λ = a_λ e^{−τ|Im λ|}`;
  - for `Λ = ∅` the statement is trivial; with the formal definition (all real `M`) the only constant is `0`.

  The constant is then the norm of a right inverse given by the open mapping theorem (`ContinuousLinearMap.exists_preimage_norm_le`). (D: weighted model.)
- **p. 403 (G), Lemma 1 (complements N-12).** The proof is two lines (§1.2): `g = f + (a(x) − f(x)) φ/φ(x)`. The factor `2` comes from `|f(x)| ≤ K M` and the absorption `KM ≤ KM/ρ` uses `ρ(x, Λ) ≤ 1` (since `x ∈ ℝ`). The hypothesis `x ∉ Λ` is automatic when `ρ(x, Λ) > 0`. Formally `ρ(x, Λ) ≥ c` is replaced by a witness `φ` with `|φ(x)| ≥ c` (D).
- **pp. 403, 407 (S), vertical shifts.** `Λ + ia` is interpolating with `K(Λ + ia) ≤ e^{2τ|a|} K(Λ)` (Lemma 1.4.1): the weights change by `e^{τ|a|}` and the shifted interpolant by another `e^{τ|a|}` on `ℝ`. This is what N-22 needs for the interpolation side.
- **p. 403 (D), `H^∞` restriction.** Formally the `H^∞(ℂ⁺_a)` interpolant is entire (`g = f e^{iτz}`), bounded on the closed half-plane `Im z ≥ a` by `K e^{2τ|a|} sup|c|`; "interpolating for `H^∞(ℂ⁺_a)`" is never stated as a separate predicate.

---

## 4. Implementation notes

### 4.1 API notes

- **`IsInterpolatingWithConst` as a function.** It unfolds to `∀ a M, … → ∃ f, …`; apply it as `h a M hM`. Dot notation works on hypotheses stated with the predicate (`hK.nonneg`), not on unfolded ones.
- **`dite` data.** For `a(z) = if h : z ∈ Λ then y ⟨z, h⟩ * … else 0` use `dif_pos`/`dif_neg` (decidability by `classical`).
- **`lp` with `p = ∞`.** `lp (fun _ : Λ ↦ ℂ) ∞`; elements are subtypes of `∀ i, ℂ`; build with `⟨fun w ↦ g w, memℓp_infty ⟨‖g‖, by rintro _ ⟨w, rfl⟩; exact g.norm_coe_le_norm w⟩⟩`. `lp.norm_apply_le_norm` needs `(∞ : ℝ≥0∞) ≠ 0` (`ENNReal.top_ne_zero`).
- **The CLM.** `LinearMap.mkContinuous (f : E →ₗ[ℂ] F) 1 (fun g ↦ …)`; linearity `map_add'`, `map_smul'` by `ext; simp`.
- **Submodule coercions.** `g : bernsteinWeighted τ` is `⟨g, hg⟩`; `(g : ℂ →ᵇ ℂ) z`. `‖(g : bernsteinWeighted τ)‖ = ‖(g : ℂ →ᵇ ℂ)‖` (`Submodule.coe_norm`, `rfl`).
- **Reflection.** `DifferentiableAt.conj_conj : DifferentiableAt 𝕜 f x → DifferentiableAt 𝕜 (conj ∘ f ∘ conj) (conj x)`; evaluate at `x := conj z`, `Complex.conj_conj`.
- **Exponentials.** `Complex.norm_exp : ‖exp z‖ = Real.exp z.re`; `(I * τ * z).re = −τ z.im`; `Complex.exp_add`, `Complex.exp_neg`, `mul_inv_cancel₀ (Complex.exp_ne_zero _)`.

### 4.2 Estimated size

| Lemma | Lines |
|---|---|
| §1.1 (`one_le`, `mono`, `subset`) | 50 |
| §1.2 `beurling_lemma1` | 40 |
| §1.3 reflection (2 lemmas) | 45 |
| §1.4 vertical shifts (3 lemmas) | 75 |
| §1.5 half-planes (2 lemmas) | 70 |
| §1.6.1–1.6.3 model, closedness, completeness | 75 |
| §1.6.4 open mapping | 80 |
| **Total** | **≈ 435** |

### 4.3 Risks

Low to moderate.
- The only nontrivial analysis is the closedness of `bernsteinWeighted` (locally uniform limits), which Mathlib supports directly, and Phragmén–Lindelöf (M02, still `sorry` there).
- The open mapping step is bookkeeping with `lp`, `Submodule` coercions and `LinearMap.mkContinuous`; the risk is elaboration friction, not mathematics.
- **Doubts about the main statements.** `beurling_lemma1` (comparator statement) is true as stated: no hypothesis `x ∉ Λ` is needed, `0 ≤ K` is assumed (it is also automatic), and `Λ = ∅` is consistent with the junk value `K(∅) = 0` (§1.2).

### 4.4 Implementation record (branch `impl/impl-m09`, 2026-11-02)

All 15 `sorry`s of `Interpolation/{Basic,OpenMapping}.lean` are proved (11 + 4). No frozen statement was changed: `scripts/check_statements.py reviewed-m09-m11 .` prints `OK`. Axioms of `beurling_lemma1` and `exists_isInterpolatingWithConst`: `propext`, `Classical.choice`, `Quot.sound` only. Size: 450 lines in the two files (265 inserted), against the estimate of ≈ 435.

**Reused.** Referee rv3's scratch proofs, essentially verbatim: `T1.lean` for `beurling_lemma1` (`hc1 : c ≤ 1` moved into the `hKM` step) and `T2.lean` for `exists_isInterpolatingWithConst` (`dif_pos` → `↓reduceDIte`, `haveI` → `have`).

**Helpers added** (in `OCS`, `Basic.lean`):
- `norm_mul_exp_le_of_add_ofReal_mul_I`. It is the weight bound under a vertical shift, `|c| e^{−τ|Im(w + ia)|} ≤ M ⇒ |c| e^{−τ|Im w|} ≤ M e^{τ|a|}` (`abs_add_le`, `nlinarith`), and is shared by Lemmas 1.4.1 and 1.4.2.
- `isInterpolatingWithConst_empty_iff : IsInterpolatingWithConst τ ∅ K ↔ K = 0`. This is the "only with `0`" of §1.1, from referee rv3's `T1.lean` (`M = −1`).

**Deviations from §1 / §4.1.**
- §1.5.1–1.5.2 (half-planes): both are proved directly with the data `c(w) e^{∓iτw}` (`if a < Im w`), not through reflection. The weight bound is `e^{τ Im w} e^{−τ|Im w|} ≤ 1` (`Real.exp_le_one_iff`, `le_abs_self` / `neg_abs_le`). The final bounds are M02 `norm_mul_cexp_le_of_le_im` / `norm_mul_cexp_le_of_im_le`.
- §1.6.2 (closedness): direct route. We use `isClosed_of_closure_subset` and `mem_closure_iff_seq_limit`, then `choose` the `f_n`. On a compact `L`, `IsCompact.isBounded.exists_norm_le` gives `|Im z| ≤ ‖z‖ ≤ R`, and `Metric.tendstoUniformlyOn_iff` with `BoundedContinuousFunction.dist_coe_le_dist` gives `|f_n(z) − F(z)| ≤ dist(u_n, g) e^{τR}`. Then come `tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ` and `TendstoLocallyUniformlyOn.differentiableOn`. Membership is M02 `memBernstein_of_norm_le` with the bound `‖g‖`. M02's `exists_tendsto_of_cauchy` is not used.
- §1.6.3: `have := isClosed_bernsteinWeighted hτ; exact IsClosed.completeSpace_coe`. No `inferInstanceAs` is needed (the `Submodule` and `Set` coercions agree up to instance unification).
- §1.6.1: `BoundedContinuousFunction.ofNormedAddCommGroup`; continuity by `fun_prop` once `hf.1.continuous` is in context.

**Mathlib v4.35 pitfalls met.**
- `if_pos` / `dif_pos` are deprecated (in favour of `ite_eq_left` / `dite_eq_left`). Inside `simp only`, use `hw, ↓reduceIte` / `hw, ↓reduceDIte`.
- `intro x - h` is not accepted (the `-` pattern needs `rintro`).
- The style linter `linter.style.haveILetI` flags `haveI` for a `Prop`. A plain `have` of an `IsClosed`/`CompleteSpace` hypothesis is picked up by instance search afterwards.
