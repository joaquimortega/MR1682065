# Formalization notebook

**Source:** J. Ortega-Cerdà and K. Seip, *Multipliers for entire functions and an interpolation problem of Beurling*, J. Funct. Anal. **162** (1999), 400–415 (MR1682065). Page numbers are the journal's.

This notebook records what we noticed in the source while formalizing it: mistakes, gaps, clarifications, simplifications and deliberate divergences.

**Verification.** Every claim about what the paper prints was checked against 300-dpi (in places 400-dpi) renders of the publisher's PDF. A first reading at 110 dpi missed the bar in `σ(z,ζ) = |z−ζ|/(1+|z−ζ̄|)` on p. 401; entries affected by that misreading have been withdrawn. The PDF's text layer is not trusted for formulas.

**Entry types:**
- **E**: erratum (false as printed);
- **G**: gap or implicit step;
- **T**: typo;
- **S**: simplification;
- **X**: generalization;
- **D**: formalization divergence.

**Status:**
- **open**: noticed while writing the blueprint, not yet independently checked;
- **confirmed**: checked by an independent referee agent and/or by the formalization (stated in the entry).

---

## §3: the multiplier lemma and the function `H_A`

### N-01 (E, confirmed by referee rv2 and rv4) — p. 406, Lemma 3 (3): an additive constant
From (4), summing over `j`, `log|F| − U = Re ∫ H(t)/(z−t)² dt − ∫ H(t)/t² dt`. The holomorphic function with this real part is `∫ H/(z−t)² dt − c₀`, with `c₀ = ∫ H(t)/t² dt` real. So the identity on p. 407 gives `log F − U − iV = ∫ H/(z−t)² − c₀`. This is bounded by `π‖H‖_∞/|Im z| + |c₀|`, not by `π‖1/m‖_∞/|Im z|`.

(Referee rv4: the identity on p. 407 does print `−∫ H/t²`; the error is the next claim, "This identity implies (3)".)

**Fix.** Normalise `F` by the factor `e^{c₀}`. Lemma 3 only asserts the existence of `F`, so the statement is unaffected. (2) is unaffected (`≃`).

### N-02 (T, confirmed by the M12–M14 blueprint and referee rv4) — p. 408: the density `m` has the wrong normalisation
The paper sets `m = τ − ε − πw_A − πδ_A`. With `U_m` as in Lemma 3:
- `U_1(z) = ∫[log|1 − z/t| + (1 − χ_{[−1,1]}) Re(z/t)] dt = π|Im z|`;
- the Riesz measure of `U_m` is `2πm dx`, that of `Φ` is `2π(w_A + δ_A) dx` (p. 407), and that of `(τ−ε)|Im z|` is `2(τ−ε) dx`.

Harmonicity of `h = Φ + U_m − (τ−ε)|Im z|` therefore requires `m = (τ−ε)/π − w_A − δ_A`. This agrees with §5 (p. 412: "`U = ε|Im z| − log|F_{A'}/B^±|` for which `m = ε/π − m_{A'}`") and with the bounds `w_{A,R} ≤ (τ−3ε)/π`, `δ_{A,R} ≤ ε/π`, which give `m_R ≥ ε/π`.

### N-03 (T, confirmed by the M12–M14 blueprint and referee rv4) — p. 407: the averages `w_{A,R}`, `δ_{A,R}`
`w_{A,R}(x) = (1/R) ∫_{−R}^{R} w_A(x+t) dt` is twice the average of `w_A` over `[x−R, x+R]`. Since `∫ w_A = #` points (each Poisson kernel has mass 1), this average is about the density `≤ D⁺(Λ) = (τ−4ε)/π`. With the printed `1/R`, the claim `w_{A,R} ≤ (τ−3ε)/π` fails in general. It should be `1/(2R)` (same for `δ_{A,R}`).

### N-04 (E, confirmed by the M12–M14 blueprint and referee rv4) — p. 408: "`h` is bounded on the real axis"
Not justified, and false for `F_A` as printed. Write `λ = ξ + iη`, `P_s(t) = s/(π(t² + s²))`.
- The contribution of `λ` to `Φ` is `½ log((x−ξ)² + (|y|+|η|)²) − log|λ| + x ξ/|λ|²`, for `z = x + iy`.
- Its contribution to `U_m` is `−∫[log|1 − z/t| + (1−χ) Re(z/t)] P_{|η|}(t − ξ) dt`, by the Poisson identity `∫ log|z − t| P_s(t−ξ) dt = log|x + i|y| − ξ + is|`.
- Together they give `κ_λ x`, with `κ_λ = PV ∫_{−1}^{1} P_{|η|}(t − ξ) dt/t`.

So `h(z) = κ Re z + const` with `κ = Σ κ_λ`, and `κ ≠ 0` in general. For `Λ = {1 + i}`, `κ = (1/π) PV ∫_{−1}^{1} dt/(t((t−1)² + 1)) > 0`, so `h(x) = κx` is unbounded on ℝ.

**Fix.** Use the convergence factors `e^{z c_λ}`, `c_λ = ∫(1 − χ_{[−1,1]}(t)) P_{|η|}(t−ξ) dt/t`, in `F_A`. Equivalently, multiply `F_A` by `e^{−κz}`. Then `h` is constant, and (5) holds. Confirmed by the M12 blueprint, in a sharpened form: for the printed `F_A`, `h(z) = κ Re z` exactly (constant 0); with the corrected factors, `h ≡ 0`, proved per point without Liouville (`hasSum_suffPsi`).

### N-05 (G, confirmed by referee rv2 and rv4) — p. 408: the zero set in "`|H_A(z)| ≃ e^{(τ−ε)|Im z|} σ(z, Γ)`"
The estimate should refer to the zero set of `H_A`, i.e. `Λ` together with the perturbed `Γ` (see M13).

(An earlier version claimed that `F̃ = F ∏ (1 − z/(γ_k + iδ_k))/(1 − z/γ_k)` need not converge. That is wrong: each factor is `1 + z iδ_k/(γ_k(γ_k + iδ_k)(1 − z/γ_k)) = 1 + O(|z|/γ_k²)`, so the product converges absolutely. Refuted by the M06/M07 blueprint.)

### N-06 (remark, checked by referee rv2) — p. 405: "`Γ = {γ_k} ∌ 0`"
The printed `∌ 0` is correct notation for `0 ∉ Γ` (`γ_0 > 0` is the barycentre of `I_0 = [0, x_1)`); it is not a typo. Kept only because the low-resolution text layer garbles the symbol.

### N-35 (E, confirmed by referee rv4) — p. 408: "`|U_m − U_{m_R}| ≲ 1`"
False in general. The difference has a linear term. When `inf_k |η_k| = 0` it is moreover unbounded near the points `ξ_k`: the Poisson kernel of a low point is much more concentrated than its average. (Blueprint M12, P12-4.)

### N-36 (E, confirmed by referee rv4, with a caveat) — p. 408: estimate (5) when `Λ` approaches ℝ
- **Fails as printed.** The two-sided bound `|Φ + U_{m_R} − (τ−ε)|Im z|| ≲ 1` fails when `inf_k |η_k| = 0`.
- **Caveat (referee rv4).** (5) is only claimed where `dist(z, Γ)` is bounded below. So (5) itself fails only if, in addition, `dist(ξ_k, Γ)` stays bounded below along a subsequence with `η_k → 0`. This can happen; nothing in the construction prevents it.
- **A vertical shift cannot always repair it.** Take `Λ = {10^k + i r_k}`, with `(r_k)` an enumeration of ℚ with `|r_k| ≤ k`. It is separated (`σ ≥ 1/2`), two-sided Carleson, and has `D⁺ = 0`, but `inf_k |r_k + b| = 0` for every `b`.
- **What does hold is enough.**
  - `Ψ = Φ + U_m − (τ−ε)|Im z| ≤ C` everywhere.
  - `Ψ(λ₀) ≥ log min(1, 2|Im λ₀|) − C` on `Λ`.
  - The factor `min(1, 2|Im λ₀|)` cancels the `1/(2|Im λ₀|)` in `log|F_Λ'(λ₀)|`, which gives `|H'(λ₀)| ≳ e^{(τ−ε)|Im λ₀|}/(1 + |Im λ₀|)`. (Blueprint M12/M13, P12-5.)

### N-37 (G, revised after referee rv4) — p. 408: "here the second estimate is a consequence of the first"
This is true if the first estimate is stated with the actual zero set `Λ ∪ Γ̃` of `H_A`, not with `Γ`. The derivative bound then follows from the mean value property of `log|H/(z − λ_k)|` on a circle of radius `c·min(1, …)`. The real gap is that the paper never proves this corrected first estimate, see N-05 and N-36. The formalization computes `|H'(λ)|` directly from the product (M13).

### N-38 (G, confirmed by referee rv4) — p. 410: steps left implicit in the interpolation argument
- The holomorphy of `f = H u`: it is a removable singularity at the points of `Λ'`, by Weyl's lemma and `dslope`.
- The bound for `|H u|` on ℝ needs `|H(x)| ≲ |x − λ|` near the zeros, since Lemma 4 only bounds `|u(x)|` by `C(1 + Σ |c_λ|/|x − λ|)`, which is large when `x` is close to a point of `Λ` near ℝ.
- The exponential type of `H u`.
- The normal-family passage from finite `Λ'` to `Λ`. (M14, P14-2–P14-5.)

### N-39 (D, confirmed by referee rv4) — the averaging of `w_A` (p. 407)
The formalization replaces the box average `w_{A,R}` by a Poisson lift: points with `|Im λ| < A` are raised to height `|Im λ| + R`. This is `P_R * w_A`, by the semigroup law of the Poisson kernel. `δ_A` is left unaveraged. Every one-point term then has a sign (`T_λ ≤ 0`), which gives the upper bound on `Ψ` without second-order Taylor estimates. The paper's box average also works (M12 §1.10). Also `|δ_k| ≤ 1/2` instead of `≤ 1` for the perturbation of `Γ`, chosen by pigeonhole.

## §4: Lemma 4

### N-07 (G, confirmed by referee rv1) — p. 410: the properties of Jones' formula are quoted, not proved
The decay `O(|z|^{−2})` and the bound on a strip in terms of the Carleson constant are taken from [J]. On ℝ (and on the strip `0 ≤ Im z ≤ 2`, since the data live in `Im ≥ 10`), the bound reduces to the layer-cake inequality `∫ e^{−F(t)} dm(t) ≤ 1` for `F(t) = m((−∞, t])`. Here `m` is the push-forward of `(y + Im w)/|z − w̄|² d|σ|(w)` by `Im`. The remaining factor is `exp(∫_{Im w ≤ Im ζ} (Im ζ + Im w)/|ζ − w̄|² d|σ|) ≤ e^{C·Carleson}`. Formalized in M04 (no external hypothesis).

### N-08 (S/X, confirmed by referee rv1) — p. 409: `limsup = 0`
Lemma 4 states `limsup_{z→∞} |u(z)| e^{−ε|Im z|} < ∞`. The proof gives `= 0`: `|u₂| e^{−ε|Im z|} ≤ |v₁| = O(|z|^{−2})`, `u₁` tends to 0 by dominated convergence since `μ` is compactly supported, and `u₃` because `∂̄u₂ → 0` along the strips `1 ≤ |Im z| ≤ 2` (decay of `v₁`) and the kernel is integrable over horizontal strips. MR1949832 uses the `= 0` version (`OC.TheoremOCS`), which is proved here as `OCS.theoremOCS`.

### N-18 (T, confirmed by referee rv1) — p. 410: Jones' kernel
The denominator of the kernel is printed `(z − ζ)(z − ζ)`; it is `(z − ζ)(z − ζ̄)`. The residue at `z = ζ` is then `(2i/π) Im ζ/(ζ − ζ̄) = 1/π`, as needed for `∂̄v₁ = σ`.

### N-19 (T, confirmed by referee rv1) — p. 410: the sign in `u₂`
Since `∂̄v₁ = e^{iεz} dμ₂` in `ℂ⁺`, the upper half-plane term must be `u₂ = φ e^{−iεz} v₁`, not `φ e^{iεz} v₁` (and `φ e^{iεz} v₂` in the lower half-plane).

### N-20 (G, confirmed by referee rv1 and rv4) — p. 410: applying Lemma 4 to the interpolation measure
"The measure `μ = Σ (a_k/H'_Λ(λ_k)) δ_{λ_k}` satisfies the hypothesis of that lemma."
- **The hypothesis fails at small scales.** After the damping `e^{−ε|Im z|}`, the atoms have size about `1 + |Im λ_k|`. A point with `|Im λ_k| < r` therefore violates `|μ|(D(x, r)) ≤ K r` for small `r`.
- **When it matters.** The claim is literally true when `inf_k |Im λ_k| > 0`. The large-scale version is needed exactly because of N-36 (points of `Λ` approaching ℝ). (Referee rv4.)
- **Fix.** Every estimate in the proof of Lemma 4 only uses discs of radius `r ≥ 1`. The formalization proves `lemma4_strong` under this large-scale Carleson condition (`IsCarlesonLarge`) and applies it.
- **Normalisation.** With `∂̄(1/(πz)) = δ₀` (the normalisation of the paper's kernels), `f = H_Λ u` gives `f(λ_k) = a_k/π`. One must solve `∂̄u = π Σ (a_k/H'_Λ(λ_k)) δ_{λ_k}`.

### N-21 (withdrawn, refuted by referee rv2) — p. 407: "`‖δ_A‖_∞ → 0` … by the separation of `Λ`"
An earlier version of this entry claimed that separation alone does not give this. With the paper's `σ(z,ζ) = |z−ζ|/(1+|z−ζ̄|)`, separation includes pseudo-hyperbolic separation, and it does give `‖δ_A‖_∞ ≲ 1/A`. So the paper's justification is correct. (M03's `lintegral_abs_im_ge_le` proves the bound from the Carleson condition, which is also fine.)

### N-22 (G, confirmed by the M12–M14 blueprint and referee rv4) — p. 407: vertical shifts
The reduction "we may assume `η_k ≠ 0`" uses that separation, the Carleson condition and the density are stable under vertical shifts. For the Carleson condition this needs separation, since the shift changes `|Im λ|` by `|a|` for every point near ℝ. Not stated.

### N-23 (T, confirmed by referee rv2) — p. 406, identity (4): a sign
The correct identity is `∫_{x_j}^{x_{j+1}} log|1 − z/t| dμ(t) = ∫_{x_j}^{x_{j+1}} H(t)/t² dt − Re ∫_{x_j}^{x_{j+1}} H(t)/(z − t)² dt`, the opposite sign to the printed one; it was checked numerically. Correspondingly, the normalisation of N-01 multiplies `F` by `e^{−c₀}` relative to the corrected identity.

### N-24 (S, confirmed by referee rv2) — p. 406: the constant in (3)
`‖H‖_∞ ≤ max_j |I_j|/2 ≤ ‖1/m‖_∞/2`, so (3) holds with `π‖1/m‖_∞/(2|Im z|)`.

### N-25 (G, confirmed by referee rv2) — p. 407: "The Carleson condition implies `Σ |Im λ_k/λ_k²| < ∞`"
Also needs separation, to control the finitely many points near 0; and `F_A` also needs `Σ 1/|λ_k|² < ∞`, which comes from separation.

### N-26 (G, confirmed by referee rv2) — p. 406: "(4) immediately implies (2)"
This needs a split into the interval containing `Re z`, its neighbours, and the far intervals. The far ones are summed through `|∫ H/(z−t)²| ≤ ‖H‖_∞ ∫_{|t − Re z| ≥ 1} dt/|z−t|² ≤ 2‖H‖_∞`. The formalization makes the constants explicit (M07).

### N-27 (G/T, bullets 1–2 confirmed, bullet 3 revised by referee rv1) — pp. 409–410: Lemma 4's proof
- "A bounded solution `v₁` to `∂̄v₁ = e^{iεz} dμ₂` in `ℂ⁺`": Jones' solution is bounded on ℝ and on strips away from the support of `μ₂`, but not near atoms. Only the strip bound `0 ≤ Im z ≤ 2` is used; it is `(3/π) e^{12K}` (M04).
- "A strip of width one / width 2" means half-width: the cut-off `φ` is 0 for `|Im z| ≤ 1` and 1 for `|Im z| ≥ 2`.
- The correction `u₃` integrates over non-compact strips. Since the kernel `sin(εw)/(πεw²)` is integrable over horizontal strips, a bounded `∂̄u₂` already gives the weak equation and `limsup < ∞`; only the refinement `limsup = 0` (N-08) uses `∂̄u₂ → 0`. So there is no gap here (referee rv1).

### N-28 (T, found by referee rv1) — p. 409, Lemma 4: "the Carleson constant of `μ`"
"`C` depends only on `ε` and on the Carleson constant of `μ`" should read "of `e^{−ε|Im z|} dμ`": the hypothesis is that `e^{−ε|Im z|} dμ` is a two-sided Carleson measure, and `μ` itself need not be one.

## §6: sampling

### N-09 (T, confirmed by referee rv2) — pp. 413–414: normalisation of `D⁻`
"It is enough to show that `D⁻(Λ) ≥ τ`" and "assume … `D⁻(Λ) = τ − ε`" should read `τ/π` and `(τ − ε)/π`. Theorem 2 is stated with `D⁻ > τ/π`, and `G = ∏ sin(π(z−λ_k)/(R−2r))` has type `π n/(R−2r)`.

### N-10 (S, confirmed by referee rv2) — p. 413, Lemma 5: "for `σ(z,w) < 1`"
With `σ(z, w) = |z−w|/(1+|z−w̄|)` the restriction is unnecessary. The inequality holds for all `z, w`, with constant `4√2 e^{2τ}`.
- *Same closed half-plane:* Schwarz–Pick for `f e^{iτz}` on `{Im > −1}`.
- *Opposite half-planes:* split at ℝ.

Confirmed by referee rv2, who also gives a proof with constant `3e^{2τ}` using only the Cauchy estimate on discs of radius `1 + Im ζ` and the mean value inequality. (An earlier version of this entry called the condition vacuous. That rested on a misreading of `σ` from a low-resolution render: the denominator is `1 + |z − ζ̄|`, not `1 + |z − ζ|`.)

### N-11 (G, superseded by N-42) — p. 413: sufficiency in Theorem 2 is omitted
"We omit this part of the proof because it is in essence identical to Beurling's proof for real sequences." Not formalized in v1.0. Phase 2 proves it (N-42).

### N-13 (T, confirmed by referee rv2) — p. 412: the sampling inequality
The display has `e^{−τ|Im|}` on the left; it should be `e^{−τ|Im z|}`.

### N-14 (G, confirmed by referee rv2) — p. 413, Lemma 5: the Bernstein-type inequality and the subsequence
- The gradient bound `|∇(|f|e^{−τ|Im z|})| ≲ ‖f‖/(1+|Im z|)` is stated only where `f ≠ 0` and `Im z ≠ 0`. Integrating it along segments, including segments that cross ℝ, is not addressed. The formal proof uses `||g(z)| − |g(w)|| ≤ |g(z) − g(w)|` with `g = f e^{iτz}`, the mean value inequality on a closed half-plane, and a split at the real crossing point; this gives the Euclidean Lipschitz form. The form with the paper's `σ` needs the sharper Cauchy estimate `|g'(ζ)| ≤ e^{2τ}‖f‖/(1 + Im ζ)` (discs of radius `1 + Im ζ`); the constant is `3e^{2τ}` (referee rv2; Schwarz–Pick on `{Im > −1}` would give `4√2 e^{2τ}`). See N-10.
- "The bounded analytic function `f(z)e^{iτz}` in `ℂ⁺_{−1}`": its bound is `e^{2τ}‖f‖`, not `‖f‖`.
- How the separated subsequence is chosen is not said. We take a `σ`-maximal `η`-separated subset (Zorn) with `η = 1/(16(C+1)e^{2τ})`, `C` the sampling constant. It is sampling with constant `2C` (using the Bernstein inequality with the paper's `σ`, constant `8e^{2τ}`).

### N-15 (T/G, confirmed by referee rv2) — p. 414: the point `x*` and the order of choices
- `x*` is "the maximum of `|G(x)|` in the interval `[t+r, t+R−r)`", a half-open interval where a maximum need not be attained. Periodicity saves it: use the closed interval, which has length `R − 2r`, one period.
- `G(x*) ≠ 0` is needed and not stated. It holds because `G` has finitely many real zeros per period.
- `r` (the half-height) must be fixed first, with `r > C/δ`; then `R` and `t`. Also, for the fixed half-height, `liminf_R n⁻_r(R)/R ≤ D⁻(Λ)` because `D⁻` is a supremum over the half-height. "Since `r` can be chosen arbitrarily big" covers this.
- In `S_r(t,R)` the roles of the letters are swapped with respect to `n⁻_A(r)` (here `r` is the half-height), and `S_r` is half-open in `x`, while `n⁻` uses open rectangles. Harmless.

### N-16 (S, confirmed by referee rv2) — p. 414: separation is not needed for `D⁻ ≥ τ/π`
The contradiction argument becomes a quantitative counting bound: for every sampling `Λ` with constant `C`, every rectangle of half-height `A > C/δ` and width `R > 2A` contains at least `(τ−δ)(R−2A)/π` points. Hence `D⁻(Λ) ≥ τ/π` for every sampling sequence. Separation is used only to apply Beurling's stability theorem (for the strict inequality).

### N-17 (G, confirmed by referee rv2) — pp. 401, 403: standard steps used without comment
- Phragmén–Lindelöf for `𝓑_τ` needs the `ε`-trick: apply it to `f(z)e^{i(τ+ε)z}` and let `ε → 0`.
- Completeness of `𝓑_τ` (used for the interpolation constant on p. 403) needs that locally uniform limits of entire functions are entire, plus Phragmén–Lindelöf.
- p. 403, the restriction to `H^∞(ℂ^+_a)`: for `a < 0` the bound for `g e^{iτz}` on `ℂ^+_a` is `‖g‖e^{2τ|a|}`, not `‖g‖`.

## §2: necessity in Theorem 1

### N-12 (G, confirmed by referee rv3; caveat resolved in phase 2, N-40) — p. 403: Beurling's Lemmas 1 and 2 are stated without proof
Lemma 1 is elementary: add `(a_x − f(x)) φ/φ(x)` to an interpolant on `Λ`. It is proved here (`beurling_lemma1`).

Lemma 2 is used as the hypothesis `BeurlingLemma2`. In [B] the lemmas concern real sequences; the paper uses them for complex `Λ` without comment. **Caveat (referee rv3):** nothing in this project shows that `BeurlingLemma2`, the complex version, is true; the obvious derivations are circular. If it were false, `theorem1` and `theorem1_necessity_density` would hold vacuously, and comparator would still accept them. By contrast `BeurlingStability` is implied by Theorem 2 of the paper, so it is not vacuous if the paper is right.

**Resolved (phase 2).** Both `BeurlingLemma2` and `BeurlingStability` are now proved for complex sequences (`beurling_lemma2`, `beurling_stability`; N-40, N-41). `theorem1` and `theorem1_necessity_density` no longer take the hypothesis; the conditional versions are kept as `theorem1_of_beurlingLemma2` and `theorem1_necessity_density_of_beurlingLemma2`.

### N-29 (T, confirmed by referee rv3) — p. 403: two misprints in the restriction to `H^∞`
- `f = g e^{irz}` should be `f = g e^{iτz}`.
- `sup_k |a_k| e^{−τ Im λ'_k}` lacks the absolute value on `Im λ'_k`. This is harmless: the printed quantity dominates the required one.
- In the definition of `ρ(x, Λ)`, the condition `|φ(x)| ≤ 1, x ∈ ℝ` reuses the letter `x`, which already denotes the fixed point.

### N-30 (G, confirmed by referee rv3) — p. 403: the interpolation constant and "This statement is equivalent …"
- **The interpolation constant.** "An argument based on the open mapping theorem" is not given. The formalization models `𝓑_τ` isometrically as the closed subspace `{f e^{−τ|Im z|}}` of bounded continuous functions; the norms agree by Phragmén–Lindelöf. The target is `ℓ^∞(Λ)`.
- **The equivalence.** It is correct with the paper's `σ`, using the half-planes `ℂ^±_a` the paper mentions ("any half-plane"). Shifted half-planes are really needed: `{iε, −iε}` is separated in `ℂ⁺_0` and in `ℂ⁻_0` separately, while `σ(iε, −iε) → 0`. The values `a ∈ {−1, 0, 1}` suffice (M10).
- **Carleson's theorem.** Only its easy half is used: interpolating ⇒ uniformly separated ⇒ Carleson. It is proved here with finite Blaschke products and a stopping-time argument on boxes (M10).

### N-31 (withdrawn, refuted by referee rv3) — p. 404: "we remove the point from `Λ` closest to `x`"
An earlier version of this entry claimed that the step fails. It does not: `Λ` is `η`-separated (M10). If `λ₀` is the point closest to `x`, at distance `d₀`, every other point is at distance at least `max(d₀, η − d₀) ≥ η/2` from `x`, uniformly in `x`. So Lemma 2 applies with `δ = min(η/2, ·)`. The formalization's variant (remove the at most one point in `D(x, η/2)`, always add `Q+2` points) is a simplification, not a repair.

### N-32 (G, confirmed by referee rv3) — p. 404: placing the new real points
"We may add `Q+1` real points … at most at distance 1 from `x` … keeping a lower bound on the separating distance" needs a pigeonhole argument for the positions. The uniform interpolation constant comes from iterating Lemma 1 with Lemma 2 at each step: `K_{j+1} = (1 + 2K_j)/C(δ, K_j, τ)`. Not spelled out.

### N-33 (S, confirmed by referee rv3) — p. 405: the kernel bound in the averaging step
The pointwise bound `2(1 − |Im z|/s)⁺` integrated in `s` gives `2A − 2(log A + 1)|Im z|` only for `|Im z| ≥ 1`. The paper repairs this with the extra term over `S_1(x, R)`. The bound `∫ k_A ≥ 2(A − 1) − 2y log A`, valid for all `y ≥ 0`, removes that term and that use of separation (M11).

### N-34 (T, confirmed by referee rv3) — p. 404: subscripts
In `n_Λ(x, s)`, `m_Λ(x, s)` and `μ_Λ`, the subscript is `Λ` (the sequence), not the strip width `A`. The two letters look alike in print; checked at 300 dpi.

---

## Phase 2: Beurling's results for complex sequences

Source for this section: A. Beurling, *Collected Works*, vol. 2 (Birkhäuser 1989), Mittag-Leffler lectures 1977–78:
- Ch. IV, "Balayage of Fourier–Stieltjes transforms" (pp. 341–350);
- Ch. V, "Interpolation for an interval on ℝ¹" (pp. 351–365).

The paper's reference "[B, pp. 351–365]" is Ch. V. Its "Lemma 2 [B, p. 353]" is Beurling's Lemma 5, and its "[B, Theorem 4, p. 345]" is Ch. IV, Theorem 4. Beurling treats real sequences only.

### N-40 (G, confirmed by the formalization and referee rv5) — p. 403: Beurling's Lemma 2 holds for complex sequences
The paper applies Beurling's Lemma 2 to complex `Λ` without comment. In v1.0 it was the hypothesis `BeurlingLemma2`, with the caveat of N-12. It is now proved (`beurling_lemma2`, M18) by Beurling's argument.
- **Lemma 1.** `K₀` is lower semicontinuous under weak limits of translates.
- **Lemma 3.** An interpolating set is not a uniqueness set, so `ρ(x, Λ) > 0` off `Λ`.
- **Lemma 4.** Adding a point; this is `beurling_lemma1`.
- **Lemma 5.** Contradiction along a weak limit.

One step does not transfer verbatim. Beurling's Lemma 3 shows that an interpolating uniqueness set would be sampling ("balayage possible"), and that sampling survives the removal of one point. For the second claim he uses his density characterization of sampling (Ch. IV, Theorem 5), and its complex analogue is exactly what the paper leaves out. Here that step comes from the stability theorem (N-41) instead.
- The function `T(z) = csinc(δ(z−x₁))(z−w₁)/(x₁−w₁)` of type `δ` vanishes at the removed point.
- Sampling for `𝓑_{τ+δ}`, applied to `fT`, controls `f(x₁)` by the values of `f` on `Λ∖{w₁}` (`IsSamplingConst.diff_singleton`).

The interpolation half of Beurling's theory therefore rests on the sampling half, as in [B].

### N-41 (G/S, confirmed by the formalization and referee rv5) — p. 413: Beurling's stability theorem holds for complex sequences, and Hahn–Banach replaces balayage
The paper quotes the complex version of [B, Ch. IV, Thm 4] (`BeurlingStability`). It is now proved (`beurling_stability`, M17).

Beurling's proof uses three ingredients for real sequences:
- a duality between sampling and *balayage* of Fourier–Stieltjes transforms;
- conditions (α) and (β), the latter spectral synthesis for an interval;
- weak* limits of the balayage measures.

None of this is in Mathlib. For complex points the "measures" would also involve Poisson kernels. The proof only needs a much weaker fact:

  *if `Λ` is sampling with constant `C`, then `f ↦ f(x₀)` is represented on the decaying functions of `𝓑_τ` (those with `|f(z)|e^{-τ|Im z|} → 0`) by an `ℓ¹(Λ)` vector of norm `≤ C`.*

This is Hahn–Banach on `ℓ^∞(Λ)`, with no Fourier analysis at all. The approximants `f((1−1/j)z)·csinc(τz/2j)²` are decaying and converge boundedly to `f`, so a representation on a weak limit `Λ*` extends to all of `𝓑_τ` by dominated convergence. Hence `Λ*` is sampling with the same constant (Beurling's Ch. IV, Theorem 1).

**Order of limits.** The weak limit is taken first, then `j → ∞` with the coefficients fixed. Suprema cannot replace the linear representation: `f_j` and `f` differ on `Λ*` at distance `≈ j`.

Stability then follows exactly as in [B]. If it failed, normal families along an ultrafilter would produce a nonzero `g ∈ 𝓑_τ` vanishing on a weak limit of translates.

Referee rv5 also found a shorter route, and the code uses it (`isDecayingSamplingConst_ulimSet`, I-18). For decaying `f` the sampling inequality passes directly to weak limits, by W2 and the Lipschitz bound. Hahn–Banach is then needed only once, on the limit set.

### N-42 (G, confirmed by the formalization) — p. 413: the omitted sufficiency in Theorem 2 (supersedes N-11)
"We omit this part of the proof because it is in essence identical to Beurling's proof for real sequences." Confirmed: it is now proved (`theorem2_sufficiency`, M19) by Beurling's Ch. IV, Theorem 3 (⇐) and Theorem 5.
- If `Λ' ⊆ Λ` is separated with `D⁻(Λ') > τ/π` and `Λ'` is not sampling, normal families give a nonzero `g ∈ 𝓑_τ` vanishing on a weak limit `Λ*` of translates of `Λ'`.
- `Λ*` inherits the lower rectangle counts (heights grow by 1, widths shrink by 1).
- Jensen's formula on discs centred on `ℝ` then forces `g ≡ 0`.

For complex sets the only change is the counting. Points in `rect(x−(ρ−A), 2(ρ−A), A) ⊆ D̄(x, ρ)` are counted, and Jensen's sum is bounded below by geometric layering, `log(R/ρ) ≥ log(1/q)·#{k ≤ N : ρ ≤ Rq^k}`. With `q = 1 − ε`, `q^N < ε`, this gives the sharp constant `2dR(1 − O(ε))` against `2τR/π`.

`theorem2` now states the full equivalence.

---

## Implementation notes

### I-01 — Mathlib v4.35 naming (M03)
- `mul_le_mul_right h a : a*b ≤ a*c` and `mul_le_mul_left h a : b*a ≤ c*a`: no primes, with left/right swapped compared with older Mathlib (the same for `add_le_add_left/right`).
- `le_or_lt` is now `le_or_gt`; `Set.mem_setOf_eq` is deprecated in favour of `Set.mem_ofPred_eq`.
- `dirac_apply'` must be written `Measure.dirac_apply'`.
- `Infinite.exists_subset_card_eq` must be written `Set.Infinite.…`, to avoid a clash with the root `Infinite` class.

### I-02 — Unused hypotheses in frozen statements (M03)
`setOf_lt_poisson_eq_ball` does not need its hypothesis `lam < 1/t`: for `lam ≥ 1/t` both sides are empty. Renaming it to `_h` would have changed the frozen statement text, so the linter was at first silenced with `have _ := h`. The lint pass of 2026-11-04 removed this and every other such workaround (`have _ := h`, `_h` binders, `set_option linter.… false`): the unused hypotheses were deleted from the statements and the callers updated.

### I-03 — Stale `.olean`s (M03)
`lake env lean File.lean` reads the old `.olean`s of edited imports; run `lake build` on the edited import first.

### I-04 — Lean pitfalls met in M04 (Jones' formula)
- **Measure binding.** In `∫⁻ ζ, ∫⁻ z in Q, f ∂ρ` the `∂ρ` binds to the *inner* integral; write `∫⁻ ζ, (∫⁻ z in Q, f) ∂ρ`. Without the parentheses the measure silently moves to the inner integral, and the only symptom is a confusing type mismatch.
- **Unused instance arguments in frozen statements.** Three frozen statements carry an `[IsFiniteMeasure ρ]` that their proofs do not use (`jonesPot_nonneg`, `jonesPot_self_le`, `jonesPot_eq_toReal`). Using `omit` would have changed the statements, so the section at first set `set_option linter.unusedSectionVars false`; the lint pass of 2026-11-04 replaced this by `omit [IsFiniteMeasure ρ] in` on these three statements.
- **Mathlib v4.35 renames:** `ofReal_norm_eq_enorm` → `ofReal_norm`; `push_neg` → `push Not`; `hasDerivAt_integral_of_dominated_loc_of_deriv_le` now takes a neighbourhood `s ∈ 𝓝 x₀` instead of an `ε`.
- **`ring`.** It cannot prove identities with products inside inverses; it works after `simp only [div_eq_mul_inv, mul_inv]`.
- **Heartbeats.** A one-step `unfold` + `exact` continuity proof hit the heartbeat limit; splitting it into small `have`s fixed it.
- **Measurability and Tonelli** (the layer-cake lemma, 1.1.1 and 1.1.4):
  - `Measure.le_map_apply` together with inner regularity avoids measurability side conditions;
  - Tonelli is applied to the indicator of `{(a, s) | f a < s}`, which is measurable by `Monotone.measurable`.

### I-05 — Mathlib v4.35 naming (M02)
- `Finset.prod_le_prod` is now the ordered-monoid lemma (the old `prod_le_prod'`); the version with nonnegativity hypotheses is `Finset.prod_le_prod₀`.
- `Set.Infinite.diff` is deprecated in favour of `Set.Infinite.sdiff`.
- `TendstoLocallyUniformly.tendsto_at` does not exist; use `(tendstoLocallyUniformlyOn_univ.2 h).tendsto_at (mem_univ z)`.
- `FirstCountableTopology C(ℂ, ℂ)` is found by instance search, so the subsequence form of the normal-family lemma takes about ten lines.

### I-06 — Self-shadowing in dot-notation lemmas (M02)
Inside the proof of `MemBernstein.iSup_le`, the bare name `iSup_le` refers to the theorem being defined; write `_root_.iSup_le`. The same happens with `abs_sub_le` inside `MemBernstein.abs_sub_le`.

### I-07 — The Bernstein-type inequality with the paper's `σ` (M02; N-10, N-14)
The formal proof follows referee rv2's route: the Cauchy estimate on discs of radius `1 + Im ζ` plus the mean value inequality, constant `3e^{2τ}` (opposite half-planes: `2e^{2τ}`). It is stated with `8e^{2τ}`. Only Mathlib tools are needed; Mathlib has no half-plane Schwarz–Pick lemma.

### I-08 — Mathlib v4.35 API notes (M06, canonical products)
- **Renames.** `Set.union_diff_cancel` → `Set.union_sdiff_cancel`; `Set.diff_subset` → `Set.sdiff_subset`; `DifferentiableOn.fun_finset_prod` → `DifferentiableOn.fun_finsetProd`.
- **Products of functions.** `HasDerivAt.mul` is stated for the function product `c * d`; the version for `fun y ↦ c y * d y` is `HasDerivAt.fun_mul`.
- **`tprod_singleton`** only rewrites with the function given explicitly.
- **`HasProdLocallyUniformlyOn`** is a `def`: convert it with `hasProdLocallyUniformlyOn_iff_tendstoLocallyUniformlyOn` before `.differentiableOn`.
- **Heartbeats.** An anonymous constructor containing `summable_inv_sq.comp_injective …` hit the heartbeat limit at `whnf`; `have := …; exact this` fixed it.
- **Small syntax points.** `filter_upwards … with a ⟨h1, -⟩` is rejected (use `_`); `π` needs `open Real`.
- **The convergence estimate** for genus-one factors is a pointwise bound `|f − 1| ≤ 9|z/a|² + 2|z(c_a − 1/a)|` (for small arguments). It gives a summable majorant on discs without exponential factors.

### I-09 — Lean pitfalls met in M08 (Lemma 5, Theorem 2)
- **`ENNReal.ofReal_mul`.** `rw [ENNReal.ofReal_mul C.2]` fails for `C : ℝ≥0`: the pattern `ofReal (C.val * ?)` does not match `ofReal (↑C * B)`. Use `C.coe_nonneg`.
- **`norm_sub_rev`.** Without arguments it rewrites the first match and can undo an earlier rewrite; give explicit arguments.
- **Bounded suprema `⨆ w ∈ Λ', …`.** Give `le_iSup₂` the function explicitly: `le_iSup₂ (f := fun w (_ : w ∈ Λ') ↦ …) w hw`.
- **Zorn.** `zorn_subset` with upper bound `⋃₀ c` also covers the empty chain; maximality is used through `Maximal.eq_of_subset`.

### I-10 — Lean pitfalls met in M09
- `if_pos`/`dif_pos` are deprecated (`ite_eq_left`/`dite_eq_left`); inside `simp only` use `hw, ↓reduceIte` or `↓reduceDIte`.
- The style linter flags `haveI` for a `Prop`; a plain `have` of an `IsClosed`/`CompleteSpace` fact is still found by instance search.
- `intro x - h` is rejected; the `-` pattern needs `rintro`.
- The open-mapping proof of the interpolation constant and the proof of Beurling's Lemma 1 are the referee's scratch proofs (rv3), used almost verbatim.

### I-11 — M06 (Blaschke products): techniques and pitfalls
- **The division lemma** (`|f| ≤ ‖f‖ |B|` after dividing by a finite Blaschke product) avoids the maximum principle on rectangles:
  - a Schwarz lemma in `ℂ⁺`, via a Möbius map and Mathlib's `Complex.dist_le_div_mul_dist_of_mapsTo_ball`, which needs no `M ≥ 0`;
  - division by one factor, with `Complex.differentiableOn_dslope` for the removable singularity;
  - induction on the `Finset`.
- **Poisson bound.** A full-scale layer-cake version gives `2C` (the frozen statement keeps `5C`). The Blaschke condition for separated Carleson sequences follows from M03's bounds without dyadic shells.
- **Pitfalls.**
  - `Finset.prod_le_one₀` is the version for nonnegative reals (`Finset.prod_le_one` is the ordered-monoid lemma).
  - `simpa` on `HasProdUniformlyOn` fails on mismatched `CommMonoid ℂ` instance paths; `simp only … at h; exact h` works.
  - Anonymous constructors into `def`-Props can hit `whnf` heartbeat limits.
  - Binder types in `fun w _ ↦ …` inside `fun_finsetProd` must be annotated.

### I-12 — M10: the easy half of Carleson's theorem, and pitfalls
- **Necessity without Carleson's theorem.** The necessity of separation and of the Carleson condition is proved without quoting Carleson's interpolation theorem:
  - divide the extremal functions by finite Blaschke products, which gives uniform separation;
  - run a stopping-time argument over boxes on finite sums;
  - treat the lower half-plane through the `conj` image.
- **Coercions in `ENNReal.ofReal_sum_of_nonneg (fun w _ ↦ …)`.** Over a `Finset ↥S`, Lean takes `w : ℂ` through the coercion; write `fun (w : ↥S) _ ↦ …`.
- **`private` names.** `private` does not avoid a clash with an imported public declaration of the same name, so generic helpers carry an `_aux` suffix.
- **A transient segfault.** One parallel `lake build` crashed (exit 139) on an unrelated file; a rerun succeeded.

### I-13 — M11 (density necessity): techniques and pitfalls
- **The averaged Jensen kernel.** `k_A(u, y) = k_A(u + y, 0)` for `u, y ≥ 0`, so `∫₀^A k_A(·, y) ≥ ∫₀^A k_A(·, 0) − y log A = A − 1 − y log A` (by `integral_log`). No case split on `y` is needed (cf. N-33).
- **Jensen's formula.** Mathlib's formula (`AnalyticOnNhd.circleAverage_log_norm`) is used with the divisor lemmas `MeromorphicOn.AnalyticOnNhd.divisor_apply` and `divisor_nonneg`; use the full names or `open MeromorphicOn`. Finiteness of the order comes from `analyticOrderAt_ne_top_of_isPreconnected`. The circle-average lemmas are in namespace `Real`.
- **`limsup` in `ℝ≥0∞`.** `limsup (u + v) ≤ limsup u + limsup v` on `atTop : Filter ℝ` cannot use `ENNReal.limsup_add_le`, which needs `CountableInterFilter`. Use `ENNReal.le_of_forall_pos_le_add`; `le_add_of_forall_lt` needs an `AddCommGroup`.
- **Other pitfalls.**
  - `rw [Finset.sum_filter]` rewrites the first filtered sum; pass the predicate explicitly.
  - `Finset.card_nsmul_le_sum` needs explicit arguments.
  - `Set.inter_union_diff` is deprecated in favour of `Set.inter_union_sdiff`.

### I-14 — M14 (Theorem 1 sufficiency): techniques and pitfalls
- **Integrals against the finite interpolation measure** use Mathlib's `integral_sum_dirac`, which has no integrability side conditions. The Cauchy kernel is written `c_λ/(π(z − λ))`, so the copied `integral_holo_mul_dbar_div` applies verbatim; this is the factor `π` of N-20.
- **The type of `f = H u`** comes from a bound off a compact set (`mem_cocompact`) plus `IsCompact.exists_bound_of_continuousOn`; no explicit radius is needed.
- **Pitfalls.**
  - `rw` sees through local definitions made with `set`; give the pattern explicitly.
  - `gcongr` on `a*b*c ≤ d*e*f` pairs factors by syntactic shape; use `mul_le_mul` when the grouping differs.
  - After `tsum_fintype`, use `Finset.tsum_subtype'` for sums over `↥(↑s : Set ℂ)`.
  - `LocallyIntegrable.smul` concludes about the function `c • f`.
  - With `open scoped Classical`, `simp only [h, ↓reduceIte]` needs the hypothesis literally in the form of the `if`.

### I-15 — M07 (Lemma 3): techniques and pitfalls
- **The Peano identity (4)** is proved without differentiating `H`, since `m` is only measurable. It uses a Taylor formula with integral remainder and a swap of integration over a triangle (`Ioc × Ioc`, via indicators).
- **The normalising constant.** `multLogConst_eq` identifies the constant `c₀` (N-01, N-23): for every `j`, `E_j(log|·|) = −∫_{I_j} H/t²`. The proof lets `z = iε → 0⁺` in the per-interval identity, with dominated convergence on both sides; it needs the bound `|H_j(x)| ≤ (b/2)·min((x−x_j)², (x_{j+1}−x)²)`.
- **Pitfalls.**
  - `Equiv.Set.congr` is deprecated in favour of `Set.equivOfEq`.
  - `HasDerivAt.mul` and `.pow` are about pointwise `Pi` products; after `convert`, use `funext; simp only [Pi.mul_apply]; ring`.
  - `continuous_id.intervalIntegrable` produces `id t`; name the function explicitly.
  - `positivity [h]` accepts extra hypotheses.
  - `@[to_additive]` lemmas such as `Summable.tsum_le_tsum` are not found by `grep`, which only shows the multiplicative source.

### I-16 — M13 (the function `H_Λ`): techniques and pitfalls
- **The density step (Lemma 1.2) without the layer-cake formula.**
  - Group the points in blocks `nL ≤ |Re λ − t| < (n+1)L`, each covered by two rectangles.
  - On a block, `P_{|η|+R} ≤ (1 + A/R) P_R(nL)`.
  - Then `Σ_n P_R(nL) ≤ 1/(πR) + 1/(2L)` by telescoping `arctan`.
- **The perturbation of `Γ`** is chosen by rounding. The candidate heights are `−½ + j/(N+1)`, and each point of `Λ` rules out only one of them. `Γ`, `Γ̃` and `Γ_ℂ` are indexed by `ℤ`, and the product identity for `F̃` follows from `HasProd.unique`.
- **Pitfalls.**
  - `Measurable.ennreal_tsum` → `Measurable.tsum`; `Set.image_diff` → `Set.image_sdiff`.
  - `Set.mem_sdiff` clashes with `Filter.mem_sdiff` under `open Filter`.
  - The argument of `zero_le` is implicit.
  - `(Equiv.subRight k).tsum_eq` on concrete real expressions hits the heartbeat limit; prove the lemma for an abstract constant and instantiate it.
  - `field_simp` may close the goal by itself.
- **Merge note.** A `private` helper `multGammaC_eq_range` in M13 clashed with the public lemma of the same name in M07; `private` does not shield against imported names (I-12). The M13 copy was removed.

### I-17 — M12 (potentials): techniques and pitfalls
- **The semigroup law of the Poisson kernel** is proved with real partial fractions and one explicit primitive; the degenerate case is handled by continuity.
- **The principal value `c(s, ξ)`.** On `(0, 1]` the symmetrised integrand equals `4sξ/(π((t−ξ)²+s²)((t+ξ)²+s²))`, which has a smooth primitive. No limit is needed, and the bound has constant `8/π` (the frozen statement has 11).
- **The Poisson identity** `∫ log|z − t| P_s(t − ξ) dt = log|x + i|y| − ξ + is|` uses Fubini and dominated convergence as the height tends to `∞`. Mathlib's `cauchyPDFReal` gives `∫ P = 1`.
- **The one-sided estimates** use a single Carleson measure `Σ(1 + |Im λ|) δ_λ` and the Poisson bound at heights `1` and `|η₀| + 1`, uniformly in `λ₀`.
- **Pitfalls.**
  - `linarith` fails on atoms containing `1 ^ 2`.
  - `gcongr` can split `a + b ≤ (a + b) + c` wrongly.
  - `field_simp`, `nlinarith` and `ring` time out with many `set` variables in scope; use `clear_value` or move the inequality to a lemma.

### I-18 — Phase 2 (M16–M19): techniques and pitfalls
- **Weak limits as ultrafilter limit sets.** `ulimSet 𝒰 Λ = {z | ∀ ε > 0, ∀ᶠ i in 𝒰, ∃ λ ∈ Λ i, |λ − z| < ε}`. With `IsCompact.ultrafilter_le_nhds'` this avoids subsequence extraction and any topology on closed sets.
  - W2 (no stray points), separation of the limit, and the lower semicontinuity of the interpolation constant are each short.
  - Normal families along the same ultrafilter (`MemBernstein.exists_tendstoLocallyUniformly`) match the set limits.
- **Stability, §3 route.** The code follows referee rv5:
  1. `isDecayingSamplingConst_ulimSet`: for decaying `f`, the sampling bound passes to the limit set by suprema. This needs no separation and no Hahn–Banach.
  2. `exists_coeff_of_submodule`: Hahn–Banach applied once, on the limit set, over `decayingSubmodule`.
  3. `decayApprox`, then `tendsto_tsum_of_dominated_convergence`.

  The blueprint's route through "partners" and limit coefficients is correct but longer.
- **Constants.** The project's Lipschitz bound for `|f|e^{-τ|Im|}` is `e^{2τ} sup_ℝ|f|`, not the sharp Bernstein constant `τ sup|f|`. The blueprint's `η = 1/(4τ)` in "removing a point" was wrong for `τ < 1` (rv5). The code uses `η = e^{-2τ}/4`.
- **Dividing out zeros.** `MemBernstein.dslope_mem`, then `HasFPowerSeriesAt.eq_pow_order_mul_iterate_dslope` and `iterate_dslope_fslope_ne_zero` for zeros of higher order. A lemma named `MemBernstein.dslope` would shadow `dslope` inside its own proof.
- **Empty sets.** `IsInterpolatingWithConst τ ∅ K ↔ K = 0`, because the data bound `M` may be negative. `isInterpolatingWithConst_ulimSet` therefore assumes the limit set is nonempty, and M18 treats an empty limit separately.

### I-19 — Port to Lean v4.37.0-rc2 (25 December 2026)
The project was moved from Lean / Mathlib v4.36.0 to Lean v4.37.0-rc2 and Mathlib `a7bad5a`. No statement and no definition changed: `OCSChallenge.lean` is the same file. All the files are now modules (`module`, `public import`, `@[expose] public noncomputable section`). One lemma of Mathlib has a new name (`LinearEquiv.coe_toLinearMap`), and the elements of subtypes use `.property` instead of `.2`, as the new Mathlib linter asks.
