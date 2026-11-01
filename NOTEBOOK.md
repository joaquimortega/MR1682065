# Formalization notebook

**Source:** J. Ortega-Cerdà and K. Seip, *Multipliers for entire functions and an interpolation problem of Beurling*, J. Funct. Anal. **162** (1999), 400–415 (MR1682065). Page numbers are the journal's.

This notebook records what we noticed in the source while formalizing it: mistakes, gaps, clarifications, simplifications and deliberate divergences.

**Verification.** Every claim about what the paper prints was checked against 110-dpi renders of the publisher's PDF. The PDF's text layer is clean but is not trusted for formulas.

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

### N-01 (E, open) — p. 406, Lemma 3 (3): an additive constant
From (4), summing over `j`, `log|F| − U = Re ∫ H(t)/(z−t)² dt − ∫ H(t)/t² dt`. The holomorphic function with this real part is `∫ H/(z−t)² dt − c₀`, with `c₀ = ∫ H(t)/t² dt` real. So the identity on p. 407 gives `log F − U − iV = ∫ H/(z−t)² − c₀`. This is bounded by `π‖H‖_∞/|Im z| + |c₀|`, not by `π‖1/m‖_∞/|Im z|`.

**Fix.** Normalise `F` by the factor `e^{c₀}`. Lemma 3 only asserts the existence of `F`, so the statement is unaffected. (2) is unaffected (`≃`).

### N-02 (T, open) — p. 408: the density `m` has the wrong normalisation
The paper sets `m = τ − ε − πw_A − πδ_A`. With `U_m` as in Lemma 3:
- `U_1(z) = ∫[log|1 − z/t| + (1 − χ_{[−1,1]}) Re(z/t)] dt = π|Im z|`;
- the Riesz measure of `U_m` is `2πm dx`, that of `Φ` is `2π(w_A + δ_A) dx` (p. 407), and that of `(τ−ε)|Im z|` is `2(τ−ε) dx`.

Harmonicity of `h = Φ + U_m − (τ−ε)|Im z|` therefore requires `m = (τ−ε)/π − w_A − δ_A`. This agrees with §5 (p. 412: "`U = ε|Im z| − log|F_{A'}/B^±|` for which `m = ε/π − m_{A'}`") and with the bounds `w_{A,R} ≤ (τ−3ε)/π`, `δ_{A,R} ≤ ε/π`, which give `m_R ≥ ε/π`.

### N-03 (T, open) — p. 407: the averages `w_{A,R}`, `δ_{A,R}`
`w_{A,R}(x) = (1/R) ∫_{−R}^{R} w_A(x+t) dt` is twice the average of `w_A` over `[x−R, x+R]`. Since `∫ w_A = #` points (each Poisson kernel has mass 1), this average is about the density `≤ D⁺(Λ) = (τ−4ε)/π`. With the printed `1/R`, the claim `w_{A,R} ≤ (τ−3ε)/π` fails in general. It should be `1/(2R)` (same for `δ_{A,R}`).

### N-04 (E, open) — p. 408: "`h` is bounded on the real axis"
Not justified, and false for `F_A` as printed. Write `λ = ξ + iη`, `P_s(t) = s/(π(t² + s²))`.
- The contribution of `λ` to `Φ` is `½ log((x−ξ)² + (|y|+|η|)²) − log|λ| + x ξ/|λ|²`, for `z = x + iy`.
- Its contribution to `U_m` is `−∫[log|1 − z/t| + (1−χ) Re(z/t)] P_{|η|}(t − ξ) dt`, by the Poisson identity `∫ log|z − t| P_s(t−ξ) dt = log|x + i|y| − ξ + is|`.
- Together they give `κ_λ x`, with `κ_λ = PV ∫_{−1}^{1} P_{|η|}(t − ξ) dt/t`.

So `h(z) = κ Re z + const` with `κ = Σ κ_λ`, and `κ ≠ 0` in general. For `Λ = {1 + i}`, `κ = (1/π) PV ∫_{−1}^{1} dt/(t((t−1)² + 1)) > 0`, so `h(x) = κx` is unbounded on ℝ.

**Fix.** Use the convergence factors `e^{z c_λ}`, `c_λ = ∫(1 − χ_{[−1,1]}(t)) P_{|η|}(t−ξ) dt/t`, in `F_A`. Equivalently, multiply `F_A` by `e^{−κz}`. Then `h` is constant, and (5) holds. To be verified by a referee and in M12.

### N-05 (G, open) — p. 408: the perturbation `F̃`
`F̃(z) = F(z) ∏ (1 − z/(γ_k + iδ_k))/(1 − z/γ_k)` need not converge: `∏ (1 − iδ_k/(z − γ_k))` converges absolutely only if `Σ |δ_k|/|γ_k|` does, and `γ_k ≍ k`. The product needs convergence factors, and the resulting exponential must be compensated. The modulus is harmless: the vertical dipoles give `log|1 − iδ/(z − γ)| = O(|δ||y|/|z−γ|² + δ²/|z−γ|²)`, which is summable and bounded away from the points. Also "`|H_A(z)| ≃ e^{(τ−ε)|Im z|} σ(z, Γ)`" should refer to the zero set of `H_A` (`Λ` together with the perturbed `Γ`). See M13.

### N-06 (T, open) — p. 405: "`Γ = {γ_k} ∌ 0`"
The symbol is the negated membership: `0 ∉ Γ` (`γ_0 > 0` is the barycentre of `I_0 = [0, x_1)`).

## §4: Lemma 4

### N-07 (G, open) — p. 410: the properties of Jones' formula are quoted, not proved
The decay `O(|z|^{−2})` and the bound on a strip in terms of the Carleson constant are taken from [J]. On ℝ (and on the strip `0 ≤ Im z ≤ 2`, since the data live in `Im ≥ 10`), the bound reduces to the layer-cake inequality `∫ e^{−F(t)} dm(t) ≤ 1` for `F(t) = m((−∞, t])`. Here `m` is the push-forward of `(y + Im w)/|z − w̄|² d|σ|(w)` by `Im`. The remaining factor is `exp(∫_{Im w ≤ Im ζ} (Im ζ + Im w)/|ζ − w̄|² d|σ|) ≤ e^{C·Carleson}`. Formalized in M04 (no external hypothesis).

### N-08 (S/X, open) — p. 409: `limsup = 0`
Lemma 4 states `limsup_{z→∞} |u(z)| e^{−ε|Im z|} < ∞`. The proof gives `= 0`: `|u₂| e^{−ε|Im z|} ≤ |v₁| = O(|z|^{−2})`, and `u₁, u₃` tend to 0 by dominated convergence, since `μ` is compactly supported. MR1949832 uses the `= 0` version (`OC.TheoremOCS`), which is proved here as `OCS.theoremOCS`.

## §6: sampling

### N-09 (T, open) — pp. 413–414: normalisation of `D⁻`
"It is enough to show that `D⁻(Λ) ≥ τ`" and "assume … `D⁻(Λ) = τ − ε`" should read `τ/π` and `(τ − ε)/π`. Theorem 2 is stated with `D⁻ > τ/π`, and `G = ∏ sin(π(z−λ_k)/(R−2r))` has type `π n/(R−2r)`.

### N-10 (T, open) — p. 413, Lemma 5: "for `σ(z,w) < 1`"
Since `σ(z, w) = |z−w|/(1+|z−w|) < 1` always, the condition is vacuous. The Bernstein-type inequality holds for all `z, w`.

### N-11 (G, open) — p. 413: sufficiency in Theorem 2 is omitted
"We omit this part of the proof because it is in essence identical to Beurling's proof for real sequences." Not formalized.

### N-13 (T, open) — p. 412: the sampling inequality
The display has `e^{−τ|Im|}` on the left; it should be `e^{−τ|Im z|}`.

### N-14 (G, open) — p. 413, Lemma 5: the Bernstein-type inequality and the subsequence
- The gradient bound `|∇(|f|e^{−τ|Im z|})| ≲ ‖f‖/(1+|Im z|)` is stated only where `f ≠ 0` and `Im z ≠ 0`. Integrating it along segments, including segments that cross ℝ, is not addressed. The formal proof uses `||g(z)| − |g(w)|| ≤ |g(z) − g(w)|` with `g = f e^{iτz}`, the mean value inequality on a closed half-plane, and a split at the real crossing point; the constant is `2e^{2τ}‖f‖ σ(z,w)`.
- "The bounded analytic function `f(z)e^{iτz}` in `ℂ⁺_{−1}`": its bound is `e^{2τ}‖f‖`, not `‖f‖`.
- How the separated subsequence is chosen is not said. We take a maximal `η`-separated subset (Zorn) with `η = 1/(2(C+1)e^{2τ})`, `C` the sampling constant. It is sampling with constant `2C`.

### N-15 (T/G, open) — p. 414: the point `x*` and the order of choices
- `x*` is "the maximum of `|G(x)|` in the interval `[t+r, t+R−r)`", a half-open interval where a maximum need not be attained. Periodicity saves it: use the closed interval, which has length `R − 2r`, one period.
- `G(x*) ≠ 0` is needed and not stated. It holds because `G` has finitely many real zeros per period.
- `r` (the half-height) must be fixed first, with `r > C/δ`; then `R` and `t`. Also, for the fixed half-height, `liminf_R n⁻_r(R)/R ≤ D⁻(Λ)` because `D⁻` is a supremum over the half-height. "Since `r` can be chosen arbitrarily big" covers this.
- In `S_r(t,R)` the roles of the letters are swapped with respect to `n⁻_A(r)` (here `r` is the half-height), and `S_r` is half-open in `x`, while `n⁻` uses open rectangles. Harmless.

### N-16 (S, open) — p. 414: separation is not needed for `D⁻ ≥ τ/π`
The contradiction argument becomes a quantitative counting bound: for every sampling `Λ` with constant `C`, every rectangle of half-height `A > C/δ` and width `R > 2A` contains at least `(τ−δ)(R−2A)/π` points. Hence `D⁻(Λ) ≥ τ/π` for every sampling sequence. Separation is used only to apply Beurling's stability theorem (for the strict inequality).

### N-17 (G, open) — pp. 401, 403: standard steps used without comment
- Phragmén–Lindelöf for `𝓑_τ` needs the `ε`-trick: apply it to `f(z)e^{i(τ+ε)z}` and let `ε → 0`.
- Completeness of `𝓑_τ` (used for the interpolation constant on p. 403) needs that locally uniform limits of entire functions are entire, plus Phragmén–Lindelöf.
- p. 403, the restriction to `H^∞(ℂ^+_a)`: for `a < 0` the bound for `g e^{iτz}` on `ℂ^+_a` is `‖g‖e^{2τ|a|}`, not `‖g‖`.

## §2: necessity in Theorem 1

### N-12 (G, open) — p. 403: Beurling's Lemmas 1 and 2 are stated without proof
Lemma 1 is elementary: add `(a_x − f(x)) φ/φ(x)` to an interpolant on `Λ`. It is proved here (`beurling_lemma1`).

Lemma 2 is used as the hypothesis `BeurlingLemma2`. In [B] the lemmas concern real sequences; the paper uses them for complex `Λ` without comment.

---

## Implementation notes

(I-xx entries are added during the implementation.)
