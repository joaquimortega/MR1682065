# M04 — Jones' solution of `∂̄v = σ` in the upper half-plane

**Lean files:** `OrtegaCerdaSeip/Jones/LayerCake.lean` (the lemma `∫ e^{−F} dm ≤ 1`), `OrtegaCerdaSeip/Jones/Basic.lean` (definitions, the modulus of the exponential factor), `OrtegaCerdaSeip/Jones/Estimates.lean` (bound on the strip `0 ≤ Im z ≤ 2`, decay `O(|z|⁻²)`), `OrtegaCerdaSeip/Jones/Weak.lean` (the weak equation, continuity). Shared with M05: `OrtegaCerdaSeip/Foundations/HoloKernel.lean` (copied from MR1949832).

**Paper:** p. 409 (last paragraph) – p. 410 (first paragraph), inside the proof of Lemma 4. The properties of Jones' formula are quoted from [J] = P. W. Jones, *L^∞ estimates for the ∂̄ problem in a half-plane*, Acta Math. 150 (1983); see also Garnett, *Bounded analytic functions*, Ch. VIII §6. Nothing is proved in the paper; everything below is proved here.

**Depends on:**
- M00: `dbar`.
- M01: `integral_holo_mul_dbar_div` (`Foundations/HoloKernel.lean`, copied from MR1949832 `ModelKernels.lean`, uses `pompeiu`, `dbar_mul`, `dbar_eq_zero_of_differentiableAt`, `dbar_congr`, `tsupport_dbar_subset`); `lintegral_inv_norm_sub_le_of_set` (Pompeiu); `integrable_mul_of_locallyIntegrableOn` (Weyl).
- M03: `IsCarlesonLarge`, `IsCarlesonLarge.lintegral_poisson_le`.
- Mathlib:
  - layer cake / Tonelli: `MeasureTheory.lintegral_lintegral_swap`, `MeasureTheory.lintegral_indicator`, `MeasureTheory.lintegral_withDensity_eq_lintegral_mul`, `MeasureTheory.withDensity_apply`, `Monotone.measurable`, `Set.OrdConnected.measurableSet`, `IsLowerSet.ordConnected`, `MeasureTheory.tendsto_measure_Iic_atTop`, `MeasureTheory.tendsto_measure_iUnion_atTop`, `MeasureTheory.Measure.map_apply`;
  - one-variable integrals: `integral_exp_neg_Ioi`, `Real.Gamma_eq_integral`, `Real.Gamma_two`, `MeasureTheory.ofReal_integral_eq_lintegral_ofReal`;
  - integrals: `integral_re`, `MeasureTheory.integral_sub`, `MeasureTheory.integral_eq_lintegral_of_nonneg_ae`, `MeasureTheory.enorm_integral_le_lintegral_enorm`, `MeasureTheory.Measure.restrict_eq_zero`, `MeasureTheory.integral_integral_swap`, `MeasureTheory.StronglyMeasurable.integral_prod_right'`, `MeasureTheory.AEStronglyMeasurable.integral_prod_right'`;
  - parametric integrals: `hasDerivAt_integral_of_dominated_loc_of_deriv_le`, `MeasureTheory.continuousAt_of_dominated`;
  - `Complex.norm_exp`, `Complex.exp_zero`, `Complex.sub_conj`, `Complex.norm_conj`.

---

## 0. The paper

p. 409: "By hypothesis, `dσ = e^{iεz} dμ₂` is a Carleson measure in the upper half plane `ℂ₀⁺`. Thus there is a bounded solution `v₁` to `∂̄v₁ = e^{iεz} dμ₂` in `ℂ₀⁺`. This solution can be given explicitly (see [J]) as"

p. 410:

`v₁(z) = (2i/π) ∫_{ℂ⁺} Im ζ / ((z − ζ)(z − ζ)) × exp( ∫_{0 ≤ Im w ≤ Im ζ} ( i/(ζ − w̄) − i/(z − w̄) ) d|σ|(w) ) dσ(ζ).`

"It has the following properties: It decays as `|z|⁻²` when `|z| → ∞`, and it is bounded in a strip of width 2 along the real axis with a bound `K` depending only on the Carleson constant of `e^{iεz} dμ₂`. Analogously, there is a solution `v₂` to the equation `∂̄v₂ = e^{−iεz} dμ₂` in the lower half-plane with similar estimates."

(The denominator is printed `(z − ζ)(z − ζ)`, checked at 600 dpi: no bar. It must be `(z − ζ)(z − ζ̄)`, see §3 T1.)

---

## 1. Detailed proofs

**Standing assumptions.** `ρ` is a finite positive measure on `ℂ` with `Im w ≥ 10` for `ρ`-a.e. `w` (`h10`). `θ : ℂ → ℂ` is measurable with `|θ| ≤ 1`. In the paper, `ρ = |σ|`, `σ = θρ`, `σ = e^{iεz} dμ₂` restricted to `ℂ⁺`. Since `ρ` lives in `Im ≥ 10`, the paper's constraint `0 ≤ Im w` in the inner integral is automatic and is dropped. `K` is a constant with `IsCarlesonLarge ρ K` (M03). M05 uses `ρ = e^{−ε|Im w|} ν|_{Im ≥ 10}`, whose Carleson constant is that of the hypothesis of Lemma 4.

Notation, for `z = x + iy`, `ζ = s + it`, `w = u + iv`:
- `E(z, ζ) = ∫_{Im w ≤ Im ζ} (i/(ζ − w̄) − i/(z − w̄)) dρ(w)` (`jonesExponent ρ z ζ`);
- `H(z, ζ) = 2i Im ζ · e^{E(z,ζ)}/(z − ζ̄)` (`jonesH ρ z ζ`);
- `k(z, ζ) = (2i/π) Im ζ/((z − ζ)(z − ζ̄)) · e^{E(z,ζ)} = H(z, ζ)/(π(z − ζ))` (`jonesKernel ρ z ζ`);
- `v(z) = ∫ k(z, ζ) θ(ζ) dρ(ζ)` (`jonesSol ρ θ z`);
- `ω_z(w) = (Im z + Im w)/|z − w̄|² = Re(i/(z − w̄))` (`jonesWeight z w`);
- `P(z, t) = ∫_{Im w ≤ t} ω_z(w) dρ(w)` (`jonesPot ρ z t`) and `A(ζ) = P(ζ, Im ζ)`.

### 1.1 The layer-cake lemma (`Jones/LayerCake.lean`)

Let `m` be a finite measure on a measurable space `α`, `h : α → ℝ` measurable, and `F(a) = m{b : h(b) ≤ h(a)}`.

**Lemma 1.1.1 (`measure_setOf_measure_le_le`).** For every `s ∈ [0, ∞]`: `m{a : F(a) ≤ s} ≤ s`.

*Proof.* Let `G(t) = m{h ≤ t} = (h_*m)(Iic t)` (monotone), so `F = G ∘ h`. The set `D = {t ∈ ℝ : G(t) ≤ s}` is a lower set (`G` monotone), hence order-connected and measurable (`IsLowerSet.ordConnected`, `Set.OrdConnected.measurableSet`), and `{F ≤ s} = h⁻¹(D)`, so `m{F ≤ s} = (h_*m)(D)`.
- If `D = ∅`: `0 ≤ s`.
- If `D` has a greatest element `t₀`: `D = Iic t₀` and `(h_*m)(D) = G(t₀) ≤ s`.
- Otherwise `D = ⋃_n Iic t_n` for an increasing sequence `t_n ∈ D` with `t_n → sup D ∈ (−∞, ∞]` (`t_n = n` if `D` is unbounded, `t_n = sup D − 1/(n+1)` otherwise, intersected with `D`). By continuity from below (`tendsto_measure_iUnion_atTop`), `(h_*m)(D) = lim G(t_n) ≤ s`.

**Lemma 1.1.2 (`ofReal_exp_neg_eq_lintegral`).** `e^{−x} = ∫_{(x,∞)} e^{−s} ds` (`integral_exp_neg_Ioi`, `ofReal_integral_eq_lintegral_ofReal`; the integrand is integrable on `Ioi x`).

**Lemma 1.1.3 (`lintegral_Ioi_mul_exp_neg`).** `∫_0^∞ s e^{−s} ds = Γ(2) = 1` (`Real.Gamma_eq_integral` at `2`, `Real.Gamma_two`, `ofReal_integral_eq_lintegral_ofReal`).

**Lemma 1.1.4 (`lintegral_exp_neg_measure_le_le_one`, the layer-cake lemma).** `∫ e^{−F(a)} dm(a) ≤ 1`.

*Proof.* `F < ∞` since `m` is finite; write `f(a) = F(a).toReal ≥ 0`. `f` is measurable (`Monotone.measurable` for `G`, composed with `h`). By 1.1.2 and Tonelli (`lintegral_lintegral_swap`; the integrand `(a, s) ↦ 1_{f(a) < s} e^{−s}` is measurable):

`∫ e^{−f} dm = ∫_a ∫_{s > f(a)} e^{−s} ds dm = ∫_{s ∈ ℝ} e^{−s} m{f < s} ds`.

For `s ≤ 0`, `{f < s} = ∅`. For `s > 0`, `{f < s} ⊆ {F ≤ ofReal s}`, so `m{f < s} ≤ s` by 1.1.1. Hence `∫ e^{−f} dm ≤ ∫_0^∞ s e^{−s} ds = 1` (1.1.3). ∎

(Classical form: `∫ e^{−P} dP ≤ ∫_0^{P(∞)} e^{−p} dp ≤ 1`. The proof above handles atoms of `h_*m`, where `F` jumps, without Stieltjes calculus.)

### 1.2 Algebraic identities (`Jones/Basic.lean`)

1. `jonesExponent_self`: `E(ζ, ζ) = 0`; the integrand vanishes identically. (Proved: `simp`.)
2. `jonesKernel_eq_jonesH_div`: `k(z, ζ) = H(z, ζ)/(π(z − ζ))` for **all** `z, ζ`. If `z ≠ ζ, ζ̄` this is `field_simp`. If `z = ζ` or `z = ζ̄`, both sides are `0` by `x/0 = 0`. (Check: for `z = ζ̄ ≠ ζ`, `H = (…)/0 = 0`.)
3. `jonesH_self` (`Im ζ > 0`): `ζ − ζ̄ = 2i Im ζ ≠ 0` (`Complex.sub_conj`) and `e^{E(ζ,ζ)} = 1`, so `H(ζ, ζ) = 1`. *This is the residue computation: `k(·, ζ)` has a simple pole at `ζ` with residue `1/π`, so `∂̄k(·, ζ) = δ_ζ`.*
4. `re_I_div`: `Re(i/a) = Im a/|a|²` (`i/a = i ā/|a|²`); for `a = 0` both sides are `0`.
5. `jonesWeight_nonneg`, `jonesWeight_le_inv`: `|z − w̄| ≥ Im(z − w̄) = Im z + Im w`, so `ω_z(w) ≤ 1/(Im z + Im w)` when `Im z + Im w > 0`.

### 1.3 The modulus of the exponential factor

**Lemma 1.3.1 (`re_jonesExponent`, `norm_exp_jonesExponent`).** For `Im z ≥ 0` and any `ζ`: `Re E(z, ζ) = A(ζ) − P(z, Im ζ)`, hence `|e^{E(z,ζ)}| = e^{A(ζ) − P(z, Im ζ)}`.

*Proof.* Let `S = {Im w ≤ Im ζ}`.
- If `Im ζ < 10`, `ρ(S) = 0` (by `h10`), and all three integrals vanish (`Measure.restrict_eq_zero`).
- If `Im ζ ≥ 10`: for `ρ`-a.e. `w ∈ S`, `10 ≤ Im w`, so `|ζ − w̄| ≥ 20` and `|z − w̄| ≥ 10`. Both integrands are bounded, hence integrable on the finite measure `ρ|_S`. Then `Re ∫ = ∫ Re` (`integral_re`), `integral_sub`, and 1.2.4 with `Im(ζ − w̄) = Im ζ + Im w`, `Im(z − w̄) = Im z + Im w`.

`Complex.norm_exp` gives the second claim.

**Lemma 1.3.2 (`jonesPot_nonneg`).** `P(z, t) ≥ 0` for `Im z ≥ 0`: `ω_z ≥ 0` a.e.

**Lemma 1.3.3 (`jonesPot_self_le_mass`).** `A(ζ) ≤ ρ(ℂ)/20`. For `Im ζ < 10` it is `0`. Otherwise, for a.e. `w ∈ S`, `ω_ζ(w) ≤ 1/(Im ζ + Im w) ≤ 1/20` (1.2.5).

**Lemma 1.3.4 (`jonesPot_self_le`, Carleson bound).** If `IsCarlesonLarge ρ K`, then `A(ζ) ≤ 12K`.

*Proof.* If `t = Im ζ < 10`, `A(ζ) = 0`. Let `t ≥ 10`, `s = Re ζ`. For a.e. `w = u + iv ∈ S`, `10 ≤ v ≤ t`, so `t ≤ t + v ≤ 2t`, and

`ω_ζ(w) = (t + v)/((s − u)² + (t + v)²) ≤ 2t/((s − u)² + t²)`.

Moreover `|w − s|² + t² = (u − s)² + v² + t² ≤ (u − s)² + 2t² ≤ 2((s − u)² + t²)`, hence

`ω_ζ(w) ≤ 4 · t/(|w − s|² + t²)`.

Integrating over `S` and enlarging to `ℂ`, Poisson (M03 `lintegral_poisson_le`, `t ≥ 10 ≥ 1`) gives `A(ζ) ≤ 4 · 3K = 12K`. Real/`ℝ≥0∞` conversion: `A(ζ) = (∫⁻_S ofReal ω_ζ dρ).toReal` (`integral_eq_lintegral_of_nonneg_ae`). ∎

**Lemma 1.3.5 (`jonesPot_eq_toReal`, `isFiniteMeasure_withDensity_jonesWeight`).** For `Im z ≥ 0`, let `ρ_z = ω_z ρ` (`withDensity (ofReal ∘ ω_z)`). Then `ρ_z` is finite (`ω_z ≤ 1/10` a.e.) and `P(z, t) = ρ_z{Im w ≤ t}.toReal` (`integral_eq_lintegral_of_nonneg_ae`, `withDensity_apply`).

### 1.4 Measurability and holomorphy in `z`

1. **`measurable_jonesKernel`** (`SFinite ρ`). `(z, ζ, w) ↦ 1_{Im w ≤ Im ζ}(i/(ζ − w̄) − i/(z − w̄))` is measurable. So `(z, ζ) ↦ E(z, ζ)` is (strongly) measurable (`StronglyMeasurable.integral_prod_right'`, after writing the set integral as an integral of an indicator). The rest is algebra with measurable operations.
2. **`differentiableOn_jonesExponent`** (`Im w ≥ 0` a.e., `Im ζ > 0`). `E(z, ζ) = c(ζ) − ∫_S i/(z − w̄) dρ(w)`, where `c(ζ) = ∫_S i/(ζ − w̄)` is a constant: it is integrable since `|ζ − w̄| ≥ Im ζ > 0`. For `z₀ ∈ ℂ⁺` and `z ∈ D(z₀, Im z₀/2)`: `|z − w̄| ≥ Im z + Im w ≥ Im z₀/2`. So `F(z, w) = i/(z − w̄)` has `z`-derivative `−i/(z − w̄)²`, bounded by `4/(Im z₀)²`. `hasDerivAt_integral_of_dominated_loc_of_deriv_le` gives complex differentiability at `z₀`.
3. **`differentiableOn_jonesH`** (`Im ζ > 0`). `z ↦ 2i Im ζ e^{E(z,ζ)}/(z − ζ̄)`, and `z − ζ̄ ≠ 0` on `ℂ⁺`.

### 1.5 The bound on the strip (`Jones/Estimates.lean`)

**Lemma 1.5.1 (`im_div_norm_mul_norm_le`).** For `0 ≤ y = Im z ≤ 2` and `η = Im ζ ≥ 10`:

`η/(|z − ζ| |z − ζ̄|) ≤ (3/2) ω_z(ζ) = (3/2)(y + η)/|z − ζ̄|²`.

*Proof.* With `d = Re z − Re ζ`: `|z − ζ|² = d² + (η − y)²` and `|z − ζ̄|² = d² + (η + y)²`. Since `η ≥ 5y`, `η − y ≥ (2/3)(η + y) ≥ 0`, so `|z − ζ| ≥ (2/3)|z − ζ̄| > 0`. Then `η/(|z−ζ||z−ζ̄|) ≤ η/((2/3)|z − ζ̄|²) ≤ (3/2)(y + η)/|z − ζ̄|²`, using `η ≤ η + y`. ∎

**Lemma 1.5.2 (`norm_jonesKernel_le_strip`).** For `0 ≤ Im z ≤ 2`, `Im ζ ≥ 10`, and `IsCarlesonLarge ρ K`:

`|k(z, ζ)| ≤ (3/π) e^{12K} · ω_z(ζ) e^{−P(z, Im ζ)}`.

*Proof.* `|k| = (2/π) · Im ζ/(|z−ζ||z−ζ̄|) · e^{A(ζ) − P(z, Im ζ)}` (1.3.1). Apply 1.5.1 and 1.3.4. ∎

**Theorem 1.5.3 (`norm_jonesSol_le_strip`, Jones' estimate on the strip).** For `0 ≤ Im z ≤ 2`: `|v(z)| ≤ (3/π) e^{12K}`.

*Proof.*
`|v(z)| ≤ ∫ |k(z, ζ)| |θ(ζ)| dρ(ζ) ≤ (3/π) e^{12K} ∫ e^{−P(z, Im ζ)} ω_z(ζ) dρ(ζ)` (1.5.2, `ρ`-a.e. `Im ζ ≥ 10`; `enorm_integral_le_lintegral_enorm`)
`= (3/π) e^{12K} ∫ exp(−ρ_z{w : Im w ≤ Im ζ}) dρ_z(ζ)` (`lintegral_withDensity_eq_lintegral_mul`, 1.3.5)
`≤ (3/π) e^{12K}` (1.1.4 with `m = ρ_z`, `h = Im`). ∎

This is the paper's "bounded in a strip of width 2 along the real axis with a bound `K` depending only on the Carleson constant". The constant `C(K) = (3/π)e^{12K}` is explicit. No measurability of `θ` is needed: the estimate goes through `lintegral`s.

### 1.6 Crude bounds and decay

**Lemma 1.6.1 (`norm_jonesKernel_le_inv`).** For `Im z ≥ 0`, `Im ζ ≥ 0`: `|k(z, ζ)| ≤ (2/π) e^{ρ(ℂ)/20}/|z − ζ|`.

*Proof.* `|z − ζ̄| ≥ Im z + Im ζ ≥ Im ζ`, so `Im ζ/|z − ζ̄| ≤ 1` (if `Im ζ = 0` the kernel is `0`). And `|e^{E}| = e^{A − P} ≤ e^{A} ≤ e^{ρ(ℂ)/20}` (1.3.1–1.3.3). For `z = ζ` both sides are `0`. ∎

**Theorem 1.6.2 (`jonesSol_decay`).** If `ρ(Lᶜ) = 0` with `L` compact, `L ⊆ {Im ≥ 10}`, then there are `C, R` with `|v(z)| ≤ C/|z|²` for `Im z ≥ 0`, `|z| ≥ R`.

*Proof.* Let `L ⊆ D̄(0, R₀)`, `R = 2R₀ + 1`. For `|z| ≥ R` and `ζ ∈ L`: `|z − ζ|, |z − ζ̄| ≥ |z| − R₀ ≥ |z|/2` and `Im ζ ≤ R₀`. So `|k(z, ζ)| ≤ (2/π) R₀ (4/|z|²) e^{ρ(ℂ)/20}`, and `C = (8/π) R₀ e^{ρ(ℂ)/20} ρ(ℂ)` works. ∎

This is the paper's "decays as `|z|⁻²`". The constants depend on `ρ`, which is harmless: decay is only used qualitatively (growth of `u` at `∞` and integrability of `∂̄u₂` in M05).

### 1.7 The weak equation and continuity (`Jones/Weak.lean`)

**Lemma 1.7.1 (`integral_jonesKernel_mul_dbar`).** For `Im ζ > 0` and `β ∈ C_c^∞` with `tsupport β ⊆ ℂ⁺`: `∫ k(z, ζ) ∂̄β(z) dm(z) = −β(ζ)`.

*Proof.* By 1.2.2, `k(z, ζ) ∂̄β(z) = H(z, ζ) ∂̄β(z)/(π(z − ζ))`. Apply `integral_holo_mul_dbar_div` (M01) with `Ω = ℂ⁺` (open), `H(·, ζ)` holomorphic on `Ω` (1.4.3), and `H(ζ, ζ) = 1` (1.2.3). ∎

**Theorem 1.7.2 (`jonesSol_isWeakDbarSol`).** `v` is locally integrable on `ℂ⁺`, and `∫ v ∂̄β dm = −∫ β θ dρ` for every `β ∈ C_c^∞` with `tsupport β ⊆ ℂ⁺`.

*Proof.* Let `C_ρ = (2/π) e^{ρ(ℂ)/20}`.
- *Measurability.* `(z, ζ) ↦ k(z,ζ)θ(ζ)` is measurable (1.4.1, `θ` measurable), so `v` is `AEStronglyMeasurable` (`AEStronglyMeasurable.integral_prod_right'`).
- *Local integrability.* For a compact `Q ⊆ ℂ⁺`, by 1.6.1 and Tonelli:

  `∫_Q |v| dm ≤ C_ρ ∫_ζ ∫_Q dm(z)/|z − ζ| dρ(ζ) ≤ C_ρ (2π + |Q|) ρ(ℂ) < ∞`

  (`lintegral_inv_norm_sub_le_of_set`). Then `locallyIntegrableOn_iff` for the open set `ℂ⁺`.
- *Identity.* With `Q = tsupport β` and `M = sup |∂̄β|`, the same bound shows that `(z, ζ) ↦ k(z,ζ) θ(ζ) ∂̄β(z)` is integrable on `m × ρ`. By Fubini (`integral_integral_swap`) and 1.7.1 (for `ρ`-a.e. `ζ`, `Im ζ ≥ 10 > 0`):

  `∫ v ∂̄β dm = ∫_ζ θ(ζ) ∫_z k(z, ζ) ∂̄β(z) dm dρ = −∫ β θ dρ`. ∎

**Theorem 1.7.3 (`continuousOn_jonesSol`).** If `L` is closed with `ρ(Lᶜ) = 0`, then `v` is continuous on `ℂ⁺ ∖ L`.

*Proof.* Let `z₀ ∈ ℂ⁺ ∖ L` and `δ = min(dist(z₀, L), Im z₀)/2 > 0`. If `L = ∅`, then `ρ = 0` and `v ≡ 0`. For `z ∈ D(z₀, δ)` and `ρ`-a.e. `ζ ∈ L`: `|z − ζ| ≥ δ` and `Im z > 0`, so `|k(z, ζ)θ(ζ)| ≤ C_ρ/δ` (1.6.1), a constant, which is integrable for the finite `ρ`. For such `ζ`, `z ↦ k(z, ζ)` is continuous at `z₀`: `z₀ ≠ ζ, ζ̄`, and `E(·, ζ)` is continuous by 1.4.2. Then `continuousAt_of_dominated`. ∎

Together with Weyl's lemma, 1.7.2 and 1.7.3 show that `v` is holomorphic in `ℂ⁺ ∖ L`. M05 only needs continuity.

---

## 2. Lean statements

All statements below compile and are proved; see §5 for the implementation notes. (At the scaffold stage every proof was `sorry` except `jonesExponent_self` and the copied `Foundations/HoloKernel.lean`.)

```lean
-- OrtegaCerdaSeip/Jones/LayerCake.lean
theorem measure_setOf_measure_le_le {α : Type*} [MeasurableSpace α] (m : Measure α)
    [IsFiniteMeasure m] {h : α → ℝ} (hh : Measurable h) (s : ℝ≥0∞) :
    m {a | m {b | h b ≤ h a} ≤ s} ≤ s

theorem ofReal_exp_neg_eq_lintegral (x : ℝ) :
    ENNReal.ofReal (Real.exp (-x)) = ∫⁻ s in Ioi x, ENNReal.ofReal (Real.exp (-s))

theorem lintegral_Ioi_mul_exp_neg :
    ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal s * ENNReal.ofReal (Real.exp (-s)) = 1

theorem lintegral_exp_neg_measure_le_le_one {α : Type*} [MeasurableSpace α] (m : Measure α)
    [IsFiniteMeasure m] {h : α → ℝ} (hh : Measurable h) :
    ∫⁻ a, ENNReal.ofReal (Real.exp (-(m {b | h b ≤ h a}).toReal)) ∂m ≤ 1
```

```lean
-- OrtegaCerdaSeip/Jones/Basic.lean
def jonesExponent (ρ : Measure ℂ) (z ζ : ℂ) : ℂ :=
  ∫ w in {w : ℂ | w.im ≤ ζ.im}, (I / (ζ - conj w) - I / (z - conj w)) ∂ρ

def jonesH (ρ : Measure ℂ) (z ζ : ℂ) : ℂ :=
  2 * I * (ζ.im : ℂ) * Complex.exp (jonesExponent ρ z ζ) / (z - conj ζ)

def jonesKernel (ρ : Measure ℂ) (z ζ : ℂ) : ℂ :=
  2 * I / (Real.pi : ℂ) * ((ζ.im : ℂ) / ((z - ζ) * (z - conj ζ))) *
    Complex.exp (jonesExponent ρ z ζ)

def jonesSol (ρ : Measure ℂ) (θ : ℂ → ℂ) (z : ℂ) : ℂ :=
  ∫ ζ, jonesKernel ρ z ζ * θ ζ ∂ρ

def jonesWeight (z w : ℂ) : ℝ :=
  (z.im + w.im) / ‖z - conj w‖ ^ 2

def jonesPot (ρ : Measure ℂ) (z : ℂ) (t : ℝ) : ℝ :=
  ∫ w in {w : ℂ | w.im ≤ t}, jonesWeight z w ∂ρ

theorem jonesExponent_self (ρ : Measure ℂ) (ζ : ℂ) : jonesExponent ρ ζ ζ = 0

theorem jonesKernel_eq_jonesH_div (ρ : Measure ℂ) (z ζ : ℂ) :
    jonesKernel ρ z ζ = jonesH ρ z ζ / ((Real.pi : ℂ) * (z - ζ))

theorem jonesH_self (ρ : Measure ℂ) {ζ : ℂ} (hζ : 0 < ζ.im) : jonesH ρ ζ ζ = 1

theorem re_I_div (a : ℂ) : (I / a).re = a.im / ‖a‖ ^ 2

theorem jonesWeight_nonneg {z w : ℂ} (hz : 0 ≤ z.im) (hw : 0 ≤ w.im) : 0 ≤ jonesWeight z w

theorem jonesWeight_le_inv {z w : ℂ} (hzw : 0 < z.im + w.im) :
    jonesWeight z w ≤ 1 / (z.im + w.im)

section Measure

variable {ρ : Measure ℂ} [IsFiniteMeasure ρ]

theorem re_jonesExponent (h10 : ∀ᵐ w ∂ρ, 10 ≤ w.im) {z : ℂ} (hz : 0 ≤ z.im) (ζ : ℂ) :
    (jonesExponent ρ z ζ).re = jonesPot ρ ζ ζ.im - jonesPot ρ z ζ.im

theorem norm_exp_jonesExponent (h10 : ∀ᵐ w ∂ρ, 10 ≤ w.im) {z : ℂ} (hz : 0 ≤ z.im) (ζ : ℂ) :
    ‖Complex.exp (jonesExponent ρ z ζ)‖ = Real.exp (jonesPot ρ ζ ζ.im - jonesPot ρ z ζ.im)

theorem jonesPot_nonneg (h10 : ∀ᵐ w ∂ρ, 10 ≤ w.im) {z : ℂ} (hz : 0 ≤ z.im) (t : ℝ) :
    0 ≤ jonesPot ρ z t

theorem jonesPot_self_le_mass (h10 : ∀ᵐ w ∂ρ, 10 ≤ w.im) (ζ : ℂ) :
    jonesPot ρ ζ ζ.im ≤ (ρ univ).toReal / 20

theorem jonesPot_self_le (h10 : ∀ᵐ w ∂ρ, 10 ≤ w.im) {K : ℝ≥0} (hC : IsCarlesonLarge ρ K)
    (ζ : ℂ) : jonesPot ρ ζ ζ.im ≤ 12 * K

theorem jonesPot_eq_toReal (h10 : ∀ᵐ w ∂ρ, 10 ≤ w.im) {z : ℂ} (hz : 0 ≤ z.im) (t : ℝ) :
    jonesPot ρ z t =
      ((ρ.withDensity fun w ↦ ENNReal.ofReal (jonesWeight z w)) {w | w.im ≤ t}).toReal

theorem isFiniteMeasure_withDensity_jonesWeight (h10 : ∀ᵐ w ∂ρ, 10 ≤ w.im) {z : ℂ}
    (hz : 0 ≤ z.im) :
    IsFiniteMeasure (ρ.withDensity fun w ↦ ENNReal.ofReal (jonesWeight z w))

end Measure

theorem measurable_jonesKernel (ρ : Measure ℂ) [SFinite ρ] :
    Measurable (Function.uncurry (jonesKernel ρ))

theorem differentiableOn_jonesExponent {ρ : Measure ℂ} [IsFiniteMeasure ρ]
    (h0 : ∀ᵐ w ∂ρ, 0 ≤ w.im) {ζ : ℂ} (hζ : 0 < ζ.im) :
    DifferentiableOn ℂ (fun z ↦ jonesExponent ρ z ζ) {z | 0 < z.im}

theorem differentiableOn_jonesH {ρ : Measure ℂ} [IsFiniteMeasure ρ] (h0 : ∀ᵐ w ∂ρ, 0 ≤ w.im)
    {ζ : ℂ} (hζ : 0 < ζ.im) : DifferentiableOn ℂ (fun z ↦ jonesH ρ z ζ) {z | 0 < z.im}
```

```lean
-- OrtegaCerdaSeip/Jones/Estimates.lean
theorem im_div_norm_mul_norm_le {z ζ : ℂ} (hz0 : 0 ≤ z.im) (hz2 : z.im ≤ 2) (hζ : 10 ≤ ζ.im) :
    ζ.im / (‖z - ζ‖ * ‖z - conj ζ‖) ≤ 3 / 2 * jonesWeight z ζ

section Measure

variable {ρ : Measure ℂ} [IsFiniteMeasure ρ]

theorem norm_jonesKernel_le_strip (h10 : ∀ᵐ w ∂ρ, 10 ≤ w.im) {K : ℝ≥0}
    (hC : IsCarlesonLarge ρ K) {z ζ : ℂ} (hz0 : 0 ≤ z.im) (hz2 : z.im ≤ 2) (hζ : 10 ≤ ζ.im) :
    ‖jonesKernel ρ z ζ‖ ≤
      3 / Real.pi * Real.exp (12 * K) * (jonesWeight z ζ * Real.exp (-jonesPot ρ z ζ.im))

theorem norm_jonesSol_le_strip (h10 : ∀ᵐ w ∂ρ, 10 ≤ w.im) {K : ℝ≥0} (hC : IsCarlesonLarge ρ K)
    {θ : ℂ → ℂ} (hθ : ∀ z, ‖θ z‖ ≤ 1) {z : ℂ} (hz0 : 0 ≤ z.im) (hz2 : z.im ≤ 2) :
    ‖jonesSol ρ θ z‖ ≤ 3 / Real.pi * Real.exp (12 * K)

theorem norm_jonesKernel_le_inv (h10 : ∀ᵐ w ∂ρ, 10 ≤ w.im) {z ζ : ℂ} (hz : 0 ≤ z.im)
    (hζ : 0 ≤ ζ.im) :
    ‖jonesKernel ρ z ζ‖ ≤ 2 / Real.pi * Real.exp ((ρ univ).toReal / 20) / ‖z - ζ‖

theorem jonesSol_decay {L : Set ℂ} (hL : IsCompact L) (hρL : ρ Lᶜ = 0)
    (hL10 : ∀ w ∈ L, 10 ≤ w.im) {θ : ℂ → ℂ} (hθ : ∀ z, ‖θ z‖ ≤ 1) :
    ∃ C R : ℝ, ∀ z : ℂ, 0 ≤ z.im → R ≤ ‖z‖ → ‖jonesSol ρ θ z‖ ≤ C / ‖z‖ ^ 2

end Measure
```

```lean
-- OrtegaCerdaSeip/Jones/Weak.lean
variable {ρ : Measure ℂ} [IsFiniteMeasure ρ]

theorem integral_jonesKernel_mul_dbar (h0 : ∀ᵐ w ∂ρ, 0 ≤ w.im) {ζ : ℂ} (hζ : 0 < ζ.im)
    {β : ℂ → ℂ} (hβ : ContDiff ℝ (⊤ : ℕ∞) β) (hβc : HasCompactSupport β)
    (hβs : tsupport β ⊆ {z | 0 < z.im}) :
    ∫ z, jonesKernel ρ z ζ * dbar β z = -β ζ

theorem jonesSol_isWeakDbarSol (h10 : ∀ᵐ w ∂ρ, 10 ≤ w.im) {θ : ℂ → ℂ} (hθ : Measurable θ)
    (hθ1 : ∀ z, ‖θ z‖ ≤ 1) :
    LocallyIntegrableOn (jonesSol ρ θ) {z | 0 < z.im} ∧
      ∀ β : ℂ → ℂ, ContDiff ℝ (⊤ : ℕ∞) β → HasCompactSupport β → tsupport β ⊆ {z | 0 < z.im} →
        ∫ z, jonesSol ρ θ z * dbar β z = -∫ z, β z * θ z ∂ρ

theorem continuousOn_jonesSol (h10 : ∀ᵐ w ∂ρ, 10 ≤ w.im) {L : Set ℂ} (hL : IsClosed L)
    (hρL : ρ Lᶜ = 0) {θ : ℂ → ℂ} (hθ : Measurable θ) (hθ1 : ∀ z, ‖θ z‖ ≤ 1) :
    ContinuousOn (jonesSol ρ θ) ({z | 0 < z.im} ∩ Lᶜ)
```

```lean
-- OrtegaCerdaSeip/Foundations/HoloKernel.lean
theorem weak_contDiff_holo_mul {Ω : Set ℂ} (hΩ : IsOpen Ω) {H : ℂ → ℂ}
    (hH : DifferentiableOn ℂ H Ω) {α : ℂ → ℂ} (hα : ContDiff ℝ (⊤ : ℕ∞) α)
    (hαs : tsupport α ⊆ Ω) : ContDiff ℝ 1 (fun z ↦ H z * α z)

theorem weak_dbar_holo_mul {Ω : Set ℂ} (hΩ : IsOpen Ω) {H : ℂ → ℂ}
    (hH : DifferentiableOn ℂ H Ω) {α : ℂ → ℂ} (hα : ContDiff ℝ (⊤ : ℕ∞) α)
    (hαs : tsupport α ⊆ Ω) (z : ℂ) : dbar (fun z ↦ H z * α z) z = H z * dbar α z

theorem integral_holo_mul_dbar_div {Ω : Set ℂ} (hΩ : IsOpen Ω) {H : ℂ → ℂ} {ζ : ℂ}
    (hζ : ζ ∈ Ω) (hH : DifferentiableOn ℂ H Ω) {α : ℂ → ℂ} (hα : ContDiff ℝ (⊤ : ℕ∞) α)
    (hαc : HasCompactSupport α) (hαs : tsupport α ⊆ Ω) :
    ∫ z, H z * dbar α z / ((Real.pi : ℂ) * (z - ζ)) = -(H ζ * α ζ)
```

**Exported to M05:** `jonesSol`, `norm_jonesSol_le_strip`, `jonesSol_decay`, `jonesSol_isWeakDbarSol`, `continuousOn_jonesSol`; `integral_holo_mul_dbar_div` (for the kernel `sin εw/(πεw²)`).

---

## 3. Notes for NOTEBOOK

| # | Page | Type | Issue | Resolution |
|---|---|---|---|---|
| T1 | 410 | **T** | Jones' kernel printed `Im ζ/((z − ζ)(z − ζ))`; must be `Im ζ/((z − ζ)(z − ζ̄))`. With `(z−ζ)²` the kernel has a double pole and is not a fundamental solution. | `jonesKernel`; residue `1/π` at `ζ` (`jonesH_self`). |
| G2 | 410 | **G** (quoted, now proved) | Decay `O(|z|⁻²)` and the bound on the strip are quoted from [J]. | `jonesSol_decay` (for compactly supported `σ`: the constants depend on the support, which is all M05 needs) and `norm_jonesSol_le_strip` with the explicit bound `(3/π) e^{12K}` on `0 ≤ Im z ≤ 2`, for `σ` carried by `Im ≥ 10`. The key step is the layer-cake lemma `∫ e^{−F} dm ≤ 1` (§1.1), the heart of Jones' estimate. |
| C3 | 409 | **T** (imprecise) | "Thus there is a *bounded* solution `v₁` … in `ℂ₀⁺`." A solution of `∂̄v = σ` is unbounded near atoms of `σ` (it behaves like `c/(π(z − λ))`). Jones' theorem bounds `v` on `ℝ`, and in strips away from the support. | Only the strip bound is used (and proved). |
| C4 | 409 | **C** (clarification) | "`dσ = e^{iεz} dμ₂` is a Carleson measure in the upper half plane" with the Carleson constant of `e^{−ε|Im z|} dμ`: indeed `|e^{iεz}| = e^{−ε Im z} = e^{−ε|Im z|}` on `ℂ⁺`. | In M05, `ρ = expImMeasure ε (ν|_{Im ≥ 10})`, and `IsCarlesonLarge ρ K` follows by restriction. |
| S5 | 410 | **S** | The inner integral `∫_{0 ≤ Im w ≤ Im ζ}`: `0 ≤` is automatic since `σ` lives in `Im ≥ 10`. | `jonesExponent` integrates over `{Im w ≤ Im ζ}`. |
| S6 | 410 | **S** | "Bounded in a strip of width 2": the bound is used only on `1 ≤ Im z ≤ 2` (the support of `∇φ`), and proved on `0 ≤ Im z ≤ 2`. The proof needs `Im ζ ≥ 5 Im z` (for `|z − ζ| ≥ (2/3)|z − ζ̄|`), which is why the split is at `|Im z| = 10`. | `im_div_norm_mul_norm_le`. |

---

## 4. Implementation notes

| Lemma | Est. lines | Notes |
|---|---|---|
| `measure_setOf_measure_le_le` | 60–80 | Work with `m.map h` on `ℝ`; `Measure.map_apply hh hD`. Case split on `BddAbove D`, `sSup D ∈ D`. Alternatively prove `(m.map h) D = ⨆ t ∈ D, (m.map h) (Iic t)` for lower sets `D ⊆ ℝ` via a sequence (`exists_seq_tendsto_sSup`) and `tendsto_measure_iUnion_atTop`. |
| `ofReal_exp_neg_eq_lintegral`, `lintegral_Ioi_mul_exp_neg` | 10 + 15 | `integral_exp_neg_Ioi`, `integrableOn_exp_neg_Ioi`, `Real.Gamma_eq_integral`, `Real.Gamma_two`. |
| `lintegral_exp_neg_measure_le_le_one` | 40 | `lintegral_lintegral_swap` with `Measurable.indicator`; `ENNReal.ofReal_toReal`; split `ℝ = Iic 0 ∪ Ioi 0`. |
| `jonesKernel_eq_jonesH_div`, `jonesH_self`, `re_I_div`, `jonesWeight_*` | 10–20 each | `by_cases`, `field_simp`, `Complex.div_re`, `Complex.normSq_eq_norm_sq`, `Complex.sub_conj`. |
| `re_jonesExponent`, `norm_exp_jonesExponent` | 40 | Factor out "for a.e. `w ∈ S`: `10 ≤ Im w`, `20 ≤ ‖ζ − conj w‖`, `10 ≤ ‖z − conj w‖`" (`ae_restrict_of_ae`). `Integrable.mono'` with constant bounds. |
| `jonesPot_nonneg`, `jonesPot_self_le_mass`, `jonesPot_eq_toReal`, finiteness | 15–25 each | `setIntegral_nonneg_ae`, `setIntegral_mono_ae` with constants. |
| `jonesPot_self_le` | 40 | The two elementary inequalities, then `lintegral_poisson_le`; conversion via `integral_eq_lintegral_of_nonneg_ae` and `ENNReal.toReal_le_of_le_ofReal`. |
| `measurable_jonesKernel` | 30 | `StronglyMeasurable.integral_prod_right'` (`[SFinite ρ]`) on `ℂ × ℂ` with the indicator of the measurable set `{(p, w) | w.im ≤ p.2.im}`. |
| `differentiableOn_jonesExponent`, `differentiableOn_jonesH` | 50 + 10 | `hasDerivAt_integral_of_dominated_loc_of_deriv_le` (needs `AEStronglyMeasurable` in `w`, integrability at `z₀`, derivative bound on a ball). |
| `im_div_norm_mul_norm_le` | 30 | `Complex.sq_norm`/`Complex.normSq_apply`; `nlinarith` on the squares; `Real.sqrt` monotonicity. |
| `norm_jonesKernel_le_strip`, `norm_jonesSol_le_strip` | 30 + 50 | §1.5. |
| `norm_jonesKernel_le_inv`, `jonesSol_decay` | 25 + 40 | `IsCompact.exists_bound_of_continuousOn` or `isCompact_iff_isClosed_bounded` for `R₀`. |
| `integral_jonesKernel_mul_dbar` | 15 | Direct from `integral_holo_mul_dbar_div`. |
| `jonesSol_isWeakDbarSol` | 100 | Model: `isWeakDbarSol_kernel` in MR1949832 `ModelKernels.lean` (same structure, with `ρ` in place of `volume.restrict Ω`). |
| `continuousOn_jonesSol` | 50 | `continuousAt_of_dominated` with a constant bound; `Metric.infDist_pos_iff_notMem_closure`, `IsClosed.closure_eq`. |

**Risks.** Moderate. All arguments are elementary, but there are many integrability side conditions. The only conceptual step is the layer-cake lemma, whose proof is self-contained. Total estimate: 800–1000 lines.

---

## 5. Implementation notes (formal proof)

All statements of §2 are proved (0 `sorry` in `Jones/*.lean`; 893 lines in total). The only
`sorryAx` in `#print axioms` comes from M03: `jonesPot_self_le` and, through it,
`norm_jonesKernel_le_strip` and `norm_jonesSol_le_strip` use `IsCarlesonLarge.lintegral_poisson_le`.
Everything else depends only on `propext`, `Classical.choice`, `Quot.sound`.

Deviations from §1:
- **1.1.1** (`measure_setOf_measure_le_le`). No case analysis on `sup D`. The proof uses
  `m(h⁻¹ D) ≤ (h_*m)(D)` (`Measure.le_map_apply`, no measurability needed) and inner regularity of
  the finite measure `h_*m` on `ℝ` (`MeasurableSet.measure_eq_iSup_isCompact_of_ne_top`). A
  non-empty compact `K ⊆ D` has `max K = sSup K ∈ D` (`IsCompact.sSup_mem`), so
  `(h_*m)(K) ≤ G(max K) ≤ s`.
- **1.1.4**. Tonelli is applied to the indicator of the measurable set `{(a, s) | f a < s}`.
  Measurability of `F` comes from `Monotone.measurable` for `t ↦ (h_*m)(Iic t)`.
- **1.3**. The case `Im ζ < 10` needs no separate treatment except in `jonesPot_self_le`. The helper
  `ae_restrict_im_le` gives `10 ≤ Im w ≤ Im ζ` for a.e. `w` on `{Im w ≤ Im ζ}`. When `Im ζ < 10`,
  the restricted measure is `0` (`restrict_im_le_eq_zero`).
- **1.5.3**. `lintegral_withDensity_eq_lintegral_mul_non_measurable` replaces
  `lintegral_withDensity_eq_lintegral_mul`. This avoids proving that `ζ ↦ e^{−P(z, Im ζ)}` is
  measurable.
- **1.6.2** (`jonesSol_decay`). The proof first derives `h10` from `hL10` and `ρ(Lᶜ) = 0`. With
  `R₁ = max(R₀, 0)` it takes `C = (8/π) R₁ e^{ρ(ℂ)/20} ρ(ℂ)` and `R = 2R₁ + 1`, and uses
  `norm_integral_le_of_norm_le_const`.
- **1.7.2**. The measurability, local integrability and Fubini steps are separate lemmas:
  - `stronglyMeasurable_jonesSol`;
  - `setLIntegral_enorm_jonesKernel_le` and `lintegral_setLIntegral_enorm_jonesKernel_le`, the bound
    `C_ρ(2π + |Q|)ρ(ℂ)`, with `C_ρ = jonesConst ρ`;
  - `locallyIntegrableOn_jonesSol`;
  - `integrable_jonesKernel_mul_dbar`, integrability of `k θ ∂̄β` on `m × ρ`, via `lintegral_prod_symm`.
- **1.7.3**. A ball `D(z₀, r) ⊆ Lᶜ` (`Metric.isOpen_iff`) replaces `dist(z₀, L)`, so the case
  `L = ∅` needs no separate treatment. The dominating constant is `C_ρ/(r/2)`.
  `continuousAt_jonesKernel` is a separate lemma.
- **Linter.** Some frozen statements of the `Measure` section of `Basic.lean` (`jonesPot_nonneg`,
  `jonesPot_self_le`, `jonesPot_eq_toReal`) carried an `[IsFiniteMeasure ρ]` that their proofs do not
  use, hidden by `set_option linter.unusedSectionVars false`; the lint pass of 2026-11-04 replaced the option by
  `omit [IsFiniteMeasure ρ] in` on these statements.

New helper declarations:
- `Basic.lean`: `im_sub_conj_eq_add`, `add_im_le_norm_sub_conj`, `norm_jonesWeight_le`,
  `norm_I_div_sub_conj_le`, `jonesWeight_le_poisson`, `measurableSet_im_le`,
  `measurable_jonesWeight`, `ae_restrict_im_le`, `restrict_im_le_eq_zero`,
  `integrable_I_div_sub_conj`, `integrable_jonesWeight`, `measurable_jonesExponent`,
  `hasDerivAt_jonesExponent_integrand`, `half_im_le_of_mem_ball`.
- `Estimates.lean`: `norm_jonesKernel_eq` (the exact modulus of the kernel), `exp_jonesPot_sub_le`.
- `Weak.lean`: `measurable_jonesKernel_mul`, `stronglyMeasurable_jonesSol`, `jonesConst`,
  `jonesConst_nonneg`, `setLIntegral_enorm_jonesKernel_le`,
  `lintegral_setLIntegral_enorm_jonesKernel_le`, `locallyIntegrableOn_jonesSol`,
  `integrable_jonesKernel_mul_dbar`, `continuousAt_jonesKernel`.
