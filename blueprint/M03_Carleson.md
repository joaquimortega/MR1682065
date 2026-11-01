# M03 — Carleson measures and Carleson sequences

**Lean files:** `OrtegaCerdaSeip/Carleson/Basic.lean` (definitions, transfer lemmas), `OrtegaCerdaSeip/Carleson/Poisson.lean` (Poisson and tail integrals), `OrtegaCerdaSeip/Carleson/Sequences.lean` (point masses, separated sets, Carleson sequences, vertical shifts).

**Paper:** definitions on p. 401 (two-sided Carleson condition for sequences) and p. 409 (two-sided Carleson measures). Uses: p. 403 (`D⁺(Λ ∖ S_A) ≤ K/A`), p. 407 (`‖δ_A‖_∞ → 0`, `Σ|Im λ_k/λ_k²| < ∞`, vertical shifts), pp. 409–410 (Lemma 4 and its application to `Σ (a_k/H'(λ_k)) δ_{λ_k}`).

**Depends on:**
- M00 (`Defs.lean`): `IsTwoSidedCarleson`, `IsTwoSidedCarlesonSeq`, `IsSeparated`, `sigmaDist`, `rect`.
- M01: `volume_ball_complex` (`Foundations/Polar.lean`).
- Mathlib:
  - layer cake: `MeasureTheory.lintegral_eq_lintegral_meas_lt` (no σ-finiteness needed);
  - densities: `MeasureTheory.withDensity_apply`, `MeasureTheory.withDensity_apply_le`, `MeasureTheory.withDensity_absolutelyContinuous`, `MeasureTheory.restrict_withDensity`, `MeasureTheory.lintegral_withDensity_eq_lintegral_mul`, `MeasureTheory.isFiniteMeasure_withDensity_ofReal` (or a direct `lintegral` bound);
  - maps: `MeasureTheory.Measure.map_apply`, `MeasureTheory.setLIntegral_map`, `Complex.continuous_conj`;
  - point masses: `MeasureTheory.Measure.sum_apply`, `MeasureTheory.Measure.dirac_apply'`, `ENNReal.tsum_add`, `ENNReal.tsum_mono_subtype`, `tsum_subtype`;
  - areas: `Complex.volume_preserving_equiv_real_prod`, `Real.volume_Ioo`, `Real.volume_Icc`, `MeasureTheory.Measure.prod_prod`, `MeasureTheory.measure_biUnion_finset`;
  - counting: `Set.PairwiseDisjoint.countable_of_isOpen`, `ENNReal.tsum_set_one`, `ENNReal.tsum_set_const`, `Set.exists_subset_encard_eq`, `Set.encard_le_coe_iff_finite_ncard_le`;
  - integrals in one variable: `integral_rpow`, `intervalIntegral.integral_comp_div`, `MeasureTheory.ofReal_integral_eq_lintegral_ofReal`.

---


> **Correction (2026-11-01, project lead).** The paper's distance is `σ(z, ζ) = |z − ζ|/(1 + |z − ζ̄|)` (checked on a 400-dpi render of p. 401; the bar over `ζ` is invisible at 110 dpi). `Defs.sigmaDist` now uses it. `σ`-separation is Euclidean separation plus pseudo-hyperbolic separation in each half-plane (`IsSeparated.isHypSeparated`, M06). Statements below that assumed `σ = |z−ζ|/(1+|z−ζ|)` have been adjusted.

## 0. The paper

**Definitions.**
- p. 401: "`Λ` is said to satisfy the *two-sided Carleson condition* if for any disk `D` centered on the real axis and of radius `r(D)`, we have `Σ_{λ_k ∈ D ∩ Λ} |Im λ_k| ≤ C r(D)`, with `C` independent of `D`. The smallest such constant `C` will be referred to as the Carleson constant of `Λ`."
- p. 401: "`Λ` is separated if there exists a number `δ > 0` such that `σ(λ_j, λ_k) ≥ δ` whenever `j ≠ k`", with `σ(z, ζ) = |z − ζ|/(1 + |z − ζ̄|)` (`Defs.sigmaDist`; note the conjugate in the denominator).
- p. 409: "We say that a measure `μ ∈ M(ℂ)` is a *two-sided Carleson measure* whenever there is a constant `K` such that `|μ|(D) ≤ K r(D)`, where `D` is any disk of radius `r(D)` with its center on the real axis. The smallest such constant `K` is called the Carleson constant of `μ`."

**Uses in the paper.**
- p. 403: "the two-sided Carleson condition (or even the separation) implies the following upper bound on the density outside `S_A`: `D⁺(Λ ∖ S_A) ≤ K/A`".
- p. 407: "`δ_A(x) = (1/π) Σ_{|η_k| ≥ A} |η_k|/((x − ξ_k)² + η_k²)`. By the separation of `Λ`, it is clear that `‖δ_A‖_∞ → 0` when `A → ∞`." "We may assume for convenience that `η_k ≠ 0` for all `k` because `Λ` may be shifted vertically: `Λ` is interpolating if and only if `Λ + ia` is interpolating, and the density and separation conditions of Theorem 1 are also stable under vertical shifts. The Carleson condition implies `Σ |Im λ_k/λ_k²| < ∞`."
- p. 409 (proof of Lemma 4): "By hypothesis, `dσ = e^{iεz} dμ₂` is a Carleson measure in the upper half plane `ℂ₀⁺`."
- p. 410: "This function `u` is obtained from Lemma 4, because the measure `μ = Σ_{λ_k ∈ Λ'} (a_k/H'_Λ(λ_k)) δ_{λ_k}` satisfies the hypothesis of that lemma", where (p. 408) `|H'_Λ(λ_k)| ≃ e^{(τ−ε)|Im λ_k|}/(1 + |Im λ_k|)` and `|a_k| ≤ e^{τ|Im λ_k|}`, so `|μ|({λ_k}) ≲ e^{ε|Im λ_k|}(1 + |Im λ_k|)`.

---

## 1. Detailed proofs

Throughout, `K : ℝ≥0`, `x, s ∈ ℝ` are identified with points of `ℂ`, and `D(x, r) = ball x r`.

### 1.1 Definitions (`Carleson/Basic.lean`)

- `IsCarlesonWith ν K`: `ν(D(x, r)) ≤ K r` for all `x ∈ ℝ`, `r > 0`. By definition `IsTwoSidedCarleson ν ↔ ∃ K, IsCarlesonWith ν K` (`isTwoSidedCarleson_iff`, `Iff.rfl`).
- `IsCarlesonLarge ν K`: `ν(D(x, r)) ≤ K r` for `x ∈ ℝ` and `r ≥ 1` only.
- `expImMeasure ε ν = e^{−ε|Im z|} dν(z)` (`withDensity`), the measure of the hypothesis of Lemma 4.

**Why the large-scale notion (gap G1, §3).** A measure with an atom `c δ_λ`, `c > 0`, at a point `λ` with `|Im λ| < r` violates `ν(D(Re λ, r)) ≤ K r` as `r → |Im λ|⁺` unless `c ≤ K |Im λ|`. The measures `Σ (a_k/H'(λ_k)) δ_{λ_k}` to which the paper applies Lemma 4 on p. 410 have atoms of size `≍ 1` at points `λ_k` that may lie on `ℝ` (real interpolating sequences are the classical case). So they are *not* two-sided Carleson in the sense of p. 409. They are Carleson at scales `r ≥ 1` (`isCarlesonLarge_diracSum`, §1.6). Every estimate used in M03–M05 needs only scales `r ≥ 1`, so M05 proves Lemma 4 under `IsCarlesonLarge` (`lemma4_strong`), which implies the printed form.

### 1.2 Elementary properties

1. `IsCarlesonWith.isCarlesonLarge`: immediate (`1 ≤ r ⇒ 0 < r`).
2. `IsCarlesonLarge.mono` (`ν' ≤ ν`), `IsCarlesonLarge.mono_const` (`K ≤ K'`): immediate.
3. `IsCarlesonLarge.measure_ball_le`: `ν(D(x, r)) ≤ K max(r, 1)` for every `r`. If `r ≥ 1`, this is the hypothesis. If `r < 1`, then `D(x, r) ⊆ D(x, 1)` and `ν(D(x, 1)) ≤ K · 1`.
4. `isCarlesonLarge_of_isFiniteMeasure`: `ν(D(x, r)) ≤ ν(ℂ) ≤ ν(ℂ) r` for `r ≥ 1`. (Used in M05 to bound Jones' solution qualitatively, with a constant depending on the measure.)
5. `IsCarlesonLarge.withDensity_le_one`: `(f ν)(D) = ∫_D f dν ≤ ν(D)` if `f ≤ 1` (`withDensity_apply`, `measurableSet_ball`, `setLIntegral_mono` with the constant `1`, `setLIntegral_one`).
6. `IsCarlesonLarge.map_conj`: `conj⁻¹(D(x, r)) = D(x, r)` for `x ∈ ℝ` (since `|z̄ − x| = |z − x|`), and `Measure.map_apply` (`conj` is continuous, hence measurable).

### 1.3 The measure `e^{−ε|Im z|} ν` and transfer on strips

1. `expImMeasure_absolutelyContinuous`: `withDensity_absolutelyContinuous`.
2. `isFiniteMeasure_expImMeasure` (`ε ≥ 0`): the density is `≤ 1`, so `expImMeasure ε ν (ℂ) ≤ ν(ℂ) < ∞`.
3. `expImMeasure_restrict`: `restrict_withDensity` (measurable `s`).
4. `expImMeasure_map_conj`: for measurable `s`, both sides give `∫_{conj⁻¹ s} e^{−ε|Im z|} dν`, because `|Im z̄| = |Im z|` (`withDensity_apply`, `setLIntegral_map`, `Measure.map_apply`). Use `Measure.ext`.
5. `IsCarlesonLarge.to_expImMeasure` (`ε ≥ 0`): 1.2.5 with `f = e^{−ε|Im z|} ≤ 1`.
6. `IsCarlesonLarge.of_expImMeasure` (**transfer on strips**, `ε ≥ 0`): if `|Im z| ≤ b` `ν`-a.e., then `1 ≤ e^{εb} e^{−ε|Im z|}` `ν`-a.e., so

   `ν(D) = ∫_D 1 dν ≤ e^{εb} ∫_D e^{−ε|Im z|} dν = e^{εb} (expImMeasure ε ν)(D) ≤ e^{εb} K r`.

   (`setLIntegral_mono_ae`, `lintegral_const_mul`; the constant is `Real.toNNReal (e^{εb}) * K`.)

### 1.4 Lebesgue measure on strips (`isCarlesonWith_volume_strip`)

For `a ≤ b`, `S = {a ≤ Im z ≤ b}`: `D(x, r) ∩ S ⊆ {x − r < Re z < x + r, a ≤ Im z ≤ b}`. Under `Complex.measurableEquivRealProd` (volume preserving, `Complex.volume_preserving_equiv_real_prod`) the right side is `Ioo (x−r) (x+r) ×ˢ Icc a b`, of measure `2r(b − a)` (`Measure.prod_prod`, `Real.volume_Ioo`, `Real.volume_Icc`). So `vol|_S(D(x, r)) ≤ 2(b − a) r`. Used by M05 with `S = {1 ≤ Im z ≤ 2}` (constant `2`).

### 1.5 Poisson integrals and tails (`Carleson/Poisson.lean`)

Fix `ν` with `IsCarlesonLarge ν K`.

**Lemma 1.5.1 (`lintegral_sqrt_div_add_one_le`).** For `t ≥ 1`: `∫_{(0, 1/t)} (√(t/s) + 1) ds ≤ 3`.

*Proof.* `∫_0^{1/t} √t s^{−1/2} ds = √t · 2 (1/t)^{1/2} = 2` (`integral_rpow` with exponent `−1/2 > −1`, then `ofReal_integral_eq_lintegral_ofReal`), and `∫_0^{1/t} 1 = 1/t ≤ 1`.

**Lemma 1.5.2 (`setOf_lt_poisson_eq_ball`).** For `t > 0` and `0 < λ < 1/t`: `{w : λ < t/(|w − s|² + t²)} = D(s, √(t/λ − t²))`.

*Proof.* `λ < t/(r² + t²) ⟺ r² + t² < t/λ ⟺ r² < t/λ − t²`, and `t/λ − t² > 0` because `λ < 1/t`; take square roots (`Real.lt_sqrt`, `r ≥ 0`).

**Lemma 1.5.3 (`IsCarlesonLarge.lintegral_poisson_le`, Poisson bound).** For `s ∈ ℝ`, `t ≥ 1`:

`∫ t/(|w − s|² + t²) dν(w) ≤ 3K`.

*Proof.* Let `f(w) = t/(|w − s|² + t²) ∈ (0, 1/t]`. By the layer-cake formula (`lintegral_eq_lintegral_meas_lt`, `f ≥ 0` continuous), `∫ f dν = ∫_{(0,∞)} ν{f > λ} dλ`.
- For `λ ≥ 1/t`, `{f > λ} = ∅`.
- For `0 < λ < 1/t`, `{f > λ} = D(s, R_λ)` with `R_λ = √(t/λ − t²)` (1.5.2), and by 1.2.3, `ν(D(s, R_λ)) ≤ K max(R_λ, 1) ≤ K(√(t/λ) + 1)`.

So `∫ f dν ≤ K ∫_0^{1/t}(√(t/λ) + 1) dλ ≤ 3K` (1.5.1).

*Remark.* For `IsCarlesonWith` the same proof gives `πK/2`. The hint's "`∫ t/|z − w̄|² dρ(w)` over `Im w ≥ 0`" follows: `|z − w̄|² = (s − Re w)² + (t + Im w)² ≥ |w − s|² + t²` for `Im w ≥ 0`. M04 uses the form above directly (`jonesPot_self_le`).

**Lemma 1.5.4 (`IsCarlesonLarge.lintegral_tail_le`, tail bound).** For `x ∈ ℝ`, `R ≥ 1`:

`∫_{|x − w| ≥ R} dν(w)/|x − w|² ≤ 6K/R`.

*Proof.* For `|x − w| ≥ R`: `R² + |x − w|² ≤ 2|x − w|²`, so `1/|x−w|² ≤ (2/R) · R/(|w − x|² + R²)`. Integrate and apply 1.5.3 with `t = R`.

**Lemma 1.5.5 (`IsCarlesonLarge.lintegral_abs_im_ge_le`, vertical tail).** For `x ∈ ℝ`, `A ≥ 1`: `∫_{|Im w| ≥ A} dν(w)/|x − w|² ≤ 6K/A`.

*Proof.* `|x − w| ≥ |Im w| ≥ A`, so `{|Im w| ≥ A} ⊆ D(x, A)ᶜ`; apply 1.5.4 (`setLIntegral_mono_set`).

For `ν = Σ_λ |Im λ| δ_λ` (Carleson by `isTwoSidedCarlesonSeq_iff`), the left side is `π δ_A(x)` (p. 407). Hence `‖δ_A‖_∞ ≤ 6K/(πA) → 0`.

*Remark (the paper's justification).* The paper derives `‖δ_A‖_∞ → 0` from the separation of `Λ`. With the paper's `σ` this is correct (referee rv1, finding 1): `σ`-separation makes the pseudo-hyperbolic discs `Δ(λ, δ/2)`, `λ ∈ Λ ∩ ℂ^±`, pairwise disjoint; each has area `≳ δ²(Im λ)²`, and on it `Im w ≍ Im λ`, `|x − w| ≲ |x − λ|`. So `π δ_A(x) ≲ δ⁻² ∫_{|Im w| ≥ A/3} dA(w)/(|Im w| |x − w|²) ≲ δ⁻²/A`, uniformly in `x`. The formalization uses the Carleson route above instead, since Theorem 1 assumes the Carleson condition anyway.

### 1.6 Point masses, separated sets, Carleson sequences (`Carleson/Sequences.lean`)

`diracSum Λ c = Σ_{λ ∈ Λ} c(λ) δ_λ := Measure.sum (fun w : Λ ↦ c w • dirac w)`.

1. **`diracSum_apply`.** For measurable `s`: `diracSum Λ c s = Σ'_{w : Λ} c(w) 1_s(w) = Σ'_{w : Λ ∩ s} c(w)` (`Measure.sum_apply`, `Measure.smul_apply`, `dirac_apply'`, `tsum_subtype` twice, `Set.indicator`).
2. **`isTwoSidedCarlesonSeq_iff`.** With `c = ofReal |Im|` and `s = ball x r`, 1 turns the measure inequality into the defining inequality of `IsTwoSidedCarlesonSeq`, verbatim.
3. **`IsSeparated.exists_pos_le_norm_sub`.** `σ(a, b) = |a−b|/(1+|a−b̄|) ≤ |a − b|`, so the same `δ` works. (The converse is false for this `σ`: Euclidean separation does not imply `IsSeparated`, e.g. `{i4^k, 1 + i4^k : k ≥ 1}`. The former M08 lemma `isSeparated_iff_exists_le_norm_sub` claimed it and has been removed; referee rv2, F2.)
4. **`encard_inter_ball_le`.** Let `Λ` be `δ`-separated (Euclidean). If `r ≤ 0` the ball is empty. Otherwise, for any finite `F ⊆ Λ ∩ D(z, r)`, the discs `D(λ, δ/2)`, `λ ∈ F`, are pairwise disjoint and contained in `D(z, r + δ/2)`. Hence `#F · π δ²/4 ≤ π (r + δ/2)²` (`measure_biUnion_finset`, `volume_ball_complex`, `measure_mono`), i.e. `#F ≤ (2r/δ + 1)²`. Bounded finite subsets give the bound on `encard` (if `Λ ∩ D` were infinite it would contain finite subsets of every size: `Set.exists_subset_encard_eq`).
5. **`encard_inter_rect_le`.** The same argument in the rectangle `{t < Re z < t + r, |Im z| < A}`. The discs `D(λ, δ/2)` lie in `(t − δ/2, t + r + δ/2) × (−A − δ/2, A + δ/2)`, of area `(r + δ)(2A + δ)` (1.4). So `#F ≤ 4(r + δ)(2A + δ)/(πδ²)`. If `r ≤ 0` or `A ≤ 0`, the rectangle is empty (and `ofReal` of a negative number is `0`). Used by M08/M11 (`nPlus`, `nMinus` are finite for separated `Λ`).
6. **`IsSeparated.countable`.** The discs `D(λ, δ/2)` are disjoint open sets, and ℂ is separable (`Set.PairwiseDisjoint.countable_of_isOpen`).
7. **`IsTwoSidedCarlesonSeq.ofReal_mul_encard_le`.** With `K` the Carleson constant: `A · #(Λ ∩ D(x,r) ∩ {|Im| ≥ A}) ≤ Σ_{Λ ∩ D(x,r)} |Im λ| ≤ K r` (`ENNReal.tsum_mono_subtype`, `tsum_const`-type bound `Σ_{w ∈ F} A ≤ Σ_{w∈F} |Im w|`). For `A ≤ 0`, `ofReal A = 0` and `0 · ∞ = 0`. This is the input for `D⁺(Λ ∖ S_A) ≤ K/A` (p. 403, M11).
8. **`tsum_one_add_abs_im_le`.** Let `δ` be as in 3 and `K₀` the Carleson constant. For `x ∈ ℝ`, `r ≥ 1`:

   `Σ_{Λ ∩ D(x,r)} (1 + |Im λ|) = #(Λ ∩ D(x,r)) + Σ_{Λ ∩ D(x,r)} |Im λ|` (`ENNReal.tsum_add`, `ENNReal.ofReal_add`).

   - Points with `|Im λ| ≥ 1`: by 7 with `A = 1`, at most `K₀ r`.
   - Points with `|Im λ| < 1`: they lie in `rect (x − r) (2r) 1`, so by 5 at most `4(2r + δ)(2 + δ)/(πδ²) ≤ 4(2 + δ)²/(πδ²) · r` (using `r ≥ 1`).

   So `K = 2K₀ + 4(2 + δ)²/(πδ²)` works.
9. **`isCarlesonLarge_diracSum`.** For `Λ' ⊆ Λ` and `c(w) ≤ 1 + |Im w|` on `Λ'`: by 1, `diracSum Λ' c (D) = Σ_{Λ' ∩ D} c ≤ Σ_{Λ ∩ D} (1 + |Im|) ≤ K r` (`ENNReal.tsum_mono_subtype`, `ENNReal.tsum_le_tsum`).

   *How M14 uses it.* With `|a_k/H'(λ_k)| ≤ M e^{ε|Im λ_k|}(1 + |Im λ_k|)`, take `ν = Σ_{Λ'} |a_k/H'(λ_k)|/M · δ_{λ_k}`, `σ = (a_k/H'(λ_k))/|a_k/H'(λ_k)|`. Then `expImMeasure ε ν = diracSum Λ' (|a_k/H'|e^{−ε|Im|}/M)` (`withDensity_sum`, `dirac_withDensity`), whose weights are `≤ 1 + |Im λ_k|`. So it is `IsCarlesonLarge` with a constant independent of `Λ'`. `ν` is finite with compact support when `Λ'` is finite.
10. **`IsSeparated.image_add`.** `σ` is invariant under real translations and under `conj`, but not under vertical ones (`σ(i, 2i) = 1/4`, while `σ(−i/2, i/2) = 1`). For `c ∈ ℂ`:

    `a + c − conj(b + c) = (a − b̄) + (c − c̄) = (a − b̄) + 2i Im c`, so `1 + |a + c − conj(b + c)| ≤ 1 + |a − b̄| + 2|Im c| ≤ (1 + 2|Im c|)(1 + |a − b̄|)`.

    Hence `σ(a + c, b + c) ≥ σ(a, b)/(1 + 2|Im c|)`, and `Λ + c` is separated with constant `δ/(1 + 2|Im c|)`.
11. **`IsTwoSidedCarlesonSeq.image_add_ofReal_mul_I`** (vertical shift by `a ∈ ℝ`). Let `δ ≤ 1` be a separation constant (3), `K₀` the Carleson constant, `K` from 8. Let `x ∈ ℝ`, `r > 0`, and `Λ_a = Λ + ia`. The map `w ↦ w + ia` is injective, so `Σ_{μ ∈ Λ_a ∩ D(x,r)} |Im μ| = Σ_{λ ∈ Λ ∩ D(x − ia, r)} |Im λ + a|` (`tsum` over an image of an injective map: `Equiv.tsum_eq` with `Equiv.Set.image`).
    - *Small radii, `r ≤ 1`.* Each `μ ∈ D(x, r)` has `|Im μ| < r`, and `#(Λ_a ∩ D(x,r)) ≤ (2/δ + 1)²` (4, using `r ≤ 1`). So the sum is `≤ (2/δ+1)² r`.
    - *Large radii, `r ≥ 1`.* `D(x − ia, r) ⊆ D(x, r + |a|)` and `|Im λ + a| ≤ |Im λ| + |a| ≤ |a|(1 + |Im λ|) + (1 + |Im λ|)`. So the sum is `≤ (1 + |a|) Σ_{Λ ∩ D(x, r+|a|)} (1 + |Im λ|) ≤ (1+|a|) K (r + |a|) ≤ (1 + |a|)² K r` (by 8, `r + |a| ≥ 1`).

    The constant `max((2/δ+1)², (1+|a|)²K)` works. **Separation is needed:** `Λ = ⋃_{n ≥ 1} {n + k/n³ : 0 ≤ k < n} ⊆ ℝ` is Carleson (all `Im λ = 0`), but `Λ + ia` has `n` points of height `a` in `D(n, 2a)`, so it is not. The paper only claims that "the density and separation conditions" are stable (p. 407), but the proof of sufficiency also needs the Carleson condition for `Λ + ia` (§3, G2).

---

## 2. Lean statements

All statements are proved (no `sorry`; axioms `propext`, `Classical.choice`, `Quot.sound` only). The helper lemmas added during the implementation are listed in §4.1.

```lean
-- OrtegaCerdaSeip/Carleson/Basic.lean
def IsCarlesonWith (ν : Measure ℂ) (K : ℝ≥0) : Prop :=
  ∀ x : ℝ, ∀ r : ℝ, 0 < r → ν (ball (x : ℂ) r) ≤ K * ENNReal.ofReal r

def IsCarlesonLarge (ν : Measure ℂ) (K : ℝ≥0) : Prop :=
  ∀ x : ℝ, ∀ r : ℝ, 1 ≤ r → ν (ball (x : ℂ) r) ≤ K * ENNReal.ofReal r

def expImMeasure (ε : ℝ) (ν : Measure ℂ) : Measure ℂ :=
  ν.withDensity fun z ↦ ENNReal.ofReal (Real.exp (-ε * |z.im|))

theorem isTwoSidedCarleson_iff {ν : Measure ℂ} :
    IsTwoSidedCarleson ν ↔ ∃ K, IsCarlesonWith ν K

theorem IsCarlesonWith.isCarlesonLarge {ν : Measure ℂ} {K : ℝ≥0} (h : IsCarlesonWith ν K) :
    IsCarlesonLarge ν K

theorem IsCarlesonLarge.mono {ν ν' : Measure ℂ} {K : ℝ≥0} (h : IsCarlesonLarge ν K)
    (h' : ν' ≤ ν) : IsCarlesonLarge ν' K

theorem IsCarlesonLarge.mono_const {ν : Measure ℂ} {K K' : ℝ≥0} (h : IsCarlesonLarge ν K)
    (hK : K ≤ K') : IsCarlesonLarge ν K'

theorem IsCarlesonLarge.measure_ball_le {ν : Measure ℂ} {K : ℝ≥0} (h : IsCarlesonLarge ν K)
    (x : ℝ) (r : ℝ) : ν (ball (x : ℂ) r) ≤ K * ENNReal.ofReal (max r 1)

theorem isCarlesonLarge_of_isFiniteMeasure (ν : Measure ℂ) [IsFiniteMeasure ν] :
    IsCarlesonLarge ν (ν univ).toNNReal

theorem IsCarlesonLarge.withDensity_le_one {ν : Measure ℂ} {K : ℝ≥0} (h : IsCarlesonLarge ν K)
    {f : ℂ → ℝ≥0∞} (hf : ∀ z, f z ≤ 1) : IsCarlesonLarge (ν.withDensity f) K

theorem IsCarlesonLarge.map_conj {ν : Measure ℂ} {K : ℝ≥0} (h : IsCarlesonLarge ν K) :
    IsCarlesonLarge (ν.map (starRingEnd ℂ)) K

theorem expImMeasure_absolutelyContinuous (ε : ℝ) (ν : Measure ℂ) : expImMeasure ε ν ≪ ν

theorem isFiniteMeasure_expImMeasure {ε : ℝ} (hε : 0 ≤ ε) (ν : Measure ℂ) [IsFiniteMeasure ν] :
    IsFiniteMeasure (expImMeasure ε ν)

theorem expImMeasure_restrict (ε : ℝ) (ν : Measure ℂ) {s : Set ℂ} (hs : MeasurableSet s) :
    expImMeasure ε (ν.restrict s) = (expImMeasure ε ν).restrict s

theorem expImMeasure_map_conj (ε : ℝ) (ν : Measure ℂ) :
    expImMeasure ε (ν.map (starRingEnd ℂ)) = (expImMeasure ε ν).map (starRingEnd ℂ)

theorem IsCarlesonLarge.to_expImMeasure {ε : ℝ} (hε : 0 ≤ ε) {ν : Measure ℂ} {K : ℝ≥0}
    (h : IsCarlesonLarge ν K) : IsCarlesonLarge (expImMeasure ε ν) K

theorem IsCarlesonLarge.of_expImMeasure {ε b : ℝ} (hε : 0 ≤ ε) {ν : Measure ℂ} {K : ℝ≥0}
    (h : IsCarlesonLarge (expImMeasure ε ν) K) (hb : ∀ᵐ z ∂ν, |z.im| ≤ b) :
    IsCarlesonLarge ν (Real.toNNReal (Real.exp (ε * b)) * K)

theorem isCarlesonWith_volume_strip {a b : ℝ} (hab : a ≤ b) :
    IsCarlesonWith (volume.restrict {z : ℂ | a ≤ z.im ∧ z.im ≤ b})
      (Real.toNNReal (2 * (b - a)))
```

```lean
-- OrtegaCerdaSeip/Carleson/Poisson.lean
theorem lintegral_sqrt_div_add_one_le {t : ℝ} (ht : 1 ≤ t) :
    ∫⁻ s in Ioo 0 (1 / t), ENNReal.ofReal (Real.sqrt (t / s) + 1) ≤ 3

theorem setOf_lt_poisson_eq_ball {t : ℝ} (ht : 0 < t) (s : ℝ) {lam : ℝ} (hlam : 0 < lam)
    (hlamt : lam < 1 / t) :
    {w : ℂ | lam < t / (‖w - s‖ ^ 2 + t ^ 2)} = ball (s : ℂ) (Real.sqrt (t / lam - t ^ 2))

theorem IsCarlesonLarge.lintegral_poisson_le {ν : Measure ℂ} {K : ℝ≥0} (h : IsCarlesonLarge ν K)
    (s : ℝ) {t : ℝ} (ht : 1 ≤ t) :
    ∫⁻ w, ENNReal.ofReal (t / (‖w - s‖ ^ 2 + t ^ 2)) ∂ν ≤ 3 * K

theorem IsCarlesonLarge.lintegral_tail_le {ν : Measure ℂ} {K : ℝ≥0} (h : IsCarlesonLarge ν K)
    (x : ℝ) {R : ℝ} (hR : 1 ≤ R) :
    ∫⁻ w in (ball (x : ℂ) R)ᶜ, ENNReal.ofReal (1 / ‖(x : ℂ) - w‖ ^ 2) ∂ν ≤
      ENNReal.ofReal (6 / R) * K

theorem IsCarlesonLarge.lintegral_abs_im_ge_le {ν : Measure ℂ} {K : ℝ≥0}
    (h : IsCarlesonLarge ν K) (x : ℝ) {A : ℝ} (hA : 1 ≤ A) :
    ∫⁻ w in {w : ℂ | A ≤ |w.im|}, ENNReal.ofReal (1 / ‖(x : ℂ) - w‖ ^ 2) ∂ν ≤
      ENNReal.ofReal (6 / A) * K
```

```lean
-- OrtegaCerdaSeip/Carleson/Sequences.lean
def diracSum (Λ : Set ℂ) (c : ℂ → ℝ≥0∞) : Measure ℂ :=
  Measure.sum fun w : Λ ↦ c w • Measure.dirac (w : ℂ)

theorem diracSum_apply (Λ : Set ℂ) (c : ℂ → ℝ≥0∞) {s : Set ℂ} (hs : MeasurableSet s) :
    diracSum Λ c s = ∑' w : ↥(Λ ∩ s), c w

theorem isTwoSidedCarlesonSeq_iff (Λ : Set ℂ) :
    IsTwoSidedCarlesonSeq Λ ↔
      ∃ K, IsCarlesonWith (diracSum Λ fun w ↦ ENNReal.ofReal |w.im|) K

theorem IsSeparated.exists_pos_le_norm_sub {Λ : Set ℂ} (h : IsSeparated Λ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ a ∈ Λ, ∀ b ∈ Λ, a ≠ b → δ ≤ ‖a - b‖

theorem encard_inter_ball_le {Λ : Set ℂ} {δ : ℝ} (hδ : 0 < δ)
    (hΛ : ∀ a ∈ Λ, ∀ b ∈ Λ, a ≠ b → δ ≤ ‖a - b‖) (z : ℂ) (r : ℝ) :
    (Λ ∩ ball z r).encard ≤ ENNReal.ofReal ((2 * r / δ + 1) ^ 2)

theorem encard_inter_rect_le {Λ : Set ℂ} {δ : ℝ} (hδ : 0 < δ)
    (hΛ : ∀ a ∈ Λ, ∀ b ∈ Λ, a ≠ b → δ ≤ ‖a - b‖) (t r A : ℝ) :
    (Λ ∩ rect t r A).encard ≤
      ENNReal.ofReal (4 * (r + δ) * (2 * A + δ) / (Real.pi * δ ^ 2))

theorem IsSeparated.countable {Λ : Set ℂ} (h : IsSeparated Λ) : Λ.Countable

theorem IsTwoSidedCarlesonSeq.ofReal_mul_encard_le {Λ : Set ℂ} (h : IsTwoSidedCarlesonSeq Λ) :
    ∃ K : ℝ≥0, ∀ x : ℝ, ∀ r : ℝ, 0 < r → ∀ A : ℝ,
      ENNReal.ofReal A * (Λ ∩ ball (x : ℂ) r ∩ {w | A ≤ |w.im|}).encard ≤
        K * ENNReal.ofReal r

theorem tsum_one_add_abs_im_le {Λ : Set ℂ} (hsep : IsSeparated Λ)
    (hC : IsTwoSidedCarlesonSeq Λ) :
    ∃ K : ℝ≥0, ∀ x : ℝ, ∀ r : ℝ, 1 ≤ r →
      ∑' w : ↥(Λ ∩ ball (x : ℂ) r), ENNReal.ofReal (1 + |(w : ℂ).im|) ≤
        K * ENNReal.ofReal r

theorem isCarlesonLarge_diracSum {Λ : Set ℂ} (hsep : IsSeparated Λ)
    (hC : IsTwoSidedCarlesonSeq Λ) :
    ∃ K : ℝ≥0, ∀ Λ' ⊆ Λ, ∀ c : ℂ → ℝ≥0∞, (∀ w ∈ Λ', c w ≤ ENNReal.ofReal (1 + |w.im|)) →
      IsCarlesonLarge (diracSum Λ' c) K

theorem IsSeparated.image_add {Λ : Set ℂ} (h : IsSeparated Λ) (c : ℂ) :
    IsSeparated ((fun w ↦ w + c) '' Λ)

theorem IsTwoSidedCarlesonSeq.image_add_ofReal_mul_I {Λ : Set ℂ} (hsep : IsSeparated Λ)
    (hC : IsTwoSidedCarlesonSeq Λ) (a : ℝ) :
    IsTwoSidedCarlesonSeq ((fun w ↦ w + (a : ℂ) * I) '' Λ)
```

**Exported to:** M04 (`IsCarlesonLarge`, `lintegral_poisson_le`); M05 (everything in `Basic`, `lintegral_tail_le`, `isCarlesonWith_volume_strip`); M14 (`isCarlesonLarge_diracSum`, `diracSum`, `IsTwoSidedCarlesonSeq.image_add_ofReal_mul_I`); M06/M07/M12 (`lintegral_abs_im_ge_le` for `δ_A`, `lintegral_tail_le` for `Σ |Im λ_k/λ_k²|`); M08/M11 (`encard_inter_rect_le`, `encard_inter_ball_le`, `IsTwoSidedCarlesonSeq.ofReal_mul_encard_le`).

---

## 3. Notes for NOTEBOOK

| # | Page | Type | Issue | Resolution |
|---|---|---|---|---|
| G1 | 410 (with 409) | **G** | Lemma 4 is applied to `μ = Σ_{λ_k ∈ Λ'} (a_k/H'_Λ(λ_k)) δ_{λ_k}`. Its atoms have size `|a_k/H'(λ_k)| ≍ e^{ε|Im λ_k|}(1+|Im λ_k|)` (from `|H'_Λ(λ_k)| ≃ e^{(τ−ε)|Im λ_k|}/(1+|Im λ_k|)`, p. 408), so `e^{−ε|Im z|}|μ|` has atoms of size `≍ 1`. An atom of size `≍ 1` at `λ` violates `|μ|(D(x, r)) ≤ K r` for small `r`, e.g. at real `λ_k`. So "`μ` satisfies the hypothesis of that lemma" is false for the hypothesis as printed (Carleson at all scales). | Every estimate in the proof of Lemma 4 uses only discs of radius `r ≥ 1` (§1.5; M04 §1.3; M05 §1.2). Lemma 4 is proved under `IsCarlesonLarge` (`lemma4_strong`, X), and `isCarlesonLarge_diracSum` shows that the measures of p. 410 satisfy it. |
| G2 | 407 | **G** | "`Λ` may be shifted vertically … the density and separation conditions of Theorem 1 are also stable under vertical shifts." The sufficiency proof also needs the Carleson condition for `Λ + ia`, which is not mentioned. It holds for *separated* `Λ` only. | `IsTwoSidedCarlesonSeq.image_add_ofReal_mul_I` (§1.6.11). |
| S3 | 401, 409 | **S** | Dyadic decompositions (the usual proofs of Carleson-measure estimates) are replaced by the layer-cake formula: the super-level sets of `t/(|w−s|²+t²)` are discs centred on `ℝ`. | §1.5. |
| X4 | 409 | **X** | Carleson estimates are proved for the large-scale condition `IsCarlesonLarge` (radii `r ≥ 1`), which is implied by the two-sided Carleson condition. | Needed for G1. |

---

## 4. Implementation notes

| Lemma | Est. lines | Notes |
|---|---|---|
| `mono`, `mono_const`, `measure_ball_le`, `isCarlesonLarge_of_isFiniteMeasure` | 5–15 each | `Measure.le_iff'`, `measure_mono`, `ball_subset_ball`, `ENNReal.ofReal_one`, `ENNReal.coe_toNNReal (measure_ne_top _ _)`. |
| `withDensity_le_one`, `map_conj`, `to_expImMeasure` | 10–20 | `withDensity_apply _ measurableSet_ball`; for `map_conj` show `starRingEnd ℂ ⁻¹' ball (x:ℂ) r = ball (x:ℂ) r` by `ext; simp [dist_eq_norm, ← Complex.norm_conj]` (`conj (z − x) = conj z − x`). |
| `isFiniteMeasure_expImMeasure`, `expImMeasure_restrict`, `expImMeasure_map_conj` | 10–25 | `isFiniteMeasure_withDensity_ofReal` needs integrability; simpler: `⟨(withDensity_apply_le _ _).trans_lt …⟩` with `lintegral_mono` and `f ≤ 1`. `Measure.ext` for `map_conj`. |
| `of_expImMeasure` | 25 | `ae_restrict_of_ae`, `setLIntegral_mono_ae`; `Real.exp_le_exp`, `ENNReal.ofReal_mul`. |
| `isCarlesonWith_volume_strip` | 30–40 | The only place where areas of rectangles appear; `Complex.volume_preserving_equiv_real_prod.measure_preimage`. |
| `lintegral_sqrt_div_add_one_le` | 30 | `lintegral_add_left`, `setLIntegral_const`, `ofReal_integral_eq_lintegral_ofReal` + `integral_rpow` (or `intervalIntegral.integral_rpow`); `Real.sqrt_eq_rpow`, `Real.div_rpow`. |
| `setOf_lt_poisson_eq_ball` | 15 | `Real.lt_sqrt`, `lt_div_iff₀`, `mem_ball`, `dist_eq_norm`. |
| `lintegral_poisson_le` | 40 | `lintegral_eq_lintegral_meas_lt`; split `Ioi 0 = Ioo 0 (1/t) ∪ Ici (1/t)` (`lintegral_union`), the second part is `0`. |
| `lintegral_tail_le`, `lintegral_abs_im_ge_le` | 20 + 10 | `setLIntegral_mono`, `lintegral_mono_set`, `lintegral_const_mul`. |
| `diracSum_apply`, `isTwoSidedCarlesonSeq_iff` | 20 + 10 | `Measure.sum_apply`, `dirac_apply'`, `tsum_subtype`. Watch the coercions `↥(Λ ∩ s) → ↥Λ → ℂ`. |
| `encard_inter_ball_le`, `encard_inter_rect_le` | 60 + 40 | Finite-subset argument; `Set.encard_le_coe_iff_finite_ncard_le`, `Set.exists_subset_encard_eq`, `Set.Finite.encard_eq_coe_toFinset_card`; `measure_biUnion_finset`, `Finset.sum_const`. Factor out one lemma "`n` disjoint discs of radius `ρ` inside a set of measure `V` ⇒ `n πρ² ≤ V`". |
| `IsSeparated.countable` | 15 | `Set.PairwiseDisjoint.countable_of_isOpen`. |
| `ofReal_mul_encard_le`, `tsum_one_add_abs_im_le`, `isCarlesonLarge_diracSum` | 30 + 50 + 20 | `ENNReal.tsum_add`; `Set.encard` vs `tsum`: `ENNReal.tsum_set_one : ∑' _ : s, 1 = s.encard`, `ENNReal.tsum_set_const`. |
| `image_add`, `image_add_ofReal_mul_I` | 15 + 70 | `Equiv.Set.image`, `Equiv.tsum_eq`. |

**Risks.** Low. The only nontrivial measure theory is the layer-cake formula (in Mathlib) and areas of rectangles. `tsum` manipulations over subtypes are tedious but routine.

### 4.1 As implemented (2026-11-02)

All 28 `sorry`s of the scaffold (31 frozen theorems, 4 definitions) are proved; no `sorry` remains, axioms `propext`, `Classical.choice`, `Quot.sound` only. The three files have 200 + 164 + 362 = 726 lines. The proofs follow §1. Deviations and additions:

- **Helpers.**
  - `Basic`: `preimage_conj_ball_ofReal` (`conj⁻¹' D(x,r) = D(x,r)`), `expIm_density_le_one`, `measurable_expIm_density`, and `volume_reIoo_imIcc` (area of `(a,b) × [c,d]`, via `Complex.measurableEquivRealProd` and `MeasurePreserving.measure_preimage_equiv`). The rectangle lemma serves both the strip (§1.4) and the counting in rectangles (§1.6.5).
  - `Poisson`: `lintegral_sqrt_div_eq` (`∫_0^{1/t} √(t/s) ds = 2`, through the Bochner integral and `integral_rpow`).
  - `Sequences`: `encard_le_ofReal_of_forall_finset` (bounded finite subsets bound `encard`, via `Set.Infinite.exists_subset_card_eq`); `card_mul_le_of_packing` (`#F · πρ² ≤ V` for `2ρ`-separated `F` whose discs `D(a, ρ)` lie in a set of area `≤ V`); `abs_im_lt_of_mem_ball`, `abs_re_sub_lt_of_mem_ball`.
- `isFiniteMeasure_expImMeasure`: `withDensity_apply_le` goes the wrong way (`∫_s f dν ≤ (f ν)(s)`), so the proof uses `withDensity_apply _ MeasurableSet.univ`.
- `setOf_lt_poisson_eq_ball`: the hypothesis `λ < 1/t` is not needed, since for `λ ≥ 1/t` both sides are empty. The statement is frozen, so the hypothesis is kept.
- `encard_inter_rect_le`: if `Λ ∩ rect t r A = ∅` there is nothing to prove; otherwise a point of it gives `r > 0` and `A > 0`. The small discs lie in `(t − δ/2, t + r + δ/2) × [−A − δ/2, A + δ/2]`.
- `tsum_one_add_abs_im_le`: the constant is `K₁ + 4(2+δ)²/(πδ²) + K₀`, where `K₁` comes from `ofReal_mul_encard_le` (in fact `K₁ = K₀`).
- `IsSeparated.image_add`: constant `δ/(1 + 2|Im c|)` (§1.6.10), not `δ`.
- `IsTwoSidedCarlesonSeq.image_add_ofReal_mul_I`:
  - Reindexing uses `Set.image_inter_preimage` and `tsum_image` for the injective translation, not `Equiv.Set.image`.
  - For small radii, the Euclidean `δ`-separation of `Λ + ia` is checked directly (`|·|` is translation invariant), not through `σ`.
  - The constant is `(2/δ + 1)² + (1 + |a|)² K`.
- Mathlib naming at this version: `mul_le_mul_right h a : a * b ≤ a * c` and `mul_le_mul_left h a : b * a ≤ c * a` (no primes; the roles are swapped relative to older Mathlib). Also `le_or_lt` is now `le_or_gt`, and `Set.mem_setOf_eq` is deprecated in favour of `Set.mem_ofPred_eq`.
