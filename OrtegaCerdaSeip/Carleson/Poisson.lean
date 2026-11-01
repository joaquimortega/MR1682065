import OrtegaCerdaSeip.Carleson.Basic

/-!
# M03 (Carleson) — Poisson integrals and tails of Carleson measures

See `blueprint/M03_Carleson.md` (§1.4).

For a large-scale Carleson measure `ν` (`ν(D(x,r)) ≤ K r` for `r ≥ 1`, `x ∈ ℝ`):
* `IsCarlesonLarge.lintegral_poisson_le`: `∫ t/(|w - s|² + t²) dν(w) ≤ 3K` for `s ∈ ℝ`, `t ≥ 1`
  (layer-cake formula: the super-level sets of the integrand are discs centred at `s`);
* `IsCarlesonLarge.lintegral_tail_le`: `∫_{|x - w| ≥ R} dν(w)/|x - w|² ≤ 6K/R` for `R ≥ 1`.

These replace the dyadic decompositions usually used for Carleson measures.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ComplexConjugate

noncomputable section

namespace OCS

/-- The one-dimensional integral of the layer-cake argument:
`∫_0^{1/t} (√(t/s) + 1) ds = 2 + 1/t ≤ 3` for `t ≥ 1`. -/
theorem lintegral_sqrt_div_add_one_le {t : ℝ} (ht : 1 ≤ t) :
    ∫⁻ s in Ioo 0 (1 / t), ENNReal.ofReal (Real.sqrt (t / s) + 1) ≤ 3 := by
  sorry

/-- The super-level sets of the Poisson-type integrand are discs:
for `0 < λ < 1/t`, `t/(|w - s|² + t²) > λ ↔ |w - s| < √(t/λ - t²)`. -/
theorem setOf_lt_poisson_eq_ball {t : ℝ} (ht : 0 < t) (s : ℝ) {lam : ℝ} (hlam : 0 < lam)
    (hlamt : lam < 1 / t) :
    {w : ℂ | lam < t / (‖w - s‖ ^ 2 + t ^ 2)} = ball (s : ℂ) (Real.sqrt (t / lam - t ^ 2)) := by
  sorry

/-- **Poisson bound.**  `∫ t/(|w - s|² + t²) dν(w) ≤ 3K` for `s ∈ ℝ` and `t ≥ 1`. -/
theorem IsCarlesonLarge.lintegral_poisson_le {ν : Measure ℂ} {K : ℝ≥0} (h : IsCarlesonLarge ν K)
    (s : ℝ) {t : ℝ} (ht : 1 ≤ t) :
    ∫⁻ w, ENNReal.ofReal (t / (‖w - s‖ ^ 2 + t ^ 2)) ∂ν ≤ 3 * K := by
  sorry

/-- **Tail bound.**  `∫_{|x - w| ≥ R} dν(w)/|x - w|² ≤ 6K/R` for `x ∈ ℝ` and `R ≥ 1`. -/
theorem IsCarlesonLarge.lintegral_tail_le {ν : Measure ℂ} {K : ℝ≥0} (h : IsCarlesonLarge ν K)
    (x : ℝ) {R : ℝ} (hR : 1 ≤ R) :
    ∫⁻ w in (ball (x : ℂ) R)ᶜ, ENNReal.ofReal (1 / ‖(x : ℂ) - w‖ ^ 2) ∂ν ≤
      ENNReal.ofReal (6 / R) * K := by
  sorry

/-- **Vertical tail.**  `∫_{|Im w| ≥ A} dν(w)/|x - w|² ≤ 6K/A` for `x ∈ ℝ`, `A ≥ 1` (since
`|x - w| ≥ |Im w|`).  For `ν = Σ_λ |Im λ| δ_λ` the left side is `π δ_A(x)` of p. 407, so
`‖δ_A‖_∞ → 0` as `A → ∞` (the paper attributes this to the separation; it is the Carleson
condition). -/
theorem IsCarlesonLarge.lintegral_abs_im_ge_le {ν : Measure ℂ} {K : ℝ≥0}
    (h : IsCarlesonLarge ν K) (x : ℝ) {A : ℝ} (hA : 1 ≤ A) :
    ∫⁻ w in {w : ℂ | A ≤ |w.im|}, ENNReal.ofReal (1 / ‖(x : ℂ) - w‖ ^ 2) ∂ν ≤
      ENNReal.ofReal (6 / A) * K := by
  sorry

end OCS
