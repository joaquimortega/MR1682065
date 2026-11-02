import OrtegaCerdaSeip.Sufficiency.HAAux

/-!
# M13 (Sufficiency) — the parameters `A` and `R`: Poisson sums over `Λ`

See `blueprint/M13_HA.md`, Lemmas 1.1 and 1.2.  The bounds are proved in `ℝ≥0∞`, which also gives
the summability of the real families (`summable_and_tsum_le_of_ennreal`).

* `ennreal_tsum_poissonKer_high_le` (`‖δ_A‖_∞ → 0`): by the Carleson condition
  (M03 `IsCarlesonLarge.lintegral_abs_im_ge_le`).
* `ennreal_tsum_poissonKer_low_le` (the density step): `n⁺_A(r) ≤ d r` for `r ≥ r₀`; the points
  with `|Im λ| < A` are grouped in blocks `nL ≤ |Re λ − t| < (n + 1)L`, each meeting two
  rectangles of length `L + 1`, and `Σ_n P_R(nL) ≤ 1/(πR) + 1/(2L)` (`arctan` bound).
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ComplexConjugate

noncomputable section

namespace OCS

/-- **`‖δ_A‖_∞ → 0`**, in `ℝ≥0∞`. -/
theorem ennreal_tsum_poissonKer_high_le {Λ : Set ℂ} (hC : IsTwoSidedCarlesonSeq Λ) {η : ℝ}
    (hη : 0 < η) :
    ∃ A : ℝ, 0 < A ∧ ∀ t : ℝ,
      ∑' w : ↥(Λ ∩ {v : ℂ | A ≤ |v.im|}),
        ENNReal.ofReal (poissonKer |(w : ℂ).im| (w : ℂ).re t) ≤ ENNReal.ofReal η := by
  sorry

/-- **The density estimate**, in `ℝ≥0∞`. -/
theorem ennreal_tsum_poissonKer_low_le {Λ : Set ℂ} {A d d' : ℝ} (hA : 0 < A)
    (hd : upperDensity Λ < ENNReal.ofReal d) (hdd' : d < d') :
    ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ R : ℝ, R₀ ≤ R → ∀ t : ℝ,
      ∑' w : ↥(Λ ∩ {v : ℂ | |v.im| < A}),
        ENNReal.ofReal (poissonKer (|(w : ℂ).im| + R) (w : ℂ).re t) ≤ ENNReal.ofReal d' := by
  sorry

end OCS
