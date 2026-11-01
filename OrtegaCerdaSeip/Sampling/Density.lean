import OrtegaCerdaSeip.Sampling.Lemma5
import OrtegaCerdaSeip.Bernstein.Sinc

/-!
# M08 (Sampling) — `D⁻(Λ) ≥ τ/π` for sampling sequences, and the necessity in Theorem 2

See `blueprint/M08_Sampling.md`, §1.4–§1.9.

Paper, pp. 413–414.  For a rectangle `rect t R r` (width `R`, height `2r`) let
`G(z) = ∏_{λ ∈ Λ ∩ rect t R r} sin(π(z - λ)/(R - 2r))`, `x₀` a maximum of `|G|` on
`[t + r, t + R - r]` (a global maximum on `ℝ`, by periodicity), and
`f(z) = G(z)/G(x₀) · sinc(δ(z - x₀))`.  If the type `π N/(R - 2r) + δ` of `f` is `≤ τ` then
`f ∈ 𝓑_τ`, `f(x₀) = 1`, `f = 0` on `Λ ∩ rect t R r`, and `|f(λ)| e^{-τ|Im λ|} ≤ 1/(δ r)` elsewhere on
`Λ`; so a sampling constant `C` satisfies `δ r ≤ C`.  Hence every rectangle of height `2A` with
`δA > C` and width `R > 2A` contains at least `(τ - δ)(R - 2A)/π` points of `Λ`, and
`D⁻(Λ) ≥ τ/π`.

The paper writes `D⁻(Λ) ≥ τ` and `D⁻(Λ) = τ - ε`; with its own definition of `D⁻` these must be
`τ/π` and `(τ - ε)/π` (README §4).  Separation of `Λ` is not used in this part.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ComplexConjugate

noncomputable section

namespace OCS

/-! ### The test function of p. 414 -/

/-- `f(z) = G(z)/G(x₀) · sinc(δ(z - x₀))`, with `G = sineProduct s P`. -/
def samplingTestFn (s : Finset ℂ) (P δ x₀ : ℝ) (z : ℂ) : ℂ :=
  sineProduct s P z / sineProduct s P x₀ * csinc (δ * (z - x₀))

theorem samplingTestFn_self (s : Finset ℂ) (P δ x₀ : ℝ) (h : sineProduct s P x₀ ≠ 0) :
    samplingTestFn s P δ x₀ x₀ = 1 := by
  sorry

theorem samplingTestFn_eq_zero (s : Finset ℂ) (P δ x₀ : ℝ) {w : ℂ} (hw : w ∈ s) :
    samplingTestFn s P δ x₀ w = 0 := by
  sorry

theorem memBernstein_samplingTestFn (s : Finset ℂ) {P δ : ℝ} (hP : 0 < P) (hδ : 0 ≤ δ) (x₀ : ℝ) :
    MemBernstein (Real.pi * s.card / P + δ) (samplingTestFn s P δ x₀) := by
  sorry

/-- `|f(z)| ≤ e^{(π N/P + δ)|Im z|} / (δ |z - x₀|)` (Phragmén–Lindelöf for `G` and the `sinc`
bound). -/
theorem norm_samplingTestFn_le (s : Finset ℂ) {P δ x₀ : ℝ} (hP : 0 < P) (hδ : 0 < δ)
    (hmax : ∀ x : ℝ, ‖sineProduct s P x‖ ≤ ‖sineProduct s P x₀‖)
    (hne : sineProduct s P x₀ ≠ 0) {z : ℂ} (hz : z ≠ x₀) :
    ‖samplingTestFn s P δ x₀ z‖ ≤ Real.exp ((Real.pi * s.card / P + δ) * |z.im|) / (δ * ‖z - x₀‖) := by
  sorry

/-- Points outside `rect t R r` are at distance `≥ r` from any `x₀ ∈ [t + r, t + R - r]`. -/
theorem le_norm_sub_of_notMem_rect {t R r x₀ : ℝ} (hx₀ : x₀ ∈ Icc (t + r) (t + R - r)) {w : ℂ}
    (hw : w ∉ rect t R r) : r ≤ ‖w - x₀‖ := by
  sorry

/-! ### The counting estimate -/

/-- **The key estimate of p. 414.** If `Λ` is sampling with constant `C` and the rectangle
`rect t R r` contains only `N` points of `Λ`, with `π N/(R - 2r) + δ ≤ τ`, then `δ r ≤ C`. -/
theorem IsSamplingConst.mul_le_of_rect {τ δ r R t : ℝ} {Λ : Set ℂ} {C : ℝ≥0}
    (hC : IsSamplingConst τ Λ C) (hδ : 0 < δ) (hR : 2 * r < R) (hfin : (Λ ∩ rect t R r).Finite)
    (htype : Real.pi * hfin.toFinset.card / (R - 2 * r) + δ ≤ τ) : δ * r ≤ C := by
  sorry

/-- Every rectangle of width `R > 2A` and height `2A`, with `δ A > C`, contains at least
`(τ - δ)(R - 2A)/π` points of a sampling sequence with constant `C`. -/
theorem IsSamplingConst.ofReal_le_nMinus {τ δ A R : ℝ} {Λ : Set ℂ} {C : ℝ≥0}
    (hC : IsSamplingConst τ Λ C) (hδ : 0 < δ) (hA : (C : ℝ) < δ * A) (hR : 2 * A < R) :
    ENNReal.ofReal ((τ - δ) * (R - 2 * A) / Real.pi) ≤ nMinus Λ A R := by
  sorry

/-- **`D⁻(Λ) ≥ τ/π` for every sampling sequence** (pp. 413–414, with the normalisation corrected;
separation is not needed). -/
theorem ofReal_div_pi_le_lowerDensity {τ : ℝ} {Λ : Set ℂ} (h : IsSampling τ Λ) :
    ENNReal.ofReal (τ / Real.pi) ≤ lowerDensity Λ := by
  sorry

/-! ### Theorem 2, necessity -/

/-- **Theorem 2, necessity, non-strict form** (§6, pp. 413–414), with no external hypothesis:
a sampling sequence contains a separated subsequence with `D⁻(Λ') ≥ τ/π`. -/
theorem theorem2_necessity_le {τ : ℝ} (hτ : 0 < τ) (Λ : Set ℂ) (h : IsSampling τ Λ) :
    ∃ Λ' ⊆ Λ, IsSeparated Λ' ∧ ENNReal.ofReal (τ / Real.pi) ≤ lowerDensity Λ' := by
  sorry

/-- **Theorem 2, necessity** (§6), as printed (`D⁻(Λ') > τ/π`), assuming Beurling's stability
theorem [B, Thm 4], which the paper quotes. -/
theorem theorem2_necessity (hB : BeurlingStability) {τ : ℝ} (hτ : 0 < τ) (Λ : Set ℂ)
    (h : IsSampling τ Λ) :
    ∃ Λ' ⊆ Λ, IsSeparated Λ' ∧ ENNReal.ofReal (τ / Real.pi) < lowerDensity Λ' := by
  sorry

end OCS
