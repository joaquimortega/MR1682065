import Mathlib

/-!
# M04 (Jones) — the layer-cake lemma `∫ e^{-F} dm ≤ 1`

See `blueprint/M04_Jones.md` (§1.1).

For a finite measure `m` and a measurable `h : α → ℝ`, put `F(a) = m{b : h b ≤ h a}` (the
distribution function of `h_* m` evaluated at `h a`).  Then `∫ e^{-F} dm ≤ 1`.  This is the heart of
Jones' `L^∞` estimate ("`∫ e^{-P} dP ≤ 1`"), which the paper quotes from [J] on p. 410.

Proof: `m{a : F(a) ≤ s} ≤ s` for every `s` (the set is `h⁻¹` of a half-line on which the
distribution function is `≤ s`), and `e^{-F} = ∫_F^∞ e^{-s} ds`, so by Tonelli
`∫ e^{-F} dm = ∫_0^∞ e^{-s} m{F < s} ds ≤ ∫_0^∞ s e^{-s} ds = Γ(2) = 1`.
-/

open MeasureTheory Set Filter
open scoped ENNReal NNReal

noncomputable section

namespace OCS

/-- The distribution function evaluated along `h` is "sub-uniform":
`m{a : m{b : h b ≤ h a} ≤ s} ≤ s`. -/
theorem measure_setOf_measure_le_le {α : Type*} [MeasurableSpace α] (m : Measure α)
    [IsFiniteMeasure m] {h : α → ℝ} (hh : Measurable h) (s : ℝ≥0∞) :
    m {a | m {b | h b ≤ h a} ≤ s} ≤ s := by
  sorry

/-- `e^{-x} = ∫_x^∞ e^{-s} ds`. -/
theorem ofReal_exp_neg_eq_lintegral (x : ℝ) :
    ENNReal.ofReal (Real.exp (-x)) = ∫⁻ s in Ioi x, ENNReal.ofReal (Real.exp (-s)) := by
  sorry

/-- `∫_0^∞ s e^{-s} ds = 1`. -/
theorem lintegral_Ioi_mul_exp_neg :
    ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal s * ENNReal.ofReal (Real.exp (-s)) = 1 := by
  sorry

/-- **Layer-cake lemma.**  `∫ exp(-m{b : h b ≤ h a}) dm(a) ≤ 1` for a finite measure `m`. -/
theorem lintegral_exp_neg_measure_le_le_one {α : Type*} [MeasurableSpace α] (m : Measure α)
    [IsFiniteMeasure m] {h : α → ℝ} (hh : Measurable h) :
    ∫⁻ a, ENNReal.ofReal (Real.exp (-(m {b | h b ≤ h a}).toReal)) ∂m ≤ 1 := by
  sorry

end OCS
