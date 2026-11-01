import OrtegaCerdaSeip.Carleson.Poisson

/-!
# M04 (Jones) — Jones' formula: definitions and the modulus of the exponential factor

See `blueprint/M04_Jones.md` (§1.2–§1.3).

Jones' solution of `∂̄v = θ ρ` in the upper half-plane (paper, p. 410, with the denominator
`(z - ζ)(z - ζ̄)`; the printed `(z - ζ)(z - ζ)` is a typo):

`v(z) = (2i/π) ∫ Im ζ / ((z - ζ)(z - ζ̄)) · exp(∫_{Im w ≤ Im ζ} (i/(ζ - w̄) - i/(z - w̄)) dρ(w)) θ(ζ) dρ(ζ)`.

Standing assumptions in M04: `ρ` is a finite positive measure carried by `{Im w ≥ 10}` (the paper's
`|σ|`, `σ = θ ρ` with `|θ| ≤ 1`).  Then all inner integrals are integrals of bounded functions.

`|exp(…)| = exp(A(ζ) - P(z, Im ζ))` with `P(z, t) = jonesPot ρ z t = ∫_{Im w ≤ t} (Im z + Im w)/|z - w̄|²`
and `A(ζ) = P(ζ, Im ζ) ≤ 12K` for a Carleson constant `K` of `ρ`.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ComplexConjugate

noncomputable section

namespace OCS

/-! ## Definitions -/

/-- The exponent of Jones' formula: `∫_{Im w ≤ Im ζ} (i/(ζ - w̄) - i/(z - w̄)) dρ(w)`. -/
def jonesExponent (ρ : Measure ℂ) (z ζ : ℂ) : ℂ :=
  ∫ w in {w : ℂ | w.im ≤ ζ.im}, (I / (ζ - conj w) - I / (z - conj w)) ∂ρ

/-- The holomorphic factor of Jones' kernel, `H(z, ζ) = 2i Im ζ e^{(…)} / (z - ζ̄)`, so that the
kernel is `H(z, ζ)/(π(z - ζ))` and `H(ζ, ζ) = 1`. -/
def jonesH (ρ : Measure ℂ) (z ζ : ℂ) : ℂ :=
  2 * I * (ζ.im : ℂ) * Complex.exp (jonesExponent ρ z ζ) / (z - conj ζ)

/-- Jones' kernel `(2i/π) · Im ζ / ((z - ζ)(z - ζ̄)) · e^{(…)}`. -/
def jonesKernel (ρ : Measure ℂ) (z ζ : ℂ) : ℂ :=
  2 * I / (Real.pi : ℂ) * ((ζ.im : ℂ) / ((z - ζ) * (z - conj ζ))) *
    Complex.exp (jonesExponent ρ z ζ)

/-- **Jones' solution** of `∂̄v = θ ρ` in the upper half-plane. -/
def jonesSol (ρ : Measure ℂ) (θ : ℂ → ℂ) (z : ℂ) : ℂ :=
  ∫ ζ, jonesKernel ρ z ζ * θ ζ ∂ρ

/-- The real weight `(Im z + Im w)/|z - w̄|²`, i.e. `Re (i/(z - w̄))`. -/
def jonesWeight (z w : ℂ) : ℝ :=
  (z.im + w.im) / ‖z - conj w‖ ^ 2

/-- `P(z, t) = ∫_{Im w ≤ t} (Im z + Im w)/|z - w̄|² dρ(w)`. -/
def jonesPot (ρ : Measure ℂ) (z : ℂ) (t : ℝ) : ℝ :=
  ∫ w in {w : ℂ | w.im ≤ t}, jonesWeight z w ∂ρ

/-! ## Algebraic identities -/

theorem jonesExponent_self (ρ : Measure ℂ) (ζ : ℂ) : jonesExponent ρ ζ ζ = 0 := by
  simp [jonesExponent]

theorem jonesKernel_eq_jonesH_div (ρ : Measure ℂ) (z ζ : ℂ) :
    jonesKernel ρ z ζ = jonesH ρ z ζ / ((Real.pi : ℂ) * (z - ζ)) := by
  sorry

theorem jonesH_self (ρ : Measure ℂ) {ζ : ℂ} (hζ : 0 < ζ.im) : jonesH ρ ζ ζ = 1 := by
  sorry

theorem re_I_div (a : ℂ) : (I / a).re = a.im / ‖a‖ ^ 2 := by
  sorry

theorem jonesWeight_nonneg {z w : ℂ} (hz : 0 ≤ z.im) (hw : 0 ≤ w.im) : 0 ≤ jonesWeight z w := by
  sorry

/-- `(Im z + Im w)/|z - w̄|² ≤ 1/(Im z + Im w)`. -/
theorem jonesWeight_le_inv {z w : ℂ} (hzw : 0 < z.im + w.im) :
    jonesWeight z w ≤ 1 / (z.im + w.im) := by
  sorry

/-! ## The modulus of the exponential factor -/

section Measure

variable {ρ : Measure ℂ} [IsFiniteMeasure ρ]

theorem re_jonesExponent (h10 : ∀ᵐ w ∂ρ, 10 ≤ w.im) {z : ℂ} (hz : 0 ≤ z.im) (ζ : ℂ) :
    (jonesExponent ρ z ζ).re = jonesPot ρ ζ ζ.im - jonesPot ρ z ζ.im := by
  sorry

theorem norm_exp_jonesExponent (h10 : ∀ᵐ w ∂ρ, 10 ≤ w.im) {z : ℂ} (hz : 0 ≤ z.im) (ζ : ℂ) :
    ‖Complex.exp (jonesExponent ρ z ζ)‖ = Real.exp (jonesPot ρ ζ ζ.im - jonesPot ρ z ζ.im) := by
  sorry

theorem jonesPot_nonneg (h10 : ∀ᵐ w ∂ρ, 10 ≤ w.im) {z : ℂ} (hz : 0 ≤ z.im) (t : ℝ) :
    0 ≤ jonesPot ρ z t := by
  sorry

/-- Crude bound, no Carleson condition: `A(ζ) = P(ζ, Im ζ) ≤ ρ(ℂ)/20`. -/
theorem jonesPot_self_le_mass (h10 : ∀ᵐ w ∂ρ, 10 ≤ w.im) (ζ : ℂ) :
    jonesPot ρ ζ ζ.im ≤ (ρ univ).toReal / 20 := by
  sorry

/-- **Carleson bound** for the positive part of the exponent: `A(ζ) = P(ζ, Im ζ) ≤ 12K`. -/
theorem jonesPot_self_le (h10 : ∀ᵐ w ∂ρ, 10 ≤ w.im) {K : ℝ≥0} (hC : IsCarlesonLarge ρ K)
    (ζ : ℂ) : jonesPot ρ ζ ζ.im ≤ 12 * K := by
  sorry

/-- `P(z, t)` is the mass of `{Im w ≤ t}` for the measure `ρ_z = (Im z + Im w)/|z - w̄|² dρ(w)`. -/
theorem jonesPot_eq_toReal (h10 : ∀ᵐ w ∂ρ, 10 ≤ w.im) {z : ℂ} (hz : 0 ≤ z.im) (t : ℝ) :
    jonesPot ρ z t =
      ((ρ.withDensity fun w ↦ ENNReal.ofReal (jonesWeight z w)) {w | w.im ≤ t}).toReal := by
  sorry

theorem isFiniteMeasure_withDensity_jonesWeight (h10 : ∀ᵐ w ∂ρ, 10 ≤ w.im) {z : ℂ}
    (hz : 0 ≤ z.im) :
    IsFiniteMeasure (ρ.withDensity fun w ↦ ENNReal.ofReal (jonesWeight z w)) := by
  sorry

end Measure

/-! ## Measurability and holomorphy in `z` -/

theorem measurable_jonesKernel (ρ : Measure ℂ) [SFinite ρ] :
    Measurable (Function.uncurry (jonesKernel ρ)) := by
  sorry

theorem differentiableOn_jonesExponent {ρ : Measure ℂ} [IsFiniteMeasure ρ]
    (h0 : ∀ᵐ w ∂ρ, 0 ≤ w.im) {ζ : ℂ} (hζ : 0 < ζ.im) :
    DifferentiableOn ℂ (fun z ↦ jonesExponent ρ z ζ) {z | 0 < z.im} := by
  sorry

theorem differentiableOn_jonesH {ρ : Measure ℂ} [IsFiniteMeasure ρ] (h0 : ∀ᵐ w ∂ρ, 0 ≤ w.im)
    {ζ : ℂ} (hζ : 0 < ζ.im) : DifferentiableOn ℂ (fun z ↦ jonesH ρ z ζ) {z | 0 < z.im} := by
  sorry

end OCS
