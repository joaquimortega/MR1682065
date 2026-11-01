import OrtegaCerdaSeip.Jones.Estimates
import OrtegaCerdaSeip.Foundations.HoloKernel
import OrtegaCerdaSeip.Foundations.Weyl

/-!
# M04 (Jones) — Jones' formula solves `∂̄v = θ ρ` in the upper half-plane

See `blueprint/M04_Jones.md` (§1.4, §1.7).

For fixed `ζ` with `Im ζ > 0`, Jones' kernel is `H(·, ζ)/(π(z - ζ))` with `H(·, ζ)` holomorphic in
`ℂ⁺` and `H(ζ, ζ) = 1` (`jonesH_self`), so `integral_holo_mul_dbar_div` (Pompeiu) gives
`∫ kernel(z, ζ) ∂̄β(z) dm(z) = -β(ζ)` for test functions `β` supported in `ℂ⁺`; Fubini then gives
the weak equation.  The kernel is `O(1/|z - ζ|)` uniformly (`norm_jonesKernel_le_inv`), which gives
local integrability and the Fubini bound.  Continuity off the support is dominated convergence.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ComplexConjugate

noncomputable section

namespace OCS

variable {ρ : Measure ℂ} [IsFiniteMeasure ρ]

/-- For `Im ζ > 0` and `β` a test function supported in `ℂ⁺`:
`∫ kernel(z, ζ) ∂̄β(z) dm(z) = -β(ζ)`. -/
theorem integral_jonesKernel_mul_dbar (h0 : ∀ᵐ w ∂ρ, 0 ≤ w.im) {ζ : ℂ} (hζ : 0 < ζ.im)
    {β : ℂ → ℂ} (hβ : ContDiff ℝ (⊤ : ℕ∞) β) (hβc : HasCompactSupport β)
    (hβs : tsupport β ⊆ {z | 0 < z.im}) :
    ∫ z, jonesKernel ρ z ζ * dbar β z = -β ζ := by
  sorry

/-- **Jones' formula solves `∂̄v = θ ρ` in `ℂ⁺`** (weak form, test functions supported in `ℂ⁺`). -/
theorem jonesSol_isWeakDbarSol (h10 : ∀ᵐ w ∂ρ, 10 ≤ w.im) {θ : ℂ → ℂ} (hθ : Measurable θ)
    (hθ1 : ∀ z, ‖θ z‖ ≤ 1) :
    LocallyIntegrableOn (jonesSol ρ θ) {z | 0 < z.im} ∧
      ∀ β : ℂ → ℂ, ContDiff ℝ (⊤ : ℕ∞) β → HasCompactSupport β → tsupport β ⊆ {z | 0 < z.im} →
        ∫ z, jonesSol ρ θ z * dbar β z = -∫ z, β z * θ z ∂ρ := by
  sorry

/-- Jones' solution is continuous in `ℂ⁺` off a closed set carrying `ρ`. -/
theorem continuousOn_jonesSol (h10 : ∀ᵐ w ∂ρ, 10 ≤ w.im) {L : Set ℂ} (hL : IsClosed L)
    (hρL : ρ Lᶜ = 0) {θ : ℂ → ℂ} (hθ : Measurable θ) (hθ1 : ∀ z, ‖θ z‖ ≤ 1) :
    ContinuousOn (jonesSol ρ θ) ({z | 0 < z.im} ∩ Lᶜ) := by
  sorry

end OCS
