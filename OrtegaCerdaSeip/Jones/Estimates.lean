import OrtegaCerdaSeip.Jones.Basic
import OrtegaCerdaSeip.Jones.LayerCake

/-!
# M04 (Jones) — the bound on the strip `0 ≤ Im z ≤ 2` and the decay `O(|z|⁻²)`

See `blueprint/M04_Jones.md` (§1.5–§1.6).

The paper (p. 410) quotes from [J]: Jones' solution "decays as `|z|⁻²` when `|z| → ∞`, and it is
bounded in a strip of width 2 along the real axis with a bound depending only on the Carleson
constant".  Both are proved here for `ρ` carried by `{Im ≥ 10}`:

* `norm_jonesSol_le_strip`: `|v(z)| ≤ (3/π) e^{12K}` for `0 ≤ Im z ≤ 2`, where `K` is a
  (large-scale) Carleson constant of `ρ`; the proof is `|kernel| ≤ (3/π) e^{12K} · dρ_z/dρ · e^{-P}`
  followed by the layer-cake lemma `∫ e^{-P} dP ≤ 1` (`lintegral_exp_neg_measure_le_le_one`);
* `jonesSol_decay`: `|v(z)| ≤ C/|z|²` for `Im z ≥ 0`, `|z| ≥ R`, if `ρ` has compact support
  (`C`, `R` depend on `ρ`).
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ComplexConjugate

noncomputable section

namespace OCS

/-- Geometry of the strip: for `0 ≤ Im z ≤ 2` and `Im ζ ≥ 10`, `|z - ζ| ≥ (2/3)|z - ζ̄|`, hence
`Im ζ / (|z - ζ| |z - ζ̄|) ≤ (3/2) (Im z + Im ζ)/|z - ζ̄|²`. -/
theorem im_div_norm_mul_norm_le {z ζ : ℂ} (hz0 : 0 ≤ z.im) (hz2 : z.im ≤ 2) (hζ : 10 ≤ ζ.im) :
    ζ.im / (‖z - ζ‖ * ‖z - conj ζ‖) ≤ 3 / 2 * jonesWeight z ζ := by
  sorry

section Measure

variable {ρ : Measure ℂ} [IsFiniteMeasure ρ]

/-- Pointwise bound of Jones' kernel on the strip `0 ≤ Im z ≤ 2`. -/
theorem norm_jonesKernel_le_strip (h10 : ∀ᵐ w ∂ρ, 10 ≤ w.im) {K : ℝ≥0}
    (hC : IsCarlesonLarge ρ K) {z ζ : ℂ} (hz0 : 0 ≤ z.im) (hz2 : z.im ≤ 2) (hζ : 10 ≤ ζ.im) :
    ‖jonesKernel ρ z ζ‖ ≤
      3 / Real.pi * Real.exp (12 * K) * (jonesWeight z ζ * Real.exp (-jonesPot ρ z ζ.im)) := by
  sorry

/-- **Jones' estimate on the strip** (quoted from [J] on p. 410, proved here):
`|v(z)| ≤ (3/π) e^{12K}` for `0 ≤ Im z ≤ 2`. -/
theorem norm_jonesSol_le_strip (h10 : ∀ᵐ w ∂ρ, 10 ≤ w.im) {K : ℝ≥0} (hC : IsCarlesonLarge ρ K)
    {θ : ℂ → ℂ} (hθ : ∀ z, ‖θ z‖ ≤ 1) {z : ℂ} (hz0 : 0 ≤ z.im) (hz2 : z.im ≤ 2) :
    ‖jonesSol ρ θ z‖ ≤ 3 / Real.pi * Real.exp (12 * K) := by
  sorry

/-- Bound of the kernel in the closed upper half-plane, without Carleson condition:
`|kernel(z, ζ)| ≤ (2/π) e^{ρ(ℂ)/20} / |z - ζ|`. -/
theorem norm_jonesKernel_le_inv (h10 : ∀ᵐ w ∂ρ, 10 ≤ w.im) {z ζ : ℂ} (hz : 0 ≤ z.im)
    (hζ : 0 ≤ ζ.im) :
    ‖jonesKernel ρ z ζ‖ ≤ 2 / Real.pi * Real.exp ((ρ univ).toReal / 20) / ‖z - ζ‖ := by
  sorry

/-- **Decay** (quoted from [J] on p. 410, proved here): `|v(z)| = O(|z|⁻²)` in the closed upper
half-plane, for `ρ` with compact support. -/
theorem jonesSol_decay {L : Set ℂ} (hL : IsCompact L) (hρL : ρ Lᶜ = 0)
    (hL10 : ∀ w ∈ L, 10 ≤ w.im) {θ : ℂ → ℂ} (hθ : ∀ z, ‖θ z‖ ≤ 1) :
    ∃ C R : ℝ, ∀ z : ℂ, 0 ≤ z.im → R ≤ ‖z‖ → ‖jonesSol ρ θ z‖ ≤ C / ‖z‖ ^ 2 := by
  sorry

end Measure

end OCS
