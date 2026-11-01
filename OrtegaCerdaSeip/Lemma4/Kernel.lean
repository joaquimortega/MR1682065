import OrtegaCerdaSeip.Carleson.Poisson
import OrtegaCerdaSeip.Foundations.HoloKernel
import OrtegaCerdaSeip.Foundations.Weyl

/-!
# M05 (Lemma 4) — the kernel `sin ε w / (π ε w²)` and the operator `u = k * (θ ν)`

See `blueprint/M05_Lemma4.md` (§1.1–§1.2).

`k(w) = sin(εw)/(π ε w²) = (1/(πw)) · sin(εw)/(εw)`: the second factor is entire with value `1` at
`0`, so `∂̄k = δ₀` (`integral_sinKernel_mul_dbar`, via `integral_holo_mul_dbar_div`).  Bounds:
`|k(w)| ≤ e^{ε|Im w|}/(π|w|)` and `|k(w)| ≤ e^{ε|Im w|}/(π ε |w|²)`.

`kerSol ε ν θ z = ∫ k(z - ζ) θ(ζ) dν(ζ)` is the paper's `u₁` (with `ν = |μ₁|`, p. 409) and `u₃`
(with `ν = Lebesgue`, `θ = ∂̄u₂`, p. 410).
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ComplexConjugate

noncomputable section

namespace OCS

/-! ## The kernel -/

/-- The kernel `k(w) = sin(εw) / (π ε w²)` of Lemma 4 (p. 409). -/
def sinKernel (ε : ℝ) (w : ℂ) : ℂ :=
  Complex.sin (ε * w) / ((Real.pi : ℂ) * ε * w ^ 2)

/-- The entire factor `z ↦ sin(ε(z - ζ))/(ε(z - ζ))` (value `1` at `ζ`), written with `dslope`. -/
def sinKernelFactor (ε : ℝ) (ζ z : ℂ) : ℂ :=
  dslope (fun z ↦ Complex.sin (ε * (z - ζ))) ζ z / ε

theorem differentiable_sinKernelFactor (ε : ℝ) (ζ : ℂ) :
    Differentiable ℂ (sinKernelFactor ε ζ) := by
  sorry

theorem sinKernelFactor_self {ε : ℝ} (hε : ε ≠ 0) (ζ : ℂ) : sinKernelFactor ε ζ ζ = 1 := by
  sorry

theorem sinKernel_sub_eq (ε : ℝ) (ζ z : ℂ) :
    sinKernel ε (z - ζ) = sinKernelFactor ε ζ z / ((Real.pi : ℂ) * (z - ζ)) := by
  sorry

theorem measurable_sinKernel (ε : ℝ) : Measurable (sinKernel ε) := by
  sorry

/-- `|k(w)| ≤ e^{ε|Im w|}/(π|w|)` (from `|sin a| ≤ |a| e^{|Im a|}`). -/
theorem norm_sinKernel_le {ε : ℝ} (hε : 0 < ε) (w : ℂ) :
    ‖sinKernel ε w‖ ≤ Real.exp (ε * |w.im|) / (Real.pi * ‖w‖) := by
  sorry

/-- `|k(w)| ≤ e^{ε|Im w|}/(π ε |w|²)` (from `|sin a| ≤ e^{|Im a|}`). -/
theorem norm_sinKernel_le_sq {ε : ℝ} (hε : 0 < ε) (w : ℂ) :
    ‖sinKernel ε w‖ ≤ Real.exp (ε * |w.im|) / (Real.pi * ε * ‖w‖ ^ 2) := by
  sorry

/-- **`∂̄k = δ₀`**: `∫ k(z - ζ) ∂̄α(z) dm(z) = -α(ζ)` for every test function `α`. -/
theorem integral_sinKernel_mul_dbar {ε : ℝ} (hε : 0 < ε) {α : ℂ → ℂ}
    (hα : ContDiff ℝ (⊤ : ℕ∞) α) (hαc : HasCompactSupport α) (ζ : ℂ) :
    ∫ z, sinKernel ε (z - ζ) * dbar α z = -α ζ := by
  sorry

/-! ## The operator `kerSol` -/

/-- `u(z) = ∫ k(z - ζ) θ(ζ) dν(ζ)`, the solution of `∂̄u = θ ν`. -/
def kerSol (ε : ℝ) (ν : Measure ℂ) (θ : ℂ → ℂ) (z : ℂ) : ℂ :=
  ∫ ζ, sinKernel ε (z - ζ) * θ ζ ∂ν

/-- **Weak equation.**  If `θ ∈ L¹(ν)` and `θ ν` is carried by a horizontal strip `|Im ζ| ≤ b`,
then `∂̄(kerSol ε ν θ) = θ ν` in the sense of distributions. -/
theorem kerSol_isWeakDbarSolMeasure {ε : ℝ} (hε : 0 < ε) {ν : Measure ℂ} [SFinite ν]
    {θ : ℂ → ℂ} (hθ : Integrable θ ν) {b : ℝ} (hb : ∀ᵐ ζ ∂ν, θ ζ ≠ 0 → |ζ.im| ≤ b) :
    IsWeakDbarSolMeasure (kerSol ε ν θ) ν θ := by
  sorry

/-- **The estimate on the real line** (p. 409, "it is plain that `u₁` has the properties"):
for `θ ν` carried by `|Im ζ| ≤ b`, `|θ| ≤ M` and `ν` large-scale Carleson with constant `K`,
`|u(x)| ≤ M (e^{εb}/π ∫_{|ζ-x|<1} dν(ζ)/|x - ζ| + 6 e^{εb} K/(π ε))`. -/
theorem enorm_kerSol_real_le {ε : ℝ} (hε : 0 < ε) {ν : Measure ℂ} {θ : ℂ → ℂ} {b : ℝ}
    {K M : ℝ≥0} (hC : IsCarlesonLarge ν K) (hθ : ∀ ζ, ‖θ ζ‖ ≤ M)
    (hb : ∀ᵐ ζ ∂ν, θ ζ ≠ 0 → |ζ.im| ≤ b) (x : ℝ) :
    ‖kerSol ε ν θ x‖ₑ ≤
      M * (ENNReal.ofReal (Real.exp (ε * b) / Real.pi) *
          ∫⁻ ζ in ball (x : ℂ) 1, (‖(x : ℂ) - ζ‖₊ : ℝ≥0∞)⁻¹ ∂ν +
        ENNReal.ofReal (6 * Real.exp (ε * b) / (Real.pi * ε)) * K) := by
  sorry

/-- Continuity off the (compact) support. -/
theorem continuousOn_kerSol {ε : ℝ} (hε : 0 < ε) {ν : Measure ℂ} [IsFiniteMeasure ν]
    {L : Set ℂ} (hL : IsCompact L) (hνL : ν Lᶜ = 0) {θ : ℂ → ℂ}
    (hθ : AEStronglyMeasurable θ ν) {M : ℝ} (hθM : ∀ ζ, ‖θ ζ‖ ≤ M) :
    ContinuousOn (kerSol ε ν θ) Lᶜ := by
  sorry

/-- Growth: `|u(z)| e^{-ε|Im z|} → 0` as `z → ∞`, for compactly supported `ν`. -/
theorem tendsto_kerSol {ε : ℝ} (hε : 0 < ε) {ν : Measure ℂ} [IsFiniteMeasure ν]
    {L : Set ℂ} (hL : IsCompact L) (hνL : ν Lᶜ = 0) {θ : ℂ → ℂ}
    (hθ : AEStronglyMeasurable θ ν) {M : ℝ} (hθM : ∀ ζ, ‖θ ζ‖ ≤ M) :
    Tendsto (fun z ↦ ‖kerSol ε ν θ z‖ * Real.exp (-ε * |z.im|)) (cocompact ℂ) (𝓝 0) := by
  sorry

/-! ## Densities with respect to Lebesgue measure (the correction `u₃`) -/

theorem kerSol_volume_eq_restrict (ε : ℝ) {g : ℂ → ℂ} {S : Set ℂ} (hS : MeasurableSet S)
    (hg : ∀ z ∉ S, g z = 0) : kerSol ε volume g = kerSol ε (volume.restrict S) g := by
  sorry

/-- `k * g` is continuous for `g` continuous, bounded and supported in a horizontal strip. -/
theorem continuous_kerSol_volume {ε : ℝ} (hε : 0 < ε) {g : ℂ → ℂ} (hg : Continuous g)
    {b M : ℝ} (hgM : ∀ z, ‖g z‖ ≤ M) (hgb : ∀ z, g z ≠ 0 → |z.im| ≤ b) :
    Continuous (kerSol ε volume g) := by
  sorry

/-- Growth of `k * g` for `g` bounded, supported in a horizontal strip and `g → 0` at `∞`. -/
theorem tendsto_kerSol_volume {ε : ℝ} (hε : 0 < ε) {g : ℂ → ℂ}
    (hg : AEStronglyMeasurable g volume) {b M : ℝ} (hgM : ∀ z, ‖g z‖ ≤ M)
    (hgb : ∀ z, g z ≠ 0 → |z.im| ≤ b) (hg0 : Tendsto g (cocompact ℂ) (𝓝 0)) :
    Tendsto (fun z ↦ ‖kerSol ε volume g z‖ * Real.exp (-ε * |z.im|)) (cocompact ℂ) (𝓝 0) := by
  sorry

end OCS
