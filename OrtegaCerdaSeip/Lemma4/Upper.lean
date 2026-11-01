import OrtegaCerdaSeip.Lemma4.Kernel
import OrtegaCerdaSeip.Jones.Weak

/-!
# M05 (Lemma 4) — the part of `μ` in `Im z ≥ 10`: `u₂ - u₃`

See `blueprint/M05_Lemma4.md` (§1.3).

For `ν` carried by a compact set in `{Im z ≥ 10}` (the paper's `μ₂` restricted to `ℂ⁺`):
* `ρ = e^{-ε|Im w|} ν` (`expImMeasure ε ν`) and `θ(w) = e^{iε Re w} σ(w)`, so that
  `θ ρ = e^{iεw} σ ν` (the paper's `dσ = e^{iεz} dμ₂`, p. 409);
* `v₁ = jonesSol ρ θ` (Jones' solution of `∂̄v₁ = e^{iεz} dμ₂` in `ℂ⁺`);
* `u₂ = φ e^{-iεz} v₁` with the cut-off `φ(z) = χ(Im z - 1)`, `χ = Real.smoothTransition`
  (`φ = 0` for `Im z ≤ 1`, `φ = 1` for `Im z ≥ 2`); the paper prints `e^{iεz} v₁` (typo);
* `g = ∂̄u₂ - μ₂ = (∂̄φ) e^{-iεz} v₁`, supported in `1 ≤ Im z ≤ 2` and bounded there by Jones'
  strip estimate;
* `u₃ = k * g` (`kerSol ε volume g`), and `upperSol = u₂ - u₃`.

On `ℝ`, `upperSol = -u₃` is bounded by a constant depending only on `ε` and the Carleson constant.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ComplexConjugate

noncomputable section

namespace OCS

/-! ## The cut-off -/

/-- The cut-off `φ(z) = χ(Im z - 1)`: `0` for `Im z ≤ 1`, `1` for `Im z ≥ 2`, smooth. -/
def cutoff (z : ℂ) : ℝ :=
  Real.smoothTransition (z.im - 1)

theorem cutoff_eq_zero {z : ℂ} (hz : z.im ≤ 1) : cutoff z = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem cutoff_eq_one {z : ℂ} (hz : 2 ≤ z.im) : cutoff z = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem contDiff_cutoff : ContDiff ℝ (⊤ : ℕ∞) (fun z ↦ (cutoff z : ℂ)) := by
  sorry

theorem dbar_cutoff_eq_zero {z : ℂ} (hz : z.im < 1 ∨ 2 < z.im) :
    dbar (fun z ↦ (cutoff z : ℂ)) z = 0 := by
  sorry

theorem exists_norm_dbar_cutoff_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ z, ‖dbar (fun z ↦ (cutoff z : ℂ)) z‖ ≤ C := by
  sorry

/-! ## The data of the upper part -/

/-- `θ(w) = e^{iε Re w} σ(w)`, so that `θ · e^{-ε Im w} = e^{iεw} σ(w)`. -/
def upperTheta (ε : ℝ) (σ : ℂ → ℂ) (w : ℂ) : ℂ :=
  Complex.exp ((ε * w.re : ℝ) * I) * σ w

/-- The density `g = (∂̄φ) e^{-iεz} v₁` of the correction `u₃` (supported in `1 ≤ Im z ≤ 2`). -/
def upperG (ε : ℝ) (ν : Measure ℂ) (σ : ℂ → ℂ) (z : ℂ) : ℂ :=
  dbar (fun z ↦ (cutoff z : ℂ)) z * Complex.exp (-(I * ε * z)) *
    jonesSol (expImMeasure ε ν) (upperTheta ε σ) z

/-- The solution for the part of the measure in `Im z ≥ 10`: `u₂ - u₃`. -/
def upperSol (ε : ℝ) (ν : Measure ℂ) (σ : ℂ → ℂ) (z : ℂ) : ℂ :=
  (cutoff z : ℂ) * Complex.exp (-(I * ε * z)) * jonesSol (expImMeasure ε ν) (upperTheta ε σ) z -
    kerSol ε volume (upperG ε ν σ) z

theorem norm_upperTheta_le {ε : ℝ} {σ : ℂ → ℂ} (hσ1 : ∀ z, ‖σ z‖ ≤ 1) (w : ℂ) :
    ‖upperTheta ε σ w‖ ≤ 1 := by
  sorry

theorem upperG_eq_zero (ε : ℝ) (ν : Measure ℂ) (σ : ℂ → ℂ) {z : ℂ}
    (hz : z.im < 1 ∨ 2 < z.im) : upperG ε ν σ z = 0 := by
  sorry

section Hyp

variable {ε : ℝ} {ν : Measure ℂ} [IsFiniteMeasure ν] {σ : ℂ → ℂ} {L : Set ℂ}

theorem ae_ten_le_im_expImMeasure (hνL : ν Lᶜ = 0) (hL10 : ∀ w ∈ L, 10 ≤ w.im) :
    ∀ᵐ w ∂(expImMeasure ε ν), 10 ≤ w.im := by
  sorry

/-- `∫ β θ dρ = ∫ β e^{iεw} σ dν`: the Jones datum is `e^{iεz} dμ₂`. -/
theorem integral_upperTheta (hε : 0 ≤ ε) (hL : IsCompact L) (hνL : ν Lᶜ = 0)
    (hL10 : ∀ w ∈ L, 10 ≤ w.im) (hσ : Measurable σ) (hσ1 : ∀ z, ‖σ z‖ ≤ 1) {β : ℂ → ℂ}
    (hβ : Continuous β) :
    ∫ w, β w * upperTheta ε σ w ∂(expImMeasure ε ν) =
      ∫ w, β w * Complex.exp (I * ε * w) * σ w ∂ν := by
  sorry

/-- **Uniform bound for `g = ∂̄u₂ - μ₂`**, from Jones' strip estimate. -/
theorem norm_upperG_le (hε : 0 < ε) :
    ∃ C₀ : ℝ, ∀ (K : ℝ≥0) (ν : Measure ℂ) (σ : ℂ → ℂ) (L : Set ℂ), IsFiniteMeasure ν →
      ν Lᶜ = 0 → (∀ w ∈ L, 10 ≤ w.im) → (∀ z, ‖σ z‖ ≤ 1) →
      IsCarlesonLarge (expImMeasure ε ν) K →
      ∀ z, ‖upperG ε ν σ z‖ ≤ C₀ * Real.exp (12 * K) := by
  sorry

theorem continuous_upperG (hε : 0 < ε) (hL : IsCompact L) (hνL : ν Lᶜ = 0)
    (hL10 : ∀ w ∈ L, 10 ≤ w.im) (hσ : Measurable σ) (hσ1 : ∀ z, ‖σ z‖ ≤ 1) :
    Continuous (upperG ε ν σ) := by
  sorry

theorem tendsto_upperG (hε : 0 < ε) (hL : IsCompact L) (hνL : ν Lᶜ = 0)
    (hL10 : ∀ w ∈ L, 10 ≤ w.im) (hσ1 : ∀ z, ‖σ z‖ ≤ 1) :
    Tendsto (upperG ε ν σ) (cocompact ℂ) (𝓝 0) := by
  sorry

theorem integrable_upperG (hε : 0 < ε) (hL : IsCompact L) (hνL : ν Lᶜ = 0)
    (hL10 : ∀ w ∈ L, 10 ≤ w.im) (hσ : Measurable σ) (hσ1 : ∀ z, ‖σ z‖ ≤ 1) :
    Integrable (upperG ε ν σ) := by
  sorry

/-- **`∂̄(u₂ - u₃) = μ₂`** (p. 410, "the function `u = u₁ + u₂ - u₃` satisfies `∂̄u = μ`"). -/
theorem upperSol_isWeakDbarSolMeasure (hε : 0 < ε) (hL : IsCompact L) (hνL : ν Lᶜ = 0)
    (hL10 : ∀ w ∈ L, 10 ≤ w.im) (hσ : Measurable σ) (hσ1 : ∀ z, ‖σ z‖ ≤ 1) :
    IsWeakDbarSolMeasure (upperSol ε ν σ) ν σ := by
  sorry

theorem continuousOn_upperSol (hε : 0 < ε) (hL : IsCompact L) (hνL : ν Lᶜ = 0)
    (hL10 : ∀ w ∈ L, 10 ≤ w.im) (hσ : Measurable σ) (hσ1 : ∀ z, ‖σ z‖ ≤ 1) :
    ContinuousOn (upperSol ε ν σ) Lᶜ := by
  sorry

theorem tendsto_upperSol (hε : 0 < ε) (hL : IsCompact L) (hνL : ν Lᶜ = 0)
    (hL10 : ∀ w ∈ L, 10 ≤ w.im) (hσ : Measurable σ) (hσ1 : ∀ z, ‖σ z‖ ≤ 1) :
    Tendsto (fun z ↦ ‖upperSol ε ν σ z‖ * Real.exp (-ε * |z.im|)) (cocompact ℂ) (𝓝 0) := by
  sorry

end Hyp

/-- **The estimate on `ℝ`** for the upper part: `|u₂(x) - u₃(x)| = |u₃(x)| ≤ C(ε, K)`. -/
theorem norm_upperSol_real_le {ε : ℝ} (hε : 0 < ε) (K : ℝ≥0) :
    ∃ C : ℝ, ∀ (ν : Measure ℂ) (σ : ℂ → ℂ) (L : Set ℂ), IsFiniteMeasure ν → ν Lᶜ = 0 →
      (∀ w ∈ L, 10 ≤ w.im) → (∀ z, ‖σ z‖ ≤ 1) → IsCarlesonLarge (expImMeasure ε ν) K →
      ∀ x : ℝ, ‖upperSol ε ν σ x‖ ≤ C := by
  sorry

end OCS
