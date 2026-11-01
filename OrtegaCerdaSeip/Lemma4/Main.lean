import OrtegaCerdaSeip.Lemma4.Upper
import OrtegaCerdaSeip.Lemma4.Weak

/-!
# M05 (Lemma 4) — assembly: `lemma4`, `theoremOCS`

See `blueprint/M05_Lemma4.md` (§1.5–§1.6).

`lemma4Sol ε ν σ = u₁ + (u₂ - u₃)⁺ + (u₂ - u₃)⁻`, where (with `μ = σν`)
* `u₁ = kerSol ε (ν|_{|Im| < 10}) σ` (p. 409);
* `(u₂ - u₃)⁺ = upperSol ε (ν|_{Im ≥ 10}) σ` (p. 410, Jones' solution `v₁` in `ℂ⁺`);
* `(u₂ - u₃)⁻` is obtained from `upperSol` by the reflection `z ↦ z̄` applied to `ν|_{Im ≤ -10}`
  (the paper's `v₂` in the lower half-plane).

`lemma4_strong` is the master statement: large-scale Carleson hypothesis (needed for the application
on p. 410, see `blueprint/M03_Carleson.md` §3), `|σ| ≤ 1`, and all four conclusions of
`TheoremOCS` together with the estimate of Lemma 4 at every `x ∈ ℝ`.  `lemma4` and `theoremOCS`
(statements of `comparator/statements.lean`) follow.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ComplexConjugate

noncomputable section

namespace OCS

/-- The solution of Lemma 4: `u₁ + (u₂ - u₃)` on the three pieces `|Im| < 10`, `Im ≥ 10`,
`Im ≤ -10` of the measure. -/
def lemma4Sol (ε : ℝ) (ν : Measure ℂ) (σ : ℂ → ℂ) (z : ℂ) : ℂ :=
  kerSol ε (ν.restrict {w | |w.im| < 10}) σ z + upperSol ε (ν.restrict {w | 10 ≤ w.im}) σ z +
    reflectFun (upperSol ε ((ν.restrict {w | w.im ≤ -10}).map (starRingEnd ℂ)) (reflectFun σ)) z

/-- The three pieces of `ν`. -/
theorem restrict_add_restrict_add_restrict (ν : Measure ℂ) :
    ν.restrict {w | |w.im| < 10} + ν.restrict {w | 10 ≤ w.im} +
      ((ν.restrict {w | w.im ≤ -10}).map (starRingEnd ℂ)).map (starRingEnd ℂ) = ν := by
  sorry

section Hyp

variable {ε : ℝ} {ν : Measure ℂ} [IsFiniteMeasure ν] {σ : ℂ → ℂ} {L : Set ℂ}

theorem lemma4Sol_isWeakDbarSolMeasure (hε : 0 < ε) (hL : IsCompact L) (hνL : ν Lᶜ = 0)
    (hσ : Measurable σ) (hσ1 : ∀ z, ‖σ z‖ ≤ 1) :
    IsWeakDbarSolMeasure (lemma4Sol ε ν σ) ν σ := by
  sorry

theorem continuousOn_lemma4Sol (hε : 0 < ε) (hL : IsCompact L) (hνL : ν Lᶜ = 0)
    (hσ : Measurable σ) (hσ1 : ∀ z, ‖σ z‖ ≤ 1) :
    ContinuousOn (lemma4Sol ε ν σ) Lᶜ := by
  sorry

theorem tendsto_lemma4Sol (hε : 0 < ε) (hL : IsCompact L) (hνL : ν Lᶜ = 0)
    (hσ : Measurable σ) (hσ1 : ∀ z, ‖σ z‖ ≤ 1) :
    Tendsto (fun z ↦ ‖lemma4Sol ε ν σ z‖ * Real.exp (-ε * |z.im|)) (cocompact ℂ) (𝓝 0) := by
  sorry

end Hyp

/-- The estimate of Lemma 4 on `ℝ`, with a constant depending only on `ε` and `K`. -/
theorem lemma4Sol_real_le {ε : ℝ} (hε : 0 < ε) (K : ℝ≥0) :
    ∃ C : ℝ≥0, ∀ (ν : Measure ℂ) (σ : ℂ → ℂ) (L : Set ℂ), IsFiniteMeasure ν → IsCompact L →
      ν Lᶜ = 0 → (∀ z, ‖σ z‖ ≤ 1) → IsCarlesonLarge (expImMeasure ε ν) K →
      ∀ x : ℝ, ENNReal.ofReal ‖lemma4Sol ε ν σ x‖ ≤
        C * (1 + ∫⁻ z in ball (x : ℂ) 1, (‖(x : ℂ) - z‖₊ : ℝ≥0∞)⁻¹ ∂ν) := by
  sorry

/-- **Lemma 4, strong form** (master statement).  Large-scale Carleson hypothesis, `|σ| ≤ 1`;
conclusions: weak equation, holomorphy off `L`, `|u(z)| e^{-ε|Im z|} → 0`, and the estimate on `ℝ`
with `C = C(ε, K)`. -/
theorem lemma4_strong {ε : ℝ} (hε : 0 < ε) (K : ℝ≥0) :
    ∃ C : ℝ≥0, ∀ (ν : Measure ℂ) (σ : ℂ → ℂ) (L : Set ℂ),
      IsFiniteMeasure ν → IsCompact L → ν Lᶜ = 0 → Measurable σ → (∀ z, ‖σ z‖ ≤ 1) →
      IsCarlesonLarge (expImMeasure ε ν) K →
      IsWeakDbarSolMeasure (lemma4Sol ε ν σ) ν σ ∧ DifferentiableOn ℂ (lemma4Sol ε ν σ) Lᶜ ∧
        Tendsto (fun z ↦ ‖lemma4Sol ε ν σ z‖ * Real.exp (-ε * |z.im|)) (cocompact ℂ) (𝓝 0) ∧
        ∀ x : ℝ, ENNReal.ofReal ‖lemma4Sol ε ν σ x‖ ≤
          C * (1 + ∫⁻ z in ball (x : ℂ) 1, (‖(x : ℂ) - z‖₊ : ℝ≥0∞)⁻¹ ∂ν) := by
  sorry

/-- **Lemma 4** (p. 409), as printed: the complex measure `μ` is `σ ν` with `ν = |μ|`. -/
theorem lemma4 {ε : ℝ} (hε : 0 < ε) (K : ℝ≥0) :
    ∃ C : ℝ≥0, ∀ (ν : Measure ℂ) (σ : ℂ → ℂ), IsFiniteMeasure ν →
      (∃ L : Set ℂ, IsCompact L ∧ ν Lᶜ = 0) → Measurable σ → (∀ z, ‖σ z‖ = 1) →
      (∀ x : ℝ, ∀ r : ℝ, 0 < r →
        (ν.withDensity fun z ↦ ENNReal.ofReal (Real.exp (-ε * |z.im|))) (ball (x : ℂ) r) ≤
          K * ENNReal.ofReal r) →
      ∃ u : ℂ → ℂ, IsWeakDbarSolMeasure u ν σ ∧
        (∃ M R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → ‖u z‖ * Real.exp (-ε * |z.im|) ≤ M) ∧
        ∀ x : ℝ, ENNReal.ofReal ‖u x‖ ≤
          C * (1 + ∫⁻ z in ball (x : ℂ) 1, (‖(x : ℂ) - z‖₊ : ℝ≥0∞)⁻¹ ∂ν) := by
  sorry

/-- **Lemma 4 in the form quoted in MR1949832** (`OC.TheoremOCS`): `limsup = 0`, and `u` is
holomorphic off the support. -/
theorem theoremOCS : TheoremOCS := by
  sorry

end OCS
