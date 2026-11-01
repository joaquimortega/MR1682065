import OrtegaCerdaSeip.Foundations.Weyl

/-!
# M05 (Lemma 4) — generic facts on `IsWeakDbarSolMeasure`: sums, reflection, holomorphy

See `blueprint/M05_Lemma4.md` (§1.4).

* `IsWeakDbarSolMeasure.add`: `∂̄u₁ = σν₁`, `∂̄u₂ = σν₂` ⇒ `∂̄(u₁ + u₂) = σ(ν₁ + ν₂)`;
* `IsWeakDbarSolMeasure.reflect`: if `∂̄u = σν` then `∂̄(conj ∘ u ∘ conj) = (conj ∘ σ ∘ conj) · conj_*ν`.
  This turns the solution for the part of `μ` in `Im z ≥ 10` into the one for `Im z ≤ -10`
  (the paper's `v₂`, "analogously", p. 410);
* `IsWeakDbarSolMeasure.differentiableOn`: a solution that is continuous off a closed set `L`
  carrying `ν` is holomorphic off `L` (Weyl's lemma, `differentiableOn_of_isWeakDbarSol_zero`).
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ComplexConjugate

noncomputable section

namespace OCS

/-- `z ↦ conj (f (conj z))`. -/
def reflectFun (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  conj (f (conj z))

theorem reflectFun_reflectFun (f : ℂ → ℂ) : reflectFun (reflectFun f) = f := by
  funext z
  simp [reflectFun]

theorem norm_reflectFun (f : ℂ → ℂ) (z : ℂ) : ‖reflectFun f z‖ = ‖f (conj z)‖ := by
  simp [reflectFun]

theorem reflectFun_ofReal (f : ℂ → ℂ) (x : ℝ) : reflectFun f x = conj (f x) := by
  simp [reflectFun]

theorem measurable_reflectFun {f : ℂ → ℂ} (hf : Measurable f) : Measurable (reflectFun f) := by
  sorry

theorem continuousOn_reflectFun {f : ℂ → ℂ} {s : Set ℂ} (hf : ContinuousOn f s) :
    ContinuousOn (reflectFun f) (starRingEnd ℂ ⁻¹' s) := by
  sorry

theorem dbar_reflectFun {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f (conj z)) :
    dbar (reflectFun f) z = conj (dbar f (conj z)) := by
  sorry

theorem tendsto_reflectFun {f : ℂ → ℂ} {ε : ℝ}
    (h : Tendsto (fun z ↦ ‖f z‖ * Real.exp (-ε * |z.im|)) (cocompact ℂ) (𝓝 0)) :
    Tendsto (fun z ↦ ‖reflectFun f z‖ * Real.exp (-ε * |z.im|)) (cocompact ℂ) (𝓝 0) := by
  sorry

/-- **Reflection of weak solutions.** -/
theorem IsWeakDbarSolMeasure.reflect {u : ℂ → ℂ} {ν : Measure ℂ} {σ : ℂ → ℂ}
    (h : IsWeakDbarSolMeasure u ν σ) :
    IsWeakDbarSolMeasure (reflectFun u) (ν.map (starRingEnd ℂ)) (reflectFun σ) := by
  sorry

/-- **Sum of weak solutions.** -/
theorem IsWeakDbarSolMeasure.add {u₁ u₂ : ℂ → ℂ} {ν₁ ν₂ : Measure ℂ} [IsFiniteMeasure ν₁]
    [IsFiniteMeasure ν₂] {σ : ℂ → ℂ} (hσ : Measurable σ) {M : ℝ} (hσM : ∀ z, ‖σ z‖ ≤ M)
    (h₁ : IsWeakDbarSolMeasure u₁ ν₁ σ) (h₂ : IsWeakDbarSolMeasure u₂ ν₂ σ) :
    IsWeakDbarSolMeasure (u₁ + u₂) (ν₁ + ν₂) σ := by
  sorry

/-- **Holomorphy off the support.**  A weak solution of `∂̄u = σν` that is continuous off a closed
set `L` with `ν(Lᶜ) = 0` is holomorphic off `L`. -/
theorem IsWeakDbarSolMeasure.differentiableOn {u : ℂ → ℂ} {ν : Measure ℂ} {σ : ℂ → ℂ}
    {L : Set ℂ} (h : IsWeakDbarSolMeasure u ν σ) (hL : IsClosed L) (hνL : ν Lᶜ = 0)
    (hc : ContinuousOn u Lᶜ) : DifferentiableOn ℂ u Lᶜ := by
  sorry

end OCS
