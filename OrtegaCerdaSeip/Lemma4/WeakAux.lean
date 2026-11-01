import OrtegaCerdaSeip.Lemma4.Weak

/-!
# M05 (Lemma 4) — proofs of the generic facts of `Lemma4/Weak.lean`

See `blueprint/M05_Lemma4.md` (§1.4).

`Lemma4/Weak.lean` is owned by another work package (M05a).  This file proves the facts of
`Weak.lean` that the assembly (`Lemma4/Main.lean`) uses, under the same statements with the suffix
`_aux`:

* `continuousOn_reflectFun_aux`, `tendsto_reflectFun_aux`, `dbar_reflectFun_aux`;
* `IsWeakDbarSolMeasure.reflect_aux` (reflection `z ↦ z̄` of weak solutions);
* `IsWeakDbarSolMeasure.add_aux` (sums);
* `IsWeakDbarSolMeasure.differentiableOn_aux` (holomorphy off the support, via Weyl's lemma).

They are drop-in proofs for the corresponding declarations of `Weak.lean`: once those are proved,
this file can be deleted and the five names in `Main.lean` reverted.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ComplexConjugate

noncomputable section

namespace OCS

/-! ## `conj` as a map of `(ℂ, volume)` -/

theorem measurePreserving_conj_aux : MeasurePreserving (starRingEnd ℂ) volume volume :=
  Complex.conjLIE.measurePreserving

theorem measurableEmbedding_conj_aux : MeasurableEmbedding (starRingEnd ℂ) :=
  Complex.conjLIE.toHomeomorph.measurableEmbedding

theorem tendsto_conj_cocompact_aux : Tendsto (starRingEnd ℂ) (cocompact ℂ) (cocompact ℂ) := by
  rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
  simpa using tendsto_norm_cobounded_atTop

theorem preimage_conj_preimage_conj_aux (s : Set ℂ) :
    starRingEnd ℂ ⁻¹' (starRingEnd ℂ ⁻¹' s) = s := by
  ext z
  simp

/-! ## Elementary properties of `reflectFun` -/

theorem measurable_reflectFun_aux {f : ℂ → ℂ} (hf : Measurable f) : Measurable (reflectFun f) :=
  continuous_conj.measurable.comp (hf.comp continuous_conj.measurable)

theorem norm_reflectFun_le_one_aux {σ : ℂ → ℂ} (hσ1 : ∀ z, ‖σ z‖ ≤ 1) (z : ℂ) :
    ‖reflectFun σ z‖ ≤ 1 := by
  rw [norm_reflectFun]
  exact hσ1 _

theorem continuousOn_reflectFun_aux {f : ℂ → ℂ} {s : Set ℂ} (hf : ContinuousOn f s) :
    ContinuousOn (reflectFun f) (starRingEnd ℂ ⁻¹' s) :=
  continuous_conj.comp_continuousOn (hf.comp continuous_conj.continuousOn (mapsTo_preimage _ _))

theorem tendsto_reflectFun_aux {f : ℂ → ℂ} {ε : ℝ}
    (h : Tendsto (fun z ↦ ‖f z‖ * Real.exp (-ε * |z.im|)) (cocompact ℂ) (𝓝 0)) :
    Tendsto (fun z ↦ ‖reflectFun f z‖ * Real.exp (-ε * |z.im|)) (cocompact ℂ) (𝓝 0) := by
  refine (h.comp tendsto_conj_cocompact_aux).congr fun z ↦ ?_
  simp [reflectFun]

theorem contDiff_reflectFun_aux {f : ℂ → ℂ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    ContDiff ℝ (⊤ : ℕ∞) (reflectFun f) :=
  Complex.conjCLE.contDiff.comp (hf.comp Complex.conjCLE.contDiff)

theorem hasCompactSupport_reflectFun_aux {f : ℂ → ℂ} (hf : HasCompactSupport f) :
    HasCompactSupport (reflectFun f) :=
  (hf.comp_homeomorph Complex.conjLIE.toHomeomorph).comp_left (map_zero (starRingEnd ℂ))

theorem locallyIntegrable_reflectFun_aux {u : ℂ → ℂ} (hu : LocallyIntegrable u) :
    LocallyIntegrable (reflectFun u) := by
  rw [locallyIntegrable_iff] at hu ⊢
  intro k hk
  have hk' : IsCompact (starRingEnd ℂ ⁻¹' k) := by
    rw [← Set.image_eq_preimage_of_inverse (f := starRingEnd ℂ) (fun z ↦ by simp)
      (fun z ↦ by simp)]
    exact hk.image continuous_conj
  have h1 : IntegrableOn (u ∘ starRingEnd ℂ) k := by
    have := (measurePreserving_conj_aux.integrableOn_comp_preimage measurableEmbedding_conj_aux
      (f := u) (s := starRingEnd ℂ ⁻¹' k)).2 (hu _ hk')
    rwa [preimage_conj_preimage_conj_aux] at this
  exact (Complex.conjCLE : ℂ →L[ℝ] ℂ).integrable_comp h1

/-! ## `∂̄` of a reflected function -/

theorem dbar_reflectFun_aux {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f (conj z)) :
    dbar (reflectFun f) z = conj (dbar f (conj z)) := by
  have hg : HasFDerivAt (f ∘ starRingEnd ℂ)
      ((fderiv ℝ f (conj z)).comp (Complex.conjCLE : ℂ →L[ℝ] ℂ)) z :=
    hf.hasFDerivAt.comp z Complex.conjCLE.hasFDerivAt
  have h1 : ∀ v, fderiv ℝ (reflectFun f) z v = conj (fderiv ℝ f (conj z) (conj v)) := by
    intro v
    have e : reflectFun f = fun w ↦ conj ((f ∘ starRingEnd ℂ) w) := rfl
    rw [e, fderiv_conj_apply hg.differentiableAt v, hg.fderiv]
    simp
  simp only [dbar, h1, map_one, conj_I, map_neg, map_mul, map_add, map_div₀, map_ofNat]
  ring

/-! ## Reflection, sums and holomorphy of weak solutions -/

/-- **Reflection of weak solutions.** -/
theorem IsWeakDbarSolMeasure.reflect_aux {u : ℂ → ℂ} {ν : Measure ℂ} {σ : ℂ → ℂ}
    (h : IsWeakDbarSolMeasure u ν σ) :
    IsWeakDbarSolMeasure (reflectFun u) (ν.map (starRingEnd ℂ)) (reflectFun σ) := by
  refine ⟨locallyIntegrable_reflectFun_aux h.1, fun β hβ hβc ↦ ?_⟩
  -- the reflected test function `α = conj ∘ β ∘ conj`
  have hα := contDiff_reflectFun_aux hβ
  have hαc := hasCompactSupport_reflectFun_aux hβc
  have hdβ : ∀ z, dbar β z = conj (dbar (reflectFun β) (conj z)) := by
    intro z
    have := dbar_reflectFun_aux (f := reflectFun β) (z := z) (hα.differentiable (by simp) _)
    rwa [reflectFun_reflectFun] at this
  have hcomp := measurePreserving_conj_aux.integral_comp measurableEmbedding_conj_aux
    (fun z ↦ u z * dbar (reflectFun β) z)
  have hmap := measurableEmbedding_conj_aux.integral_map (μ := ν)
    (fun z ↦ β z * reflectFun σ z)
  calc ∫ z, reflectFun u z * dbar β z
      = ∫ z, conj (u (conj z) * dbar (reflectFun β) (conj z)) := by
        refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
        show reflectFun u z * dbar β z = conj (u (conj z) * dbar (reflectFun β) (conj z))
        rw [hdβ z, map_mul]
        rfl
    _ = conj (∫ z, u z * dbar (reflectFun β) z) := by rw [integral_conj, hcomp]
    _ = conj (-∫ z, reflectFun β z * σ z ∂ν) := by rw [h.2 _ hα hαc]
    _ = -∫ z, β z * reflectFun σ z ∂(ν.map (starRingEnd ℂ)) := by
        rw [map_neg, ← integral_conj, hmap]
        congr 1
        refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
        simp [reflectFun]

/-- A test function times a bounded measurable function is integrable for a finite measure. -/
theorem integrable_testFun_mul_aux {ν : Measure ℂ} [IsFiniteMeasure ν] {α σ : ℂ → ℂ}
    (hα : Continuous α) (hαc : HasCompactSupport α) (hσ : Measurable σ) {M : ℝ}
    (hσM : ∀ z, ‖σ z‖ ≤ M) : Integrable (fun z ↦ α z * σ z) ν := by
  obtain ⟨C, hC⟩ := hα.bounded_above_of_compact_support hαc
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  refine Integrable.of_bound (hα.aestronglyMeasurable.mul hσ.aestronglyMeasurable) (C * M)
    (ae_of_all _ fun z ↦ ?_)
  rw [norm_mul]
  exact mul_le_mul (hC z) (hσM z) (norm_nonneg _) hC0

/-- **Sum of weak solutions.** -/
theorem IsWeakDbarSolMeasure.add_aux {u₁ u₂ : ℂ → ℂ} {ν₁ ν₂ : Measure ℂ} [IsFiniteMeasure ν₁]
    [IsFiniteMeasure ν₂] {σ : ℂ → ℂ} (hσ : Measurable σ) {M : ℝ} (hσM : ∀ z, ‖σ z‖ ≤ M)
    (h₁ : IsWeakDbarSolMeasure u₁ ν₁ σ) (h₂ : IsWeakDbarSolMeasure u₂ ν₂ σ) :
    IsWeakDbarSolMeasure (u₁ + u₂) (ν₁ + ν₂) σ := by
  refine ⟨h₁.1.add h₂.1, fun α hα hαc ↦ ?_⟩
  have hα1 := contDiff_one_of_top hα
  have i1 := integrable_mul_dbar_of_locallyIntegrableOn (Ω := univ) (h₁.1.locallyIntegrableOn univ)
    hα1 hαc (subset_univ _)
  have i2 := integrable_mul_dbar_of_locallyIntegrableOn (Ω := univ) (h₂.1.locallyIntegrableOn univ)
    hα1 hαc (subset_univ _)
  simp only [Pi.add_apply, add_mul]
  rw [integral_add i1 i2, h₁.2 α hα hαc, h₂.2 α hα hαc,
    integral_add_measure (integrable_testFun_mul_aux hα.continuous hαc hσ hσM)
      (integrable_testFun_mul_aux hα.continuous hαc hσ hσM)]
  ring

/-- **Holomorphy off the support.** -/
theorem IsWeakDbarSolMeasure.differentiableOn_aux {u : ℂ → ℂ} {ν : Measure ℂ} {σ : ℂ → ℂ}
    {L : Set ℂ} (h : IsWeakDbarSolMeasure u ν σ) (hL : IsClosed L) (hνL : ν Lᶜ = 0)
    (hc : ContinuousOn u Lᶜ) : DifferentiableOn ℂ u Lᶜ := by
  refine differentiableOn_of_isWeakDbarSol_zero hL.isOpen_compl hc
    ⟨h.1.locallyIntegrableOn _, locallyIntegrableOn_zero, fun α hα hαc hs ↦ ?_⟩
  rw [h.2 α hα hαc]
  -- `α = 0` on `L`, which carries `ν`
  have h0 : ∫ z, α z * σ z ∂ν = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [(mem_ae_iff.2 hνL : ∀ᵐ z ∂ν, z ∈ L)] with z hz
    rw [image_eq_zero_of_notMem_tsupport fun h' ↦ hs h' hz, zero_mul]
    rfl
  rw [h0]
  simp

end OCS
