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
  have h : ContDiff ℝ (⊤ : ℕ∞) cutoff :=
    Real.smoothTransition.contDiff.comp (Complex.imCLM.contDiff.sub contDiff_const)
  exact Complex.ofRealCLM.contDiff.comp h

theorem dbar_cutoff_eq_zero {z : ℂ} (hz : z.im < 1 ∨ 2 < z.im) :
    dbar (fun z ↦ (cutoff z : ℂ)) z = 0 := by
  rcases hz with hz | hz
  · have h : (fun z ↦ (cutoff z : ℂ)) =ᶠ[𝓝 z] fun _ ↦ (0 : ℂ) := by
      filter_upwards [(isOpen_lt continuous_im continuous_const).mem_nhds hz] with w hw
      simp [cutoff_eq_zero (le_of_lt hw)]
    rw [dbar_congr h]
    simp [dbar]
  · have h : (fun z ↦ (cutoff z : ℂ)) =ᶠ[𝓝 z] fun _ ↦ (1 : ℂ) := by
      filter_upwards [(isOpen_lt continuous_const continuous_im).mem_nhds hz] with w hw
      simp [cutoff_eq_one (le_of_lt hw)]
    rw [dbar_congr h]
    simp [dbar]

theorem continuous_dbar_cutoff : Continuous (dbar (fun z ↦ (cutoff z : ℂ))) :=
  continuous_dbar (contDiff_one_of_top contDiff_cutoff)

/-- `∂̄φ` only depends on `Im z`: `φ` is invariant under real translations. -/
theorem dbar_cutoff_eq_im (z : ℂ) :
    dbar (fun z ↦ (cutoff z : ℂ)) z = dbar (fun z ↦ (cutoff z : ℂ)) ((z.im : ℂ) * I) := by
  have h1 : (fun w ↦ (cutoff (w - (z.re : ℂ)) : ℂ)) = fun w ↦ (cutoff w : ℂ) := by
    funext w
    simp [cutoff]
  have h2 := dbar_comp_sub (fun z ↦ (cutoff z : ℂ)) (z.re : ℂ) z
  simp only [h1] at h2
  rw [h2]
  congr 1
  apply Complex.ext <;> simp

theorem exists_norm_dbar_cutoff_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ z, ‖dbar (fun z ↦ (cutoff z : ℂ)) z‖ ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (1 : ℝ)) (b := 2)).exists_bound_of_continuousOn
    ((continuous_dbar_cutoff.comp (continuous_ofReal.mul continuous_const)).continuousOn)
  refine ⟨max C 0, le_max_right _ _, fun z ↦ ?_⟩
  by_cases hz : z.im < 1 ∨ 2 < z.im
  · rw [dbar_cutoff_eq_zero hz, norm_zero]
    exact le_max_right _ _
  · simp only [not_or, not_lt] at hz
    rw [dbar_cutoff_eq_im z]
    exact (hC z.im ⟨hz.1, hz.2⟩).trans (le_max_left _ _)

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
  rw [upperTheta, norm_mul, norm_exp_ofReal_mul_I, one_mul]
  exact hσ1 w

theorem upperG_eq_zero (ε : ℝ) (ν : Measure ℂ) (σ : ℂ → ℂ) {z : ℂ}
    (hz : z.im < 1 ∨ 2 < z.im) : upperG ε ν σ z = 0 := by
  simp [upperG, dbar_cutoff_eq_zero hz]

theorem norm_cutoff_le_one (z : ℂ) : ‖(cutoff z : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real, Real.norm_eq_abs, cutoff, abs_of_nonneg (Real.smoothTransition.nonneg _)]
  exact Real.smoothTransition.le_one _

/-- `|e^{-iεz}| = e^{ε Im z}`. -/
theorem norm_exp_neg_I_mul (ε : ℝ) (z : ℂ) :
    ‖Complex.exp (-(I * ε * z))‖ = Real.exp (ε * z.im) := by
  rw [Complex.norm_exp]
  congr 1
  simp

theorem continuous_exp_neg_I_mul (ε : ℝ) : Continuous fun z : ℂ ↦ Complex.exp (-(I * ε * z)) := by
  fun_prop

theorem measurable_upperTheta (ε : ℝ) {σ : ℂ → ℂ} (hσ : Measurable σ) :
    Measurable (upperTheta ε σ) := by
  unfold upperTheta
  fun_prop

theorem ae_mem_of_measure_compl {ν : Measure ℂ} {L : Set ℂ} (hνL : ν Lᶜ = 0) :
    ∀ᵐ w ∂ν, w ∈ L :=
  mem_ae_iff.2 hνL

/-- The strip `1 ≤ Im z ≤ 2` carrying `∂̄φ`. -/
theorem measurableSet_strip_one_two : MeasurableSet {z : ℂ | 1 ≤ z.im ∧ z.im ≤ 2} :=
  (measurableSet_le measurable_const measurable_im).inter
    (measurableSet_le measurable_im measurable_const)

theorem upperG_eq_zero_of_notMem (ε : ℝ) (ν : Measure ℂ) (σ : ℂ → ℂ) {z : ℂ}
    (hz : z ∉ {z : ℂ | 1 ≤ z.im ∧ z.im ≤ 2}) : upperG ε ν σ z = 0 := by
  apply upperG_eq_zero
  have hz' : ¬(1 ≤ z.im ∧ z.im ≤ 2) := hz
  rwa [not_and_or, not_le, not_le] at hz'

theorem abs_im_le_of_upperG_ne_zero (ε : ℝ) (ν : Measure ℂ) (σ : ℂ → ℂ) {z : ℂ}
    (hz : upperG ε ν σ z ≠ 0) : |z.im| ≤ 2 := by
  by_contra h
  apply hz
  apply upperG_eq_zero
  rcases le_or_gt 1 z.im with h1 | h1
  · right
    rw [abs_of_nonneg (by linarith)] at h
    linarith
  · left; exact h1

section Hyp

variable {ε : ℝ} {ν : Measure ℂ} [IsFiniteMeasure ν] {σ : ℂ → ℂ} {L : Set ℂ}

theorem ae_ten_le_im_expImMeasure (hνL : ν Lᶜ = 0) (hL10 : ∀ w ∈ L, 10 ≤ w.im) :
    ∀ᵐ w ∂(expImMeasure ε ν), 10 ≤ w.im :=
  Filter.Eventually.mono
    ((expImMeasure_absolutelyContinuous ε ν).ae_le (ae_mem_of_measure_compl hνL))
    fun w hw ↦ hL10 w hw

/-- `∫ β θ dρ = ∫ β e^{iεw} σ dν`: the Jones datum is `e^{iεz} dμ₂`. -/
theorem integral_upperTheta (hε : 0 ≤ ε) (hL : IsCompact L) (hνL : ν Lᶜ = 0)
    (hL10 : ∀ w ∈ L, 10 ≤ w.im) (hσ : Measurable σ) (hσ1 : ∀ z, ‖σ z‖ ≤ 1) {β : ℂ → ℂ}
    (hβ : Continuous β) :
    ∫ w, β w * upperTheta ε σ w ∂(expImMeasure ε ν) =
      ∫ w, β w * Complex.exp (I * ε * w) * σ w ∂ν := by
  have hmeas : Measurable fun z : ℂ ↦ ENNReal.ofReal (Real.exp (-ε * |z.im|)) := by fun_prop
  rw [expImMeasure, integral_withDensity_eq_integral_toReal_smul hmeas
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae ?_
  filter_upwards [ae_mem_of_measure_compl hνL] with w hw
  have him : |w.im| = w.im := abs_of_nonneg (by linarith [hL10 w hw])
  have hexp : Complex.exp (I * ε * w) =
      (Real.exp (-ε * w.im) : ℂ) * Complex.exp ((ε * w.re : ℝ) * I) := by
    rw [Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    apply Complex.ext <;> simp
  rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, him, upperTheta, Complex.real_smul, hexp]
  ring

/-- **Uniform bound for `g = ∂̄u₂ - μ₂`**, from Jones' strip estimate. -/
theorem norm_upperG_le (hε : 0 < ε) :
    ∃ C₀ : ℝ, ∀ (K : ℝ≥0) (ν : Measure ℂ) (σ : ℂ → ℂ) (L : Set ℂ), IsFiniteMeasure ν →
      ν Lᶜ = 0 → (∀ w ∈ L, 10 ≤ w.im) → (∀ z, ‖σ z‖ ≤ 1) →
      IsCarlesonLarge (expImMeasure ε ν) K →
      ∀ z, ‖upperG ε ν σ z‖ ≤ C₀ * Real.exp (12 * K) := by
  obtain ⟨Cφ, hCφ0, hCφ⟩ := exists_norm_dbar_cutoff_le
  refine ⟨Cφ * Real.exp (2 * ε) * (3 / Real.pi), fun K ν σ L hν hνL hL10 hσ1 hC z ↦ ?_⟩
  have := isFiniteMeasure_expImMeasure hε.le ν
  by_cases hz : z.im < 1 ∨ 2 < z.im
  · rw [upperG_eq_zero ε ν σ hz, norm_zero]
    positivity
  · simp only [not_or, not_lt] at hz
    rw [upperG, norm_mul, norm_mul, norm_exp_neg_I_mul]
    have h2 : Real.exp (ε * z.im) ≤ Real.exp (2 * ε) := Real.exp_le_exp.2 (by nlinarith)
    have h3 := norm_jonesSol_le_strip (ae_ten_le_im_expImMeasure hνL hL10) hC
      (norm_upperTheta_le (ε := ε) hσ1) (z := z) (by linarith) hz.2
    calc ‖dbar (fun z ↦ (cutoff z : ℂ)) z‖ * Real.exp (ε * z.im) *
          ‖jonesSol (expImMeasure ε ν) (upperTheta ε σ) z‖
        ≤ Cφ * Real.exp (2 * ε) * (3 / Real.pi * Real.exp (12 * K)) := by
          gcongr
          exact hCφ z
      _ = Cφ * Real.exp (2 * ε) * (3 / Real.pi) * Real.exp (12 * K) := by ring

theorem continuous_upperG (hε : 0 < ε) (hL : IsCompact L) (hνL : ν Lᶜ = 0)
    (hL10 : ∀ w ∈ L, 10 ≤ w.im) (hσ : Measurable σ) (hσ1 : ∀ z, ‖σ z‖ ≤ 1) :
    Continuous (upperG ε ν σ) := by
  have := isFiniteMeasure_expImMeasure hε.le ν
  have hv : ContinuousOn (jonesSol (expImMeasure ε ν) (upperTheta ε σ)) ({z | 0 < z.im} ∩ Lᶜ) :=
    continuousOn_jonesSol (ae_ten_le_im_expImMeasure hνL hL10) hL.isClosed
      (expImMeasure_absolutelyContinuous ε ν hνL) (measurable_upperTheta ε hσ)
      (norm_upperTheta_le hσ1)
  rw [continuous_iff_continuousAt]
  intro z
  by_cases hz : z.im < 1 ∨ 2 < z.im
  · have h0 : (fun _ ↦ (0 : ℂ)) =ᶠ[𝓝 z] upperG ε ν σ := by
      rcases hz with hz | hz
      · filter_upwards [(isOpen_lt continuous_im continuous_const).mem_nhds hz] with w hw
        exact (upperG_eq_zero ε ν σ (Or.inl hw)).symm
      · filter_upwards [(isOpen_lt continuous_const continuous_im).mem_nhds hz] with w hw
        exact (upperG_eq_zero ε ν σ (Or.inr hw)).symm
    exact continuousAt_const.congr h0
  · simp only [not_or, not_lt] at hz
    have hmem : {w : ℂ | 0 < w.im} ∩ Lᶜ ∈ 𝓝 z := by
      refine inter_mem ((isOpen_lt continuous_const continuous_im).mem_nhds ?_)
        (hL.isClosed.isOpen_compl.mem_nhds fun hzL ↦ ?_)
      · show 0 < z.im
        linarith
      · linarith [hL10 z hzL]
    exact (continuous_dbar_cutoff.continuousAt.mul
      (continuous_exp_neg_I_mul ε).continuousAt).mul (hv.continuousAt hmem)

/-- Decay of `g`: `|g(z)| ≤ D/|z|²` for `|z| ≥ R` (from the decay of Jones' solution). -/
theorem upperG_decay (hε : 0 < ε) (hL : IsCompact L) (hνL : ν Lᶜ = 0)
    (hL10 : ∀ w ∈ L, 10 ≤ w.im) (hσ1 : ∀ z, ‖σ z‖ ≤ 1) :
    ∃ D R : ℝ, 0 ≤ D ∧ 1 ≤ R ∧ ∀ z : ℂ, R ≤ ‖z‖ → ‖upperG ε ν σ z‖ ≤ D / ‖z‖ ^ 2 := by
  have := isFiniteMeasure_expImMeasure hε.le ν
  obtain ⟨Cφ, hCφ0, hCφ⟩ := exists_norm_dbar_cutoff_le
  obtain ⟨C, R, hCR⟩ := jonesSol_decay hL (expImMeasure_absolutelyContinuous ε ν hνL) hL10
    (θ := upperTheta ε σ) (norm_upperTheta_le hσ1)
  refine ⟨Cφ * Real.exp (2 * ε) * max C 0, max R 1, by positivity, le_max_right _ _,
    fun z hz ↦ ?_⟩
  have hz0 : 0 < ‖z‖ := lt_of_lt_of_le one_pos ((le_max_right _ _).trans hz)
  by_cases hz' : z.im < 1 ∨ 2 < z.im
  · rw [upperG_eq_zero ε ν σ hz', norm_zero]
    positivity
  · simp only [not_or, not_lt] at hz'
    rw [upperG, norm_mul, norm_mul, norm_exp_neg_I_mul]
    have h2 : Real.exp (ε * z.im) ≤ Real.exp (2 * ε) := Real.exp_le_exp.2 (by nlinarith)
    have h3 : ‖jonesSol (expImMeasure ε ν) (upperTheta ε σ) z‖ ≤ max C 0 / ‖z‖ ^ 2 :=
      (hCR z (by linarith) ((le_max_left _ _).trans hz)).trans
        (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity))
    calc ‖dbar (fun z ↦ (cutoff z : ℂ)) z‖ * Real.exp (ε * z.im) *
          ‖jonesSol (expImMeasure ε ν) (upperTheta ε σ) z‖
        ≤ Cφ * Real.exp (2 * ε) * (max C 0 / ‖z‖ ^ 2) := by
          gcongr
          exact hCφ z
      _ = Cφ * Real.exp (2 * ε) * max C 0 / ‖z‖ ^ 2 := by ring

theorem tendsto_upperG (hε : 0 < ε) (hL : IsCompact L) (hνL : ν Lᶜ = 0)
    (hL10 : ∀ w ∈ L, 10 ≤ w.im) (hσ1 : ∀ z, ‖σ z‖ ≤ 1) :
    Tendsto (upperG ε ν σ) (cocompact ℂ) (𝓝 0) := by
  obtain ⟨D, R, -, -, hDR⟩ := upperG_decay hε hL hνL hL10 hσ1
  have hlim : Tendsto (fun z : ℂ ↦ D / ‖z‖ ^ 2) (cocompact ℂ) (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop two_ne_zero).comp tendsto_norm_cocompact_atTop)
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [tendsto_norm_cocompact_atTop.eventually_ge_atTop R] with z hz using hDR z hz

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
