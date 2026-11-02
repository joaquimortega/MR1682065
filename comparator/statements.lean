/-- **Theorem 1** (p. 401). A sequence `Λ` is interpolating for `𝓑_τ` if and only if it is
separated, satisfies the two-sided Carleson condition, and `D⁺(Λ) < τ/π`. -/
theorem theorem1 {τ : ℝ} (hτ : 0 < τ) (Λ : Set ℂ) :
    IsInterpolating τ Λ ↔
      IsSeparated Λ ∧ IsTwoSidedCarlesonSeq Λ ∧ upperDensity Λ < ENNReal.ofReal (τ / Real.pi) := by
  sorry

/-- **Theorem 1** along the paper's route: the necessity of the density condition from Beurling's
Lemma 2, taken as a hypothesis (it is proved: `beurling_lemma2`). -/
theorem theorem1_of_beurlingLemma2 (hB : BeurlingLemma2) {τ : ℝ} (hτ : 0 < τ) (Λ : Set ℂ) :
    IsInterpolating τ Λ ↔
      IsSeparated Λ ∧ IsTwoSidedCarlesonSeq Λ ∧ upperDensity Λ < ENNReal.ofReal (τ / Real.pi) := by
  sorry

/-- **Theorem 1, sufficiency** (§§3–4), with no external hypothesis. -/
theorem theorem1_sufficiency {τ : ℝ} (hτ : 0 < τ) (Λ : Set ℂ) (hsep : IsSeparated Λ)
    (hC : IsTwoSidedCarlesonSeq Λ) (hD : upperDensity Λ < ENNReal.ofReal (τ / Real.pi)) :
    IsInterpolating τ Λ := by
  sorry

/-- **Theorem 1, necessity of separation and of the Carleson condition** (§2, p. 403). -/
theorem theorem1_necessity_separated_carleson {τ : ℝ} (hτ : 0 < τ) (Λ : Set ℂ)
    (h : IsInterpolating τ Λ) : IsSeparated Λ ∧ IsTwoSidedCarlesonSeq Λ := by
  sorry

/-- **Theorem 1, necessity of the density condition** (§2, pp. 403–405). -/
theorem theorem1_necessity_density {τ : ℝ} (hτ : 0 < τ) (Λ : Set ℂ)
    (h : IsInterpolating τ Λ) : upperDensity Λ < ENNReal.ofReal (τ / Real.pi) := by
  sorry

/-- **Theorem 1, necessity of the density condition**, the paper's proof (§2, pp. 403–405), from
Beurling's Lemma 2 taken as a hypothesis. -/
theorem theorem1_necessity_density_of_beurlingLemma2 (hB : BeurlingLemma2) {τ : ℝ} (hτ : 0 < τ)
    (Λ : Set ℂ) (h : IsInterpolating τ Λ) : upperDensity Λ < ENNReal.ofReal (τ / Real.pi) := by
  sorry

/-- **Lemma 3** (the multiplier lemma, p. 405).  `m ≃ 1` is written `a ≤ m ≤ b` with `a > 0`;
`π ‖1/m‖_∞` is replaced by the (larger or equal) `π / a`. -/
theorem lemma3 {m : ℝ → ℝ} (hm : Measurable m) {a b : ℝ} (ha : 0 < a) (hlow : ∀ t, a ≤ m t)
    (hup : ∀ t, m t ≤ b) (C : ℝ) :
    ∃ (F : ℂ → ℂ) (Γ : Set ℝ), Differentiable ℂ F ∧ (∀ z, F z = 0 ↔ ∃ γ ∈ Γ, z = γ) ∧
      IsSeparated ((fun t : ℝ ↦ (t : ℂ)) '' Γ) ∧ (0 : ℝ) ∉ Γ ∧
      (∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ z : ℂ, |z.im| ≤ 1 →
        c₁ * Metric.infDist z ((fun t : ℝ ↦ (t : ℂ)) '' Γ) ≤ ‖F z‖ * Real.exp (-multU m C z) ∧
        ‖F z‖ * Real.exp (-multU m C z) ≤ c₂ * Metric.infDist z ((fun t : ℝ ↦ (t : ℂ)) '' Γ)) ∧
      ∃ (V : ℂ → ℝ) (L : ℂ → ℂ),
        DifferentiableOn ℂ (fun z ↦ (multU m C z : ℂ) + Complex.I * V z) {z | z.im ≠ 0} ∧
        (∀ z, V ((starRingEnd ℂ) z) = -V z) ∧
        DifferentiableOn ℂ L {z | z.im ≠ 0} ∧ (∀ z, z.im ≠ 0 → Complex.exp (L z) = F z) ∧
        ∀ z, z.im ≠ 0 → ‖L z - multU m C z - Complex.I * V z‖ ≤ Real.pi / a / |z.im| := by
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

/-- **Beurling's Lemma 1** (p. 403; quoted without proof in the paper, proved here):
`K(Λ ∪ {x}) ≤ (1 + 2K(Λ)) / ρ(x, Λ)`, with `ρ(x, Λ) ≥ c` witnessed by `φ`. -/
theorem beurling_lemma1 {τ K c : ℝ} (hc : 0 < c) (hK : 0 ≤ K) {Λ : Set ℂ} {x : ℝ}
    (hΛ : IsInterpolatingWithConst τ Λ K) {φ : ℂ → ℂ} (hφ : MemBernstein τ φ)
    (hφ0 : ∀ w ∈ Λ, φ w = 0) (hφ1 : ∀ y : ℝ, ‖φ y‖ ≤ 1) (hφx : c ≤ ‖φ x‖) :
    IsInterpolatingWithConst τ (insert (x : ℂ) Λ) ((1 + 2 * K) / c) := by
  sorry

/-- **Lemma 5** (p. 413). A sampling sequence contains a separated sampling subsequence. -/
theorem lemma5 {τ : ℝ} (hτ : 0 < τ) (Λ : Set ℂ) (h : IsSampling τ Λ) :
    ∃ Λ' ⊆ Λ, IsSeparated Λ' ∧ IsSampling τ Λ' := by
  sorry

/-- **Theorem 2, necessity, non-strict form** (§6, pp. 413–414), with no external hypothesis:
a sampling sequence contains a separated subsequence with `D⁻(Λ') ≥ τ/π`. -/
theorem theorem2_necessity_le {τ : ℝ} (hτ : 0 < τ) (Λ : Set ℂ) (h : IsSampling τ Λ) :
    ∃ Λ' ⊆ Λ, IsSeparated Λ' ∧ ENNReal.ofReal (τ / Real.pi) ≤ lowerDensity Λ' := by
  sorry

/-- **Theorem 2, necessity** (§6), as printed: `D⁻(Λ') > τ/π`. -/
theorem theorem2_necessity {τ : ℝ} (hτ : 0 < τ) (Λ : Set ℂ) (h : IsSampling τ Λ) :
    ∃ Λ' ⊆ Λ, IsSeparated Λ' ∧ ENNReal.ofReal (τ / Real.pi) < lowerDensity Λ' := by
  sorry

/-- **Theorem 2, necessity**, the paper's proof (§6), from Beurling's stability theorem
[B, Thm 4] taken as a hypothesis (it is proved: `beurling_stability`). -/
theorem theorem2_necessity_of_beurlingStability (hB : BeurlingStability) {τ : ℝ} (hτ : 0 < τ)
    (Λ : Set ℂ) (h : IsSampling τ Λ) :
    ∃ Λ' ⊆ Λ, IsSeparated Λ' ∧ ENNReal.ofReal (τ / Real.pi) < lowerDensity Λ' := by
  sorry

/-- **Theorem 2, sufficiency** (p. 413; the paper omits the proof, "in essence identical to
Beurling's"): a sequence containing a separated subsequence with `D⁻(Λ') > τ/π` is sampling. -/
theorem theorem2_sufficiency {τ : ℝ} (hτ : 0 < τ) (Λ : Set ℂ) {Λ' : Set ℂ} (hsub : Λ' ⊆ Λ)
    (hsep : IsSeparated Λ') (hd : ENNReal.ofReal (τ / Real.pi) < lowerDensity Λ') :
    IsSampling τ Λ := by
  sorry

/-- **Theorem 2** (p. 413). `Λ` is sampling for `𝓑_τ` if and only if it contains a separated
subsequence `Λ'` with `D⁻(Λ') > τ/π`. -/
theorem theorem2 {τ : ℝ} (hτ : 0 < τ) (Λ : Set ℂ) :
    IsSampling τ Λ ↔
      ∃ Λ' ⊆ Λ, IsSeparated Λ' ∧ ENNReal.ofReal (τ / Real.pi) < lowerDensity Λ' := by
  sorry

/-- **Beurling's Lemma 2** ([B, p. 353], Beurling's Lemma 5; paper, p. 403) for complex
sequences, quoted without proof in the paper. -/
theorem beurling_lemma2 : BeurlingLemma2 := by
  sorry

/-- **Beurling's stability theorem** ([B, Theorem 4, p. 345]; paper, p. 413) for complex
sequences, quoted without proof in the paper. -/
theorem beurling_stability : BeurlingStability := by
  sorry
