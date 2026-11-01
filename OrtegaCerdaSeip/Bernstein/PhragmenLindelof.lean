import OrtegaCerdaSeip.Bernstein.Basic

/-!
# M02 (Bernstein) — The Phragmén–Lindelöf bound `|f(z)| ≤ ‖f‖ e^{τ|Im z|}` and its consequences

See `blueprint/M02_Bernstein.md`, §1.3–§1.5.

The paper (p. 401) uses: if `f ∈ 𝓑_τ` then `|f(z)| ≤ ‖f‖_{L^∞(ℝ)} e^{τ|Im z|}` for all `z`
("the Phragmén–Lindelöf principle implies").  We derive it from Mathlib's
`PhragmenLindelof.quadrant_I`, `PhragmenLindelof.quadrant_II` and
`PhragmenLindelof.right_half_plane_of_bounded_on_real`, applied to `f(z) e^{i(τ+ε)z}` (upper
half-plane, after the rotation `z = I w`), then `ε → 0`; the lower half-plane follows by
applying the upper case to `z ↦ f(-z)`.

Consequences: the identity `sup_ℂ |f| e^{-τ|Im z|} = sup_ℝ |f|` (in `ℝ≥0∞`, in the exact shape of
`IsSampling`), the converse `|f(z)| ≤ M e^{τ|Im z|} ⇒ f ∈ 𝓑_τ`, boundedness of `f e^{±iτz}` in the
closed half-planes (restriction to `H^∞`), complex translations (vertical shifts with the factor
`e^{τ|a|}`), derivatives (Cauchy estimate), and completeness of `𝓑_τ` for the sup norm on `ℝ`
("this inequality also shows that `𝓑_τ` is complete", p. 401).
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ComplexConjugate

noncomputable section

namespace OCS

variable {f : ℂ → ℂ} {τ : ℝ}

/-! ### Phragmén–Lindelöf -/

/-- **Phragmén–Lindelöf in the closed upper half-plane.** -/
theorem norm_le_mul_exp_im_of_im_nonneg (hd : Differentiable ℂ f) (he : IsExpTypeLE τ f)
    (hτ : 0 ≤ τ) {M : ℝ} (hM : ∀ x : ℝ, ‖f x‖ ≤ M) {z : ℂ} (hz : 0 ≤ z.im) :
    ‖f z‖ ≤ M * Real.exp (τ * z.im) := by
  sorry

/-- **Phragmén–Lindelöf** (p. 401): an entire function of exponential type `≤ τ` bounded by `M`
on `ℝ` satisfies `|f(z)| ≤ M e^{τ|Im z|}`. -/
theorem norm_le_mul_exp_abs_im (hd : Differentiable ℂ f) (he : IsExpTypeLE τ f) (hτ : 0 ≤ τ)
    {M : ℝ} (hM : ∀ x : ℝ, ‖f x‖ ≤ M) (z : ℂ) : ‖f z‖ ≤ M * Real.exp (τ * |z.im|) := by
  sorry

theorem MemBernstein.norm_le (hf : MemBernstein τ f) (hτ : 0 ≤ τ) {M : ℝ}
    (hM : ∀ x : ℝ, ‖f x‖ ≤ M) (z : ℂ) : ‖f z‖ ≤ M * Real.exp (τ * |z.im|) :=
  norm_le_mul_exp_abs_im hf.1 hf.2.1 hτ hM z

/-- The weighted modulus `|f(z)| e^{-τ|Im z|}` is bounded by `sup_ℝ |f|`. -/
theorem MemBernstein.norm_mul_exp_le (hf : MemBernstein τ f) (hτ : 0 ≤ τ) {M : ℝ}
    (hM : ∀ x : ℝ, ‖f x‖ ≤ M) (z : ℂ) : ‖f z‖ * Real.exp (-τ * |z.im|) ≤ M := by
  sorry

/-- `sup_{z ∈ ℂ} |f(z)| e^{-τ|Im z|} = sup_{x ∈ ℝ} |f(x)|` (the left side is the one in
`IsSampling`). -/
theorem MemBernstein.iSup_eq (hf : MemBernstein τ f) (hτ : 0 ≤ τ) :
    (⨆ z : ℂ, ENNReal.ofReal (‖f z‖ * Real.exp (-τ * |z.im|))) = ⨆ x : ℝ, ENNReal.ofReal ‖f x‖ := by
  sorry

theorem MemBernstein.iSup_le (hf : MemBernstein τ f) (hτ : 0 ≤ τ) {M : ℝ}
    (hM : ∀ x : ℝ, ‖f x‖ ≤ M) :
    (⨆ z : ℂ, ENNReal.ofReal (‖f z‖ * Real.exp (-τ * |z.im|))) ≤ ENNReal.ofReal M := by
  sorry

theorem MemBernstein.iSup_ne_top (hf : MemBernstein τ f) (hτ : 0 ≤ τ) :
    (⨆ z : ℂ, ENNReal.ofReal (‖f z‖ * Real.exp (-τ * |z.im|))) ≠ ⊤ := by
  sorry

/-- Converse of Phragmén–Lindelöf: an entire function with `|f(z)| ≤ M e^{τ|Im z|}` is in
`𝓑_τ` (and `|f| ≤ M` on `ℝ`). -/
theorem memBernstein_of_norm_le (hd : Differentiable ℂ f) (hτ : 0 ≤ τ) {M : ℝ}
    (h : ∀ z, ‖f z‖ ≤ M * Real.exp (τ * |z.im|)) : MemBernstein τ f := by
  sorry

/-! ### Restriction to the half-planes (`H^∞`) -/

/-- `f(z) e^{iτz}` is bounded by `sup_ℝ |f|` on the closed upper half-plane. -/
theorem MemBernstein.norm_mul_cexp_le_of_im_nonneg (hf : MemBernstein τ f) (hτ : 0 ≤ τ) {M : ℝ}
    (hM : ∀ x : ℝ, ‖f x‖ ≤ M) {z : ℂ} (hz : 0 ≤ z.im) :
    ‖f z * Complex.exp (I * τ * z)‖ ≤ M := by
  sorry

/-- `f(z) e^{-iτz}` is bounded by `sup_ℝ |f|` on the closed lower half-plane. -/
theorem MemBernstein.norm_mul_cexp_le_of_im_nonpos (hf : MemBernstein τ f) (hτ : 0 ≤ τ) {M : ℝ}
    (hM : ∀ x : ℝ, ‖f x‖ ≤ M) {z : ℂ} (hz : z.im ≤ 0) :
    ‖f z * Complex.exp (-(I * τ * z))‖ ≤ M := by
  sorry

/-- `f(z) e^{iτz}` is bounded on every upper half-plane `ℂ⁺_a = {Im z ≥ a}` (p. 403). -/
theorem MemBernstein.norm_mul_cexp_le_of_le_im (hf : MemBernstein τ f) (hτ : 0 ≤ τ) {M : ℝ}
    (hM : ∀ x : ℝ, ‖f x‖ ≤ M) (a : ℝ) {z : ℂ} (hz : a ≤ z.im) :
    ‖f z * Complex.exp (I * τ * z)‖ ≤ M * Real.exp (2 * τ * |a|) := by
  sorry

/-- `f(z) e^{-iτz}` is bounded on every lower half-plane `ℂ⁻_a = {Im z ≤ a}` (p. 403). -/
theorem MemBernstein.norm_mul_cexp_le_of_im_le (hf : MemBernstein τ f) (hτ : 0 ≤ τ) {M : ℝ}
    (hM : ∀ x : ℝ, ‖f x‖ ≤ M) (a : ℝ) {z : ℂ} (hz : z.im ≤ a) :
    ‖f z * Complex.exp (-(I * τ * z))‖ ≤ M * Real.exp (2 * τ * |a|) := by
  sorry

/-! ### Complex translations -/

/-- Translation by any `c ∈ ℂ` maps `𝓑_τ` into itself. -/
theorem MemBernstein.comp_sub (hf : MemBernstein τ f) (hτ : 0 ≤ τ) (c : ℂ) :
    MemBernstein τ (fun z ↦ f (z - c)) := by
  sorry

/-- The bound on `ℝ` of a translate: `|f(x - c)| ≤ M e^{τ|Im c|}`. -/
theorem MemBernstein.norm_comp_sub_le (hf : MemBernstein τ f) (hτ : 0 ≤ τ) {M : ℝ}
    (hM : ∀ x : ℝ, ‖f x‖ ≤ M) (c : ℂ) (x : ℝ) : ‖f ((x : ℂ) - c)‖ ≤ M * Real.exp (τ * |c.im|) := by
  sorry

/-- Vertical shifts: `|f(x - i a)| ≤ M e^{τ|a|}` on `ℝ`. -/
theorem MemBernstein.norm_comp_sub_I_mul_le (hf : MemBernstein τ f) (hτ : 0 ≤ τ) {M : ℝ}
    (hM : ∀ x : ℝ, ‖f x‖ ≤ M) (a x : ℝ) : ‖f ((x : ℂ) - I * a)‖ ≤ M * Real.exp (τ * |a|) := by
  sorry

/-! ### Derivatives -/

/-- Cauchy estimate on the unit circle: `|f'(z)| ≤ M e^{τ} e^{τ|Im z|}`. -/
theorem MemBernstein.norm_deriv_le (hf : MemBernstein τ f) (hτ : 0 ≤ τ) {M : ℝ}
    (hM : ∀ x : ℝ, ‖f x‖ ≤ M) (z : ℂ) :
    ‖deriv f z‖ ≤ M * Real.exp τ * Real.exp (τ * |z.im|) := by
  sorry

theorem MemBernstein.memBernstein_deriv (hf : MemBernstein τ f) (hτ : 0 ≤ τ) :
    MemBernstein τ (deriv f) := by
  sorry

/-! ### Completeness (p. 401) -/

/-- **`𝓑_τ` is complete for the sup norm on `ℝ`.**  A sequence in `𝓑_τ` that is uniformly Cauchy
on `ℝ` converges, in the weighted norm `sup_ℂ |·| e^{-τ|Im z|}`, to some `f ∈ 𝓑_τ`. -/
theorem MemBernstein.exists_tendsto_of_cauchy {F : ℕ → ℂ → ℂ} (hτ : 0 ≤ τ)
    (hF : ∀ n, MemBernstein τ (F n))
    (hC : ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N, ∀ x : ℝ, ‖F m x - F n x‖ ≤ ε) :
    ∃ f, MemBernstein τ f ∧
      ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ z : ℂ, ‖F n z - f z‖ ≤ ε * Real.exp (τ * |z.im|) := by
  sorry

end OCS
