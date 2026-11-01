import OrtegaCerdaSeip.Sufficiency.HA
import OrtegaCerdaSeip.Lemma4.Main
import OrtegaCerdaSeip.Bernstein.NormalFamily
import OrtegaCerdaSeip.Foundations.Weyl
import OrtegaCerdaSeip.Foundations.HoloKernel

/-!
# M14 (Sufficiency) — Theorem 1, sufficiency

See `blueprint/M14_Sufficiency.md`.  Paper, p. 407 (vertical shifts) and p. 410.

1. **Vertical shift** (p. 407): `Λ ↦ Λ + ib` with `b` chosen so that `Λ + ib` has no real point
   (`exists_im_add_ne_zero`, `Λ` is countable); separation, the Carleson condition (M03) and
   `D⁺` (`upperDensity_image_add_le`) are preserved, and interpolation transfers back
   (`IsInterpolating.of_image_add`, Phragmén–Lindelöf for translations, M02).
2. **Finite subsets** (p. 410): for `s ⊆ Λ` finite, `u = lemma4Sol ε ν σ` solves
   `∂̄u = Σ_{λ ∈ s} c_λ δ_λ`, `c_λ = π a(λ)/H'(λ)` (NOTEBOOK N-20: the factor `π`), with
   `ν = Σ |c_λ| δ_λ` (`finMeasure`) and `σ = c_λ/|c_λ|` (`finPolar`); the large-scale Carleson
   hypothesis of `lemma4_strong` holds with a constant independent of `s`
   (`exists_isCarlesonLarge_diracSum_le_mul`, `expImMeasure_diracSum`).  Then
   `f = H u` off `s`, `f = a` on `s` (`finInterp`) is entire (`differentiable_finInterp`: Weyl's
   lemma near each `λ ∈ s` and `dslope`), of type `≤ τ`, and `|f| ≤ K` on `ℝ` with `K`
   independent of `s` (`exists_finite_interp`; `|H(x)| ≤ L|x − λ|` near the zeros,
   `norm_le_mul_norm_sub_of_eq_zero`).
3. **Normal families** (p. 410): a cluster point along `atTop : Filter (Finset Λ)`
   (`MemBernstein.exists_clusterPt`, M02) interpolates on all of `Λ` (`isInterpolating_of_finite`).
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ComplexConjugate

noncomputable section

namespace OCS

/-! ## Measures carried by finitely many points -/

/-- `e^{−ε|Im z|} d(Σ c_λ δ_λ) = Σ c_λ e^{−ε|Im λ|} δ_λ`.  (General; belongs to M03.) -/
theorem expImMeasure_diracSum (ε : ℝ) (Λ : Set ℂ) (c : ℂ → ℝ≥0∞) :
    expImMeasure ε (diracSum Λ c) =
      diracSum Λ fun w ↦ c w * ENNReal.ofReal (Real.exp (-ε * |w.im|)) := by
  sorry

/-- `∫_S g d(Σ c_λ δ_λ) = Σ_{λ ∈ Λ ∩ S} c_λ g(λ)`.  (General; belongs to M03.) -/
theorem setLIntegral_diracSum (Λ : Set ℂ) (c : ℂ → ℝ≥0∞) {S : Set ℂ} (hS : MeasurableSet S)
    (g : ℂ → ℝ≥0∞) :
    ∫⁻ z in S, g z ∂(diracSum Λ c) = ∑' w : ↥(Λ ∩ S), c w * g w := by
  sorry

/-- Scaled form of M03 `isCarlesonLarge_diracSum`: weights `c(λ) ≤ B(1 + |Im λ|)` give the
constant `K B`, with `K` independent of `Λ' ⊆ Λ`, `B` and `c`.  (Belongs to M03.) -/
theorem exists_isCarlesonLarge_diracSum_le_mul {Λ : Set ℂ} (hsep : IsSeparated Λ)
    (hC : IsTwoSidedCarlesonSeq Λ) :
    ∃ K : ℝ≥0, ∀ Λ' ⊆ Λ, ∀ B : ℝ≥0, ∀ c : ℂ → ℝ≥0∞,
      (∀ w ∈ Λ', c w ≤ B * ENNReal.ofReal (1 + |w.im|)) →
        IsCarlesonLarge (diracSum Λ' c) (K * B) := by
  sorry

/-- The finite measure `ν = Σ_{λ ∈ s} |c_λ| δ_λ`. -/
def finMeasure (s : Finset ℂ) (c : ℂ → ℂ) : Measure ℂ :=
  diracSum (s : Set ℂ) fun w ↦ ENNReal.ofReal ‖c w‖

/-- The polar part `σ(λ) = c_λ/|c_λ|` for `λ ∈ s` (`0` elsewhere and where `c_λ = 0`), so that
`μ = σ ν = Σ_{λ ∈ s} c_λ δ_λ`. -/
def finPolar (s : Finset ℂ) (c : ℂ → ℂ) (z : ℂ) : ℂ :=
  ∑ w ∈ s, ({w} : Set ℂ).indicator (fun _ ↦ c w / (‖c w‖ : ℂ)) z

/-- (A theorem, not an instance, so that the `sorry` does not propagate through instance
resolution; use `haveI`.) -/
theorem isFiniteMeasure_finMeasure (s : Finset ℂ) (c : ℂ → ℂ) :
    IsFiniteMeasure (finMeasure s c) := by
  sorry

theorem finMeasure_compl (s : Finset ℂ) (c : ℂ → ℂ) : finMeasure s c (s : Set ℂ)ᶜ = 0 := by
  sorry

theorem measurable_finPolar (s : Finset ℂ) (c : ℂ → ℂ) : Measurable (finPolar s c) := by
  sorry

theorem norm_finPolar_le_one (s : Finset ℂ) (c : ℂ → ℂ) (z : ℂ) : ‖finPolar s c z‖ ≤ 1 := by
  sorry

theorem finPolar_mul_norm (s : Finset ℂ) (c : ℂ → ℂ) {w : ℂ} (hw : w ∈ s) :
    finPolar s c w * ‖c w‖ = c w := by
  sorry

/-! ## The interpolating function on a finite set -/

open scoped Classical in
/-- `f = H u` off `s` and `f = a` on `s` (the holomorphic extension of `H u` across the
removable singularities, p. 410). -/
def finInterp (H u : ℂ → ℂ) (s : Set ℂ) (a : ℂ → ℂ) (z : ℂ) : ℂ :=
  if z ∈ s then a z else H z * u z

/-- **`H u` is entire** (p. 410, "then `f = H_Λ u` is a holomorphic function such that
`f(λ_k) = a_k`").  Near `λ ∈ s`, `u − c_λ/(π(z − λ))` is weakly holomorphic (the weak equation and
`integral_holo_mul_dbar_div`), hence holomorphic (`weyl_dbar`), and
`H u = (c_λ/π) dslope H λ + H g` with value `c_λ H'(λ)/π = a(λ)` at `λ`. -/
theorem differentiable_finInterp {H u a c : ℂ → ℂ} {s : Finset ℂ} (hH : Differentiable ℂ H)
    (hHs : ∀ w ∈ s, H w = 0) (hc : ∀ w ∈ s, c w * deriv H w = Real.pi * a w)
    (hu : IsWeakDbarSolMeasure u (finMeasure s c) (finPolar s c))
    (hud : DifferentiableOn ℂ u (s : Set ℂ)ᶜ) :
    Differentiable ℂ (finInterp H u (s : Set ℂ) a) := by
  sorry

/-- **`|H(x)| ≤ L |x − λ|` near a zero** (`|Im λ| ≤ 1`, `x ∈ ℝ`), from the Cauchy estimate
`|H'| ≤ C e^{τ'} e^{τ'|Im|}` (M02 `MemBernstein.norm_deriv_le`) on the segment `[λ, x]`. -/
theorem norm_le_mul_norm_sub_of_eq_zero {τ' C : ℝ} {H : ℂ → ℂ} (hτ' : 0 ≤ τ')
    (hH : MemBernstein τ' H) (hC : ∀ x : ℝ, ‖H x‖ ≤ C) {w : ℂ} (hw : H w = 0)
    (hwim : |w.im| ≤ 1) (x : ℝ) :
    ‖H x‖ ≤ C * Real.exp (2 * τ') * ‖(x : ℂ) - w‖ := by
  sorry

/-- **Interpolation on finite subsets with uniform bounds** (p. 410).  Given `H` as in
`exists_HA` and a bound `M` for the data, there is `K` such that every datum `a` with
`|a(λ)| e^{−τ|Im λ|} ≤ M` on `Λ` is interpolated on every finite `s ⊆ Λ` by some `f ∈ 𝓑_τ` with
`|f| ≤ K` on `ℝ`. -/
theorem exists_finite_interp {τ ε C c : ℝ} (hτ : 0 < τ) (hε : 0 < ε) (hετ : ε < τ) (hc : 0 < c)
    {Λ : Set ℂ} (hsep : IsSeparated Λ) (hC : IsTwoSidedCarlesonSeq Λ)
    (hreal : ∀ w ∈ Λ, w.im ≠ 0) {H : ℂ → ℂ} (hHd : Differentiable ℂ H) (hH0 : ∀ w ∈ Λ, H w = 0)
    (hHle : ∀ z : ℂ, ‖H z‖ ≤ C * Real.exp ((τ - ε) * |z.im|))
    (hH' : ∀ w ∈ Λ, c * Real.exp ((τ - ε) * |w.im|) / (1 + |w.im|) ≤ ‖deriv H w‖) (M : ℝ) :
    ∃ K : ℝ, ∀ a : ℂ → ℂ, (∀ w ∈ Λ, ‖a w‖ * Real.exp (-τ * |w.im|) ≤ M) →
      ∀ s : Finset ℂ, (s : Set ℂ) ⊆ Λ →
        ∃ f : ℂ → ℂ, MemBernstein τ f ∧ (∀ w ∈ s, f w = a w) ∧ ∀ x : ℝ, ‖f x‖ ≤ K := by
  sorry

/-- **From finite to infinite interpolation** (p. 410, "by using a normal family argument"):
cluster points along `atTop : Filter (Finset Λ)` (M02 `MemBernstein.exists_clusterPt`). -/
theorem isInterpolating_of_finite {τ : ℝ} (hτ : 0 ≤ τ) {Λ : Set ℂ}
    (h : ∀ M : ℝ, ∃ K : ℝ, ∀ a : ℂ → ℂ, (∀ w ∈ Λ, ‖a w‖ * Real.exp (-τ * |w.im|) ≤ M) →
      ∀ s : Finset ℂ, (s : Set ℂ) ⊆ Λ →
        ∃ f : ℂ → ℂ, MemBernstein τ f ∧ (∀ w ∈ s, f w = a w) ∧ ∀ x : ℝ, ‖f x‖ ≤ K) :
    IsInterpolating τ Λ := by
  sorry

/-! ## Vertical shifts (p. 407) -/

/-- A countable `Λ` can be shifted vertically off the real axis. -/
theorem exists_im_add_ne_zero {Λ : Set ℂ} (hΛ : Λ.Countable) :
    ∃ b : ℝ, ∀ w ∈ (fun v ↦ v + (b : ℂ) * I) '' Λ, w.im ≠ 0 := by
  sorry

/-- `D⁺(Λ + ib) ≤ D⁺(Λ)` (`n⁺_A(r)(Λ + ib) ≤ n⁺_{A+|b|}(r)(Λ)`).  (Belongs to M03/M09.) -/
theorem upperDensity_image_add_le (b : ℝ) (Λ : Set ℂ) :
    upperDensity ((fun v ↦ v + (b : ℂ) * I) '' Λ) ≤ upperDensity Λ := by
  sorry

/-- If `Λ + ib` is interpolating, so is `Λ` (`f(z) = g(z + ib)`, M02 `MemBernstein.comp_sub`).
(Belongs to M09.) -/
theorem IsInterpolating.of_image_add {τ : ℝ} (hτ : 0 ≤ τ) {Λ : Set ℂ} (b : ℝ)
    (h : IsInterpolating τ ((fun v ↦ v + (b : ℂ) * I) '' Λ)) : IsInterpolating τ Λ := by
  sorry

/-! ## Theorem 1, sufficiency -/

/-- Sufficiency for `Λ ∩ ℝ = ∅` (`exists_HA`, `exists_finite_interp`, `isInterpolating_of_finite`). -/
theorem theorem1_sufficiency_of_im_ne_zero {τ : ℝ} (hτ : 0 < τ) {Λ : Set ℂ}
    (hsep : IsSeparated Λ) (hC : IsTwoSidedCarlesonSeq Λ)
    (hD : upperDensity Λ < ENNReal.ofReal (τ / Real.pi)) (hreal : ∀ w ∈ Λ, w.im ≠ 0) :
    IsInterpolating τ Λ := by
  sorry

/-- **Theorem 1, sufficiency** (§§3–4), with no external hypothesis. -/
theorem theorem1_sufficiency {τ : ℝ} (hτ : 0 < τ) (Λ : Set ℂ) (hsep : IsSeparated Λ)
    (hC : IsTwoSidedCarlesonSeq Λ) (hD : upperDensity Λ < ENNReal.ofReal (τ / Real.pi)) :
    IsInterpolating τ Λ := by
  sorry

end OCS
