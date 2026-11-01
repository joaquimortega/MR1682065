import OrtegaCerdaSeip.Bernstein.PhragmenLindelof

/-!
# M02 (Bernstein) — The Bernstein-type estimate of Lemma 5 (p. 413)

See `blueprint/M02_Bernstein.md`, §1.5.

For `f ∈ 𝓑_τ` with `|f| ≤ M` on `ℝ`, put `h(z) = |f(z)| e^{-τ|Im z|}` and `g = f e^{iτz}`.  On
`{Im ≥ 0}` we have `h = |g|`, and `|g| ≤ e^{2τ} M` on `{Im ≥ -1}` (Phragmén–Lindelöf).  Two forms:

* **Lipschitz form** (`abs_sub_le`): `|h(z) - h(w)| ≤ e^{2τ} M |z - w|`.  The Cauchy estimate on
  circles of radius `1` gives `|g'| ≤ e^{2τ} M` on `{Im ≥ 0}`.  The mean value inequality on that
  convex set and `||g(z)| - |g(w)|| ≤ |g(z) - g(w)|` give the bound there.  The lower half-plane
  follows by the reflection `z ↦ -z`, and a segment crossing `ℝ` is split at its real point.
* **`σ`-form** (`abs_sub_le_sigmaDist`, as printed on p. 413):
  `|h(z) - h(w)| ≤ 8 e^{2τ} M σ(z, w)` with `σ(z, w) = |z - w|/(1 + |z - w̄|)`.  This does *not*
  follow from the Lipschitz form far from `ℝ` (for `z = iy`, `w = iy + 1`, `σ → 0`); it needs the
  sharper Cauchy estimate `|g'(ζ)| ≤ e^{2τ} M/(1 + Im ζ)` (radius `1 + Im ζ`).  See the docstring of
  `abs_sub_le_sigmaDist`.

The paper states the `σ`-form "for `σ(z, w) < 1`".  That restriction is unnecessary, and it is not
vacuous: `σ` can exceed `1` across `ℝ` (`σ(i, -i) = 2`).  For `σ ≥ 1` the inequality is trivial.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ComplexConjugate

noncomputable section

namespace OCS

variable {f : ℂ → ℂ} {τ : ℝ}

/-- Cauchy estimate for `g = f e^{iτz}` on the closed upper half-plane. -/
theorem MemBernstein.norm_deriv_mul_cexp_le (hf : MemBernstein τ f) (hτ : 0 ≤ τ) {M : ℝ}
    (hM : ∀ x : ℝ, ‖f x‖ ≤ M) {z : ℂ} (hz : 0 ≤ z.im) :
    ‖deriv (fun w ↦ f w * Complex.exp (I * τ * w)) z‖ ≤ Real.exp (2 * τ) * M := by
  sorry

/-- The Lipschitz bound on the closed upper half-plane. -/
theorem MemBernstein.abs_sub_le_of_im_nonneg (hf : MemBernstein τ f) (hτ : 0 ≤ τ) {M : ℝ}
    (hM : ∀ x : ℝ, ‖f x‖ ≤ M) {z w : ℂ} (hz : 0 ≤ z.im) (hw : 0 ≤ w.im) :
    |‖f z‖ * Real.exp (-τ * |z.im|) - ‖f w‖ * Real.exp (-τ * |w.im|)| ≤
      Real.exp (2 * τ) * M * ‖z - w‖ := by
  sorry

/-- **Bernstein-type inequality** (p. 413), Lipschitz form: `h = |f| e^{-τ|Im z|}` is
`e^{2τ} M`-Lipschitz on `ℂ`. -/
theorem MemBernstein.abs_sub_le (hf : MemBernstein τ f) (hτ : 0 ≤ τ) {M : ℝ}
    (hM : ∀ x : ℝ, ‖f x‖ ≤ M) (z w : ℂ) :
    |‖f z‖ * Real.exp (-τ * |z.im|) - ‖f w‖ * Real.exp (-τ * |w.im|)| ≤
      Real.exp (2 * τ) * M * ‖z - w‖ := by
  sorry

/-- **Bernstein-type inequality** (p. 413), as printed:
`||f(z)| e^{-τ|Im z|} - |f(w)| e^{-τ|Im w|}| ≲ σ(z, w) ‖f‖`, for all `z, w`, with
`σ(z, w) = |z − w|/(1 + |z − w̄|)`.  Proof (blueprint M02, Lemma 1.5.4; constant `3 e^{2τ}`), with
`g = f e^{iτz}`, `B = e^{2τ} M`, `t = |z − w|`:
* *Same closed upper half-plane*, `m = min(Im z, Im w) ≥ 0`.  The disc of radius `1 + Im ζ` about
  `ζ` lies in `{Im ≥ −1}`, where `|g| ≤ B`, so the Cauchy estimate gives `|g'(ζ)| ≤ B/(1 + m)` on
  the convex set `{Im ≥ m}`.  The mean value inequality gives `|Δh| ≤ |Δg| ≤ B t/(1 + m)`, and
  `|z − w̄| ≤ t + 2m`.  If `t ≤ 1 + m`, then `1 + |z − w̄| ≤ 3(1 + m)`, so `|Δh| ≤ 3Bσ`.  If
  `t > 1 + m`, then `σ > 1/3`, and the trivial `|Δh| ≤ M` gives `|Δh| ≤ 3Mσ`.
* *Same closed lower half-plane*: apply this to `f(−·)`; `z ↦ −z` preserves `σ`.
* *Opposite half-planes*: `|z − w̄| ≤ |z − w|`, so `σ ≥ t/(1 + t) ≥ min(1, t)/2`.  `abs_sub_le`
  and `|Δh| ≤ M` give `|Δh| ≤ B min(1, t) ≤ 2Bσ`.
(Schwarz–Pick on `{Im > −1}` gives `4√2 e^{2τ}` instead, but needs a half-plane Schwarz–Pick lemma,
which Mathlib lacks.) -/
theorem MemBernstein.abs_sub_le_sigmaDist (hf : MemBernstein τ f) (hτ : 0 ≤ τ) {M : ℝ}
    (hM : ∀ x : ℝ, ‖f x‖ ≤ M) (z w : ℂ) :
    |‖f z‖ * Real.exp (-τ * |z.im|) - ‖f w‖ * Real.exp (-τ * |w.im|)| ≤
      8 * Real.exp (2 * τ) * M * sigmaDist z w := by
  sorry

end OCS
