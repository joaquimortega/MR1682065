import OrtegaCerdaSeip.Bernstein.PhragmenLindelof

/-!
# M02 (Bernstein) — The Bernstein-type estimate of Lemma 5 (p. 413)

See `blueprint/M02_Bernstein.md`, §1.6.

For `f ∈ 𝓑_τ` with `|f| ≤ M` on `ℝ`, the weighted modulus `h(z) = |f(z)| e^{-τ|Im z|}` is
Lipschitz with constant `e^{2τ} M`:

`|h(z) - h(w)| ≤ e^{2τ} M |z - w|`,   hence   `|h(z) - h(w)| ≤ 2 e^{2τ} M σ(z, w)`.

The paper (p. 413) states the second form "for `σ(z, w) < 1`", which is every pair (`σ < 1`
always).  Proof: on `{Im ≥ 0}`, `h = |g|` with `g = f e^{iτz}`, which is bounded by `e^{2τ} M` on
`{Im ≥ -1}` (Phragmén–Lindelöf), so the Cauchy estimate on circles of radius `1` gives
`|g'| ≤ e^{2τ} M` on `{Im ≥ 0}`; the mean value inequality on that convex set and
`||g(z)| - |g(w)|| ≤ |g(z) - g(w)|` give the Lipschitz bound there.  The lower half-plane follows by
reflection `z ↦ -z`, and a segment crossing `ℝ` is split at its real point.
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
`σ(z, w) = |z − w|/(1 + |z − w̄|)`.  Proof: for `z, w` in the closed upper half-plane apply the
Schwarz–Pick lemma to `g = f e^{iτz}`, bounded by `e^{2τ} M` on `{Im > −1}`, whose pseudo-hyperbolic
distance satisfies `ρ_{−1}(z, w) = |z − w|/|z − w̄ + 2i| ≤ √2 σ(z, w)`; for `z, w` in opposite
half-planes split at the point where the segment `[z, w]` meets `ℝ`.  This gives the constant
`4√2 e^{2τ} ≤ 8 e^{2τ}`. -/
theorem MemBernstein.abs_sub_le_sigmaDist (hf : MemBernstein τ f) (hτ : 0 ≤ τ) {M : ℝ}
    (hM : ∀ x : ℝ, ‖f x‖ ≤ M) (z w : ℂ) :
    |‖f z‖ * Real.exp (-τ * |z.im|) - ‖f w‖ * Real.exp (-τ * |w.im|)| ≤
      8 * Real.exp (2 * τ) * M * sigmaDist z w := by
  sorry

end OCS
