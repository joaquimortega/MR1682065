# M01 — Foundations (copied)

**Lean files:** `OrtegaCerdaSeip/Foundations/{Basic,Wirtinger,Polar,Pompeiu,LocalEstimates,Weyl}.lean`.

**Status:** compiled, sorry-free (copied proofs).

**Provenance.** `Wirtinger`, `Polar`, `Pompeiu`, `LocalEstimates` and `Weyl` are verbatim copies of `OrtegaCerdaMultipliers/Foundations/*.lean` from `../MR1949832` (github.com/joaquimortega/MR1949832, commit `4aa833e`). The only changes are the namespace `OC` → `OCS` and the imports; each file records this in its module docstring. MR1949832 copied them from `../MR1340337` (commit `22104d9`). `Basic.lean` holds the two non-statement-level definitions they use, identical to MR1949832's:
- `lap φ = ¼ Δφ = ∂²φ/∂z∂z̄`;
- `IsWeakDbarSol Ω u g`.

This project does **not** depend on MR1949832 (MR1949832 will vendor this library to discharge `OC.TheoremOCS`), hence the copy.

**Depends on:** M00 (`dbar`); Mathlib.

## Contents (main declarations)

**`Wirtinger.lean`** — `∂ = dz`, `∂̄ = dbar` calculus:
- `differentiableAt_iff_dbar_eq_zero`, `dbar_eq_zero_of_differentiableAt`;
- `dbar_add/sub/mul/const_mul/neg/conj/cexp`, `dbar_comp_sub`;
- `continuousOn_dbar`, `contDiff_dbar`, `hasCompactSupport_dbar`;
- integration by parts `integral_mul_dbar` (`∫ u ∂̄α = −∫ (∂̄u) α`, for `u ∈ C¹(Ω)` and `α ∈ C¹_c(Ω)`), `integral_dbar_eq_zero`, `integral_mul_dz`;
- Laplacian identities `dz_dbar_eq_laplacian`, `lap_log_normSq`, `lap_comp_normSq`;
- `isWeakDbarSol_of_contDiffOn`.

**`Polar.lean`** — polar coordinates:
- `integral_eq_integral_circleAverage`, `lintegral_ball_comp_norm_sub`;
- `lintegral_inv_norm_sub_ball` (`∫_{B(a,R)} |z−a|⁻¹ = 2πR`), `integrableOn_inv_sub_ball`, `locallyIntegrable_inv_sub`;
- `volume_ball_complex`, `lintegral_inv_normSq_sub_ball_eq_top`.

**`Pompeiu.lean`** — Cauchy transform `cauchyTransform f w = (1/π)∫ f(z)/(w − z) dz`:
- `pompeiu` (`α ∈ C¹_c ⇒ cauchyTransform (dbar α) = α`);
- `isWeakDbarSol_cauchyTransform` (`f` continuous with compact support);
- `dbar_cauchyTransform` (`β ∈ C^∞_c`);
- `differentiableOn_cauchyTransform` (off the support);
- `norm_cauchyTransform_le`;
- `integrable_div_sub`, `integral_mul_cauchyTransform_comm` (Fubini for the Cauchy kernel).

**`LocalEstimates.lean`** — `norm_sq_le_lintegral_ball` (mean value: `πr²|g(a)|² ≤ ∫_{B(a,r)} |g|²` for holomorphic `g`) and `norm_deriv_sq_le`.

**`Weyl.lean`** — Weyl's lemma for `∂̄`:
- `weyl_dbar`, `IsWeakDbarSol.exists_holomorphic` (weakly holomorphic ⇒ a.e. equal to a holomorphic function);
- `differentiableOn_of_isWeakDbarSol_zero` (continuous and weakly holomorphic ⇒ holomorphic);
- `IsWeakDbarSol.sub/mono/congr`;
- `removable_of_lintegral_div_normSq`.

Key statements (verbatim):

```lean
theorem pompeiu {α : ℂ → ℂ} (hα : ContDiff ℝ 1 α) (hc : HasCompactSupport α) (w : ℂ) :
    cauchyTransform (dbar α) w = α w
theorem integral_mul_dbar {Ω : Set ℂ} (hΩ : IsOpen Ω) {u α : ℂ → ℂ} (hu : ContDiffOn ℝ 1 u Ω)
    (hα : ContDiff ℝ 1 α) (hc : HasCompactSupport α) (hs : tsupport α ⊆ Ω) :
    ∫ z, u z * dbar α z = -∫ z, dbar u z * α z
theorem weyl_dbar {Ω : Set ℂ} (hΩ : IsOpen Ω) {u : ℂ → ℂ} (hu : LocallyIntegrableOn u Ω)
    (h : ∀ α : ℂ → ℂ, ContDiff ℝ (⊤ : ℕ∞) α → HasCompactSupport α → tsupport α ⊆ Ω →
      ∫ z, u z * dbar α z = 0) :
    ∃ H : ℂ → ℂ, DifferentiableOn ℂ H Ω ∧ ∀ᵐ z ∂(volume.restrict Ω), u z = H z
theorem differentiableOn_of_isWeakDbarSol_zero {Ω : Set ℂ} (hΩ : IsOpen Ω) {u : ℂ → ℂ}
    (hc : ContinuousOn u Ω) (h : IsWeakDbarSol Ω u 0) : DifferentiableOn ℂ u Ω
theorem differentiableAt_iff_dbar_eq_zero {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z) :
    DifferentiableAt ℂ f z ↔ dbar f z = 0
theorem lintegral_inv_norm_sub_ball (a : ℂ) {R : ℝ} (hR : 0 ≤ R) :
    ∫⁻ z in Metric.ball a R, ENNReal.ofReal ‖z - a‖⁻¹ = ENNReal.ofReal (2 * Real.pi * R)
theorem norm_sq_le_lintegral_ball {g : ℂ → ℂ} {a : ℂ} {r : ℝ} (hr : 0 < r)
    (hg : DifferentiableOn ℂ g (Metric.ball a r)) :
    ENNReal.ofReal (Real.pi * r ^ 2 * ‖g a‖ ^ 2) ≤ ∫⁻ z in Metric.ball a r, ENNReal.ofReal (‖g z‖ ^ 2)
```

Other modules may add further files to `Foundations/` (e.g. a general Fubini lemma for kernels against finite measures) if they are reused. New files carry no provenance line.

**Added by M04/M05:** `Foundations/HoloKernel.lean` — `weak_contDiff_holo_mul`, `weak_dbar_holo_mul`, `integral_holo_mul_dbar_div` (`∫ H(z) ∂̄α(z)/(π(z − ζ)) dm = −H(ζ)α(ζ)` for `H` holomorphic on an open `Ω ∋ ζ`, `tsupport α ⊆ Ω`). Unlike other new files, it is a copy (with proofs) of `OrtegaCerdaMultipliers/ModelKernels.lean` §4 of MR1949832 (commit `a9c02a4`) and carries a provenance line. Used for the kernel of Lemma 4 (M05) and Jones' kernel (M04).
