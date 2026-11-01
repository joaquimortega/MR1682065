import OrtegaCerdaSeip.Bernstein.Estimate

/-!
# M08 (Sampling) — Lemma 5: a sampling sequence contains a separated sampling subsequence

See `blueprint/M08_Sampling.md`, §1.1–§1.3.

Paper, p. 413.  Let `C` be a sampling constant of `Λ` for `𝓑_τ`, and
`σ(z, w) = |z − w|/(1 + |z − w̄|)`.  Take a maximal subset `Λ' ⊆ Λ` whose points are at mutual
`σ`-distance `≥ η` (Zorn; only the symmetry `sigmaDist_comm` and `σ(w, w) = 0` are needed).  Every
point of `Λ` is then within `σ`-distance `< η` of `Λ'`, and `Λ'` is `IsSeparated` by definition.
By the Bernstein-type inequality in `σ`-form (M02, `MemBernstein.abs_sub_le_sigmaDist`),
`sup_Λ |f| e^{-τ|Im|} ≤ sup_{Λ'} |f| e^{-τ|Im|} + 8 e^{2τ} η ‖f‖`, and
`‖f‖ = sup_ℂ |f| e^{-τ|Im z|}` (M02, `MemBernstein.iSup_eq`).  So for `8 C e^{2τ} η ≤ 1/2` the set
`Λ'` is sampling with constant `2C`.  `lemma5` takes `η = 1/(16 (C + 1) e^{2τ})`.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ComplexConjugate

noncomputable section

namespace OCS

/-- `Λ` is a sampling sequence for `𝓑_τ` with constant `C` (the body of `IsSampling`). -/
def IsSamplingConst (τ : ℝ) (Λ : Set ℂ) (C : ℝ≥0) : Prop :=
  ∀ f : ℂ → ℂ, MemBernstein τ f →
    (⨆ z : ℂ, ENNReal.ofReal (‖f z‖ * Real.exp (-τ * |z.im|))) ≤
      C * ⨆ w ∈ Λ, ENNReal.ofReal (‖f w‖ * Real.exp (-τ * |w.im|))

theorem isSampling_iff_exists_isSamplingConst {τ : ℝ} {Λ : Set ℂ} :
    IsSampling τ Λ ↔ ∃ C, IsSamplingConst τ Λ C :=
  Iff.rfl

/-- Real-valued form of the sampling inequality. -/
theorem IsSamplingConst.norm_mul_exp_le {τ : ℝ} {Λ : Set ℂ} {C : ℝ≥0}
    (h : IsSamplingConst τ Λ C) {f : ℂ → ℂ} (hf : MemBernstein τ f) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ w ∈ Λ, ‖f w‖ * Real.exp (-τ * |w.im|) ≤ B) (z : ℂ) :
    ‖f z‖ * Real.exp (-τ * |z.im|) ≤ C * B := by
  sorry

/-- `σ` is symmetric: `|z − w̄| = |w − z̄|`. -/
theorem sigmaDist_comm (z w : ℂ) : sigmaDist z w = sigmaDist w z := by
  sorry

/-- A maximal `η`-separated subset for `σ` (Zorn): its points are `σ`-separated by `η`, and every
point of `Λ` is within `σ`-distance `η` of it. -/
theorem exists_maximal_separated_subset (Λ : Set ℂ) {η : ℝ} (hη : 0 < η) :
    ∃ Λ' ⊆ Λ, (∀ a ∈ Λ', ∀ b ∈ Λ', a ≠ b → η ≤ sigmaDist a b) ∧
      ∀ w ∈ Λ, ∃ w' ∈ Λ', sigmaDist w w' < η := by
  sorry

/-- If every point of a sampling set `Λ` is `σ`-close (within `η`) to `Λ'` and
`8 C e^{2τ} η ≤ 1/2`, then `Λ'` is sampling with constant `2C` (uses
`MemBernstein.abs_sub_le_sigmaDist`). -/
theorem IsSamplingConst.of_forall_exists_near {τ η : ℝ} (hτ : 0 ≤ τ) {C : ℝ≥0} {Λ Λ' : Set ℂ}
    (h : IsSamplingConst τ Λ C) (hη : 0 ≤ η) (hCη : (C : ℝ) * (8 * Real.exp (2 * τ)) * η ≤ 1 / 2)
    (hnear : ∀ w ∈ Λ, ∃ w' ∈ Λ', sigmaDist w w' < η) : IsSamplingConst τ Λ' (2 * C) := by
  sorry

/-- **Lemma 5** (p. 413). A sampling sequence contains a separated sampling subsequence. -/
theorem lemma5 {τ : ℝ} (hτ : 0 < τ) (Λ : Set ℂ) (h : IsSampling τ Λ) :
    ∃ Λ' ⊆ Λ, IsSeparated Λ' ∧ IsSampling τ Λ' := by
  sorry

end OCS
