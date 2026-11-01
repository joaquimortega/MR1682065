import OrtegaCerdaSeip.Products.Canonical
import OrtegaCerdaSeip.Lemma3.Potential

/-!
# M07 (Lemma 3) — the multiplier `F` and the proof of Lemma 3

See `blueprint/M07_Lemma3.md`, §1.9–§1.13.  Paper, pp. 405–407.

`F(z) = e^{−κz + C + ∑_j E_j(log|·|)} ∏_j (1 − z/γ_j) e^{z/γ_j}` (`multF`).  The exponential
factor realises the paper's choice `log|F| = U + ∑_j ∫_{I_j} log|1 − z/t| dμ(t)` (the linear
term `−κz`) *and* removes the constant `c₀ = ∫ H/t²` (README §4): with this normalisation
`log|F(z)| − U(z) = ∑_j E_j(log|· − z|)` for `z ∉ Γ` (`log_norm_multF_sub_multU`), which is
`−Re G(z)` off `ℝ` and `log dist(z, Γ) + O(1)` for `|Im z| ≤ 1`.

`L = −κz + β + ∑_j (Log(1 − z/γ_j) + z/γ_j)` (`multL`) is a holomorphic logarithm of `F` on
`ℂ ∖ ℝ`, and `V = Im(L + G)` (`multV`, `0` on `ℝ`) is the harmonic conjugate of `U` with
`V(z̄) = −V(z)`; then `L − U − iV = −G` and (3) follows from `|G| ≤ π/(2a|Im z|)`.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ComplexConjugate

noncomputable section

namespace OCS

/-- The zero set `Γ` as a subset of `ℂ`. -/
def multGammaC (m : ℝ → ℝ) : Set ℂ :=
  (fun t : ℝ ↦ (t : ℂ)) '' multGamma m

/-- The additive constant `β = C + ∑_j E_j(log|·|)` (`= C − ∫ H/t²`). -/
def multBeta (m : ℝ → ℝ) (C : ℝ) : ℝ :=
  C + multLogConst m

/-- The multiplier `F(z) = e^{−κz + β} ∏_{γ ∈ Γ} (1 − z/γ) e^{z/γ}`. -/
def multF (m : ℝ → ℝ) (C : ℝ) (z : ℂ) : ℂ :=
  Complex.exp (-(multKappa m : ℂ) * z + multBeta m C) *
    canonicalProd (multGammaC m) (fun w ↦ w⁻¹) z

/-- The logarithm `L(z) = −κz + β + ∑_{γ ∈ Γ} (Log(1 − z/γ) + z/γ)` of `F` on `ℂ ∖ ℝ`. -/
def multL (m : ℝ → ℝ) (C : ℝ) (z : ℂ) : ℂ :=
  -(multKappa m : ℂ) * z + multBeta m C + canonicalLog (multGammaC m) (fun w ↦ w⁻¹) z

/-- The harmonic conjugate `V = Im(L + G)` off `ℝ`, `V = 0` on `ℝ`. -/
def multV (m : ℝ → ℝ) (C : ℝ) (z : ℂ) : ℝ :=
  if z.im = 0 then 0 else (multL m C z + multG m z).im

/-! ## `F` is an entire function with zero set `Γ` -/

theorem isGenusOneData_multGammaC {m : ℝ → ℝ} {a b : ℝ} (hw : IsMultWeight m a b) :
    IsGenusOneData (multGammaC m) (fun w ↦ w⁻¹) := by
  sorry

theorem differentiable_multF {m : ℝ → ℝ} {a b : ℝ} (hw : IsMultWeight m a b) (C : ℝ) :
    Differentiable ℂ (multF m C) := by
  sorry

theorem multF_eq_zero_iff {m : ℝ → ℝ} {a b : ℝ} (hw : IsMultWeight m a b) (C : ℝ) (z : ℂ) :
    multF m C z = 0 ↔ ∃ γ ∈ multGamma m, z = γ := by
  sorry

theorem multF_conj {m : ℝ → ℝ} {a b : ℝ} (hw : IsMultWeight m a b) (C : ℝ) (z : ℂ) :
    multF m C (conj z) = conj (multF m C z) := by
  sorry

/-! ## The main identity -/

/-- **Main identity.**  For `z ∉ Γ`: `log|F(z)| − U(z) = ∑_j E_j(log|· − z|)`. -/
theorem log_norm_multF_sub_multU {m : ℝ → ℝ} {a b : ℝ} (hw : IsMultWeight m a b) (C : ℝ)
    {z : ℂ} (hz : z ∉ multGammaC m) :
    Real.log ‖multF m C z‖ - multU m C z =
      ∑' j : ℤ, multErr m (fun t ↦ Real.log ‖(t : ℂ) - z‖) j := by
  sorry

/-- Off `ℝ`: `log|F(z)| − U(z) = −Re G(z)`. -/
theorem log_norm_multF_sub_multU_eq_multG {m : ℝ → ℝ} {a b : ℝ} (hw : IsMultWeight m a b)
    (C : ℝ) {z : ℂ} (hz : z.im ≠ 0) :
    Real.log ‖multF m C z‖ - multU m C z = -(multG m z).re := by
  sorry

/-! ## Estimate (2) -/

/-- Near the real axis: `|∑_j E_j(log|· − z|) − log dist(z, Γ)| ≤ K` (`K = K(a, b)`). -/
theorem exists_abs_sum_multErr_sub_log_infDist_le {m : ℝ → ℝ} {a b : ℝ}
    (hw : IsMultWeight m a b) :
    ∃ K : ℝ, ∀ z : ℂ, |z.im| ≤ 1 → z ∉ multGammaC m →
      |(∑' j : ℤ, multErr m (fun t ↦ Real.log ‖(t : ℂ) - z‖) j) -
          Real.log (infDist z (multGammaC m))| ≤ K := by
  sorry

/-- **Estimate (2)**: `|F(z)| e^{−U(z)} ≃ dist(z, Γ)` for `|Im z| ≤ 1`. -/
theorem multF_estimate_two {m : ℝ → ℝ} {a b : ℝ} (hw : IsMultWeight m a b) (C : ℝ) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ z : ℂ, |z.im| ≤ 1 →
      c₁ * infDist z (multGammaC m) ≤ ‖multF m C z‖ * Real.exp (-multU m C z) ∧
      ‖multF m C z‖ * Real.exp (-multU m C z) ≤ c₂ * infDist z (multGammaC m) := by
  sorry

/-! ## The logarithm `L`, the conjugate `V`, estimate (3) -/

theorem differentiableOn_multL {m : ℝ → ℝ} {a b : ℝ} (hw : IsMultWeight m a b) (C : ℝ) :
    DifferentiableOn ℂ (multL m C) {z | z.im ≠ 0} := by
  sorry

theorem exp_multL {m : ℝ → ℝ} {a b : ℝ} (hw : IsMultWeight m a b) (C : ℝ) {z : ℂ}
    (hz : z.im ≠ 0) : Complex.exp (multL m C z) = multF m C z := by
  sorry

theorem multL_conj {m : ℝ → ℝ} {a b : ℝ} (hw : IsMultWeight m a b) (C : ℝ) {z : ℂ}
    (hz : z.im ≠ 0) : multL m C (conj z) = conj (multL m C z) := by
  sorry

/-- `U + iV = L + G` off `ℝ`. -/
theorem multU_add_I_mul_multV {m : ℝ → ℝ} {a b : ℝ} (hw : IsMultWeight m a b) (C : ℝ) {z : ℂ}
    (hz : z.im ≠ 0) :
    (multU m C z : ℂ) + Complex.I * multV m C z = multL m C z + multG m z := by
  sorry

theorem multV_conj {m : ℝ → ℝ} {a b : ℝ} (hw : IsMultWeight m a b) (C : ℝ) (z : ℂ) :
    multV m C (conj z) = -multV m C z := by
  sorry

theorem differentiableOn_multU_add_I_mul_multV {m : ℝ → ℝ} {a b : ℝ} (hw : IsMultWeight m a b)
    (C : ℝ) :
    DifferentiableOn ℂ (fun z ↦ (multU m C z : ℂ) + Complex.I * multV m C z) {z | z.im ≠ 0} := by
  sorry

/-- **Estimate (3)**, with the sharper constant `π/(2a)`: `L − U − iV = −G`. -/
theorem multF_estimate_three {m : ℝ → ℝ} {a b : ℝ} (hw : IsMultWeight m a b) (C : ℝ) {z : ℂ}
    (hz : z.im ≠ 0) :
    ‖multL m C z - multU m C z - Complex.I * multV m C z‖ ≤ Real.pi / (2 * a) / |z.im| := by
  sorry

/-! ## Lemma 3 -/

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

end OCS
