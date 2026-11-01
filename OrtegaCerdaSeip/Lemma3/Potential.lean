import OrtegaCerdaSeip.Lemma3.Partition

/-!
# M07 (Lemma 3) — the potential `U` and the Cauchy-type integral `G`

See `blueprint/M07_Lemma3.md`, §1.5–§1.8.  Paper, pp. 405–407.

* `integrable_multU_integrand`: the integrand of `multU` is integrable for every `z`
  (log singularities at `t = 0` and `t = z`; `O(|z|²/t²)` at infinity);
* `multU_conj`: `U(z̄) = U(z)`;
* `hasSum_multU`: `U(z) − C = ∑_j ∫_{I_j} (…)`;
* the linear coefficients `c_j = 1/γ_j − ∫_{I_j} (1 − χ_{[−1,1]}) m/t`, `κ = ∑ c_j`
  (`multLinCoeff`, `multKappa`), and the constant `∑_j E_j(log|·|) = −∫ H/t²` (`multLogConst`);
* `multG z = ∫ H(t)/(z − t)² dt`: holomorphic off `ℝ`, `|G(z)| ≤ π/(2a|Im z|)`,
  `G(z̄) = conj G(z)`, and `∑_j E_j(log|· − z|) = −Re G(z)` (the paper's (4), summed, with the
  sign corrected).
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ComplexConjugate

noncomputable section

namespace OCS

/-- The integrand of `multU`: `[log|1 − z/t| + (1 − χ_{[−1,1]}(t)) Re(z/t)] m(t)`. -/
def multUIntegrand (m : ℝ → ℝ) (z : ℂ) (t : ℝ) : ℝ :=
  (Real.log ‖1 - z / t‖ + (1 - (Icc (-1 : ℝ) 1).indicator 1 t) * (z / t).re) * m t

theorem multU_eq (m : ℝ → ℝ) (C : ℝ) (z : ℂ) :
    multU m C z = (∫ t : ℝ, multUIntegrand m z t) + C := rfl

/-- The linear coefficient `c_j = γ_j⁻¹ − ∫_{I_j} (1 − χ_{[−1,1]}(t)) t⁻¹ m(t) dt`. -/
def multLinCoeff (m : ℝ → ℝ) (j : ℤ) : ℝ :=
  (multBary m j)⁻¹ -
    ∫ t in multPt m j..multPt m (j + 1), (1 - (Icc (-1 : ℝ) 1).indicator 1 t) * t⁻¹ * m t

/-- `κ = ∑_j c_j`. -/
def multKappa (m : ℝ → ℝ) : ℝ :=
  ∑' j : ℤ, multLinCoeff m j

/-- `∑_j E_j(log|·|) = ∑_j (log|γ_j| − ∫_{I_j} log|t| m(t) dt)`; it equals `−c₀ = −∫ H/t²`. -/
def multLogConst (m : ℝ → ℝ) : ℝ :=
  ∑' j : ℤ, multErr m (fun t ↦ Real.log |t|) j

/-- `G(z) = ∫_ℝ H(t)/(z − t)² dt`. -/
def multG (m : ℝ → ℝ) (z : ℂ) : ℂ :=
  ∫ t : ℝ, (multPeanoH m t : ℂ) / (z - t) ^ 2

/-! ## The potential `U` -/

theorem integrable_multUIntegrand {m : ℝ → ℝ} {a b : ℝ} (hw : IsMultWeight m a b) (z : ℂ) :
    Integrable (multUIntegrand m z) := by
  sorry

/-- `U(z̄) = U(z)` (no hypothesis: the integrands agree pointwise). -/
theorem multU_conj (m : ℝ → ℝ) (C : ℝ) (z : ℂ) : multU m C (conj z) = multU m C z := by
  sorry

/-- `U(z) − C = ∑_j ∫_{I_j} (…)`. -/
theorem hasSum_multU {m : ℝ → ℝ} {a b : ℝ} (hw : IsMultWeight m a b) (C : ℝ) (z : ℂ) :
    HasSum (fun j : ℤ ↦ ∫ t in multPt m j..multPt m (j + 1), multUIntegrand m z t)
      (multU m C z - C) := by
  sorry

/-- `∑ |c_j| < ∞` (`c_j = −∫_{I_j} (t − γ_j)² m/(γ_j² t) = O(|j|⁻³)` once `I_j ∩ [−1,1] = ∅`). -/
theorem summable_multLinCoeff {m : ℝ → ℝ} {a b : ℝ} (hw : IsMultWeight m a b) :
    Summable fun j : ℤ ↦ |multLinCoeff m j| := by
  sorry

/-- `∑ |E_j(log|·|)| < ∞` (Peano bound for `|j| ≥ 2`). -/
theorem summable_multErr_log {m : ℝ → ℝ} {a b : ℝ} (hw : IsMultWeight m a b) :
    Summable fun j : ℤ ↦ |multErr m (fun t ↦ Real.log |t|) j| := by
  sorry

/-- For every `z`, `∑_j |E_j(log|· − z|)| < ∞`. -/
theorem summable_multErr_logDist {m : ℝ → ℝ} {a b : ℝ} (hw : IsMultWeight m a b) (z : ℂ) :
    Summable fun j : ℤ ↦ |multErr m (fun t ↦ Real.log ‖(t : ℂ) - z‖) j| := by
  sorry

/-- The decomposition of the summand of `hasSum_multU`: for every `j` and `z ∉ Γ`,
`log|1 − z/γ_j| + Re z/γ_j − ∫_{I_j}(…) = E_j(log|· − z|) − E_j(log|·|) + c_j Re z`. -/
theorem multErr_decomp {m : ℝ → ℝ} {a b : ℝ} (hw : IsMultWeight m a b) (j : ℤ) (z : ℂ)
    (hz : z ≠ multBary m j) :
    Real.log ‖1 - z / multBary m j‖ + z.re / multBary m j -
        ∫ t in multPt m j..multPt m (j + 1), multUIntegrand m z t =
      multErr m (fun t ↦ Real.log ‖(t : ℂ) - z‖) j - multErr m (fun t ↦ Real.log |t|) j +
        multLinCoeff m j * z.re := by
  sorry

/-! ## The function `G` -/

theorem differentiableOn_multG {m : ℝ → ℝ} {a b : ℝ} (hw : IsMultWeight m a b) :
    DifferentiableOn ℂ (multG m) {z | z.im ≠ 0} := by
  sorry

/-- `|G(z)| ≤ ‖H‖_∞ ∫ dt/|z − t|² ≤ π/(2a|Im z|)`. -/
theorem norm_multG_le {m : ℝ → ℝ} {a b : ℝ} (hw : IsMultWeight m a b) {z : ℂ} (hz : z.im ≠ 0) :
    ‖multG m z‖ ≤ Real.pi / (2 * a) / |z.im| := by
  sorry

/-- `G(z̄) = conj G(z)` (no hypothesis: `H` is real and `integral_conj`). -/
theorem multG_conj (m : ℝ → ℝ) (z : ℂ) : multG m (conj z) = conj (multG m z) := by
  sorry

/-- **The paper's (4), summed** (sign corrected): for `z ∉ ℝ`,
`∑_j E_j(log|· − z|) = −Re ∫ H(t)/(z − t)² dt`. -/
theorem hasSum_multErr_logDist {m : ℝ → ℝ} {a b : ℝ} (hw : IsMultWeight m a b) {z : ℂ}
    (hz : z.im ≠ 0) :
    HasSum (fun j : ℤ ↦ multErr m (fun t ↦ Real.log ‖(t : ℂ) - z‖) j) (-(multG m z).re) := by
  sorry

/-- The constant: `∑_j E_j(log|·|) = −∫ H(t)/t² dt` (documentation of README §4; not needed for
`lemma3`). -/
theorem multLogConst_eq {m : ℝ → ℝ} {a b : ℝ} (hw : IsMultWeight m a b) :
    multLogConst m = -∫ t : ℝ, multPeanoH m t / t ^ 2 := by
  sorry

end OCS
