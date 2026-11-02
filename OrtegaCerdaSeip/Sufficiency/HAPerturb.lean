import OrtegaCerdaSeip.Sufficiency.HAAux

/-!
# M13 (Sufficiency) — the perturbed zeros: near/far bookkeeping

See `blueprint/M13_HA.md`, Lemma 1.9.  For `γ_j = multBary m j` and `γ̃_j = γ_j + iδ(γ_j)`
(`|δ| ≤ ½`), and `z` off both sets,
`Σ_j (log|z − γ̃_j| − log|z − γ_j|) = log min(1, dist(z, Γ̃)) − log min(1, dist(z, Γ)) + O(1)`
uniformly in `z` (`exists_abs_tsum_log_norm_sub_le`).

* *Far terms* (`|j − k| > M`, `k = multIdx m (Re z)`, or `|Im z| ≥ 3`):
  `|log|z − γ̃| − log|z − γ|| ≤ (¼ + |y|)/|z − γ|²`, and `|Re z − γ_j| ≥ (g/2)|j − k|`
  (`g = a/b²`), so their sum is bounded (`arctan` bound).
* *Near terms* (`|j − k| ≤ M`, `|Im z| < 3`): at most one `γ_j` (resp. `γ̃_j`) is closer than
  `g/2` to `z`, and all are within a bounded distance, so
  `Σ_{near} log|z − γ_j| = log min(1, dist(z, Γ)) + O(1)`, and the same for `Γ̃`.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ComplexConjugate

noncomputable section

namespace OCS

/-- **The perturbation changes `log|F|` by the expected amount** (blueprint Lemma 1.9, the
geometric part). -/
theorem exists_abs_tsum_log_norm_sub_le {m : ℝ → ℝ} {a b : ℝ} (hw : IsMultWeight m a b)
    {δ : ℝ → ℝ} (hδ : ∀ t, |δ t| ≤ 1 / 2) :
    ∃ K : ℝ, ∀ z : ℂ,
      (∀ j : ℤ, z ≠ (multBary m j : ℂ)) →
      (∀ j : ℤ, z ≠ (multBary m j : ℂ) + (δ (multBary m j) : ℂ) * I) →
      Summable (fun j : ℤ ↦ Real.log ‖z - ((multBary m j : ℂ) + (δ (multBary m j) : ℂ) * I)‖ -
          Real.log ‖z - (multBary m j : ℂ)‖) ∧
      |(∑' j : ℤ, (Real.log ‖z - ((multBary m j : ℂ) + (δ (multBary m j) : ℂ) * I)‖ -
          Real.log ‖z - (multBary m j : ℂ)‖)) -
        Real.log (min 1 (infDist z (range fun j : ℤ ↦
          (multBary m j : ℂ) + (δ (multBary m j) : ℂ) * I))) +
        Real.log (min 1 (infDist z (range fun j : ℤ ↦ (multBary m j : ℂ))))| ≤ K := by
  sorry

end OCS
