import OrtegaCerdaSeip.Necessity.Density
import OrtegaCerdaSeip.Sufficiency.Theorem1
import OrtegaCerdaSeip.Lemma3.Main
import OrtegaCerdaSeip.Lemma4.Main
import OrtegaCerdaSeip.Sampling.Density
import OrtegaCerdaSeip.Interpolation.Basic

/-!
# M15 — Main results

This file assembles **Theorem 1** from its three halves and imports every module that proves a
main result, so that `import OrtegaCerdaSeip.Main` makes all statements of
`comparator/statements.lean` available with the same names (namespace `OCS`):

* `theorem1` (here), from `theorem1_necessity_separated_carleson` (M10),
  `theorem1_necessity_density` (M11, assuming `BeurlingLemma2`) and `theorem1_sufficiency` (M14);
* `lemma3` (M07), `lemma4` and `theoremOCS` (M05), `beurling_lemma1` (M09), `lemma5`,
  `theorem2_necessity_le` and `theorem2_necessity` (M08).
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ComplexConjugate

noncomputable section

namespace OCS

/-- **Theorem 1** (p. 401). A sequence `Λ` is interpolating for `𝓑_τ` if and only if it is
separated, satisfies the two-sided Carleson condition, and `D⁺(Λ) < τ/π`.  The necessity of the
density condition uses Beurling's Lemma 2, which the paper quotes without proof; it is an explicit
hypothesis. -/
theorem theorem1_of_beurlingLemma2 (hB : BeurlingLemma2) {τ : ℝ} (hτ : 0 < τ) (Λ : Set ℂ) :
    IsInterpolating τ Λ ↔
      IsSeparated Λ ∧ IsTwoSidedCarlesonSeq Λ ∧ upperDensity Λ < ENNReal.ofReal (τ / Real.pi) :=
  ⟨fun h ↦ ⟨(theorem1_necessity_separated_carleson hτ Λ h).1,
      (theorem1_necessity_separated_carleson hτ Λ h).2,
      theorem1_necessity_density_of_beurlingLemma2 hB hτ Λ h⟩,
    fun h ↦ theorem1_sufficiency hτ Λ h.1 h.2.1 h.2.2⟩

end OCS
