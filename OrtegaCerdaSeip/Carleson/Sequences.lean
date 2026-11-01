import OrtegaCerdaSeip.Carleson.Basic
import OrtegaCerdaSeip.Foundations.Polar

/-!
# M03 (Carleson) — Separated sequences and Carleson sequences

See `blueprint/M03_Carleson.md` (§1.5–§1.7).

* `diracSum Λ c = Σ_{λ ∈ Λ} c(λ) δ_λ`, and the dictionary
  `IsTwoSidedCarlesonSeq Λ ↔ ∃ K, IsCarlesonWith (diracSum Λ |Im|) K`;
* counting for `δ`-separated sets in discs and in the rectangles `rect t r A` (area argument);
* for separated two-sided Carleson sequences: `Σ_{λ ∈ Λ ∩ D(x,r)} (1 + |Im λ|) ≤ K r` for `r ≥ 1`,
  hence every measure `Σ_{λ ∈ Λ'} c(λ) δ_λ` with `Λ' ⊆ Λ`, `c(λ) ≤ 1 + |Im λ|` is large-scale
  Carleson with a constant independent of `Λ'` (what M14 needs to apply Lemma 4, p. 410);
* stability under vertical shifts (p. 407).
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ComplexConjugate

noncomputable section

namespace OCS

/-! ## Sums of point masses -/

/-- The measure `Σ_{λ ∈ Λ} c(λ) δ_λ`. -/
def diracSum (Λ : Set ℂ) (c : ℂ → ℝ≥0∞) : Measure ℂ :=
  Measure.sum fun w : Λ ↦ c w • Measure.dirac (w : ℂ)

theorem diracSum_apply (Λ : Set ℂ) (c : ℂ → ℝ≥0∞) {s : Set ℂ} (hs : MeasurableSet s) :
    diracSum Λ c s = ∑' w : ↥(Λ ∩ s), c w := by
  sorry

/-- The two-sided Carleson condition for a sequence is the Carleson property of the measure
`Σ |Im λ| δ_λ`. -/
theorem isTwoSidedCarlesonSeq_iff (Λ : Set ℂ) :
    IsTwoSidedCarlesonSeq Λ ↔
      ∃ K, IsCarlesonWith (diracSum Λ fun w ↦ ENNReal.ofReal |w.im|) K := by
  sorry

/-! ## Counting points of separated sets -/

/-- Separation in the distance `σ` implies Euclidean separation with the same constant
(`σ(a, b) ≤ |a - b|`). -/
theorem IsSeparated.exists_pos_le_norm_sub {Λ : Set ℂ} (h : IsSeparated Λ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ a ∈ Λ, ∀ b ∈ Λ, a ≠ b → δ ≤ ‖a - b‖ := by
  sorry

/-- A `δ`-separated set has at most `(2r/δ + 1)²` points in a disc of radius `r`. -/
theorem encard_inter_ball_le {Λ : Set ℂ} {δ : ℝ} (hδ : 0 < δ)
    (hΛ : ∀ a ∈ Λ, ∀ b ∈ Λ, a ≠ b → δ ≤ ‖a - b‖) (z : ℂ) (r : ℝ) :
    (Λ ∩ ball z r).encard ≤ ENNReal.ofReal ((2 * r / δ + 1) ^ 2) := by
  sorry

/-- A `δ`-separated set has at most `4(r + δ)(2A + δ)/(πδ²)` points in the rectangle
`{t < Re z < t + r, |Im z| < A}`. -/
theorem encard_inter_rect_le {Λ : Set ℂ} {δ : ℝ} (hδ : 0 < δ)
    (hΛ : ∀ a ∈ Λ, ∀ b ∈ Λ, a ≠ b → δ ≤ ‖a - b‖) (t r A : ℝ) :
    (Λ ∩ rect t r A).encard ≤
      ENNReal.ofReal (4 * (r + δ) * (2 * A + δ) / (Real.pi * δ ^ 2)) := by
  sorry

theorem IsSeparated.countable {Λ : Set ℂ} (h : IsSeparated Λ) : Λ.Countable := by
  sorry

/-! ## Carleson sequences -/

/-- Points of a two-sided Carleson sequence far from the real axis are sparse:
`A · #{λ ∈ Λ ∩ D(x, r) : |Im λ| ≥ A} ≤ K r`. -/
theorem IsTwoSidedCarlesonSeq.ofReal_mul_encard_le {Λ : Set ℂ} (h : IsTwoSidedCarlesonSeq Λ) :
    ∃ K : ℝ≥0, ∀ x : ℝ, ∀ r : ℝ, 0 < r → ∀ A : ℝ,
      ENNReal.ofReal A * (Λ ∩ ball (x : ℂ) r ∩ {w | A ≤ |w.im|}).encard ≤
        K * ENNReal.ofReal r := by
  sorry

/-- For a separated two-sided Carleson sequence, `Σ_{λ ∈ Λ ∩ D(x,r)} (1 + |Im λ|) ≤ K r` for
`r ≥ 1`. -/
theorem tsum_one_add_abs_im_le {Λ : Set ℂ} (hsep : IsSeparated Λ)
    (hC : IsTwoSidedCarlesonSeq Λ) :
    ∃ K : ℝ≥0, ∀ x : ℝ, ∀ r : ℝ, 1 ≤ r →
      ∑' w : ↥(Λ ∩ ball (x : ℂ) r), ENNReal.ofReal (1 + |(w : ℂ).im|) ≤
        K * ENNReal.ofReal r := by
  sorry

/-- **The measures of p. 410.**  For a separated two-sided Carleson sequence `Λ`, every measure
`Σ_{λ ∈ Λ'} c(λ) δ_λ` with `Λ' ⊆ Λ` and `c(λ) ≤ 1 + |Im λ|` is large-scale Carleson, with a
constant independent of `Λ'` and `c`. -/
theorem isCarlesonLarge_diracSum {Λ : Set ℂ} (hsep : IsSeparated Λ)
    (hC : IsTwoSidedCarlesonSeq Λ) :
    ∃ K : ℝ≥0, ∀ Λ' ⊆ Λ, ∀ c : ℂ → ℝ≥0∞, (∀ w ∈ Λ', c w ≤ ENNReal.ofReal (1 + |w.im|)) →
      IsCarlesonLarge (diracSum Λ' c) K := by
  sorry

/-! ## Vertical shifts (p. 407) -/

theorem IsSeparated.image_add {Λ : Set ℂ} (h : IsSeparated Λ) (c : ℂ) :
    IsSeparated ((fun w ↦ w + c) '' Λ) := by
  sorry

/-- A vertical shift of a separated two-sided Carleson sequence is a two-sided Carleson
sequence. -/
theorem IsTwoSidedCarlesonSeq.image_add_ofReal_mul_I {Λ : Set ℂ} (hsep : IsSeparated Λ)
    (hC : IsTwoSidedCarlesonSeq Λ) (a : ℝ) :
    IsTwoSidedCarlesonSeq ((fun w ↦ w + (a : ℂ) * I) '' Λ) := by
  sorry

end OCS
