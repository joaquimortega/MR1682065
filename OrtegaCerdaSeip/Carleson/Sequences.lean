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
  rw [diracSum, Measure.sum_apply _ hs]
  simp only [Measure.smul_apply, Measure.dirac_apply' _ hs, smul_eq_mul]
  have h : ∀ w : ℂ, c w * s.indicator 1 w = s.indicator c w := fun w ↦ by
    by_cases hw : w ∈ s <;> simp [hw]
  simp only [h]
  rw [tsum_subtype Λ (s.indicator c), tsum_subtype (Λ ∩ s) c, indicator_indicator]

/-- The two-sided Carleson condition for a sequence is the Carleson property of the measure
`Σ |Im λ| δ_λ`. -/
theorem isTwoSidedCarlesonSeq_iff (Λ : Set ℂ) :
    IsTwoSidedCarlesonSeq Λ ↔
      ∃ K, IsCarlesonWith (diracSum Λ fun w ↦ ENNReal.ofReal |w.im|) K := by
  simp only [IsTwoSidedCarlesonSeq, IsCarlesonWith, diracSum_apply _ _ measurableSet_ball]

/-! ## Counting points of separated sets -/

/-- A set all of whose finite subsets have at most `N` elements has at most `N` elements. -/
theorem encard_le_ofReal_of_forall_finset {α : Type*} {s : Set α} {N : ℝ}
    (h : ∀ F : Finset α, ↑F ⊆ s → (F.card : ℝ) ≤ N) :
    (s.encard : ℝ≥0∞) ≤ ENNReal.ofReal N := by
  by_cases hs : s.Finite
  · rw [hs.encard_eq_coe_toFinset_card, ENat.toENNReal_coe, ← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal (h hs.toFinset (by simp))
  · obtain ⟨F, hF, hcard⟩ := Set.Infinite.exists_subset_card_eq hs (⌊N⌋₊ + 1)
    have := h F hF
    rw [hcard] at this
    push_cast at this
    have hN : 0 ≤ N := le_trans (by positivity) this
    linarith [Nat.lt_floor_add_one N]

/-- **Packing.**  If the points of a finite set `F` are `2ρ`-separated and the discs `D(a, ρ)`,
`a ∈ F`, lie in a set `T` of area at most `V`, then `#F · πρ² ≤ V`. -/
theorem card_mul_le_of_packing {F : Finset ℂ} {ρ V : ℝ} (hρ : 0 < ρ) {T : Set ℂ} (hV : 0 ≤ V)
    (hF : ∀ a ∈ F, ∀ b ∈ F, a ≠ b → 2 * ρ ≤ ‖a - b‖) (hT : ∀ a ∈ F, ball a ρ ⊆ T)
    (hTV : volume T ≤ ENNReal.ofReal V) : (F.card : ℝ) * (Real.pi * ρ ^ 2) ≤ V := by
  have hdisj : (F : Set ℂ).PairwiseDisjoint fun a ↦ ball a ρ := by
    intro a ha b hb hab
    apply ball_disjoint_ball
    rw [dist_eq_norm]
    linarith [hF a ha b hb hab]
  have h1 : volume (⋃ a ∈ F, ball a ρ) = ∑ a ∈ F, volume (ball a ρ) :=
    measure_biUnion_finset hdisj fun _ _ ↦ measurableSet_ball
  have h2 : volume (⋃ a ∈ F, ball a ρ) ≤ ENNReal.ofReal V :=
    (measure_mono (iUnion₂_subset hT)).trans hTV
  rw [h1] at h2
  simp only [volume_ball_complex _ hρ.le, Finset.sum_const, nsmul_eq_mul] at h2
  rwa [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ENNReal.ofReal_le_ofReal_iff hV] at h2

/-- Separation in the distance `σ` implies Euclidean separation with the same constant
(`σ(a, b) ≤ |a - b|`). -/
theorem IsSeparated.exists_pos_le_norm_sub {Λ : Set ℂ} (h : IsSeparated Λ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ a ∈ Λ, ∀ b ∈ Λ, a ≠ b → δ ≤ ‖a - b‖ := by
  obtain ⟨δ, hδ, hsep⟩ := h
  refine ⟨δ, hδ, fun a ha b hb hab ↦ (hsep a ha b hb hab).trans ?_⟩
  exact div_le_self (norm_nonneg _) (le_add_of_nonneg_right (norm_nonneg _))

/-- A `δ`-separated set has at most `(2r/δ + 1)²` points in a disc of radius `r`. -/
theorem encard_inter_ball_le {Λ : Set ℂ} {δ : ℝ} (hδ : 0 < δ)
    (hΛ : ∀ a ∈ Λ, ∀ b ∈ Λ, a ≠ b → δ ≤ ‖a - b‖) (z : ℂ) (r : ℝ) :
    (Λ ∩ ball z r).encard ≤ ENNReal.ofReal ((2 * r / δ + 1) ^ 2) := by
  rcases le_or_gt r 0 with hr | hr
  · rw [ball_eq_empty.2 hr, inter_empty, encard_empty]
    simp
  refine encard_le_ofReal_of_forall_finset fun F hF ↦ ?_
  have hδ2 : 0 < δ / 2 := by positivity
  have hpack := card_mul_le_of_packing hδ2 (T := ball z (r + δ / 2))
    (V := Real.pi * (r + δ / 2) ^ 2) (by positivity)
    (fun a ha b hb hab ↦ by linarith [hΛ a (hF ha).1 b (hF hb).1 hab])
    (fun a ha ↦ ball_subset_ball' (by have := (hF ha).2; rw [mem_ball] at this; linarith))
    (volume_ball_complex _ (by positivity)).le
  have key : (2 * r / δ + 1) ^ 2 = (r + δ / 2) ^ 2 / (δ / 2) ^ 2 := by
    field_simp
  rw [key, le_div_iff₀ (by positivity)]
  have hπ := Real.pi_pos
  nlinarith

/-- A `δ`-separated set has at most `4(r + δ)(2A + δ)/(πδ²)` points in the rectangle
`{t < Re z < t + r, |Im z| < A}`. -/
theorem encard_inter_rect_le {Λ : Set ℂ} {δ : ℝ} (hδ : 0 < δ)
    (hΛ : ∀ a ∈ Λ, ∀ b ∈ Λ, a ≠ b → δ ≤ ‖a - b‖) (t r A : ℝ) :
    (Λ ∩ rect t r A).encard ≤
      ENNReal.ofReal (4 * (r + δ) * (2 * A + δ) / (Real.pi * δ ^ 2)) := by
  by_cases hne : (Λ ∩ rect t r A).Nonempty
  swap
  · rw [not_nonempty_iff_eq_empty.1 hne, encard_empty]
    simp
  obtain ⟨z₀, -, hz₀⟩ := hne
  obtain ⟨h1, h2, h3⟩ := hz₀
  have hr : 0 < r := by linarith
  have hA : 0 < A := (abs_nonneg _).trans_lt h3
  refine encard_le_ofReal_of_forall_finset fun F hF ↦ ?_
  have hδ2 : 0 < δ / 2 := by positivity
  have hsub : ∀ a ∈ F, ball a (δ / 2) ⊆ {z : ℂ | t - δ / 2 < z.re ∧ z.re < t + r + δ / 2 ∧
      -A - δ / 2 ≤ z.im ∧ z.im ≤ A + δ / 2} := by
    intro a ha w hw
    obtain ⟨-, ha1, ha2, ha3⟩ := hF ha
    rw [mem_ball, dist_eq_norm] at hw
    have hre := (Complex.abs_re_le_norm (w - a)).trans_lt hw
    have him := (Complex.abs_im_le_norm (w - a)).trans_lt hw
    rw [Complex.sub_re, abs_lt] at hre
    rw [Complex.sub_im, abs_lt] at him
    rw [abs_lt] at ha3
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hvol := volume_reIoo_imIcc (t - δ / 2) (t + r + δ / 2) (-A - δ / 2) (A + δ / 2)
  rw [← ENNReal.ofReal_mul (by linarith)] at hvol
  have hpack := card_mul_le_of_packing hδ2
    (V := (t + r + δ / 2 - (t - δ / 2)) * (A + δ / 2 - (-A - δ / 2))) (by nlinarith)
    (fun a ha b hb hab ↦ by linarith [hΛ a (hF ha).1 b (hF hb).1 hab]) hsub hvol.le
  have hπ := Real.pi_pos
  rw [le_div_iff₀ (by positivity)]
  nlinarith

theorem IsSeparated.countable {Λ : Set ℂ} (h : IsSeparated Λ) : Λ.Countable := by
  obtain ⟨δ, hδ, hΛ⟩ := h.exists_pos_le_norm_sub
  refine PairwiseDisjoint.countable_of_isOpen (s := fun a ↦ ball a (δ / 2)) ?_
    (fun _ _ ↦ isOpen_ball) (fun a _ ↦ nonempty_ball.2 (by positivity))
  intro a ha b hb hab
  apply ball_disjoint_ball
  rw [dist_eq_norm]
  linarith [hΛ a ha b hb hab]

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
