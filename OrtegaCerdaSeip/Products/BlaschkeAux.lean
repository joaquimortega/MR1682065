/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import OrtegaCerdaSeip.Carleson.Poisson
import OrtegaCerdaSeip.Carleson.Sequences

/-!
# M06 (Products) — Carleson tools for Blaschke products

Auxiliary results for `Products/BlaschkeCarleson.lean` (blueprint `M06_Products.md`, §1.8),
built on M03 (`Carleson/*`):

* `lintegral_diracSum`: `∫ g d(Σ_λ c(λ) δ_λ) = Σ_λ c(λ) g(λ)`;
* `IsCarlesonWith.lintegral_poisson_le_two`: the full-scale version of M03's
  `IsCarlesonLarge.lintegral_poisson_le`: if `ν(D(x, r)) ≤ K r` for **all** `r > 0`, then
  `∫ t/(|w − s|² + t²) dν(w) ≤ 2K` for every `t > 0` (same layer-cake argument);
* `tsum_abs_im_mul_poisson_le`: the same for `ν = Σ_λ |Im λ| δ_λ`, written as a sum;
* `summable_one_add_abs_im_div`: for separated two-sided Carleson `Λ`,
  `Σ_λ (1 + |Im λ|)/(|λ|² + 1) < ∞` (M03 `isCarlesonLarge_diracSum` and the Poisson bound at `i`),
  and the consequence `summable_of_norm_le_of_one_le_norm`.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ComplexConjugate

noncomputable section

namespace OCS

/-- Integration against `Σ_{λ ∈ Λ} c(λ) δ_λ`. -/
theorem lintegral_diracSum (Λ : Set ℂ) (c : ℂ → ℝ≥0∞) (g : ℂ → ℝ≥0∞) :
    ∫⁻ z, g z ∂(diracSum Λ c) = ∑' w : Λ, c w * g w := by
  rw [diracSum, lintegral_sum_measure]
  congr 1
  funext w
  rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul]

/-- **Poisson bound, full scale.**  If `ν(D(x, r)) ≤ K r` for every disc centred on `ℝ`, then
`∫ t/(|w − s|² + t²) dν(w) ≤ 2K` for `s ∈ ℝ`, `t > 0`. -/
theorem IsCarlesonWith.lintegral_poisson_le_two {ν : Measure ℂ} {K : ℝ≥0}
    (h : IsCarlesonWith ν K) (s : ℝ) {t : ℝ} (ht : 0 < t) :
    ∫⁻ w, ENNReal.ofReal (t / (‖w - s‖ ^ 2 + t ^ 2)) ∂ν ≤ 2 * K := by
  set f : ℂ → ℝ := fun w ↦ t / (‖w - s‖ ^ 2 + t ^ 2) with hf
  have hf_nn : 0 ≤ᵐ[ν] f := ae_of_all _ fun w ↦ by positivity
  have hf_meas : AEMeasurable f ν := by
    have hden : Continuous fun w : ℂ ↦ ‖w - s‖ ^ 2 + t ^ 2 := by fun_prop
    exact (continuous_const.div hden fun w ↦ by positivity).aemeasurable
  have hf_le : ∀ w, f w ≤ 1 / t := by
    intro w
    calc f w ≤ t / t ^ 2 :=
          div_le_div_of_nonneg_left ht.le (by positivity) (by nlinarith [norm_nonneg (w - s)])
      _ = 1 / t := by field_simp
  rw [lintegral_eq_lintegral_meas_lt ν hf_nn hf_meas,
    ← Ioo_union_Ici_eq_Ioi (one_div_pos.2 ht), lintegral_union measurableSet_Ici
      ((Iio_disjoint_Ici le_rfl).mono_left Ioo_subset_Iio_self)]
  have h2 : ∫⁻ lam in Ici (1 / t), ν {w | lam < f w} = 0 := by
    rw [setLIntegral_congr_fun measurableSet_Ici (g := fun _ ↦ 0), lintegral_zero]
    intro lam hlam
    have : {w | lam < f w} = ∅ := by
      ext w
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
      exact (hf_le w).trans hlam
    simp only [this, measure_empty]
  have h1 : ∫⁻ lam in Ioo 0 (1 / t), ν {w | lam < f w} ≤
      ∫⁻ lam in Ioo 0 (1 / t), K * ENNReal.ofReal (Real.sqrt (t / lam)) := by
    refine setLIntegral_mono' measurableSet_Ioo fun lam hlam ↦ ?_
    rw [hf, setOf_lt_poisson_eq_ball ht s hlam.1]
    rcases le_or_gt (Real.sqrt (t / lam - t ^ 2)) 0 with hr | hr
    · rw [ball_eq_empty.2 hr, measure_empty]
      exact bot_le
    · refine (h s _ hr).trans (mul_le_mul_right (ENNReal.ofReal_le_ofReal ?_) _)
      exact Real.sqrt_le_sqrt (by nlinarith)
  rw [h2, add_zero]
  refine h1.trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top, lintegral_sqrt_div_eq ht, mul_comm]

/-- The Poisson bound for a sequence: if `Σ_{λ ∈ Λ ∩ D(x,r)} |Im λ| ≤ C r` for all discs centred
on `ℝ`, then `Σ_λ |Im λ| · t/(|λ − s|² + t²) ≤ 2C` for `s ∈ ℝ`, `t > 0`. -/
theorem tsum_abs_im_mul_poisson_le {Λ : Set ℂ} {C : ℝ≥0}
    (hC : ∀ x : ℝ, ∀ r : ℝ, 0 < r →
      (∑' w : ↥(Λ ∩ ball (x : ℂ) r), ENNReal.ofReal |(w : ℂ).im|) ≤ C * ENNReal.ofReal r)
    (s : ℝ) {t : ℝ} (ht : 0 < t) :
    ∑' w : Λ, ENNReal.ofReal |(w : ℂ).im| * ENNReal.ofReal (t / (‖(w : ℂ) - s‖ ^ 2 + t ^ 2)) ≤
      2 * C := by
  have hν : IsCarlesonWith (diracSum Λ fun w ↦ ENNReal.ofReal |w.im|) C := by
    intro x r hr
    rw [diracSum_apply _ _ measurableSet_ball]
    exact hC x r hr
  have := hν.lintegral_poisson_le_two s ht
  rwa [lintegral_diracSum] at this

/-- For a separated two-sided Carleson sequence, `Σ_λ (1 + |Im λ|)/(|λ|² + 1) < ∞`. -/
theorem summable_one_add_abs_im_div {Λ : Set ℂ} (hsep : IsSeparated Λ)
    (hC : IsTwoSidedCarlesonSeq Λ) :
    Summable fun w : Λ ↦ (1 + |(w : ℂ).im|) / (‖(w : ℂ)‖ ^ 2 + 1) := by
  obtain ⟨K, hK⟩ := isCarlesonLarge_diracSum hsep hC
  have hν := hK Λ subset_rfl (fun w ↦ ENNReal.ofReal (1 + |w.im|)) fun w _ ↦ le_rfl
  have h := hν.lintegral_poisson_le 0 le_rfl
  rw [lintegral_diracSum] at h
  have hfin : ∑' w : Λ, ENNReal.ofReal ((1 + |(w : ℂ).im|) / (‖(w : ℂ)‖ ^ 2 + 1)) ≠ ∞ := by
    refine ne_top_of_le_ne_top (b := 3 * (K : ℝ≥0∞))
      (ENNReal.mul_lt_top (by simp) ENNReal.coe_lt_top).ne (le_trans (le_of_eq ?_) h)
    refine tsum_congr fun w ↦ ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    simp only [ofReal_zero, sub_zero, one_pow]
    ring
  exact (ENNReal.summable_toReal hfin).congr fun w ↦ ENNReal.toReal_ofReal (by positivity)

/-- `a/r² ≤ 2a/(r² + 1)` for `a ≥ 0`, `r ≥ 1`. -/
theorem div_sq_le_two_mul_div {a r : ℝ} (ha : 0 ≤ a) (hr : 1 ≤ r) :
    a / r ^ 2 ≤ 2 * (a / (r ^ 2 + 1)) := by
  have hr2 : 1 ≤ r ^ 2 := by nlinarith
  rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

/-- A separated set has finitely many points in every disc. -/
theorem IsSeparated.finite_inter_ball {Λ : Set ℂ} (hsep : IsSeparated Λ) (z : ℂ) (r : ℝ) :
    (Λ ∩ ball z r).Finite := by
  obtain ⟨δ, hδ, hΛ⟩ := hsep.exists_pos_le_norm_sub
  have h := encard_inter_ball_le hδ hΛ z r
  have h1 : ((Λ ∩ ball z r).encard : ℝ≥0∞) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top h
  have h2 : (Λ ∩ ball z r).encard ≠ ⊤ := by
    intro e
    rw [e] at h1
    exact h1 (by simp)
  exact Set.encard_ne_top_iff.1 h2

/-- Summability test for separated two-sided Carleson sequences: a function bounded by
`2(1 + |Im λ|)/(|λ|² + 1)` for `|λ| ≥ 1` is summable. -/
theorem summable_of_norm_le_of_one_le_norm {Λ : Set ℂ} (hsep : IsSeparated Λ)
    (hC : IsTwoSidedCarlesonSeq Λ) {f : Λ → ℝ}
    (hf : ∀ w : Λ, 1 ≤ ‖(w : ℂ)‖ →
      ‖f w‖ ≤ 2 * ((1 + |(w : ℂ).im|) / (‖(w : ℂ)‖ ^ 2 + 1))) :
    Summable f := by
  refine ((summable_one_add_abs_im_div hsep hC).mul_left 2).of_norm_bounded_eventually ?_
  rw [Filter.eventually_cofinite]
  refine ((hsep.finite_inter_ball 0 1).preimage Subtype.val_injective.injOn).subset ?_
  intro w hw
  simp only [mem_ofPred_eq, not_le] at hw
  refine ⟨w.2, ?_⟩
  rw [mem_ball, dist_zero_right]
  by_contra h
  exact hw.not_ge (hf w (not_lt.1 h))

end OCS
