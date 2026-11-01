import OrtegaCerdaSeip.Bernstein.PhragmenLindelof

/-!
# M02 (Bernstein) — `sinc` functions and finite products of sines

See `blueprint/M02_Bernstein.md`, §1.7–§1.8.

* `csinc w = sin w / w` (`csinc 0 = 1`), the complex `sinc`; `S_{δ,a}(z) = csinc (δ (z - a))`
  is in `𝓑_δ`, has modulus `≤ 1` on `ℝ` (for real `a`), value `1` at `a`, and
  `|S_{δ,a}(z)| ≤ e^{δ|Im z|}/(δ|z - a|)` for `z ≠ a`.  Used on p. 414 (and in Lemma 4, M05).
* `sineProduct s P z = ∏_{w ∈ s} sin(π(z - w)/P)`, the function `G` of p. 414: entire, of
  exponential type `π |s| / P`, vanishing on `s`, with `P`-periodic modulus, and a global maximum
  of `|G|` on `ℝ` attained in any closed interval of length `P`, where `G ≠ 0`.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ComplexConjugate

noncomputable section

namespace OCS

/-! ### `sinc` -/

/-- The complex `sinc` function: `sin w / w`, with the value `1` at `0`. -/
def csinc (w : ℂ) : ℂ := if w = 0 then 1 else Complex.sin w / w

@[simp] theorem csinc_zero : csinc 0 = 1 := by simp [csinc]

theorem csinc_of_ne_zero {w : ℂ} (hw : w ≠ 0) : csinc w = Complex.sin w / w := by
  simp [csinc, hw]

theorem csinc_eq_dslope : csinc = dslope Complex.sin 0 := by
  sorry

theorem differentiable_csinc : Differentiable ℂ csinc := by
  sorry

theorem csinc_ofReal (x : ℝ) : csinc x = (Real.sinc x : ℂ) := by
  sorry

theorem norm_csinc_ofReal_le_one (x : ℝ) : ‖csinc x‖ ≤ 1 := by
  sorry

/-- `|sin w| ≤ cosh (Im w) ≤ e^{|Im w|}`. -/
theorem norm_sin_le_exp_abs_im (w : ℂ) : ‖Complex.sin w‖ ≤ Real.exp |w.im| := by
  sorry

/-- `|sinc w| ≤ e^{|Im w|}` on all of `ℂ` (Phragmén–Lindelöf, or `sinc w = ∫₀¹ cos (t w) dt`). -/
theorem norm_csinc_le_exp_abs_im (w : ℂ) : ‖csinc w‖ ≤ Real.exp |w.im| := by
  sorry

theorem norm_csinc_le_div {w : ℂ} (hw : w ≠ 0) : ‖csinc w‖ ≤ Real.exp |w.im| / ‖w‖ := by
  sorry

/-- `S_{δ,a} = csinc (δ (· - a)) ∈ 𝓑_δ`. -/
theorem memBernstein_csinc {δ : ℝ} (hδ : 0 ≤ δ) (a : ℝ) :
    MemBernstein δ (fun z ↦ csinc (δ * (z - a))) := by
  sorry

theorem norm_csinc_mul_sub_ofReal_le_one (δ a x : ℝ) : ‖csinc (δ * ((x : ℂ) - a))‖ ≤ 1 := by
  sorry

theorem csinc_mul_sub_self (δ a : ℝ) : csinc (δ * ((a : ℂ) - a)) = 1 := by
  simp

/-- `|S_{δ,a}(z)| ≤ e^{δ|Im z|} / (δ |z - a|)` for real `a` and `z ≠ a`. -/
theorem norm_csinc_mul_sub_le {δ : ℝ} (hδ : 0 < δ) (a : ℝ) {z : ℂ} (hz : z ≠ a) :
    ‖csinc (δ * (z - a))‖ ≤ Real.exp (δ * |z.im|) / (δ * ‖z - a‖) := by
  sorry

/-! ### Finite products of sines -/

/-- `G(z) = ∏_{w ∈ s} sin(π (z - w) / P)` (p. 414, with `P = R - 2r`). -/
def sineProduct (s : Finset ℂ) (P : ℝ) (z : ℂ) : ℂ :=
  ∏ w ∈ s, Complex.sin (Real.pi * (z - w) / P)

theorem differentiable_sineProduct (s : Finset ℂ) (P : ℝ) :
    Differentiable ℂ (sineProduct s P) := by
  sorry

theorem sineProduct_eq_zero (s : Finset ℂ) (P : ℝ) {w : ℂ} (hw : w ∈ s) :
    sineProduct s P w = 0 := by
  sorry

/-- `|G|` is `P`-periodic (on all of `ℂ`): `sin(θ + π) = - sin θ`. -/
theorem norm_sineProduct_add (s : Finset ℂ) (P : ℝ) (z : ℂ) :
    ‖sineProduct s P (z + P)‖ = ‖sineProduct s P z‖ := by
  sorry

theorem norm_sineProduct_le (s : Finset ℂ) {P : ℝ} (hP : 0 < P) (z : ℂ) :
    ‖sineProduct s P z‖ ≤
      Real.exp (Real.pi * s.card * |z.im| / P + Real.pi * (∑ w ∈ s, |w.im|) / P) := by
  sorry

theorem isExpTypeLE_sineProduct (s : Finset ℂ) {P : ℝ} (hP : 0 < P) :
    IsExpTypeLE (Real.pi * s.card / P) (sineProduct s P) := by
  sorry

theorem memBernstein_sineProduct (s : Finset ℂ) {P : ℝ} (hP : 0 < P) :
    MemBernstein (Real.pi * s.card / P) (sineProduct s P) := by
  sorry

/-- The maximum of `|G|` over a closed interval of length `P` is a global maximum on `ℝ`
(periodicity), and `G` does not vanish there. -/
theorem exists_max_sineProduct (s : Finset ℂ) {P : ℝ} (hP : 0 < P) (a : ℝ) :
    ∃ x₀ ∈ Icc a (a + P), sineProduct s P x₀ ≠ 0 ∧
      ∀ x : ℝ, ‖sineProduct s P x‖ ≤ ‖sineProduct s P x₀‖ := by
  sorry

end OCS
