import OrtegaCerdaSeip.Defs

/-!
# M06 (Products) — Blaschke products in a half-plane

See `blueprint/M06_Products.md`, §1.5–§1.8.

* `pseudoHyp z w = |z − w|/|z − w̄|`, the pseudo-hyperbolic distance `ρ` of `ℂ⁺` (and of `ℂ⁻`).
* `blaschkeFactor w z = (w̄/w)·(z − w)/(z − w̄)`, normalised by `b_w(0) = 1` as on p. 411 of the
  paper.  The same formula serves both half-planes: `|b_w| < 1` on the side of `w`.
* `blaschkeProd Λ = ∏_{w ∈ Λ} b_w` (unconditional `tprod`), under the convergence condition
  `IsBlaschkeSeq Λ`: `Λ ∩ ℝ = ∅` and `∑ |Im w|/|w|² < ∞`.  For `Λ ⊆ ℂ⁺` it is holomorphic in
  `ℂ⁺`, `|B| ≤ 1`, `|B| = 1` on `ℝ`, zeros exactly `Λ` (simple), `|B(z)| = ∏ ρ(z, w)`.
  The lower half-plane is obtained by reflection (`blaschkeProd_image_conj`).
* `finBlaschke s` for a `Finset`, and the division lemma `norm_le_mul_norm_finBlaschke`
  (`|f| ≤ ‖f‖_∞ |B_s|` if `f ∈ H^∞(ℂ⁺)` vanishes on `s`), used by the necessity part (M10).

The estimates that need the Carleson condition are in `Products/BlaschkeCarleson.lean`.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ComplexConjugate

noncomputable section

namespace OCS

/-! ## The pseudo-hyperbolic distance -/

/-- The pseudo-hyperbolic distance `ρ(z, w) = |z − w|/|z − w̄|` (`= 0` at `z = w̄` by the Lean
convention `x/0 = 0`). -/
def pseudoHyp (z w : ℂ) : ℝ :=
  ‖z - w‖ / ‖z - conj w‖

theorem pseudoHyp_comm (z w : ℂ) : pseudoHyp z w = pseudoHyp w z := by
  sorry

theorem pseudoHyp_nonneg (z w : ℂ) : 0 ≤ pseudoHyp z w := by
  sorry

/-- `ρ < 1` for two points of the upper half-plane. -/
theorem pseudoHyp_lt_one {z w : ℂ} (hz : 0 < z.im) (hw : 0 < w.im) : pseudoHyp z w < 1 := by
  sorry

/-- `ρ ≥ 1` for points in opposite closed half-planes (`z ≠ w`, `z ≠ w̄`). -/
theorem one_le_pseudoHyp {z w : ℂ} (hzw : z.im * w.im ≤ 0) (hne : z ≠ w) (hne' : z ≠ conj w) :
    1 ≤ pseudoHyp z w := by
  sorry

/-- `1 − ρ(z,w)² = 4 Im z Im w / |z − w̄|²` in the upper half-plane. -/
theorem one_sub_pseudoHyp_sq {z w : ℂ} (hz : 0 < z.im) (hw : 0 < w.im) :
    1 - pseudoHyp z w ^ 2 = 4 * z.im * w.im / ‖z - conj w‖ ^ 2 := by
  sorry

/-- The triangle inequality for `ρ` in the upper half-plane. -/
theorem pseudoHyp_triangle {z w v : ℂ} (hz : 0 < z.im) (hw : 0 < w.im) (hv : 0 < v.im) :
    pseudoHyp z v ≤ pseudoHyp z w + pseudoHyp w v := by
  sorry

/-- `log(1/ρ) ≤ (1 − ρ²)/(2δ²)` for `δ ≤ ρ ≤ 1`. -/
theorem neg_log_le_one_sub_sq_div {ρ δ : ℝ} (hδ : 0 < δ) (hρ : δ ≤ ρ) (hρ1 : ρ ≤ 1) :
    -Real.log ρ ≤ (1 - ρ ^ 2) / (2 * δ ^ 2) := by
  sorry

/-- Euclidean (σ-)separation gives `ρ`-separation in a horizontal strip. -/
theorem pseudoHyp_ge_of_norm_sub_ge {z w : ℂ} {d A : ℝ} (hd : 0 < d) (hzw : d ≤ ‖z - w‖)
    (hne : z ≠ conj w) (hA : |w.im| ≤ A) (hA0 : 0 ≤ A) : d / (d + 2 * A) ≤ pseudoHyp z w := by
  sorry

/-! ## Blaschke factors -/

/-- The Blaschke factor `b_w(z) = (w̄/w)·(z − w)/(z − w̄)`, with `b_w(0) = 1` (p. 411). -/
def blaschkeFactor (w z : ℂ) : ℂ :=
  conj w / w * ((z - w) / (z - conj w))

theorem norm_blaschkeFactor {w : ℂ} (hw : w ≠ 0) (z : ℂ) :
    ‖blaschkeFactor w z‖ = pseudoHyp z w := by
  sorry

theorem blaschkeFactor_eq_zero_iff {w z : ℂ} (hw : w.im ≠ 0) (hz : z ≠ conj w) :
    blaschkeFactor w z = 0 ↔ z = w := by
  sorry

/-- `|1 − b_w(z)| = 2|Im w||z| / (|w||z − w̄|)`: the convergence estimate. -/
theorem norm_one_sub_blaschkeFactor {w z : ℂ} (hw : w ≠ 0) (hz : z ≠ conj w) :
    ‖1 - blaschkeFactor w z‖ = 2 * |w.im| * ‖z‖ / (‖w‖ * ‖z - conj w‖) := by
  sorry

theorem hasDerivAt_blaschkeFactor_self {w : ℂ} (hw : w.im ≠ 0) :
    HasDerivAt (blaschkeFactor w) (conj w / w / (w - conj w)) w := by
  sorry

/-- Reflection: `b_{w̄}(z) = conj (b_w(z̄))` (for all `w, z`, junk values included). -/
theorem blaschkeFactor_conj (w z : ℂ) :
    blaschkeFactor (conj w) z = conj (blaschkeFactor w (conj z)) := by
  sorry

/-! ## Infinite Blaschke products -/

/-- The convergence condition: no real points, and `∑_{w ∈ Λ} |Im w|/|w|² < ∞`.  (For `Λ`
without accumulation at `0`, e.g. separated `Λ`, this is the Blaschke condition
`∑ |Im w|/(1 + |w|²) < ∞`.) -/
def IsBlaschkeSeq (Λ : Set ℂ) : Prop :=
  (∀ w ∈ Λ, w.im ≠ 0) ∧ Summable fun w : Λ ↦ |(w : ℂ).im| / ‖(w : ℂ)‖ ^ 2

theorem IsBlaschkeSeq.mono {Λ Λ' : Set ℂ} (h : IsBlaschkeSeq Λ) (hΛ' : Λ' ⊆ Λ) :
    IsBlaschkeSeq Λ' := by
  sorry

/-- The Blaschke product `B_Λ(z) = ∏_{w ∈ Λ} b_w(z)`. -/
def blaschkeProd (Λ : Set ℂ) (z : ℂ) : ℂ :=
  ∏' w : Λ, blaschkeFactor w z

/-- Reflection: `B_{Λ̄}(z) = conj B_Λ(z̄)`.  This transfers every statement below to the lower
half-plane. -/
theorem blaschkeProd_image_conj (Λ : Set ℂ) (z : ℂ) :
    blaschkeProd (conj '' Λ) z = conj (blaschkeProd Λ (conj z)) := by
  sorry

theorem multipliable_blaschkeFactor {Λ : Set ℂ} (hup : ∀ w ∈ Λ, 0 < w.im) (hB : IsBlaschkeSeq Λ)
    {z : ℂ} (hz : 0 < z.im) : Multipliable fun w : Λ ↦ blaschkeFactor w z := by
  sorry

/-- Locally uniform convergence in the upper half-plane. -/
theorem hasProdLocallyUniformlyOn_blaschkeProd {Λ : Set ℂ} (hup : ∀ w ∈ Λ, 0 < w.im)
    (hB : IsBlaschkeSeq Λ) :
    HasProdLocallyUniformlyOn (fun (w : Λ) (z : ℂ) ↦ blaschkeFactor w z) (blaschkeProd Λ)
      {z | 0 < z.im} := by
  sorry

theorem differentiableOn_blaschkeProd {Λ : Set ℂ} (hup : ∀ w ∈ Λ, 0 < w.im)
    (hB : IsBlaschkeSeq Λ) : DifferentiableOn ℂ (blaschkeProd Λ) {z | 0 < z.im} := by
  sorry

/-- `|B(z)| = ∏_{w ∈ Λ} ρ(z, w)` in the upper half-plane. -/
theorem hasProd_pseudoHyp {Λ : Set ℂ} (hup : ∀ w ∈ Λ, 0 < w.im) (hB : IsBlaschkeSeq Λ) {z : ℂ}
    (hz : 0 < z.im) : HasProd (fun w : Λ ↦ pseudoHyp z w) ‖blaschkeProd Λ z‖ := by
  sorry

theorem norm_blaschkeProd_le_one {Λ : Set ℂ} (hup : ∀ w ∈ Λ, 0 < w.im) (hB : IsBlaschkeSeq Λ)
    {z : ℂ} (hz : 0 < z.im) : ‖blaschkeProd Λ z‖ ≤ 1 := by
  sorry

/-- `|B| = 1` on `ℝ`.  (If `Λ` accumulates at a real point `x`, the product need not converge at
`x`; then `tprod = 1` by convention and the statement still holds.) -/
theorem norm_blaschkeProd_ofReal {Λ : Set ℂ} (hup : ∀ w ∈ Λ, 0 < w.im) (hB : IsBlaschkeSeq Λ)
    (x : ℝ) : ‖blaschkeProd Λ x‖ = 1 := by
  sorry

/-- `|B(z)| ≤ ρ(z, w)` for each zero `w`. -/
theorem norm_blaschkeProd_le_pseudoHyp {Λ : Set ℂ} (hup : ∀ w ∈ Λ, 0 < w.im)
    (hB : IsBlaschkeSeq Λ) {z w : ℂ} (hz : 0 < z.im) (hw : w ∈ Λ) :
    ‖blaschkeProd Λ z‖ ≤ pseudoHyp z w := by
  sorry

theorem blaschkeProd_eq_zero_iff {Λ : Set ℂ} (hup : ∀ w ∈ Λ, 0 < w.im) (hB : IsBlaschkeSeq Λ)
    {z : ℂ} (hz : 0 < z.im) : blaschkeProd Λ z = 0 ↔ z ∈ Λ := by
  sorry

/-- `log|B(z)| = ∑ log ρ(z, w)` off the zeros. -/
theorem hasSum_log_pseudoHyp {Λ : Set ℂ} (hup : ∀ w ∈ Λ, 0 < w.im) (hB : IsBlaschkeSeq Λ)
    {z : ℂ} (hz : 0 < z.im) (hzΛ : z ∉ Λ) :
    HasSum (fun w : Λ ↦ Real.log (pseudoHyp z w)) (Real.log ‖blaschkeProd Λ z‖) := by
  sorry

/-- Splitting off one factor. -/
theorem blaschkeProd_eq_mul {Λ : Set ℂ} (hup : ∀ w ∈ Λ, 0 < w.im) (hB : IsBlaschkeSeq Λ)
    {w z : ℂ} (hw : w ∈ Λ) (hz : 0 < z.im) :
    blaschkeProd Λ z = blaschkeFactor w z * blaschkeProd (Λ \ {w}) z := by
  sorry

/-- The derivative at a zero: `B'(w) = (w̄/w)/(w − w̄) · B_{Λ∖{w}}(w)`. -/
theorem hasDerivAt_blaschkeProd_of_mem {Λ : Set ℂ} (hup : ∀ w ∈ Λ, 0 < w.im)
    (hB : IsBlaschkeSeq Λ) {w : ℂ} (hw : w ∈ Λ) :
    HasDerivAt (blaschkeProd Λ) (conj w / w / (w - conj w) * blaschkeProd (Λ \ {w}) w) w := by
  sorry

/-- `2 Im w |B'(w)| = |B_{Λ∖{w}}(w)| = ∏_{μ ≠ w} ρ(w, μ)`. -/
theorem two_mul_im_mul_norm_deriv_blaschkeProd {Λ : Set ℂ} (hup : ∀ w ∈ Λ, 0 < w.im)
    (hB : IsBlaschkeSeq Λ) {w : ℂ} (hw : w ∈ Λ) :
    2 * w.im * ‖deriv (blaschkeProd Λ) w‖ = ‖blaschkeProd (Λ \ {w}) w‖ := by
  sorry

/-- The lower half-plane version of holomorphy (by `blaschkeProd_image_conj`). -/
theorem differentiableOn_blaschkeProd_lower {Λ : Set ℂ} (hlow : ∀ w ∈ Λ, w.im < 0)
    (hB : IsBlaschkeSeq Λ) : DifferentiableOn ℂ (blaschkeProd Λ) {z | z.im < 0} := by
  sorry

theorem norm_blaschkeProd_le_one_lower {Λ : Set ℂ} (hlow : ∀ w ∈ Λ, w.im < 0)
    (hB : IsBlaschkeSeq Λ) {z : ℂ} (hz : z.im < 0) : ‖blaschkeProd Λ z‖ ≤ 1 := by
  sorry

theorem blaschkeProd_eq_zero_iff_lower {Λ : Set ℂ} (hlow : ∀ w ∈ Λ, w.im < 0)
    (hB : IsBlaschkeSeq Λ) {z : ℂ} (hz : z.im < 0) : blaschkeProd Λ z = 0 ↔ z ∈ Λ := by
  sorry

/-! ## Finite Blaschke products (for M10) -/

/-- The finite Blaschke product `∏_{w ∈ s} b_w`. -/
def finBlaschke (s : Finset ℂ) (z : ℂ) : ℂ :=
  ∏ w ∈ s, blaschkeFactor w z

theorem differentiableOn_finBlaschke {s : Finset ℂ} (hs : ∀ w ∈ s, 0 < w.im) :
    DifferentiableOn ℂ (finBlaschke s) {z | 0 ≤ z.im} := by
  sorry

theorem norm_finBlaschke {s : Finset ℂ} (hs : ∀ w ∈ s, 0 < w.im) (z : ℂ) :
    ‖finBlaschke s z‖ = ∏ w ∈ s, pseudoHyp z w := by
  sorry

theorem norm_finBlaschke_le_one {s : Finset ℂ} (hs : ∀ w ∈ s, 0 < w.im) {z : ℂ}
    (hz : 0 ≤ z.im) : ‖finBlaschke s z‖ ≤ 1 := by
  sorry

theorem finBlaschke_eq_zero_iff {s : Finset ℂ} (hs : ∀ w ∈ s, 0 < w.im) {z : ℂ}
    (hz : 0 ≤ z.im) : finBlaschke s z = 0 ↔ z ∈ s := by
  sorry

/-- **Division by a finite Blaschke product.**  If `f` is holomorphic and bounded by `M` in `ℂ⁺`
and vanishes on the finite set `s ⊆ ℂ⁺`, then `|f(z)| ≤ M |B_s(z)|` in `ℂ⁺`. -/
theorem norm_le_mul_norm_finBlaschke {f : ℂ → ℂ} {M : ℝ} {s : Finset ℂ}
    (hs : ∀ w ∈ s, 0 < w.im) (hf : DifferentiableOn ℂ f {z | 0 < z.im})
    (hM : ∀ z : ℂ, 0 < z.im → ‖f z‖ ≤ M) (h0 : ∀ w ∈ s, f w = 0) {z : ℂ} (hz : 0 < z.im) :
    ‖f z‖ ≤ M * ‖finBlaschke s z‖ := by
  sorry

end OCS
