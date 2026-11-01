import OrtegaCerdaSeip.Defs

/-!
# M06 (Products) — Blaschke products in a half-plane

See `blueprint/M06_Products.md`, §1.5–§1.7.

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

/-- `|z − w̄|² − |z − w|² = 4 Im z Im w`. -/
theorem sq_norm_sub_conj_sub_sq_norm_sub (z w : ℂ) :
    ‖z - conj w‖ ^ 2 - ‖z - w‖ ^ 2 = 4 * z.im * w.im := by
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  simp only [sub_re, conj_re, sub_im, conj_im]
  ring

/-- `z − w̄ ≠ 0` if `Im z > 0` and `Im w ≥ 0`. -/
theorem sub_conj_ne_zero_of_im_pos {z w : ℂ} (hz : 0 < z.im) (hw : 0 ≤ w.im) : z - conj w ≠ 0 := by
  intro h
  have := congrArg Complex.im h
  simp only [sub_im, conj_im, zero_im] at this
  linarith

/-- `z − w̄ ≠ 0` if `Im z ≥ 0` and `Im w > 0`. -/
theorem sub_conj_ne_zero_of_im_pos' {z w : ℂ} (hz : 0 ≤ z.im) (hw : 0 < w.im) : z - conj w ≠ 0 := by
  intro h
  have := congrArg Complex.im h
  simp only [sub_im, conj_im, zero_im] at this
  linarith

/-- `1 − ρ(z,w)² = 4 Im z Im w / |z − w̄|²` (auxiliary form, `Im w ≥ 0`). -/
theorem one_sub_pseudoHyp_sq_aux {z w : ℂ} (hz : 0 < z.im) (hw : 0 ≤ w.im) :
    1 - pseudoHyp z w ^ 2 = 4 * z.im * w.im / ‖z - conj w‖ ^ 2 := by
  have hne : z - conj w ≠ 0 := sub_conj_ne_zero_of_im_pos hz hw
  have hd : 0 < ‖z - conj w‖ := norm_pos_iff.2 hne
  have hid := sq_norm_sub_conj_sub_sq_norm_sub z w
  unfold pseudoHyp
  rw [div_pow, eq_div_iff (by positivity), sub_mul, div_mul_cancel₀ _ (by positivity)]
  linarith

theorem pseudoHyp_comm (z w : ℂ) : pseudoHyp z w = pseudoHyp w z := by
  unfold pseudoHyp
  rw [norm_sub_rev z w, ← Complex.norm_conj (z - conj w), map_sub, Complex.conj_conj,
    norm_sub_rev (conj z) w]

theorem pseudoHyp_nonneg (z w : ℂ) : 0 ≤ pseudoHyp z w := by
  unfold pseudoHyp
  positivity

/-- `ρ < 1` for two points of the upper half-plane. -/
theorem pseudoHyp_lt_one {z w : ℂ} (hz : 0 < z.im) (hw : 0 < w.im) : pseudoHyp z w < 1 := by
  have h := one_sub_pseudoHyp_sq_aux hz hw.le
  have hpos : 0 < 4 * z.im * w.im / ‖z - conj w‖ ^ 2 := by
    have : z - conj w ≠ 0 := sub_conj_ne_zero_of_im_pos hz hw.le
    positivity
  nlinarith [pseudoHyp_nonneg z w]

/-- `ρ ≥ 1` for points in opposite closed half-planes (`z ≠ w`, `z ≠ w̄`). -/
theorem one_le_pseudoHyp {z w : ℂ} (hzw : z.im * w.im ≤ 0) (hne : z ≠ w) (hne' : z ≠ conj w) :
    1 ≤ pseudoHyp z w := by
  have hd : 0 < ‖z - conj w‖ := norm_pos_iff.2 (sub_ne_zero.2 hne')
  have hid := sq_norm_sub_conj_sub_sq_norm_sub z w
  have hle : ‖z - conj w‖ ≤ ‖z - w‖ := by
    have : ‖z - conj w‖ ^ 2 ≤ ‖z - w‖ ^ 2 := by nlinarith
    exact (pow_le_pow_iff_left₀ hd.le (norm_nonneg _) two_ne_zero).1 this
  have _ := hne
  exact (one_le_div hd).2 hle

/-- `1 − ρ(z,w)² = 4 Im z Im w / |z − w̄|²` in the upper half-plane. -/
theorem one_sub_pseudoHyp_sq {z w : ℂ} (hz : 0 < z.im) (hw : 0 < w.im) :
    1 - pseudoHyp z w ^ 2 = 4 * z.im * w.im / ‖z - conj w‖ ^ 2 := by
  exact one_sub_pseudoHyp_sq_aux hz hw.le

/-- The disc inequality behind the triangle inequality for `ρ`: for `|α|, |γ| ≤ 1`,
`|α − γ| ≤ (|α| + |γ|) |1 − γ̄α|` (from `|1 − γ̄α|² − |α − γ|² = (1 − |α|²)(1 − |γ|²)`). -/
theorem norm_sub_le_mul_norm_one_sub {α γ : ℂ} (hα : ‖α‖ ≤ 1) (hγ : ‖γ‖ ≤ 1) :
    ‖α - γ‖ ≤ (‖α‖ + ‖γ‖) * ‖1 - conj γ * α‖ := by
  have hDN : ‖1 - conj γ * α‖ ^ 2 - ‖α - γ‖ ^ 2 = (1 - ‖α‖ ^ 2) * (1 - ‖γ‖ ^ 2) := by
    simp only [Complex.sq_norm, Complex.normSq_apply, sub_re, sub_im, mul_re, mul_im, conj_re,
      conj_im, one_re, one_im]
    ring
  set N := ‖α - γ‖ ^ 2 with hNdef
  set D := ‖1 - conj γ * α‖ ^ 2 with hDdef
  set a := ‖α‖ with hadef
  set b := ‖γ‖ with hbdef
  have ha0 : 0 ≤ a := norm_nonneg _
  have hb0 : 0 ≤ b := norm_nonneg _
  have hN0 : 0 ≤ N := by positivity
  have hN : N ≤ (a + b) ^ 2 := by
    have := norm_sub_le α γ
    have h0 := norm_nonneg (α - γ)
    rw [hNdef]
    nlinarith
  have h1 : 0 ≤ (D - N) * ((a + b) ^ 2 - N) := by
    apply mul_nonneg
    · rw [hDN]
      apply mul_nonneg <;> nlinarith
    · linarith
  have h2 : 0 ≤ N * ((1 + a * b) ^ 2 - 1) := by
    apply mul_nonneg hN0
    nlinarith [mul_nonneg ha0 hb0]
  have key : N ≤ (a + b) ^ 2 * D := by nlinarith
  have : ‖α - γ‖ ^ 2 ≤ ((a + b) * ‖1 - conj γ * α‖) ^ 2 := by rw [mul_pow]; exact key
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 this

/-- The triangle inequality for `ρ` in the upper half-plane. -/
theorem pseudoHyp_triangle {z w v : ℂ} (hz : 0 < z.im) (hw : 0 < w.im) (hv : 0 < v.im) :
    pseudoHyp z v ≤ pseudoHyp z w + pseudoHyp w v := by
  have hzw : z - conj w ≠ 0 := sub_conj_ne_zero_of_im_pos hz hw.le
  have hvw : v - conj w ≠ 0 := sub_conj_ne_zero_of_im_pos hv hw.le
  have hzv : z - conj v ≠ 0 := sub_conj_ne_zero_of_im_pos hz hv.le
  have hww : w - conj w ≠ 0 := sub_conj_ne_zero_of_im_pos hw hw.le
  have hvw' : conj v - w ≠ 0 := by
    intro h; apply hvw; rw [← map_eq_zero (starRingEnd ℂ)]; simpa using h
  have hvz' : conj v - z ≠ 0 := by
    intro h; apply hzv; rw [← neg_eq_zero, neg_sub]; exact h
  set α := (z - w) / (z - conj w) with hαdef
  set γ := (v - w) / (v - conj w) with hγdef
  have hα : ‖α‖ = pseudoHyp z w := by simp only [α, pseudoHyp, norm_div]
  have hγ : ‖γ‖ = pseudoHyp w v := by
    rw [pseudoHyp_comm]; simp only [γ, pseudoHyp, norm_div]
  have e1 : α - γ = (z - v) * (w - conj w) / ((z - conj w) * (v - conj w)) := by
    simp only [α, γ]; field_simp; ring
  have e2 : 1 - conj γ * α = (conj v - z) * (w - conj w) / ((conj v - w) * (z - conj w)) := by
    simp only [α, γ, map_div₀, map_sub, conj_conj]; field_simp; ring
  have n1 : ‖conj v - w‖ = ‖v - conj w‖ := by
    rw [← Complex.norm_conj]; simp
  have n2 : ‖conj v - z‖ = ‖z - conj v‖ := norm_sub_rev _ _
  have hpos : 0 < ‖1 - conj γ * α‖ := by
    rw [e2]
    exact norm_pos_iff.2 (div_ne_zero (mul_ne_zero hvz' hww) (mul_ne_zero hvw' hzw))
  have hρ : pseudoHyp z v = ‖α - γ‖ / ‖1 - conj γ * α‖ := by
    rw [e1, e2, norm_div, norm_div, norm_mul, norm_mul, norm_mul, norm_mul, n1, n2]
    unfold pseudoHyp
    have : ‖w - conj w‖ ≠ 0 := norm_ne_zero_iff.2 hww
    have : ‖z - conj w‖ ≠ 0 := norm_ne_zero_iff.2 hzw
    have : ‖v - conj w‖ ≠ 0 := norm_ne_zero_iff.2 hvw
    have : ‖z - conj v‖ ≠ 0 := norm_ne_zero_iff.2 hzv
    field_simp
  have hle := norm_sub_le_mul_norm_one_sub (α := α) (γ := γ)
    (by rw [hα]; exact (pseudoHyp_lt_one hz hw).le)
    (by rw [hγ]; exact (pseudoHyp_lt_one hw hv).le)
  rw [hρ, div_le_iff₀ hpos, ← hα, ← hγ]
  exact hle

/-- `log(1/ρ) ≤ (1 − ρ²)/(2δ²)` for `δ ≤ ρ ≤ 1`. -/
theorem neg_log_le_one_sub_sq_div {ρ δ : ℝ} (hδ : 0 < δ) (hρ : δ ≤ ρ) (hρ1 : ρ ≤ 1) :
    -Real.log ρ ≤ (1 - ρ ^ 2) / (2 * δ ^ 2) := by
  have hρ0 : 0 < ρ := hδ.trans_le hρ
  have h1 := Real.one_sub_inv_le_log_of_pos (pow_pos hρ0 2)
  rw [Real.log_pow] at h1
  push_cast at h1
  have hρ2 : 0 < ρ ^ 2 := by positivity
  calc -Real.log ρ ≤ ((ρ ^ 2)⁻¹ - 1) / 2 := by linarith
    _ = (1 - ρ ^ 2) / (2 * ρ ^ 2) := by field_simp
    _ ≤ (1 - ρ ^ 2) / (2 * δ ^ 2) := by
        apply div_le_div_of_nonneg_left (by nlinarith) (by positivity)
        nlinarith

/-- Euclidean separation gives `ρ`-separation in a horizontal strip. -/
theorem pseudoHyp_ge_of_norm_sub_ge {z w : ℂ} {d A : ℝ} (hd : 0 < d) (hzw : d ≤ ‖z - w‖)
    (hne : z ≠ conj w) (hA : |w.im| ≤ A) (hA0 : 0 ≤ A) : d / (d + 2 * A) ≤ pseudoHyp z w := by
  have hD : 0 < ‖z - conj w‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  have hconj : ‖w - conj w‖ = 2 * |w.im| := by
    rw [sub_conj, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs,
      abs_mul, abs_two]
  have htri : ‖z - conj w‖ ≤ ‖z - w‖ + 2 * A := by
    calc ‖z - conj w‖ = ‖(z - w) + (w - conj w)‖ := by ring_nf
      _ ≤ ‖z - w‖ + ‖w - conj w‖ := norm_add_le _ _
      _ ≤ ‖z - w‖ + 2 * A := by rw [hconj]; linarith
  unfold pseudoHyp
  rw [div_le_div_iff₀ (by positivity) hD]
  nlinarith

/-! ## Blaschke factors -/

/-- The Blaschke factor `b_w(z) = (w̄/w)·(z − w)/(z − w̄)`, with `b_w(0) = 1` (p. 411). -/
def blaschkeFactor (w z : ℂ) : ℂ :=
  conj w / w * ((z - w) / (z - conj w))

theorem norm_blaschkeFactor {w : ℂ} (hw : w ≠ 0) (z : ℂ) :
    ‖blaschkeFactor w z‖ = pseudoHyp z w := by
  have hw' : ‖w‖ ≠ 0 := norm_ne_zero_iff.2 hw
  simp only [blaschkeFactor, pseudoHyp, norm_mul, norm_div, Complex.norm_conj, div_self hw',
    one_mul]

theorem blaschkeFactor_eq_zero_iff {w z : ℂ} (hw : w.im ≠ 0) (hz : z ≠ conj w) :
    blaschkeFactor w z = 0 ↔ z = w := by
  have hw0 : w ≠ 0 := fun h ↦ hw (by simp [h])
  have hcw : conj w ≠ 0 := (map_ne_zero _).2 hw0
  have hz' : z - conj w ≠ 0 := sub_ne_zero.2 hz
  simp only [blaschkeFactor, mul_eq_zero, div_eq_zero_iff, hcw, hw0, hz', sub_eq_zero,
    false_or, or_false]

/-- `|1 − b_w(z)| = 2|Im w||z| / (|w||z − w̄|)`: the convergence estimate. -/
theorem norm_one_sub_blaschkeFactor {w z : ℂ} (hw : w ≠ 0) (hz : z ≠ conj w) :
    ‖1 - blaschkeFactor w z‖ = 2 * |w.im| * ‖z‖ / (‖w‖ * ‖z - conj w‖) := by
  have hz' : z - conj w ≠ 0 := sub_ne_zero.2 hz
  have e : 1 - blaschkeFactor w z = z * (w - conj w) / (w * (z - conj w)) := by
    unfold blaschkeFactor
    field_simp
    ring
  have hconj : ‖w - conj w‖ = 2 * |w.im| := by
    rw [sub_conj, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs,
      abs_mul, abs_two]
  rw [e, norm_div, norm_mul, norm_mul, hconj]
  ring

theorem hasDerivAt_blaschkeFactor_self {w : ℂ} (hw : w.im ≠ 0) :
    HasDerivAt (blaschkeFactor w) (conj w / w / (w - conj w)) w := by
  have hw0 : w ≠ 0 := fun h ↦ hw (by simp [h])
  have hd : w - conj w ≠ 0 := by
    intro h
    have := congrArg Complex.im h
    simp only [sub_im, conj_im, zero_im, sub_neg_eq_add] at this
    exact hw (by linarith)
  have h1 : HasDerivAt (fun z ↦ z - w) 1 w := (hasDerivAt_id w).sub_const w
  have h2 : HasDerivAt (fun z ↦ z - conj w) 1 w := (hasDerivAt_id w).sub_const _
  have h3 := (h1.div h2 hd).const_mul (conj w / w)
  have e : (conj w / w * ((1 * (w - conj w) - (w - w) * 1) / (w - conj w) ^ 2)) =
      conj w / w / (w - conj w) := by
    field_simp
    ring
  rw [e] at h3
  exact h3

/-- Reflection: `b_{w̄}(z) = conj (b_w(z̄))` (for all `w, z`, junk values included). -/
theorem blaschkeFactor_conj (w z : ℂ) :
    blaschkeFactor (conj w) z = conj (blaschkeFactor w (conj z)) := by
  simp only [blaschkeFactor, map_mul, map_div₀, map_sub, conj_conj]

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
