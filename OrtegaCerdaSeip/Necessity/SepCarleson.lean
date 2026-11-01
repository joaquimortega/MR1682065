import OrtegaCerdaSeip.Interpolation.OpenMapping
import OrtegaCerdaSeip.Products.Blaschke
import OrtegaCerdaSeip.Sampling.Lemma5

/-!
# M10 (Necessity) — An interpolating sequence is separated and two-sided Carleson

See `blueprint/M10_NecessityCarleson.md`.

Paper, §2, p. 403: `Λ ∩ ℂ^±_a` is interpolating for `H^∞(ℂ^±_a)`, and Carleson's interpolation
theorem [G, p. 287] gives hyperbolic separation and the one-sided Carleson condition in every
`ℂ^±_a`, "equivalent to the separation and two-sided Carleson condition of Theorem 1".

We prove the needed (easy) half of Carleson's theorem instead.
* **Uniform separation** (`IsInterpolatingWithConst.one_le_mul_prod_pseudoHyp`): with `g ∈ H^∞(ℂ⁺_a)`,
  `g(w) = 1`, `g = 0` on a finite `s`, the division by the finite Blaschke product `B_s` (M06,
  `norm_le_mul_norm_finBlaschke`) gives `1 ≤ K e^{2τ|a|} ∏_{μ∈s} ρ_a(w, μ)`.
* **Separation** for the paper's `σ(z,ζ) = |z−ζ|/(1+|z−ζ̄|)`: `s = {w'}` in the half-planes `ℂ⁺_{-1}`
  (both points with `Im > −1`) and its reflection; points far apart are trivially separated.
* **Uniform separation ⇒ Carleson** (`IsUniformlySeparated.tsum_im_le`): from
  `Σ_μ (1 − ρ(w,μ)²) ≤ 2 log(1/δ)` and `1 − ρ² = 4 Im z Im w/|z − w̄|²`, a box whose top half
  contains a point of `Λ` carries `Σ Im ≤ (5/2)(1 + 2 log(1/δ)) ℓ`; otherwise split the box into
  its two halves (stopping time, by induction on the number of dyadic levels of a finite set).
* `theorem1_necessity_separated_carleson`, exactly as in `comparator/statements.lean`.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ComplexConjugate

noncomputable section

namespace OCS

/-! ## Helpers -/

/-- `σ` is invariant under the reflection `z ↦ z̄`. -/
theorem sigmaDist_conj_conj (z w : ℂ) : sigmaDist (conj z) (conj w) = sigmaDist z w := by
  sorry

/-- The Carleson box `Q(t, ℓ) = {t ≤ Re z < t + ℓ, 0 < Im z ≤ ℓ}` over `[t, t + ℓ)`.  Its top half is
`ℓ/2 < Im z ≤ ℓ`; its two halves are `Q(t, ℓ/2)` and `Q(t + ℓ/2, ℓ/2)`. -/
def carlesonBox (t ℓ : ℝ) : Set ℂ :=
  {z : ℂ | t ≤ z.re ∧ z.re < t + ℓ ∧ 0 < z.im ∧ z.im ≤ ℓ}

/-- `Λ` is *uniformly separated with constant `δ`* (in `ℂ⁺`): `∏_{μ ∈ s} ρ(w, μ) ≥ δ` for every
`w ∈ Λ` and every finite `s ⊆ Λ ∖ {w}`. -/
def IsUniformlySeparated (Λ : Set ℂ) (δ : ℝ) : Prop :=
  ∀ w ∈ Λ, ∀ s : Finset ℂ, (∀ μ ∈ s, μ ∈ Λ ∧ μ ≠ w) → δ ≤ ∏ μ ∈ s, pseudoHyp w μ

/-! ## Uniform separation from interpolation (finite Blaschke products) -/

section Interp

variable {τ K : ℝ} {Λ : Set ℂ}

/-- **Uniform separation in `ℂ⁺_a`.**  If `Λ` is interpolating for `𝓑_τ` with constant `K`, then
for `w ∈ Λ ∩ ℂ⁺_a` and every finite `s ⊆ (Λ ∩ ℂ⁺_a) ∖ {w}`,
`1 ≤ K e^{2τ|a|} ∏_{μ∈s} ρ(w − ia, μ − ia)`. -/
theorem IsInterpolatingWithConst.one_le_mul_prod_pseudoHyp (hτ : 0 ≤ τ)
    (h : IsInterpolatingWithConst τ Λ K) (a : ℝ) {w : ℂ} (hw : w ∈ Λ) (hwa : a < w.im)
    (s : Finset ℂ) (hs : ∀ μ ∈ s, μ ∈ Λ ∧ a < μ.im ∧ μ ≠ w) :
    1 ≤ K * Real.exp (2 * τ * |a|) * ∏ μ ∈ s, pseudoHyp (w - a * I) (μ - a * I) := by
  sorry

/-- The upper half `Λ ∩ ℂ⁺` of an interpolating sequence is uniformly separated, with constant
`1/max(K, 1)`. -/
theorem IsInterpolatingWithConst.isUniformlySeparated (hτ : 0 ≤ τ)
    (h : IsInterpolatingWithConst τ Λ K) :
    IsUniformlySeparated (Λ ∩ {z : ℂ | 0 < z.im}) (max K 1)⁻¹ := by
  sorry

/-! ## Separation -/

/-- Separation, for a point `w` of the closed upper half-plane: the half-plane `ℂ⁺_{-1}` and
`s = {w'}` if `Im w' > −1`; `|w − w'| ≥ 1` and `|w − w'| ≥ |w − w̄'|` otherwise. -/
theorem IsInterpolatingWithConst.le_sigmaDist_of_im_nonneg (hτ : 0 ≤ τ)
    (h : IsInterpolatingWithConst τ Λ K) {w w' : ℂ} (hw : w ∈ Λ) (hw' : w' ∈ Λ) (hne : w ≠ w')
    (him : 0 ≤ w.im) : 1 / (4 * K * Real.exp (2 * τ)) ≤ sigmaDist w w' := by
  sorry

/-- **Separation** with an explicit constant. -/
theorem IsInterpolatingWithConst.le_sigmaDist (hτ : 0 ≤ τ) (h : IsInterpolatingWithConst τ Λ K) :
    ∀ w ∈ Λ, ∀ w' ∈ Λ, w ≠ w' → 1 / (4 * K * Real.exp (2 * τ)) ≤ sigmaDist w w' := by
  sorry

theorem IsInterpolatingWithConst.isSeparated (hτ : 0 ≤ τ) (h : IsInterpolatingWithConst τ Λ K) :
    IsSeparated Λ := by
  sorry

end Interp

/-! ## Carleson's theorem, easy half: uniform separation ⇒ Carleson -/

section UniformSep

variable {Λ : Set ℂ} {δ : ℝ}

/-- `Σ_{μ ∈ s} (1 − ρ(w, μ)²) ≤ 2 log(1/δ)`, from `−log x ≥ 1 − x` (`x = ρ²`). -/
theorem IsUniformlySeparated.sum_one_sub_sq_le (hup : ∀ w ∈ Λ, 0 < w.im)
    (hU : IsUniformlySeparated Λ δ) (hδ : 0 < δ) {w : ℂ} (hw : w ∈ Λ) (s : Finset ℂ)
    (hs : ∀ μ ∈ s, μ ∈ Λ ∧ μ ≠ w) :
    ∑ μ ∈ s, (1 - pseudoHyp w μ ^ 2) ≤ 2 * Real.log δ⁻¹ := by
  sorry

/-- **A box whose top half contains a point of `Λ`.**  If `w ∈ Λ ∩ Q(t, ℓ)` has `Im w > ℓ/2`, then
every finite `F ⊆ Λ ∩ Q(t, ℓ)` has `Σ_F Im z ≤ (5/2)(1 + 2 log(1/δ)) ℓ`
(`1 − ρ(z, w)² = 4 Im z Im w/|z − w̄|² ≥ 2 Im z/(5ℓ)` on `Q(t, ℓ)`). -/
theorem IsUniformlySeparated.sum_im_le_of_mem_top (hup : ∀ w ∈ Λ, 0 < w.im)
    (hU : IsUniformlySeparated Λ δ) (hδ : 0 < δ) {t ℓ : ℝ} (hℓ : 0 < ℓ) {w : ℂ} (hw : w ∈ Λ)
    (hwQ : w ∈ carlesonBox t ℓ) (hwT : ℓ / 2 < w.im) (F : Finset ℂ)
    (hF : ∀ z ∈ F, z ∈ Λ ∧ z ∈ carlesonBox t ℓ) :
    ∑ z ∈ F, z.im ≤ 5 / 2 * (1 + 2 * Real.log δ⁻¹) * ℓ := by
  sorry

/-- **Stopping time**, by induction on `k`: finite sets of points of `Λ ∩ Q(t, ℓ)` with
`Im z > ℓ/2^k`. -/
theorem IsUniformlySeparated.sum_im_le_aux (hup : ∀ w ∈ Λ, 0 < w.im)
    (hU : IsUniformlySeparated Λ δ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (k : ℕ) {t ℓ : ℝ} (hℓ : 0 < ℓ)
    (F : Finset ℂ) (hF : ∀ z ∈ F, z ∈ Λ ∧ z ∈ carlesonBox t ℓ ∧ ℓ / 2 ^ k < z.im) :
    ∑ z ∈ F, z.im ≤ 5 / 2 * (1 + 2 * Real.log δ⁻¹) * ℓ := by
  sorry

/-- **Carleson boxes**: `Σ_{z ∈ F} Im z ≤ (5/2)(1 + 2 log(1/δ)) ℓ` for finite `F ⊆ Λ ∩ Q(t, ℓ)`. -/
theorem IsUniformlySeparated.sum_im_le (hup : ∀ w ∈ Λ, 0 < w.im) (hU : IsUniformlySeparated Λ δ)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) {t ℓ : ℝ} (hℓ : 0 < ℓ) (F : Finset ℂ)
    (hF : ∀ z ∈ F, z ∈ Λ ∧ z ∈ carlesonBox t ℓ) :
    ∑ z ∈ F, z.im ≤ 5 / 2 * (1 + 2 * Real.log δ⁻¹) * ℓ := by
  sorry

/-- **Uniform separation ⇒ Carleson** (discs centred on `ℝ`; `D(x, r) ∩ ℂ⁺ ⊆ Q(x − r, 2r)`). -/
theorem IsUniformlySeparated.tsum_im_le (hup : ∀ w ∈ Λ, 0 < w.im) (hU : IsUniformlySeparated Λ δ)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (x : ℝ) {r : ℝ} (hr : 0 < r) :
    ∑' w : ↥(Λ ∩ ball (x : ℂ) r), ENNReal.ofReal (w : ℂ).im ≤
      ENNReal.ofReal (5 * (1 + 2 * Real.log δ⁻¹) * r) := by
  sorry

end UniformSep

/-! ## The Carleson condition for interpolating sequences -/

section Carleson

variable {τ K : ℝ} {Λ : Set ℂ}

/-- The upper half of an interpolating sequence satisfies the one-sided Carleson condition. -/
theorem IsInterpolatingWithConst.tsum_im_le (hτ : 0 ≤ τ) (h : IsInterpolatingWithConst τ Λ K)
    (x : ℝ) {r : ℝ} (hr : 0 < r) :
    ∑' w : ↥(Λ ∩ {z : ℂ | 0 < z.im} ∩ ball (x : ℂ) r), ENNReal.ofReal (w : ℂ).im ≤
      ENNReal.ofReal (5 * (1 + 2 * Real.log (max K 1)) * r) := by
  sorry

/-- **Two-sided Carleson condition**: the upper half directly, the lower half by reflection
(`IsInterpolatingWithConst.image_conj`); real points contribute `0`.  Constant
`10(1 + 2 log max(K, 1))`. -/
theorem IsInterpolatingWithConst.isTwoSidedCarlesonSeq (hτ : 0 ≤ τ)
    (h : IsInterpolatingWithConst τ Λ K) : IsTwoSidedCarlesonSeq Λ := by
  sorry

end Carleson

/-- **Theorem 1, necessity of separation and of the Carleson condition** (§2, p. 403). -/
theorem theorem1_necessity_separated_carleson {τ : ℝ} (hτ : 0 < τ) (Λ : Set ℂ)
    (h : IsInterpolating τ Λ) : IsSeparated Λ ∧ IsTwoSidedCarlesonSeq Λ := by
  obtain ⟨K, -, hK⟩ := exists_isInterpolatingWithConst hτ.le h
  exact ⟨hK.isSeparated hτ.le, hK.isTwoSidedCarlesonSeq hτ.le⟩

end OCS
