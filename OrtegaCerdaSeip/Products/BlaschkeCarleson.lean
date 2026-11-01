import OrtegaCerdaSeip.Products.Blaschke
import OrtegaCerdaSeip.Products.Canonical

/-!
# M06 (Products) — Blaschke products of Carleson sequences

See `blueprint/M06_Products.md`, §1.9–§1.12.

For `Λ ⊆ ℂ⁺` satisfying the two-sided Carleson condition of the paper:
* `sum_poisson_le_of_carleson`: `∑_{w} Im z Im w/|z − w̄|² ≤ 5C` (Poisson bound, dyadic shells);
* `isBlaschkeSeq_of_carleson`: separation + Carleson ⇒ `∑ |Im w|/|w|² < ∞`;
* `isGenusOneData_re_inv_of_carleson`: the paper's `F_A = ∏ (1 − z/λ) e^{z Re(1/λ)}` converges
  (`∑ |λ|⁻² < ∞`, `∑ |Im(1/λ)| < ∞`) for separated Carleson `Λ ∌ 0`;
* `exists_norm_blaschkeProd_ge`: `|B(z)| ≥ c(δ) > 0` when `ρ(z, Λ) ≥ δ`
  (`log(1/ρ) ≤ (1 − ρ²)/(2δ²)` and `1 − ρ² = 4 Im z Im w/|z − w̄|²`);
* with **pseudo-hyperbolic separation** (`IsHypSeparated`) in addition: uniform separation
  `∏_{μ ≠ w} ρ(w, μ) ≥ δ` (`exists_uniformSep`), `2 Im w |B'(w)| ≥ δ`, and
  `|B(z)| ≥ c · inf_w ρ(z, w)`.

**Warning (see the blueprint, §3, item E1).**  The paper's separation is Euclidean
(`σ(z,ζ) = |z − ζ|/(1 + |z − ζ|)`), which does *not* imply `IsHypSeparated (Λ ∩ ℂ⁺)`:
`Λ = {i 4^k, 1 + i 4^k : k ≥ 1}` is separated and two-sided Carleson but
`ρ(i 4^k, 1 + i 4^k) → 0`.  Euclidean separation does give it in horizontal strips
(`isHypSeparated_of_isSeparated_of_abs_im_le`).
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ComplexConjugate

noncomputable section

namespace OCS

/-- Pseudo-hyperbolic separation: `ρ(w, w') ≥ δ` for distinct points of `Λ` in the same open
half-plane.  (Points in opposite half-planes have `ρ ≥ 1` anyway, except for the Lean junk value
`ρ(w, w̄) = 0`, which is why they are excluded.) -/
def IsHypSeparated (Λ : Set ℂ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ w ∈ Λ, ∀ w' ∈ Λ, w ≠ w' → 0 < w.im * w'.im → δ ≤ pseudoHyp w w'

theorem IsHypSeparated.mono {Λ Λ' : Set ℂ} (h : IsHypSeparated Λ) (hΛ' : Λ' ⊆ Λ) :
    IsHypSeparated Λ' := by
  sorry

/-- `σ`-separation (with `σ(z, w) = |z − w|/(1 + |z − w̄|)`, p. 401) implies pseudo-hyperbolic
separation: `σ(z, w) ≥ δ` gives `|z − w| ≥ δ(1 + |z − w̄|) ≥ δ |z − w̄|`. -/
theorem IsSeparated.isHypSeparated {Λ : Set ℂ} (h : IsSeparated Λ) : IsHypSeparated Λ := by
  sorry

/-- Euclidean separation implies pseudo-hyperbolic separation in a horizontal strip. -/
theorem isHypSeparated_of_isSeparated_of_abs_im_le {Λ : Set ℂ} (hsep : IsSeparated Λ) {A : ℝ}
    (hA : ∀ w ∈ Λ, |w.im| ≤ A) : IsHypSeparated Λ := by
  sorry

/-! ## Reflection invariance -/

theorem isSeparated_image_conj {Λ : Set ℂ} (h : IsSeparated Λ) : IsSeparated (conj '' Λ) := by
  sorry

theorem isTwoSidedCarlesonSeq_image_conj {Λ : Set ℂ} (h : IsTwoSidedCarlesonSeq Λ) :
    IsTwoSidedCarlesonSeq (conj '' Λ) := by
  sorry

theorem isBlaschkeSeq_image_conj {Λ : Set ℂ} (h : IsBlaschkeSeq Λ) :
    IsBlaschkeSeq (conj '' Λ) := by
  sorry

theorem isHypSeparated_image_conj {Λ : Set ℂ} (h : IsHypSeparated Λ) :
    IsHypSeparated (conj '' Λ) := by
  sorry

theorem isTwoSidedCarlesonSeq_mono {Λ Λ' : Set ℂ} (h : IsTwoSidedCarlesonSeq Λ) (hΛ' : Λ' ⊆ Λ) :
    IsTwoSidedCarlesonSeq Λ' := by
  sorry

/-! ## The Poisson bound and the Blaschke condition -/

/-- **Poisson bound for Carleson sequences.**  If `∑_{w ∈ Λ ∩ D(x,r)} |Im w| ≤ C r` for all discs
centred on `ℝ`, then `∑_{w ∈ Λ} Im z · Im w / |z − w̄|² ≤ 5C` for every `z ∈ ℂ⁺`. -/
theorem sum_poisson_le_of_carleson {Λ : Set ℂ} (hup : ∀ w ∈ Λ, 0 < w.im) {C : ℝ≥0}
    (hC : ∀ x : ℝ, ∀ r : ℝ, 0 < r →
      (∑' w : ↥(Λ ∩ ball (x : ℂ) r), ENNReal.ofReal |(w : ℂ).im|) ≤ C * ENNReal.ofReal r)
    {z : ℂ} (hz : 0 < z.im) :
    ∑' w : Λ, ENNReal.ofReal (z.im * (w : ℂ).im / ‖z - conj (w : ℂ)‖ ^ 2) ≤ 5 * C := by
  sorry

/-- Separation and the two-sided Carleson condition give the convergence condition of
`blaschkeProd` (for `Λ ∩ ℝ = ∅`). -/
theorem isBlaschkeSeq_of_carleson {Λ : Set ℂ} (hsep : IsSeparated Λ)
    (hC : IsTwoSidedCarlesonSeq Λ) (hreal : ∀ w ∈ Λ, w.im ≠ 0) : IsBlaschkeSeq Λ := by
  sorry

/-- Separation and the two-sided Carleson condition make `F_A = ∏_{λ ∈ Λ} (1 − z/λ) e^{z Re(1/λ)}`
(p. 407) a convergent genus-one product: `∑ |λ|⁻² < ∞` and `∑ |Re(1/λ) − 1/λ| = ∑ |Im λ|/|λ|² < ∞`.
-/
theorem isGenusOneData_re_inv_of_carleson {Λ : Set ℂ} (hsep : IsSeparated Λ)
    (hC : IsTwoSidedCarlesonSeq Λ) (h0 : (0 : ℂ) ∉ Λ) :
    IsGenusOneData Λ (fun w ↦ ((w⁻¹).re : ℂ)) := by
  sorry

/-! ## Lower bounds for `|B|` -/

/-- **`|B|` is bounded below away from its zeros.**  For `Λ ⊆ ℂ⁺` Carleson and `δ > 0` there is
`c > 0` with `|B(z)| ≥ c` whenever `ρ(z, w) ≥ δ` for all `w ∈ Λ`. -/
theorem exists_norm_blaschkeProd_ge {Λ : Set ℂ} (hup : ∀ w ∈ Λ, 0 < w.im) (hB : IsBlaschkeSeq Λ)
    (hC : IsTwoSidedCarlesonSeq Λ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ c : ℝ, 0 < c ∧ ∀ z : ℂ, 0 < z.im → (∀ w ∈ Λ, δ ≤ pseudoHyp z w) →
      c ≤ ‖blaschkeProd Λ z‖ := by
  sorry

/-- **Uniform separation** (Carleson): `∏_{μ ∈ Λ, μ ≠ w} ρ(w, μ) ≥ δ` for all `w ∈ Λ`. -/
theorem exists_uniformSep {Λ : Set ℂ} (hup : ∀ w ∈ Λ, 0 < w.im) (hB : IsBlaschkeSeq Λ)
    (hC : IsTwoSidedCarlesonSeq Λ) (hhyp : IsHypSeparated Λ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ w ∈ Λ, δ ≤ ‖blaschkeProd (Λ \ {w}) w‖ := by
  sorry

/-- `2 Im w |B'(w)| ≥ δ` on `Λ`. -/
theorem exists_two_mul_im_mul_norm_deriv_ge {Λ : Set ℂ} (hup : ∀ w ∈ Λ, 0 < w.im)
    (hB : IsBlaschkeSeq Λ) (hC : IsTwoSidedCarlesonSeq Λ) (hhyp : IsHypSeparated Λ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ w ∈ Λ, δ ≤ 2 * w.im * ‖deriv (blaschkeProd Λ) w‖ := by
  sorry

/-- `|B(z)| ≥ c · inf_{w ∈ Λ} ρ(z, w)` in `ℂ⁺` (the infimum is `0` for empty `Λ`). -/
theorem exists_norm_blaschkeProd_ge_mul_iInf {Λ : Set ℂ} (hup : ∀ w ∈ Λ, 0 < w.im)
    (hB : IsBlaschkeSeq Λ) (hC : IsTwoSidedCarlesonSeq Λ) (hhyp : IsHypSeparated Λ) :
    ∃ c : ℝ, 0 < c ∧ ∀ z : ℂ, 0 < z.im → c * (⨅ w : Λ, pseudoHyp z w) ≤ ‖blaschkeProd Λ z‖ := by
  sorry

end OCS
