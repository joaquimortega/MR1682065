import OrtegaCerdaSeip.Defs

/-!
# M06 (Products) — genus-one canonical products

See `blueprint/M06_Products.md`, §1.1–§1.4.

For a set `Z ⊆ ℂ ∖ {0}` with `∑_{a ∈ Z} |a|⁻² < ∞` and convergence factors `c : ℂ → ℂ` with
`∑_{a ∈ Z} |c a − 1/a| < ∞` we define
`P_{Z,c}(z) = ∏_{a ∈ Z} (1 − z/a) e^{z c_a}` (an unconditional `tprod` over the subtype `↥Z`).
This covers the Weierstrass product `c_a = 1/a` (Lemma 3, p. 406) and the paper's
`F_A(z) = ∏ (1 − z/λ) e^{z Re(1/λ)}` (p. 407), for which `∑ |Re(1/λ) − 1/λ| = ∑ |Im λ|/|λ|²`.

Main results: `P` is entire (`differentiable_canonicalProd`), locally uniformly convergent
(`hasProdLocallyUniformlyOn_canonicalProd`), vanishes exactly on `Z` (`canonicalProd_eq_zero_iff`)
with simple zeros (`hasDerivAt_canonicalProd_of_mem`), `log|P| = ∑ (log|1 − z/a| + Re(z c_a))` off
`Z` (`hasSum_log_norm_canonicalProd`); change of convergence factors
(`canonicalProd_congr_factor`), unions (`canonicalProd_union`), conjugation symmetry
(`canonicalProd_conj`), and an explicit logarithm off the "rays" of `Z`
(`canonicalLog`, `exp_canonicalLog`, `differentiableOn_canonicalLog`).
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ComplexConjugate

noncomputable section

namespace OCS

/-! ## Definitions -/

/-- The genus-one factor `(1 − z/a) e^{z c}`. -/
def genusOneFactor (a c z : ℂ) : ℂ :=
  (1 - z / a) * Complex.exp (z * c)

/-- The data of a genus-one canonical product: `0 ∉ Z`, `∑_{a ∈ Z} |a|⁻² < ∞` and
`∑_{a ∈ Z} |c_a − a⁻¹| < ∞`.  (`Z` is then countable and locally finite.) -/
structure IsGenusOneData (Z : Set ℂ) (c : ℂ → ℂ) : Prop where
  zero_notMem : (0 : ℂ) ∉ Z
  summable_inv_sq : Summable fun a : Z ↦ ‖(a : ℂ)‖⁻¹ ^ 2
  summable_sub_inv : Summable fun a : Z ↦ ‖c a - (a : ℂ)⁻¹‖

/-- The canonical product `P_{Z,c}(z) = ∏_{a ∈ Z} (1 − z/a) e^{z c_a}`. -/
def canonicalProd (Z : Set ℂ) (c : ℂ → ℂ) (z : ℂ) : ℂ :=
  ∏' a : Z, genusOneFactor a (c a) z

/-- An explicit logarithm of `P_{Z,c}`: `∑_{a ∈ Z} (Log(1 − z/a) + z c_a)` (principal `Log`).
It is a logarithm of `P` wherever every `1 − z/a` lies in the slit plane. -/
def canonicalLog (Z : Set ℂ) (c : ℂ → ℂ) (z : ℂ) : ℂ :=
  ∑' a : Z, (Complex.log (1 - z / a) + z * c a)

/-! ## The hypotheses -/

theorem IsGenusOneData.mono {Z W : Set ℂ} {c : ℂ → ℂ} (h : IsGenusOneData Z c) (hW : W ⊆ Z) :
    IsGenusOneData W c := by
  sorry

/-- `Z ∪ W` carries genus-one data if `Z` and `W` do. -/
theorem IsGenusOneData.union {Z W : Set ℂ} {c : ℂ → ℂ} (hZ : IsGenusOneData Z c)
    (hW : IsGenusOneData W c) : IsGenusOneData (Z ∪ W) c := by
  sorry

/-- Changing the convergence factors by a summable amount. -/
theorem IsGenusOneData.of_summable_sub {Z : Set ℂ} {c c' : ℂ → ℂ} (h : IsGenusOneData Z c)
    (hc : Summable fun a : Z ↦ ‖c' a - c a‖) : IsGenusOneData Z c' := by
  sorry

/-- A set carrying genus-one data has finitely many points in every ball. -/
theorem IsGenusOneData.finite_inter_ball {Z : Set ℂ} {c : ℂ → ℂ} (h : IsGenusOneData Z c)
    (R : ℝ) : (Z ∩ ball (0 : ℂ) R).Finite := by
  sorry

theorem IsGenusOneData.countable {Z : Set ℂ} {c : ℂ → ℂ} (h : IsGenusOneData Z c) :
    Z.Countable := by
  sorry

/-! ## Convergence, holomorphy, zeros -/

/-- The product converges locally uniformly on `ℂ`. -/
theorem hasProdLocallyUniformlyOn_canonicalProd {Z : Set ℂ} {c : ℂ → ℂ}
    (h : IsGenusOneData Z c) :
    HasProdLocallyUniformlyOn (fun (a : Z) (z : ℂ) ↦ genusOneFactor a (c a) z)
      (canonicalProd Z c) univ := by
  sorry

theorem multipliable_genusOneFactor {Z : Set ℂ} {c : ℂ → ℂ} (h : IsGenusOneData Z c) (z : ℂ) :
    Multipliable fun a : Z ↦ genusOneFactor a (c a) z := by
  sorry

/-- `P_{Z,c}` is entire. -/
theorem differentiable_canonicalProd {Z : Set ℂ} {c : ℂ → ℂ} (h : IsGenusOneData Z c) :
    Differentiable ℂ (canonicalProd Z c) := by
  sorry

/-- The zero set of `P_{Z,c}` is exactly `Z`. -/
theorem canonicalProd_eq_zero_iff {Z : Set ℂ} {c : ℂ → ℂ} (h : IsGenusOneData Z c) {z : ℂ} :
    canonicalProd Z c z = 0 ↔ z ∈ Z := by
  sorry

/-- Splitting off one factor. -/
theorem canonicalProd_eq_mul {Z : Set ℂ} {c : ℂ → ℂ} (h : IsGenusOneData Z c) {a : ℂ}
    (ha : a ∈ Z) (z : ℂ) :
    canonicalProd Z c z = genusOneFactor a (c a) z * canonicalProd (Z \ {a}) c z := by
  sorry

/-- The zeros are simple: `P'(a) = −a⁻¹ e^{a c_a} P_{Z∖{a}}(a) ≠ 0`. -/
theorem hasDerivAt_canonicalProd_of_mem {Z : Set ℂ} {c : ℂ → ℂ} (h : IsGenusOneData Z c) {a : ℂ}
    (ha : a ∈ Z) :
    HasDerivAt (canonicalProd Z c) (-a⁻¹ * Complex.exp (a * c a) * canonicalProd (Z \ {a}) c a)
      a := by
  sorry

theorem deriv_canonicalProd_ne_zero {Z : Set ℂ} {c : ℂ → ℂ} (h : IsGenusOneData Z c) {a : ℂ}
    (ha : a ∈ Z) : deriv (canonicalProd Z c) a ≠ 0 := by
  sorry

/-- `log|P(z)| = ∑_{a ∈ Z} (log|1 − z/a| + Re(z c_a))` for `z ∉ Z`. -/
theorem hasSum_log_norm_canonicalProd {Z : Set ℂ} {c : ℂ → ℂ} (h : IsGenusOneData Z c) {z : ℂ}
    (hz : z ∉ Z) :
    HasSum (fun a : Z ↦ Real.log ‖1 - z / a‖ + (z * c a).re)
      (Real.log ‖canonicalProd Z c z‖) := by
  sorry

/-! ## Algebraic manipulations -/

/-- Changing the convergence factors multiplies `P` by `e^{z ∑ (c'_a − c_a)}`. -/
theorem canonicalProd_congr_factor {Z : Set ℂ} {c c' : ℂ → ℂ} (h : IsGenusOneData Z c)
    (h' : IsGenusOneData Z c') (z : ℂ) :
    canonicalProd Z c' z = Complex.exp (z * ∑' a : Z, (c' a - c a)) * canonicalProd Z c z := by
  sorry

/-- The product over a disjoint union is the product of the products. -/
theorem canonicalProd_union {Z W : Set ℂ} {c : ℂ → ℂ} (hZ : IsGenusOneData Z c)
    (hW : IsGenusOneData W c) (hd : Disjoint Z W) (z : ℂ) :
    canonicalProd (Z ∪ W) c z = canonicalProd Z c z * canonicalProd W c z := by
  sorry

/-- Conjugation symmetry: `P(z̄) = conj P(z)` if `Z` and `c` are symmetric.  For `Z ⊆ ℝ` and real
`c` (Lemma 3) the hypotheses are trivial. -/
theorem canonicalProd_conj {Z : Set ℂ} {c : ℂ → ℂ} (h : IsGenusOneData Z c)
    (hZ : ∀ a ∈ Z, conj a ∈ Z) (hc : ∀ a ∈ Z, c (conj a) = conj (c a)) (z : ℂ) :
    canonicalProd Z c (conj z) = conj (canonicalProd Z c z) := by
  sorry

/-- Multiplication by `e^{αz+β}` adds `Re(αz+β)` to `log|·|`. -/
theorem log_norm_exp_mul (α β z w : ℂ) (hw : w ≠ 0) :
    Real.log ‖Complex.exp (α * z + β) * w‖ = (α * z + β).re + Real.log ‖w‖ := by
  sorry

/-! ## An explicit logarithm off the rays -/

/-- If `a ∈ ℝ` and `z ∉ ℝ`, then `1 − z/a` lies in the slit plane (also for `a = 0`, where
`z/0 = 0`). -/
theorem one_sub_div_mem_slitPlane {a z : ℂ} (ha : a.im = 0) (hz : z.im ≠ 0) :
    1 - z / a ∈ slitPlane := by
  sorry

/-- The series defining `canonicalLog` converges locally uniformly on any open set where all
`1 − z/a` lie in the slit plane, and its sum is holomorphic there. -/
theorem differentiableOn_canonicalLog {Z : Set ℂ} {c : ℂ → ℂ} (h : IsGenusOneData Z c)
    {Ω : Set ℂ} (hΩ : IsOpen Ω) (hslit : ∀ z ∈ Ω, ∀ a ∈ Z, 1 - z / a ∈ slitPlane) :
    DifferentiableOn ℂ (canonicalLog Z c) Ω := by
  sorry

theorem hasSum_canonicalLog {Z : Set ℂ} {c : ℂ → ℂ} (h : IsGenusOneData Z c) (z : ℂ) :
    HasSum (fun a : Z ↦ Complex.log (1 - z / a) + z * c a) (canonicalLog Z c z) := by
  sorry

/-- `exp (canonicalLog Z c z) = P_{Z,c}(z)` whenever every `1 − z/a` lies in the slit plane. -/
theorem exp_canonicalLog {Z : Set ℂ} {c : ℂ → ℂ} (h : IsGenusOneData Z c) {z : ℂ}
    (hslit : ∀ a ∈ Z, 1 - z / a ∈ slitPlane) :
    Complex.exp (canonicalLog Z c z) = canonicalProd Z c z := by
  sorry

/-- Conjugation symmetry of the explicit logarithm. -/
theorem canonicalLog_conj {Z : Set ℂ} {c : ℂ → ℂ} (h : IsGenusOneData Z c)
    (hZ : ∀ a ∈ Z, conj a ∈ Z) (hc : ∀ a ∈ Z, c (conj a) = conj (c a)) {z : ℂ}
    (hslit : ∀ a ∈ Z, 1 - z / a ∈ slitPlane) :
    canonicalLog Z c (conj z) = conj (canonicalLog Z c z) := by
  sorry

end OCS
