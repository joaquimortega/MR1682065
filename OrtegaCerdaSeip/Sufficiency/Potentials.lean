import OrtegaCerdaSeip.Lemma3.Potential
import OrtegaCerdaSeip.Products.BlaschkeCarleson
import OrtegaCerdaSeip.Carleson.Poisson
import OrtegaCerdaSeip.Carleson.Sequences
import OrtegaCerdaSeip.Sufficiency.PoissonIntegrals

/-!
# M12 (Sufficiency) — potentials: Poisson identities, `U_1 = π|Im z|`, and `Φ + U_m`

See `blueprint/M12_Potentials.md`.  Paper, pp. 407–408.

Notation: `λ = ξ + iη ∈ Λ`, `s = |η|`, `P_s(t − ξ) = s/(π((t − ξ)² + s²))` (`poissonKer s ξ t`).

* **Poisson identities** (§1.1–§1.3): `∫ P_s = 1`, the semigroup law `P_b * P_s = P_{b+s}`,
  `∫ log|z − t| P_s(t − ξ) dt = log|Re z − ξ + i(|Im z| + s)|`
  (`integral_log_norm_sub_mul_poissonKer`), and the principal value
  `PV ∫ P_s(t − ξ) dt/t = ξ/(ξ² + s²)`, in the form `poissonConv_eq`.
* **Potentials** (§1.4–§1.5): `U_1(z) = π|Im z|` (`multU_one`), and the potential of one Poisson
  kernel, `U_{P_s(·−ξ)}(z) = log|Re z − ξ + i(|Im z| + s)| − log|ξ + is| + Re z · c(s, ξ)`
  (`multU_poissonKer`), where `c(s, ξ) = ∫ (1 − χ_{[−1,1]}(t)) P_s(t − ξ) dt/t` (`poissonConv`).
* **The density `m`** (§1.6).  Every point `λ` with `|η| < A` is *lifted* to height
  `h_λ = |η| + R` (Poisson smoothing of `w_A` by `P_R`, a deliberate replacement of the paper's
  box average `w_{A,R}`, see the blueprint §3, D1); points with `|η| ≥ A` keep `h_λ = |η|`
  (`liftHeight`).  `m = (τ − ε)/π − Σ_λ P_{h_λ}(· − ξ)` (`suffWeight`).
* **`Φ` and the corrected `F_A`** (§1.7–§1.9).  `suffPhi Λ c z = Σ_λ (log|Re z − ξ + i(|Im z| + |η|)| −
  log|λ| + Re z · c_λ)` is the paper's `Φ = log|F_A/B^±|` (for `F_A` with real convergence factors
  `c_λ`), regularised on `ℝ`.  With the corrected convergence factors `c_λ = c(h_λ, ξ)`
  (`suffConv`; NOTEBOOK N-04), `Ψ = Φ + U_m − (τ − ε)|Im z|` (`suffPsi`) is
  `Σ_λ (T_λ(z) − T_λ(0))` with `T_λ ≤ 0` (`hasSum_suffPsi`, `liftTerm_nonpos`), so `Ψ` is bounded
  above (`suffPsi_le`) and bounded below at the points of `Λ` up to `log min(1, 2|Im λ|)`
  (`suffPsi_ge`).  The paper's two-sided `|Ψ| ≲ 1` is false in general (blueprint §3, E2).
* **Documentation of N-04** (§1.10): for the paper's factors `Re(1/λ)` the one-point difference is
  `Re z · PV ∫_{−1}^{1} P_s(t − ξ) dt/t`, which is `> 0` for `ξ > 0`
  (`paperTerm_sub_multU_poissonKer`, `integral_poissonKer_sub_pos`).
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ComplexConjugate

noncomputable section

namespace OCS

/-! ## Definitions -/

/-- The Poisson kernel of the upper half-plane at the point `ξ + i s`, as a function of `t ∈ ℝ`:
`P_s(t − ξ) = s/(π((t − ξ)² + s²))`.  (Junk value `0` for `s = 0`.) -/
def poissonKer (s ξ t : ℝ) : ℝ :=
  s / (Real.pi * ((t - ξ) ^ 2 + s ^ 2))

/-- `c(s, ξ) = ∫ (1 − χ_{[−1,1]}(t)) P_s(t − ξ) dt / t`: the coefficient of `Re z` in the
potential `U_{P_s(·−ξ)}` of Lemma 3's form, and the corrected convergence factor of `F_A`
(NOTEBOOK N-04). -/
def poissonConv (s ξ : ℝ) : ℝ :=
  ∫ t : ℝ, (1 - (Icc (-1 : ℝ) 1).indicator 1 t) * (t⁻¹ * poissonKer s ξ t)

/-- The lifted height `h_λ = |Im λ| + R` if `|Im λ| < A`, and `h_λ = |Im λ|` otherwise. -/
def liftHeight (A R : ℝ) (w : ℂ) : ℝ :=
  |w.im| + if |w.im| < A then R else 0

/-- The density `m(t) = (τ − ε)/π − Σ_{λ ∈ Λ} P_{h_λ}(t − Re λ)` (the paper's
`m_R = τ − ε − πw_{A,R} − πδ_{A,R}`, normalised as in NOTEBOOK N-02, with the box average replaced
by the lift `h_λ`). -/
def suffWeight (τ ε A R : ℝ) (Λ : Set ℂ) (t : ℝ) : ℝ :=
  (τ - ε) / Real.pi - ∑' w : Λ, poissonKer (liftHeight A R w) (w : ℂ).re t

/-- The corrected convergence factors `c_λ = c(h_λ, Re λ)`. -/
def suffConv (A R : ℝ) (w : ℂ) : ℝ :=
  poissonConv (liftHeight A R w) w.re

/-- The regularised `Φ`:
`Φ_c(z) = Σ_{λ ∈ Λ} (log|Re z − Re λ + i(|Im z| + |Im λ|)| − log|λ| + Re z · c_λ)`.
For `z ∈ ℂ^± ∖ Λ` it is `log|P_{Λ,c}(z)/B^±(z)|` (paper, p. 407), `P_{Λ,c}` the canonical product
with real convergence factors `c`. -/
def suffPhi (Λ : Set ℂ) (c : ℂ → ℝ) (z : ℂ) : ℝ :=
  ∑' w : Λ, (Real.log ‖((z.re - (w : ℂ).re : ℝ) : ℂ) + ((|z.im| + |(w : ℂ).im| : ℝ) : ℂ) * I‖ -
    Real.log ‖(w : ℂ)‖ + z.re * c w)

/-- The points of `Λ ∖ {λ₀}` in the open half-plane of `λ₀`: the zeros of `B^±_{Λ∖{λ₀}}`. -/
def sameSide (Λ : Set ℂ) (w₀ : ℂ) : Set ℂ :=
  (Λ ∩ {v : ℂ | 0 < v.im * w₀.im}) \ {w₀}

/-- `Ψ = Φ + U_m − (τ − ε)|Im z|`, with the corrected factors and the density `m = suffWeight`
(the paper's `Φ + U_{m_R} − (τ − ε)|Im z|`, p. 408). -/
def suffPsi (τ ε A R : ℝ) (Λ : Set ℂ) (z : ℂ) : ℝ :=
  suffPhi Λ (suffConv A R) z + multU (suffWeight τ ε A R Λ) 0 z - (τ - ε) * |z.im|

/-- The one-point term `T_λ(z) = log|Re z − ξ + i(|Im z| + |η|)| − log|Re z − ξ + i(|Im z| + h_λ)|`;
`Ψ(z) = Σ_λ (T_λ(z) − T_λ(0))`. -/
def liftTerm (A R : ℝ) (w z : ℂ) : ℝ :=
  Real.log ‖((z.re - w.re : ℝ) : ℂ) + ((|z.im| + |w.im| : ℝ) : ℂ) * I‖ -
    Real.log ‖((z.re - w.re : ℝ) : ℂ) + ((|z.im| + liftHeight A R w : ℝ) : ℂ) * I‖

/-! ## The Poisson kernel -/

/-- `poissonKer` is the helper kernel `pker` of `PoissonIntegrals.lean`. -/
theorem poissonKer_eq_pker : poissonKer = pker := rfl

theorem poissonKer_nonneg {s : ℝ} (hs : 0 ≤ s) (ξ t : ℝ) : 0 ≤ poissonKer s ξ t :=
  pker_nonneg hs ξ t

theorem poissonKer_le {s : ℝ} (hs : 0 < s) (ξ t : ℝ) : poissonKer s ξ t ≤ 1 / (Real.pi * s) :=
  pker_le hs ξ t

theorem integrable_poissonKer {s : ℝ} (hs : 0 < s) (ξ : ℝ) : Integrable (poissonKer s ξ) :=
  integrable_pker hs ξ

/-- `∫ P_s(t − ξ) dt = 1`. -/
theorem integral_poissonKer {s : ℝ} (hs : 0 < s) (ξ : ℝ) : ∫ t, poissonKer s ξ t = 1 :=
  integral_pker hs ξ

/-- **The semigroup law** `P_b * P_s = P_{b+s}`:
`∫ P_b(t − a) P_s(t − ξ) dt = P_{b+s}(a − ξ)`. -/
theorem integral_poissonKer_mul_poissonKer {b s : ℝ} (hb : 0 < b) (hs : 0 < s) (a ξ : ℝ) :
    ∫ t, poissonKer b a t * poissonKer s ξ t = poissonKer (b + s) ξ a :=
  integral_pker_mul_pker hb hs a ξ

theorem integrable_log_norm_sub_mul_poissonKer {s : ℝ} (hs : 0 < s) (ξ : ℝ) (z : ℂ) :
    Integrable fun t : ℝ ↦ Real.log ‖z - t‖ * poissonKer s ξ t :=
  integrable_log_norm_sub_mul_pker hs ξ z

/-- **Poisson identity** (p. 408, used implicitly):
`∫ log|z − t| P_s(t − ξ) dt = log|Re z − ξ + i(|Im z| + s)|` for every `z ∈ ℂ` (including real
`z`, where the integrand has a logarithmic singularity). -/
theorem integral_log_norm_sub_mul_poissonKer {s : ℝ} (hs : 0 < s) (ξ : ℝ) (z : ℂ) :
    ∫ t : ℝ, Real.log ‖z - t‖ * poissonKer s ξ t =
      Real.log ‖((z.re - ξ : ℝ) : ℂ) + ((|z.im| + s : ℝ) : ℂ) * I‖ :=
  integral_log_norm_sub_mul_pker hs ξ z

/-- **The principal value** `PV ∫ P_s(t − ξ) dt/t = ξ/(ξ² + s²) = Re(1/(ξ + is))`, written as
`c(s, ξ) = ξ/(ξ² + s²) − ∫_0^1 (P_s(t − ξ) − P_s(−t − ξ)) dt/t`; the last integral is
`PV ∫_{−1}^{1} P_s(t − ξ) dt/t`, the paper's `κ_λ` of NOTEBOOK N-04. -/
theorem poissonConv_eq {s : ℝ} (hs : 0 < s) (ξ : ℝ) :
    poissonConv s ξ = ξ / (ξ ^ 2 + s ^ 2) -
      ∫ t in (0 : ℝ)..1, (poissonKer s ξ t - poissonKer s ξ (-t)) / t :=
  pconv_eq hs ξ

/-- `|c(s, ξ) − ξ/(ξ² + s²)| ≤ 11 s/|ξ + is|³` once `|ξ + is| ≥ 2` (mean value theorem on
`[−1, 1]`). -/
theorem abs_poissonConv_sub_le {s : ℝ} (hs : 0 < s) {ξ : ℝ} (hρ : 4 ≤ ξ ^ 2 + s ^ 2) :
    |poissonConv s ξ - ξ / (ξ ^ 2 + s ^ 2)| ≤ 11 * s / Real.sqrt (ξ ^ 2 + s ^ 2) ^ 3 :=
  abs_pconv_sub_le hs hρ

/-! ## Potentials -/

/-- **`U_1(z) = π|Im z|`** (p. 408; NOTEBOOK N-02). -/
theorem multU_one (z : ℂ) : multU (fun _ ↦ 1) 0 z = Real.pi * |z.im| := by
  sorry

/-- **The potential of one Poisson kernel**:
`U_{P_s(·−ξ)}(z) = log|Re z − ξ + i(|Im z| + s)| − log|ξ + is| + Re z · c(s, ξ)`. -/
theorem multU_poissonKer {s : ℝ} (hs : 0 < s) (ξ : ℝ) (z : ℂ) :
    multU (poissonKer s ξ) 0 z =
      Real.log ‖((z.re - ξ : ℝ) : ℂ) + ((|z.im| + s : ℝ) : ℂ) * I‖ -
        Real.log ‖(ξ : ℂ) + (s : ℂ) * I‖ + z.re * poissonConv s ξ := by
  sorry

/-- `0 ≤ h_λ` and `|Im λ| ≤ h_λ ≤ |Im λ| + R`. -/
theorem abs_im_le_liftHeight (A : ℝ) {R : ℝ} (hR : 0 ≤ R) (w : ℂ) :
    |w.im| ≤ liftHeight A R w ∧ liftHeight A R w ≤ |w.im| + R := by
  unfold liftHeight
  split_ifs <;> constructor <;> linarith

theorem liftHeight_pos {A R : ℝ} (hA : 0 < A) (hR : 0 < R) (w : ℂ) : 0 < liftHeight A R w := by
  unfold liftHeight
  split_ifs with h
  · positivity
  · push Not at h
    linarith

/-- `m ≤ (τ − ε)/π`. -/
theorem suffWeight_le (τ ε A : ℝ) {R : ℝ} (hR : 0 ≤ R) (Λ : Set ℂ) (t : ℝ) :
    suffWeight τ ε A R Λ t ≤ (τ - ε) / Real.pi := by
  unfold suffWeight
  have : 0 ≤ ∑' w : Λ, poissonKer (liftHeight A R w) (w : ℂ).re t :=
    tsum_nonneg fun w ↦ poissonKer_nonneg ((abs_nonneg _).trans
      (abs_im_le_liftHeight A hR (w : ℂ)).1) _ _
  linarith

/-- `Σ_λ P_{h_λ}(t − ξ)` is bounded on `ℝ` for separated two-sided Carleson `Λ`: points with
`|η| < A` are counted in unit boxes (separation), the others are controlled by the Carleson
condition (M03 `IsCarlesonLarge.lintegral_abs_im_ge_le`). -/
theorem exists_tsum_poissonKer_liftHeight_le {Λ : Set ℂ} (hsep : IsSeparated Λ)
    (hC : IsTwoSidedCarlesonSeq Λ) {A R : ℝ} (hA : 0 < A) (hR : 0 < R) :
    ∃ B : ℝ, ∀ t : ℝ, Summable (fun w : Λ ↦ poissonKer (liftHeight A R w) (w : ℂ).re t) ∧
      ∑' w : Λ, poissonKer (liftHeight A R w) (w : ℂ).re t ≤ B := by
  sorry

/-- **Superposition**: `(τ − ε)|Im z| − U_m(z) = Σ_λ U_{P_{h_λ}(·−ξ)}(z)` (from `multU_one`,
linearity, and `integral_tsum`). -/
theorem hasSum_multU_poissonKer {Λ : Set ℂ} (hsep : IsSeparated Λ) (hC : IsTwoSidedCarlesonSeq Λ)
    {A R : ℝ} (hA : 0 < A) (hR : 0 < R) (τ ε : ℝ) (z : ℂ) :
    HasSum (fun w : Λ ↦ multU (poissonKer (liftHeight A R w) (w : ℂ).re) 0 z)
      ((τ - ε) * |z.im| - multU (suffWeight τ ε A R Λ) 0 z) := by
  sorry

/-! ## `Φ`, the corrected `F_A`, and `Ψ` -/

/-- The corrected convergence factors define a genus-one product
(`Σ |λ|⁻² < ∞` by M06, and `|c(h_λ, ξ) − 1/λ| ≲ (|η| + R + 1)/|λ|³ + |η|/|λ|²` by
`abs_poissonConv_sub_le`). -/
theorem isGenusOneData_suffConv {Λ : Set ℂ} (hsep : IsSeparated Λ) (hC : IsTwoSidedCarlesonSeq Λ)
    (hreal : ∀ w ∈ Λ, w.im ≠ 0) {A R : ℝ} (hA : 0 < A) (hR : 0 < R) :
    IsGenusOneData Λ (fun w ↦ (suffConv A R w : ℂ)) := by
  sorry

/-- The series defining `Φ_c` converges absolutely for genus-one data with real factors. -/
theorem summable_suffPhi {Λ : Set ℂ} {c : ℂ → ℝ} (h : IsGenusOneData Λ (fun w ↦ (c w : ℂ)))
    (hreal : ∀ w ∈ Λ, w.im ≠ 0) (z : ℂ) :
    Summable fun w : Λ ↦ Real.log ‖((z.re - (w : ℂ).re : ℝ) : ℂ) +
        ((|z.im| + |(w : ℂ).im| : ℝ) : ℂ) * I‖ - Real.log ‖(w : ℂ)‖ + z.re * c w := by
  sorry

/-- `log|P_{Λ,c}(z)| ≤ Φ_c(z)` off `Λ`: termwise, `|z − λ| ≤ |Re z − ξ + i(|Im z| + |η|)|`.
(In `ℂ^±` the difference is `log|B^±(z)| ≤ 0`, the paper's `Φ = log|F_A/B^±|`.) -/
theorem log_norm_canonicalProd_le_suffPhi {Λ : Set ℂ} {c : ℂ → ℝ}
    (h : IsGenusOneData Λ (fun w ↦ (c w : ℂ))) (hreal : ∀ w ∈ Λ, w.im ≠ 0) {z : ℂ} (hz : z ∉ Λ) :
    Real.log ‖canonicalProd Λ (fun w ↦ (c w : ℂ)) z‖ ≤ suffPhi Λ c z := by
  sorry

/-- **`|P'(λ₀)|` in terms of `Φ`**: for `λ₀ ∈ Λ`,
`log|P'_{Λ,c}(λ₀)| = Φ_c(λ₀) − log(2|Im λ₀|) + Σ_{λ ≠ λ₀ on the side of λ₀} log ρ(λ₀, λ)`,
the last sum being `log|B^±_{Λ∖{λ₀}}(λ₀)|`. -/
theorem log_norm_deriv_canonicalProd {Λ : Set ℂ} {c : ℂ → ℝ}
    (h : IsGenusOneData Λ (fun w ↦ (c w : ℂ))) (hreal : ∀ w ∈ Λ, w.im ≠ 0) {w₀ : ℂ}
    (hw₀ : w₀ ∈ Λ) :
    Real.log ‖deriv (canonicalProd Λ (fun w ↦ (c w : ℂ))) w₀‖ =
      suffPhi Λ c w₀ - Real.log (2 * |w₀.im|) +
        ∑' w : sameSide Λ w₀, Real.log (pseudoHyp w₀ w) := by
  sorry

/-- `T_λ ≤ 0` (the lift only increases the height). -/
theorem liftTerm_nonpos (A : ℝ) {R : ℝ} (hR : 0 ≤ R) {w : ℂ} (hw : w.im ≠ 0) (z : ℂ) :
    liftTerm A R w z ≤ 0 := by
  unfold liftTerm
  rw [log_norm_add_mul_I, log_norm_add_mul_I, sub_nonpos]
  have h1 : 0 < |z.im| + |w.im| := by positivity
  have h2 := (abs_im_le_liftHeight A hR w).1
  gcongr

/-- **The main identity** (the corrected form of "`h = constant`", p. 408):
`Ψ(z) = Σ_λ (T_λ(z) − T_λ(0))`, for any `τ, ε`.  The coefficients of `Re z` cancel termwise
because the convergence factors are `c(h_λ, ξ)`, and `(τ − ε)|Im z|` cancels against
`(τ − ε)/π · U_1`. -/
theorem hasSum_suffPsi {Λ : Set ℂ} (hsep : IsSeparated Λ) (hC : IsTwoSidedCarlesonSeq Λ)
    (hreal : ∀ w ∈ Λ, w.im ≠ 0) {A R : ℝ} (hA : 0 < A) (hR : 0 < R) (τ ε : ℝ) (z : ℂ) :
    HasSum (fun w : Λ ↦ liftTerm A R w z - liftTerm A R w 0) (suffPsi τ ε A R Λ z) := by
  sorry

/-- **Upper bound** `Ψ ≤ C` on `ℂ` (`C = −Σ_λ T_λ(0) = Σ_{|η| < A} log(|ξ + i(|η| + R)|/|λ|)`). -/
theorem suffPsi_le {Λ : Set ℂ} (hsep : IsSeparated Λ) (hC : IsTwoSidedCarlesonSeq Λ)
    (hreal : ∀ w ∈ Λ, w.im ≠ 0) {A R : ℝ} (hA : 0 < A) (hR : 0 < R) (τ ε : ℝ) :
    ∃ C : ℝ, ∀ z : ℂ, suffPsi τ ε A R Λ z ≤ C := by
  sorry

/-- **Lower bound on `Λ`**: `Ψ(λ₀) ≥ log min(1, 2|Im λ₀|) − C`.  The self-term gives
`log(2|η₀|/(2|η₀| + R))`; the other terms are summed using `|λ₀ − λ*| ≥ |λ₀ − λ|` (Euclidean
separation) and the count of points with `|η| < A` in unit boxes.  (No uniform two-sided bound
`|Ψ| ≲ 1` holds when `inf |Im λ| = 0`.) -/
theorem suffPsi_ge {Λ : Set ℂ} (hsep : IsSeparated Λ) (hC : IsTwoSidedCarlesonSeq Λ)
    (hreal : ∀ w ∈ Λ, w.im ≠ 0) {A R : ℝ} (hA : 0 < A) (hR : 0 < R) (τ ε : ℝ) :
    ∃ C : ℝ, ∀ w₀ ∈ Λ, Real.log (min 1 (2 * |w₀.im|)) - C ≤ suffPsi τ ε A R Λ w₀ := by
  sorry

/-! ## NOTEBOOK N-04: the paper's convergence factors -/

/-- For the paper's factor `Re(1/λ)` and the unlifted kernel `P_{|η|}`, the one-point contribution
to `h = Φ + U_m − (τ − ε)|Im z|` is `Re z · κ_λ`, `κ_λ = PV ∫_{−1}^{1} P_{|η|}(t − ξ) dt/t`. -/
theorem paperTerm_sub_multU_poissonKer {w : ℂ} (hw : w.im ≠ 0) (z : ℂ) :
    (Real.log ‖((z.re - w.re : ℝ) : ℂ) + ((|z.im| + |w.im| : ℝ) : ℂ) * I‖ - Real.log ‖w‖ +
        z.re * (w⁻¹).re) - multU (poissonKer |w.im| w.re) 0 z =
      z.re * ∫ t in (0 : ℝ)..1, (poissonKer |w.im| w.re t - poissonKer |w.im| w.re (-t)) / t := by
  sorry

/-- `κ_λ > 0` for `Re λ > 0` (e.g. `λ = 1 + i`): so for `Λ = {1 + i}` the paper's
`h(x) = κ_λ x` is unbounded on `ℝ` (NOTEBOOK N-04 confirmed). -/
theorem integral_poissonKer_sub_pos {s ξ : ℝ} (hs : 0 < s) (hξ : 0 < ξ) :
    0 < ∫ t in (0 : ℝ)..1, (poissonKer s ξ t - poissonKer s ξ (-t)) / t :=
  integral_pker_sub_div_pos hs hξ

end OCS
