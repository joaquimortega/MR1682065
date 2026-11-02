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

/-- **The potential of one Poisson kernel**:
`U_{P_s(·−ξ)}(z) = log|Re z − ξ + i(|Im z| + s)| − log|ξ + is| + Re z · c(s, ξ)`. -/
theorem multU_poissonKer {s : ℝ} (hs : 0 < s) (ξ : ℝ) (z : ℂ) :
    multU (poissonKer s ξ) 0 z =
      Real.log ‖((z.re - ξ : ℝ) : ℂ) + ((|z.im| + s : ℝ) : ℂ) * I‖ -
        Real.log ‖(ξ : ℂ) + (s : ℂ) * I‖ + z.re * poissonConv s ξ := by
  rw [multU, add_zero]
  exact integral_multU_pker hs ξ z

/-- Linearity of `m ↦ U_m` in a constant factor. -/
theorem multU_const_mul (c : ℝ) (m : ℝ → ℝ) (z : ℂ) :
    multU (fun t ↦ c * m t) 0 z = c * multU m 0 z := by
  simp only [multU, add_zero]
  rw [← integral_const_mul]
  congr 1
  funext t
  ring

theorem poissonConv_zero {S : ℝ} (hS : 0 < S) : poissonConv S 0 = 0 := by
  rw [poissonConv_eq hS]
  have : ∀ t : ℝ, poissonKer S 0 t - poissonKer S 0 (-t) = 0 := fun t ↦ by
    simp [poissonKer]
  simp [this]

/-- **`U_1(z) = π|Im z|`** (p. 408; NOTEBOOK N-02). -/
theorem multU_one (z : ℂ) : multU (fun _ ↦ 1) 0 z = Real.pi * |z.im| := by
  have hw : IsMultWeight (fun _ : ℝ ↦ (1 : ℝ)) 1 1 :=
    ⟨measurable_const, one_pos, fun _ ↦ le_rfl, fun _ ↦ le_rfl⟩
  have hk := integrable_multUIntegrand hw z
  set φ : ℝ → ℝ → ℝ := fun S t ↦ Real.pi * S * poissonKer S 0 t with hφ
  have hφ1 : ∀ S, 0 < S → ∀ t, 0 ≤ φ S t ∧ φ S t ≤ 1 := by
    intro S hS t
    have hpi := Real.pi_pos
    have hd : 0 < t ^ 2 + S ^ 2 := by positivity
    have e : φ S t = S ^ 2 / (t ^ 2 + S ^ 2) := by
      simp only [hφ, poissonKer, sub_zero]
      field_simp
    rw [e]
    exact ⟨by positivity, (div_le_one hd).mpr (by nlinarith [sq_nonneg t])⟩
  have hcongr : ∀ S, multUIntegrand (φ S) z = fun t ↦ multUIntegrand (fun _ ↦ 1) z t * φ S t := by
    intro S
    funext t
    simp only [multUIntegrand, mul_one]
  have hlim1 : Tendsto (fun S ↦ multU (φ S) 0 z) atTop (𝓝 (multU (fun _ ↦ 1) 0 z)) := by
    simp only [multU_eq, add_zero]
    refine tendsto_integral_filter_of_dominated_convergence
      (fun t ↦ ‖multUIntegrand (fun _ ↦ 1) z t‖) ?_ ?_ hk.norm ?_
    · refine Eventually.of_forall fun S ↦ ?_
      rw [hcongr S]
      refine hk.aestronglyMeasurable.mul (Measurable.aestronglyMeasurable ?_)
      simp only [hφ, poissonKer]
      fun_prop
    · filter_upwards [eventually_gt_atTop 0] with S hS
      refine ae_of_all _ fun t ↦ ?_
      rw [hcongr S, norm_mul, Real.norm_of_nonneg (hφ1 S hS t).1]
      exact mul_le_of_le_one_right (norm_nonneg _) (hφ1 S hS t).2
    · refine ae_of_all _ fun t ↦ ?_
      simp_rw [hcongr]
      have h1 : Tendsto (fun S ↦ φ S t) atTop (𝓝 1) := by
        refine (tendsto_div_sq_ratio tendsto_inv_atTop_zero (eventually_ne_atTop 0)
          0 0 0 t).congr' ?_
        filter_upwards [eventually_gt_atTop 0] with S hS
        have hpi := Real.pi_pos
        simp only [hφ, poissonKer, sub_zero]
        field_simp
        ring
      have := h1.const_mul (multUIntegrand (fun _ ↦ 1) z t)
      rw [mul_one] at this
      exact this
  have hlim2 : Tendsto (fun S ↦ multU (φ S) 0 z) atTop (𝓝 (Real.pi * |z.im|)) := by
    have h := (tendsto_mul_log_sub_log z.re (abs_nonneg z.im)).const_mul (Real.pi / 2)
    rw [show Real.pi / 2 * (2 * |z.im|) = Real.pi * |z.im| by ring] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with S hS
    rw [hφ, multU_const_mul (Real.pi * S) (poissonKer S 0), multU_poissonKer hS,
      poissonConv_zero hS, log_norm_add_mul_I, log_norm_add_mul_I]
    simp only [sub_zero, mul_zero, add_zero]
    ring_nf
  exact tendsto_nhds_unique hlim1 hlim2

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

/-! ### Uniform sums over separated two-sided Carleson sequences -/

/-- Real summability and a bound on the sum from a bound on the `ℝ≥0∞`-sum. -/
theorem summable_and_tsum_le_of_ofReal {ι : Type*} {f : ι → ℝ} (hf : ∀ i, 0 ≤ f i) {B : ℝ}
    (hB : 0 ≤ B) (h : ∑' i, ENNReal.ofReal (f i) ≤ ENNReal.ofReal B) :
    Summable f ∧ ∑' i, f i ≤ B := by
  have hfin : ∑' i, ENNReal.ofReal (f i) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top h
  have hs : Summable f :=
    (ENNReal.summable_toReal hfin).congr fun i ↦ ENNReal.toReal_ofReal (hf i)
  refine ⟨hs, ?_⟩
  rw [← ENNReal.ofReal_le_ofReal_iff hB, ENNReal.ofReal_tsum_of_nonneg hf hs]
  exact h

/-- The Poisson sums of `Σ_λ (1 + |Im λ|) δ_λ` are bounded uniformly at every height `T ≥ 1`
(M03 `isCarlesonLarge_diracSum`, `IsCarlesonLarge.lintegral_poisson_le`). -/
theorem exists_tsum_poisson_le {Λ : Set ℂ} (hsep : IsSeparated Λ)
    (hC : IsTwoSidedCarlesonSeq Λ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x : ℝ, ∀ T : ℝ, 1 ≤ T →
      ∑' w : Λ, ENNReal.ofReal ((1 + |(w : ℂ).im|) * (T / (‖(w : ℂ) - x‖ ^ 2 + T ^ 2))) ≤
        ENNReal.ofReal K := by
  obtain ⟨K, hK⟩ := isCarlesonLarge_diracSum hsep hC
  have hν := hK Λ subset_rfl (fun w ↦ ENNReal.ofReal (1 + |w.im|)) fun w _ ↦ le_rfl
  refine ⟨3 * K, by positivity, fun x T hT ↦ ?_⟩
  have h := hν.lintegral_poisson_le x hT
  rw [lintegral_diracSum] at h
  have hT0 : 0 < T := by linarith
  calc ∑' w : Λ, ENNReal.ofReal ((1 + |(w : ℂ).im|) * (T / (‖(w : ℂ) - x‖ ^ 2 + T ^ 2)))
      = ∑' w : Λ, ENNReal.ofReal (1 + |(w : ℂ).im|) *
          ENNReal.ofReal (T / (‖(w : ℂ) - x‖ ^ 2 + T ^ 2)) :=
        tsum_congr fun w ↦ ENNReal.ofReal_mul (by positivity)
    _ ≤ 3 * K := h
    _ = ENNReal.ofReal (3 * K) := by
        rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_coe_nnreal]
        norm_num

theorem norm_sub_ofReal_sq (w : ℂ) (t : ℝ) : ‖w - t‖ ^ 2 = (t - w.re) ^ 2 + w.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, sub_zero]
  ring

/-- `P_{h_λ}(t − ξ) ≤ C (1 + |η|)/(|λ − t|² + 1)`. -/
theorem poissonKer_liftHeight_le {A R : ℝ} (hA : 0 < A) (hR : 0 < R) (w : ℂ) (t : ℝ) :
    poissonKer (liftHeight A R w) w.re t ≤
      (1 + 1 / A ^ 2 + (A + R) * (1 + (A ^ 2 + 1) / R ^ 2)) *
        ((1 + |w.im|) * (1 / (‖w - t‖ ^ 2 + 1 ^ 2))) := by
  unfold poissonKer liftHeight
  rw [norm_sub_ofReal_sq]
  have hη2 : w.im ^ 2 = |w.im| ^ 2 := (sq_abs _).symm
  rw [hη2]
  set u := (t - w.re) ^ 2 with hu
  have hu0 : 0 ≤ u := sq_nonneg _
  have hpi := Real.pi_gt_three
  have hc1 : 0 ≤ 1 / A ^ 2 := by positivity
  have hc2 : 0 ≤ (A + R) * (1 + (A ^ 2 + 1) / R ^ 2) := by positivity
  set η := |w.im| with hη
  have hη0 : 0 ≤ η := abs_nonneg _
  have hD : 0 < u + η ^ 2 + 1 ^ 2 := by positivity
  split_ifs with hlow
  · -- low point: height `η + R`
    have h1 : (η + R) / (Real.pi * (u + (η + R) ^ 2)) ≤ (A + R) / (u + R ^ 2) := by
      refine div_le_div₀ (by positivity) (by linarith) (by positivity) ?_
      nlinarith [sq_nonneg η, mul_nonneg hη0 hR.le]
    have h2 : (A + R) / (u + R ^ 2) ≤ (A + R) * (1 + (A ^ 2 + 1) / R ^ 2) / (u + η ^ 2 + 1 ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) hD, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have e : (1 + (A ^ 2 + 1) / R ^ 2) * (u + R ^ 2) =
          u + R ^ 2 + (A ^ 2 + 1) * u / R ^ 2 + (A ^ 2 + 1) := by
        field_simp
        ring
      rw [e]
      have : 0 ≤ (A ^ 2 + 1) * u / R ^ 2 := by positivity
      nlinarith [sq_nonneg η, abs_nonneg w.im]
    calc (η + R) / (Real.pi * (u + (η + R) ^ 2))
        ≤ (A + R) * (1 + (A ^ 2 + 1) / R ^ 2) / (u + η ^ 2 + 1 ^ 2) := h1.trans h2
      _ ≤ (1 + 1 / A ^ 2 + (A + R) * (1 + (A ^ 2 + 1) / R ^ 2)) * (1 + η) /
            (u + η ^ 2 + 1 ^ 2) :=
          div_le_div_of_nonneg_right (by nlinarith) hD.le
      _ = _ := by ring
  · -- high point: height `η ≥ A`
    push Not at hlow
    rw [add_zero]
    have hηA : A ≤ η := hlow
    have hη0' : 0 < η := hA.trans_le hηA
    have h1 : η / (Real.pi * (u + η ^ 2)) ≤ (1 + 1 / A ^ 2) * η / (u + η ^ 2 + 1 ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) hD]
      have hA2 : A ^ 2 ≤ η ^ 2 := by nlinarith
      have key : u + η ^ 2 + 1 ^ 2 ≤ (1 + 1 / A ^ 2) * (u + η ^ 2) := by
        have e : (1 + 1 / A ^ 2) * (u + η ^ 2) = u + η ^ 2 + (u + η ^ 2) / A ^ 2 := by
          field_simp
        rw [e]
        have : 1 ≤ (u + η ^ 2) / A ^ 2 := by
          rw [le_div_iff₀ (by positivity)]; linarith
        linarith
      calc η * (u + η ^ 2 + 1 ^ 2) ≤ η * ((1 + 1 / A ^ 2) * (u + η ^ 2)) :=
            mul_le_mul_of_nonneg_left key hη0
        _ ≤ (1 + 1 / A ^ 2) * η * (Real.pi * (u + η ^ 2)) := by
            have : 0 ≤ (1 + 1 / A ^ 2) * η * (u + η ^ 2) := by positivity
            nlinarith
    calc η / (Real.pi * (u + η ^ 2)) ≤ (1 + 1 / A ^ 2) * η / (u + η ^ 2 + 1 ^ 2) := h1
      _ ≤ (1 + 1 / A ^ 2 + (A + R) * (1 + (A ^ 2 + 1) / R ^ 2)) * (1 + η) /
            (u + η ^ 2 + 1 ^ 2) :=
          div_le_div_of_nonneg_right (mul_le_mul (by linarith) (by linarith) hη0 (by positivity))
            hD.le
      _ = _ := by ring

/-- `Σ_λ P_{h_λ}(t − ξ)` is bounded on `ℝ` for separated two-sided Carleson `Λ`: points with
`|η| < A` are counted in unit boxes (separation), the others are controlled by the Carleson
condition (M03 `IsCarlesonLarge.lintegral_abs_im_ge_le`). -/
theorem exists_tsum_poissonKer_liftHeight_le {Λ : Set ℂ} (hsep : IsSeparated Λ)
    (hC : IsTwoSidedCarlesonSeq Λ) {A R : ℝ} (hA : 0 < A) (hR : 0 < R) :
    ∃ B : ℝ, ∀ t : ℝ, Summable (fun w : Λ ↦ poissonKer (liftHeight A R w) (w : ℂ).re t) ∧
      ∑' w : Λ, poissonKer (liftHeight A R w) (w : ℂ).re t ≤ B := by
  obtain ⟨K, hK0, hK⟩ := exists_tsum_poisson_le hsep hC
  set C := 1 + 1 / A ^ 2 + (A + R) * (1 + (A ^ 2 + 1) / R ^ 2) with hC_def
  have hC0 : 0 ≤ C := by positivity
  refine ⟨C * K, fun t ↦ ?_⟩
  have h : ∑' w : Λ, ENNReal.ofReal (poissonKer (liftHeight A R w) (w : ℂ).re t) ≤
      ENNReal.ofReal (C * K) := by
    calc ∑' w : Λ, ENNReal.ofReal (poissonKer (liftHeight A R w) (w : ℂ).re t)
        ≤ ∑' w : Λ, ENNReal.ofReal C *
            ENNReal.ofReal ((1 + |(w : ℂ).im|) * (1 / (‖(w : ℂ) - t‖ ^ 2 + 1 ^ 2))) :=
          ENNReal.tsum_le_tsum fun w ↦ by
            rw [← ENNReal.ofReal_mul hC0]
            exact ENNReal.ofReal_le_ofReal (poissonKer_liftHeight_le hA hR w t)
      _ = ENNReal.ofReal C *
            ∑' w : Λ, ENNReal.ofReal ((1 + |(w : ℂ).im|) * (1 / (‖(w : ℂ) - t‖ ^ 2 + 1 ^ 2))) :=
          ENNReal.tsum_mul_left
      _ ≤ ENNReal.ofReal C * ENNReal.ofReal K := by
          gcongr
          exact hK t 1 le_rfl
      _ = ENNReal.ofReal (C * K) := (ENNReal.ofReal_mul hC0).symm
  exact summable_and_tsum_le_of_ofReal
    (fun w : Λ ↦ poissonKer_nonneg (liftHeight_pos hA hR (w : ℂ)).le _ _) (by positivity) h

/-- **Superposition**: `(τ − ε)|Im z| − U_m(z) = Σ_λ U_{P_{h_λ}(·−ξ)}(z)` (from `multU_one`,
linearity, and `integral_tsum`). -/
theorem hasSum_multU_poissonKer {Λ : Set ℂ} (hsep : IsSeparated Λ) (hC : IsTwoSidedCarlesonSeq Λ)
    {A R : ℝ} (hA : 0 < A) (hR : 0 < R) (τ ε : ℝ) (z : ℂ) :
    HasSum (fun w : Λ ↦ multU (poissonKer (liftHeight A R w) (w : ℂ).re) 0 z)
      ((τ - ε) * |z.im| - multU (suffWeight τ ε A R Λ) 0 z) := by
  have : Countable Λ := hsep.countable.to_subtype
  obtain ⟨B, hB⟩ := exists_tsum_poissonKer_liftHeight_le hsep hC hA hR
  have hw : IsMultWeight (fun _ : ℝ ↦ (1 : ℝ)) 1 1 :=
    ⟨measurable_const, one_pos, fun _ ↦ le_rfl, fun _ ↦ le_rfl⟩
  have hk := integrable_multUIntegrand hw z
  set k := multUIntegrand (fun _ ↦ (1 : ℝ)) z with hk_def
  set q : Λ → ℝ → ℝ := fun w t ↦ poissonKer (liftHeight A R w) (w : ℂ).re t with hq
  set Q : ℝ → ℝ := fun t ↦ ∑' w : Λ, q w t with hQ
  have hpos : ∀ w : Λ, 0 < liftHeight A R w := fun w ↦ liftHeight_pos hA hR w
  have hqnn : ∀ w t, 0 ≤ q w t := fun w t ↦ poissonKer_nonneg (hpos w).le _ _
  have hqmeas : ∀ w, Measurable (q w) := fun w ↦ (continuous_pker (hpos w) _).measurable
  have hQmeas : Measurable Q := Measurable.tsum hqmeas
  have hQnn : ∀ t, 0 ≤ Q t := fun t ↦ tsum_nonneg (hqnn · t)
  have hmU : ∀ w : Λ, multU (q w) 0 z = ∫ t, k t * q w t := fun w ↦ by
    rw [multU_eq, add_zero]
    congr 1
    funext t
    simp only [multUIntegrand, hk_def, mul_one]
  have hkQ : Integrable fun t ↦ k t * Q t := by
    refine (hk.norm.mul_const B).mono' (hk.aestronglyMeasurable.mul hQmeas.aestronglyMeasurable)
      (ae_of_all _ fun t ↦ ?_)
    rw [norm_mul, Real.norm_of_nonneg (hQnn t)]
    exact mul_le_mul_of_nonneg_left (hB t).2 (norm_nonneg _)
  have hsum : HasSum (fun w : Λ ↦ ∫ t, k t * q w t) (∫ t, k t * Q t) := by
    refine hasSum_integral_of_dominated_convergence (fun w t ↦ ‖k t‖ * q w t)
      (fun w ↦ hk.aestronglyMeasurable.mul (hqmeas w).aestronglyMeasurable)
      (fun w ↦ ae_of_all _ fun t ↦ ?_) (ae_of_all _ fun t ↦ (hB t).1.mul_left _) ?_
      (ae_of_all _ fun t ↦ (hB t).1.hasSum.mul_left (k t))
    · rw [norm_mul, Real.norm_of_nonneg (hqnn w t)]
    · simp_rw [tsum_mul_left]
      refine hkQ.norm.congr (ae_of_all _ fun t ↦ ?_)
      simp only [hQ]
      rw [norm_mul, Real.norm_of_nonneg (hQnn t)]
  have hU : multU (suffWeight τ ε A R Λ) 0 z = (τ - ε) * |z.im| - ∫ t, k t * Q t := by
    rw [multU_eq, add_zero]
    have e : ∀ t, multUIntegrand (suffWeight τ ε A R Λ) z t =
        (τ - ε) / Real.pi * k t - k t * Q t := by
      intro t
      simp only [multUIntegrand, suffWeight, hk_def, hQ, hq]
      ring
    simp_rw [e]
    rw [integral_sub (hk.const_mul _) hkQ, integral_const_mul]
    have h1 : ∫ t, k t = Real.pi * |z.im| := by
      rw [← multU_one z, multU_eq, add_zero]
    rw [h1]
    field_simp
  rw [hU, sub_sub_cancel]
  convert hsum using 1
  funext w
  exact hmU w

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
  have hs : 0 < |w.im| := abs_pos.mpr hw
  rw [multU_poissonKer hs, poissonConv_eq hs]
  have hnorm : Real.log ‖w‖ = Real.log ‖(w.re : ℂ) + ((|w.im| : ℝ) : ℂ) * I‖ := by
    rw [log_norm_add_mul_I, sq_abs, ← log_norm_add_mul_I, Complex.re_add_im]
  have hinv : (w⁻¹).re = w.re / (w.re ^ 2 + |w.im| ^ 2) := by
    rw [Complex.inv_re, Complex.normSq_apply, sq_abs]
    ring
  rw [hnorm, hinv]
  ring

/-- `κ_λ > 0` for `Re λ > 0` (e.g. `λ = 1 + i`): so for `Λ = {1 + i}` the paper's
`h(x) = κ_λ x` is unbounded on `ℝ` (NOTEBOOK N-04 confirmed). -/
theorem integral_poissonKer_sub_pos {s ξ : ℝ} (hs : 0 < s) (hξ : 0 < ξ) :
    0 < ∫ t in (0 : ℝ)..1, (poissonKer s ξ t - poissonKer s ξ (-t)) / t :=
  integral_pker_sub_div_pos hs hξ

end OCS
