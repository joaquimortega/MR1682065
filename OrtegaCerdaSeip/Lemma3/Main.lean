import OrtegaCerdaSeip.Products.Canonical
import OrtegaCerdaSeip.Lemma3.Potential

/-!
# M07 (Lemma 3) — the multiplier `F` and the proof of Lemma 3

See `blueprint/M07_Lemma3.md`, §1.9–§1.13.  Paper, pp. 405–407.

`F(z) = e^{−κz + C + ∑_j E_j(log|·|)} ∏_j (1 − z/γ_j) e^{z/γ_j}` (`multF`).  The exponential
factor realises the paper's choice `log|F| = U + ∑_j ∫_{I_j} log|1 − z/t| dμ(t)` (the linear
term `−κz`) *and* removes the constant `c₀ = ∫ H/t²` (README §4): with this normalisation
`log|F(z)| − U(z) = ∑_j E_j(log|· − z|)` for `z ∉ Γ` (`log_norm_multF_sub_multU`), which is
`−Re G(z)` off `ℝ` and `log dist(z, Γ) + O(1)` for `|Im z| ≤ 1`.

`L = −κz + β + ∑_j (Log(1 − z/γ_j) + z/γ_j)` (`multL`) is a holomorphic logarithm of `F` on
`ℂ ∖ ℝ`, and `V = Im(L + G)` (`multV`, `0` on `ℝ`) is the harmonic conjugate of `U` with
`V(z̄) = −V(z)`; then `L − U − iV = −G` and (3) follows from `|G| ≤ π/(2a|Im z|)`.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ComplexConjugate

noncomputable section

namespace OCS

/-- The zero set `Γ` as a subset of `ℂ`. -/
def multGammaC (m : ℝ → ℝ) : Set ℂ :=
  (fun t : ℝ ↦ (t : ℂ)) '' multGamma m

/-- The additive constant `β = C + ∑_j E_j(log|·|)` (`= C − ∫ H/t²`). -/
def multBeta (m : ℝ → ℝ) (C : ℝ) : ℝ :=
  C + multLogConst m

/-- The multiplier `F(z) = e^{−κz + β} ∏_{γ ∈ Γ} (1 − z/γ) e^{z/γ}`. -/
def multF (m : ℝ → ℝ) (C : ℝ) (z : ℂ) : ℂ :=
  Complex.exp (-(multKappa m : ℂ) * z + multBeta m C) *
    canonicalProd (multGammaC m) (fun w ↦ w⁻¹) z

/-- The logarithm `L(z) = −κz + β + ∑_{γ ∈ Γ} (Log(1 − z/γ) + z/γ)` of `F` on `ℂ ∖ ℝ`. -/
def multL (m : ℝ → ℝ) (C : ℝ) (z : ℂ) : ℂ :=
  -(multKappa m : ℂ) * z + multBeta m C + canonicalLog (multGammaC m) (fun w ↦ w⁻¹) z

/-- The harmonic conjugate `V = Im(L + G)` off `ℝ`, `V = 0` on `ℝ`. -/
def multV (m : ℝ → ℝ) (C : ℝ) (z : ℂ) : ℝ :=
  if z.im = 0 then 0 else (multL m C z + multG m z).im

/-! ## `F` is an entire function with zero set `Γ` -/

theorem multGammaC_eq_range (m : ℝ → ℝ) :
    multGammaC m = range fun j : ℤ ↦ ((multBary m j : ℝ) : ℂ) := by
  rw [multGammaC, multGamma, ← range_comp]
  rfl

theorem injective_multBaryC {m : ℝ → ℝ} {a b : ℝ} (hw : IsMultWeight m a b) :
    Function.Injective fun j : ℤ ↦ ((multBary m j : ℝ) : ℂ) :=
  Complex.ofReal_injective.comp (strictMono_multBary hw).injective

/-- The enumeration `ℤ ≃ Γ`, `j ↦ γ_j`. -/
def multGammaEquiv {m : ℝ → ℝ} {a b : ℝ} (hw : IsMultWeight m a b) : ℤ ≃ multGammaC m :=
  (Equiv.ofInjective _ (injective_multBaryC hw)).trans
    (Set.equivOfEq (multGammaC_eq_range m).symm)

@[simp]
theorem multGammaEquiv_apply {m : ℝ → ℝ} {a b : ℝ} (hw : IsMultWeight m a b) (j : ℤ) :
    (multGammaEquiv hw j : ℂ) = multBary m j := rfl

theorem mem_multGammaC_iff {m : ℝ → ℝ} {z : ℂ} :
    z ∈ multGammaC m ↔ ∃ γ ∈ multGamma m, z = γ := by
  constructor
  · rintro ⟨γ, hγ, rfl⟩; exact ⟨γ, hγ, rfl⟩
  · rintro ⟨γ, hγ, rfl⟩; exact ⟨γ, hγ, rfl⟩

theorem im_eq_zero_of_mem_multGammaC {m : ℝ → ℝ} {z : ℂ} (hz : z ∈ multGammaC m) : z.im = 0 := by
  obtain ⟨γ, _, rfl⟩ := hz; simp

theorem notMem_multGammaC_of_im_ne_zero {m : ℝ → ℝ} {z : ℂ} (hz : z.im ≠ 0) :
    z ∉ multGammaC m := fun h ↦ hz (im_eq_zero_of_mem_multGammaC h)

theorem conj_mem_multGammaC {m : ℝ → ℝ} : ∀ a ∈ multGammaC m, conj a ∈ multGammaC m := by
  rintro _ ⟨γ, hγ, rfl⟩; exact ⟨γ, hγ, by simp⟩

theorem inv_conj_eq : ∀ a ∈ (univ : Set ℂ), (conj a)⁻¹ = conj a⁻¹ := fun a _ ↦ by
  rw [map_inv₀]

theorem isGenusOneData_multGammaC {m : ℝ → ℝ} {a b : ℝ} (hw : IsMultWeight m a b) :
    IsGenusOneData (multGammaC m) (fun w ↦ w⁻¹) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨γ, hγ, h⟩
    exact zero_notMem_multGamma hw (by rw [Complex.ofReal_eq_zero.mp h] at hγ; exact hγ)
  · rw [← (multGammaEquiv hw).summable_iff]
    have := summable_multBary_inv_sq hw
    refine this.congr fun j ↦ ?_
    simp [Function.comp_apply, Complex.norm_real]
  · simp

theorem differentiable_multF {m : ℝ → ℝ} {a b : ℝ} (hw : IsMultWeight m a b) (C : ℝ) :
    Differentiable ℂ (multF m C) := by
  unfold multF
  exact ((differentiable_id.const_mul _).add_const _).cexp.mul
    (differentiable_canonicalProd (isGenusOneData_multGammaC hw))

theorem multF_eq_zero_iff {m : ℝ → ℝ} {a b : ℝ} (hw : IsMultWeight m a b) (C : ℝ) (z : ℂ) :
    multF m C z = 0 ↔ ∃ γ ∈ multGamma m, z = γ := by
  unfold multF
  rw [mul_eq_zero, canonicalProd_eq_zero_iff (isGenusOneData_multGammaC hw), mem_multGammaC_iff]
  simp [Complex.exp_ne_zero]

theorem multF_conj {m : ℝ → ℝ} {a b : ℝ} (hw : IsMultWeight m a b) (C : ℝ) (z : ℂ) :
    multF m C (conj z) = conj (multF m C z) := by
  unfold multF
  rw [canonicalProd_conj (isGenusOneData_multGammaC hw) conj_mem_multGammaC
    (fun a _ ↦ by rw [map_inv₀]), map_mul, ← Complex.exp_conj]
  congr 2
  simp [map_add, map_mul, map_neg, Complex.conj_ofReal]

/-! ## The main identity -/

theorem hasSum_multErr_logDist_all {m : ℝ → ℝ} {a b : ℝ} (hw : IsMultWeight m a b) (C : ℝ)
    {z : ℂ} (hz : z ∉ multGammaC m) :
    HasSum (fun j : ℤ ↦ multErr m (fun t ↦ Real.log ‖(t : ℂ) - z‖) j)
      (Real.log ‖multF m C z‖ - multU m C z) := by
  have hG := isGenusOneData_multGammaC hw
  have hP0 : canonicalProd (multGammaC m) (fun w ↦ w⁻¹) z ≠ 0 :=
    fun h ↦ hz ((canonicalProd_eq_zero_iff hG).mp h)
  -- `log|P|` as a sum over `ℤ`
  have hP := hasSum_log_norm_canonicalProd hG hz
  rw [← (multGammaEquiv hw).hasSum_iff] at hP
  have hP' : HasSum (fun j : ℤ ↦ Real.log ‖1 - z / (multBary m j : ℂ)‖ + z.re / multBary m j)
      (Real.log ‖canonicalProd (multGammaC m) (fun w ↦ w⁻¹) z‖) := by
    refine hP.congr_fun fun j ↦ ?_
    simp only [Function.comp_apply, multGammaEquiv_apply]
    rw [← div_eq_mul_inv, Complex.div_ofReal_re]
  have hU := hasSum_multU hw C z
  have hL : HasSum (fun j ↦ multErr m (fun t ↦ Real.log |t|) j) (multLogConst m) :=
    (summable_multErr_log hw).of_abs.hasSum
  have hc : HasSum (fun j ↦ multLinCoeff m j * z.re) (multKappa m * z.re) :=
    ((summable_multLinCoeff hw).of_abs.hasSum).mul_right z.re
  have hsum := ((hP'.sub hU).add hL).sub hc
  have hF : Real.log ‖multF m C z‖ =
      -multKappa m * z.re + (C + multLogConst m) +
        Real.log ‖canonicalProd (multGammaC m) (fun w ↦ w⁻¹) z‖ := by
    rw [multF, log_norm_exp_mul _ _ _ _ hP0, multBeta]
    simp
  rw [hF]
  convert hsum using 1
  · funext j
    have hzj : z ≠ multBary m j := fun h ↦ hz ⟨multBary m j, ⟨j, rfl⟩, h.symm⟩
    rw [multErr_decomp hw j z hzj]
    ring
  · ring

/-- **Main identity.**  For `z ∉ Γ`: `log|F(z)| − U(z) = ∑_j E_j(log|· − z|)`. -/
theorem log_norm_multF_sub_multU {m : ℝ → ℝ} {a b : ℝ} (hw : IsMultWeight m a b) (C : ℝ)
    {z : ℂ} (hz : z ∉ multGammaC m) :
    Real.log ‖multF m C z‖ - multU m C z =
      ∑' j : ℤ, multErr m (fun t ↦ Real.log ‖(t : ℂ) - z‖) j :=
  (hasSum_multErr_logDist_all hw C hz).tsum_eq.symm

/-- Off `ℝ`: `log|F(z)| − U(z) = −Re G(z)`. -/
theorem log_norm_multF_sub_multU_eq_multG {m : ℝ → ℝ} {a b : ℝ} (hw : IsMultWeight m a b)
    (C : ℝ) {z : ℂ} (hz : z.im ≠ 0) :
    Real.log ‖multF m C z‖ - multU m C z = -(multG m z).re := by
  rw [log_norm_multF_sub_multU hw C (notMem_multGammaC_of_im_ne_zero hz)]
  exact (hasSum_multErr_logDist hw hz).tsum_eq

/-! ## Estimate (2) -/

/-- Near the real axis: `|∑_j E_j(log|· − z|) − log dist(z, Γ)| ≤ K` (`K = K(a, b)`). -/
theorem exists_abs_sum_multErr_sub_log_infDist_le {m : ℝ → ℝ} {a b : ℝ}
    (hw : IsMultWeight m a b) :
    ∃ K : ℝ, ∀ z : ℂ, |z.im| ≤ 1 → z ∉ multGammaC m →
      |(∑' j : ℤ, multErr m (fun t ↦ Real.log ‖(t : ℂ) - z‖) j) -
          Real.log (infDist z (multGammaC m))| ≤ K := by
  sorry

/-- **Estimate (2)**: `|F(z)| e^{−U(z)} ≃ dist(z, Γ)` for `|Im z| ≤ 1`. -/
theorem multF_estimate_two {m : ℝ → ℝ} {a b : ℝ} (hw : IsMultWeight m a b) (C : ℝ) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ z : ℂ, |z.im| ≤ 1 →
      c₁ * infDist z (multGammaC m) ≤ ‖multF m C z‖ * Real.exp (-multU m C z) ∧
      ‖multF m C z‖ * Real.exp (-multU m C z) ≤ c₂ * infDist z (multGammaC m) := by
  sorry

/-! ## The logarithm `L`, the conjugate `V`, estimate (3) -/

theorem differentiableOn_multL {m : ℝ → ℝ} {a b : ℝ} (hw : IsMultWeight m a b) (C : ℝ) :
    DifferentiableOn ℂ (multL m C) {z | z.im ≠ 0} := by
  unfold multL
  have hΩ : IsOpen {z : ℂ | z.im ≠ 0} := isOpen_ne_fun Complex.continuous_im continuous_const
  refine (((differentiable_id.const_mul _).add_const _).differentiableOn).add
    (differentiableOn_canonicalLog (isGenusOneData_multGammaC hw) hΩ fun z hz a ha ↦ ?_)
  exact one_sub_div_mem_slitPlane (im_eq_zero_of_mem_multGammaC ha) hz

theorem exp_multL {m : ℝ → ℝ} {a b : ℝ} (hw : IsMultWeight m a b) (C : ℝ) {z : ℂ}
    (hz : z.im ≠ 0) : Complex.exp (multL m C z) = multF m C z := by
  unfold multL multF
  rw [Complex.exp_add, exp_canonicalLog (isGenusOneData_multGammaC hw)
    fun a ha ↦ one_sub_div_mem_slitPlane (im_eq_zero_of_mem_multGammaC ha) hz]

theorem multL_conj {m : ℝ → ℝ} {a b : ℝ} (hw : IsMultWeight m a b) (C : ℝ) {z : ℂ}
    (hz : z.im ≠ 0) : multL m C (conj z) = conj (multL m C z) := by
  unfold multL
  rw [canonicalLog_conj (isGenusOneData_multGammaC hw) conj_mem_multGammaC
    (fun a _ ↦ by rw [map_inv₀])
    fun a ha ↦ one_sub_div_mem_slitPlane (im_eq_zero_of_mem_multGammaC ha) hz]
  simp [map_add, map_mul, map_neg, Complex.conj_ofReal]

/-- `U + iV = L + G` off `ℝ`. -/
theorem multU_add_I_mul_multV {m : ℝ → ℝ} {a b : ℝ} (hw : IsMultWeight m a b) (C : ℝ) {z : ℂ}
    (hz : z.im ≠ 0) :
    (multU m C z : ℂ) + Complex.I * multV m C z = multL m C z + multG m z := by
  have hre : (multL m C z + multG m z).re = multU m C z := by
    have h1 : (multL m C z).re = Real.log ‖multF m C z‖ := by
      rw [← exp_multL hw C hz, Complex.norm_exp, Real.log_exp]
    have h2 := log_norm_multF_sub_multU_eq_multG hw C hz
    rw [add_re, h1]
    linarith
  have hV : multV m C z = (multL m C z + multG m z).im := by
    rw [multV, ite_eq_right hz]
  apply Complex.ext
  · simp [hre]
  · simp [hV]

theorem multV_conj {m : ℝ → ℝ} {a b : ℝ} (hw : IsMultWeight m a b) (C : ℝ) (z : ℂ) :
    multV m C (conj z) = -multV m C z := by
  by_cases hz : z.im = 0
  · have hz' : ((starRingEnd ℂ) z).im = 0 := by rw [Complex.conj_im, hz, neg_zero]
    rw [multV, multV, ite_eq_left hz, ite_eq_left hz', neg_zero]
  · have hz' : ((starRingEnd ℂ) z).im ≠ 0 := by rw [Complex.conj_im]; exact neg_ne_zero.mpr hz
    rw [multV, multV, ite_eq_right hz, ite_eq_right hz', multL_conj hw C hz, multG_conj, ← map_add,
      Complex.conj_im]

theorem differentiableOn_multU_add_I_mul_multV {m : ℝ → ℝ} {a b : ℝ} (hw : IsMultWeight m a b)
    (C : ℝ) :
    DifferentiableOn ℂ (fun z ↦ (multU m C z : ℂ) + Complex.I * multV m C z) {z | z.im ≠ 0} :=
  ((differentiableOn_multL hw C).add (differentiableOn_multG hw)).congr
    fun _ hz ↦ multU_add_I_mul_multV hw C hz

/-- **Estimate (3)**, with the sharper constant `π/(2a)`: `L − U − iV = −G`. -/
theorem multF_estimate_three {m : ℝ → ℝ} {a b : ℝ} (hw : IsMultWeight m a b) (C : ℝ) {z : ℂ}
    (hz : z.im ≠ 0) :
    ‖multL m C z - multU m C z - Complex.I * multV m C z‖ ≤ Real.pi / (2 * a) / |z.im| := by
  have h : multL m C z - multU m C z - Complex.I * multV m C z = -multG m z := by
    have := multU_add_I_mul_multV hw C hz
    linear_combination -this
  rw [h, norm_neg]
  exact norm_multG_le hw hz

/-! ## Lemma 3 -/

/-- **Lemma 3** (the multiplier lemma, p. 405).  `m ≃ 1` is written `a ≤ m ≤ b` with `a > 0`;
`π ‖1/m‖_∞` is replaced by the (larger or equal) `π / a`. -/
theorem lemma3 {m : ℝ → ℝ} (hm : Measurable m) {a b : ℝ} (ha : 0 < a) (hlow : ∀ t, a ≤ m t)
    (hup : ∀ t, m t ≤ b) (C : ℝ) :
    ∃ (F : ℂ → ℂ) (Γ : Set ℝ), Differentiable ℂ F ∧ (∀ z, F z = 0 ↔ ∃ γ ∈ Γ, z = γ) ∧
      IsSeparated ((fun t : ℝ ↦ (t : ℂ)) '' Γ) ∧ (0 : ℝ) ∉ Γ ∧
      (∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ z : ℂ, |z.im| ≤ 1 →
        c₁ * Metric.infDist z ((fun t : ℝ ↦ (t : ℂ)) '' Γ) ≤ ‖F z‖ * Real.exp (-multU m C z) ∧
        ‖F z‖ * Real.exp (-multU m C z) ≤ c₂ * Metric.infDist z ((fun t : ℝ ↦ (t : ℂ)) '' Γ)) ∧
      ∃ (V : ℂ → ℝ) (L : ℂ → ℂ),
        DifferentiableOn ℂ (fun z ↦ (multU m C z : ℂ) + Complex.I * V z) {z | z.im ≠ 0} ∧
        (∀ z, V ((starRingEnd ℂ) z) = -V z) ∧
        DifferentiableOn ℂ L {z | z.im ≠ 0} ∧ (∀ z, z.im ≠ 0 → Complex.exp (L z) = F z) ∧
        ∀ z, z.im ≠ 0 → ‖L z - multU m C z - Complex.I * V z‖ ≤ Real.pi / a / |z.im| := by
  have hw : IsMultWeight m a b := ⟨hm, ha, hlow, hup⟩
  refine ⟨multF m C, multGamma m, differentiable_multF hw C, multF_eq_zero_iff hw C,
    isSeparated_multGamma hw, zero_notMem_multGamma hw, multF_estimate_two hw C, multV m C,
    multL m C, differentiableOn_multU_add_I_mul_multV hw C, multV_conj hw C,
    differentiableOn_multL hw C, fun z hz ↦ exp_multL hw C hz, fun z hz ↦ ?_⟩
  refine (multF_estimate_three hw C hz).trans ?_
  have hy : 0 < |z.im| := abs_pos.mpr hz
  have : Real.pi / (2 * a) ≤ Real.pi / a := by
    apply div_le_div_of_nonneg_left Real.pi_pos.le ha (by linarith)
  exact div_le_div_of_nonneg_right this hy.le

end OCS
