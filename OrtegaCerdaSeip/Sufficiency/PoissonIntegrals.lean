import Mathlib

/-!
# M12 helpers — explicit integrals against the Poisson kernel of the upper half-plane

See `blueprint/M12_Potentials.md`, §1.1–§1.4.  Everything here is stated for the explicit kernel
`pker s ξ t = s/(π((t − ξ)² + s²))`, which is definitionally `OCS.poissonKer`.

* `integral_pker_mul_pker`: the semigroup law `P_b * P_s = P_{b+s}` (an explicit real primitive
  for `a ≠ ξ`, then continuity in `a`);
* `integrable_log_norm_sub_mul_pker`: `log|z − t| P_s(t − ξ)` is integrable;
* `integral_log_norm_sub_mul_pker`: the Poisson identity
  `∫ log|z − t| P_s(t − ξ) dt = log|Re z − ξ + i(|Im z| + s)|` (Tonelli in the height, then the
  limit at infinite height).
-/

open MeasureTheory Set Filter Topology

noncomputable section

namespace OCS

/-- The Poisson kernel `P_s(t − ξ)` (definitionally equal to `OCS.poissonKer`). -/
def pker (s ξ t : ℝ) : ℝ :=
  s / (Real.pi * ((t - ξ) ^ 2 + s ^ 2))

theorem log_norm_add_mul_I (x y : ℝ) :
    Real.log ‖(x : ℂ) + (y : ℂ) * Complex.I‖ = Real.log (x ^ 2 + y ^ 2) / 2 := by
  rw [Complex.norm_add_mul_I, Real.log_sqrt (by positivity)]

/-! ## Elementary limits -/

theorem tendsto_div_sq_ratio {l : Filter ℝ} (hl : Tendsto (fun t : ℝ ↦ t⁻¹) l (𝓝 0))
    (hl0 : ∀ᶠ t in l, t ≠ 0) (a b c d : ℝ) :
    Tendsto (fun t : ℝ ↦ ((t - a) ^ 2 + b ^ 2) / ((t - c) ^ 2 + d ^ 2)) l (𝓝 1) := by
  have key : Tendsto (fun t : ℝ ↦ ((1 - a * t⁻¹) ^ 2 + (b * t⁻¹) ^ 2) /
      ((1 - c * t⁻¹) ^ 2 + (d * t⁻¹) ^ 2)) l
      (𝓝 (((1 - a * 0) ^ 2 + (b * 0) ^ 2) / ((1 - c * 0) ^ 2 + (d * 0) ^ 2))) := by
    refine Tendsto.div ?_ ?_ (by norm_num)
    · exact (((tendsto_const_nhds.sub (hl.const_mul a)).pow 2).add ((hl.const_mul b).pow 2))
    · exact (((tendsto_const_nhds.sub (hl.const_mul c)).pow 2).add ((hl.const_mul d).pow 2))
  simp only [mul_zero, sub_zero, one_pow, zero_pow two_ne_zero, add_zero, div_one] at key
  refine key.congr' ?_
  filter_upwards [hl0] with t ht
  field_simp

theorem tendsto_log_sub_log {l : Filter ℝ} (hl : Tendsto (fun t : ℝ ↦ t⁻¹) l (𝓝 0))
    (hl' : Tendsto (fun t : ℝ ↦ |t|) l atTop) (a b c d : ℝ) :
    Tendsto (fun t : ℝ ↦ Real.log ((t - a) ^ 2 + b ^ 2) - Real.log ((t - c) ^ 2 + d ^ 2)) l
      (𝓝 0) := by
  have hev : ∀ᶠ t in l, |a| + |c| + 1 < |t| := hl'.eventually_gt_atTop _
  have hl0 : ∀ᶠ t in l, t ≠ 0 := by
    filter_upwards [hev] with t ht
    rintro rfl
    simp at ht
    linarith [abs_nonneg a, abs_nonneg c]
  have h := (tendsto_div_sq_ratio hl hl0 a b c d).log one_ne_zero
  rw [Real.log_one] at h
  refine h.congr' ?_
  filter_upwards [hev] with t ht
  have h1 : 0 < (t - a) ^ 2 + b ^ 2 := by
    have : t - a ≠ 0 := by
      intro h0
      have : t = a := by linarith
      rw [this] at ht
      linarith [abs_nonneg c]
    positivity
  have h2 : 0 < (t - c) ^ 2 + d ^ 2 := by
    have : t - c ≠ 0 := by
      intro h0
      have : t = c := by linarith
      rw [this] at ht
      linarith [abs_nonneg a]
    positivity
  rw [Real.log_div h1.ne' h2.ne']

theorem tendsto_log_sub_log_atTop (a b c d : ℝ) :
    Tendsto (fun t : ℝ ↦ Real.log ((t - a) ^ 2 + b ^ 2) - Real.log ((t - c) ^ 2 + d ^ 2)) atTop
      (𝓝 0) :=
  tendsto_log_sub_log tendsto_inv_atTop_zero
    (tendsto_abs_atTop_atTop.comp tendsto_id) a b c d

theorem tendsto_log_sub_log_atBot (a b c d : ℝ) :
    Tendsto (fun t : ℝ ↦ Real.log ((t - a) ^ 2 + b ^ 2) - Real.log ((t - c) ^ 2 + d ^ 2)) atBot
      (𝓝 0) :=
  tendsto_log_sub_log tendsto_inv_atBot_zero
    (tendsto_abs_atBot_atTop.comp tendsto_id) a b c d

theorem tendsto_arctan_sub_div_atTop {b : ℝ} (hb : 0 < b) (a : ℝ) :
    Tendsto (fun t : ℝ ↦ Real.arctan ((t - a) / b)) atTop (𝓝 (Real.pi / 2)) := by
  have h : Tendsto (fun t : ℝ ↦ (t - a) / b) atTop atTop :=
    (tendsto_atTop_add_const_right _ (-a) tendsto_id).atTop_div_const hb |>.congr
      (fun t ↦ by simp [sub_eq_add_neg])
  exact (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp h

theorem tendsto_arctan_sub_div_atBot {b : ℝ} (hb : 0 < b) (a : ℝ) :
    Tendsto (fun t : ℝ ↦ Real.arctan ((t - a) / b)) atBot (𝓝 (-(Real.pi / 2))) := by
  have h : Tendsto (fun t : ℝ ↦ (t - a) / b) atBot atBot :=
    (tendsto_atBot_add_const_right _ (-a) tendsto_id).atBot_div_const hb |>.congr
      (fun t ↦ by simp [sub_eq_add_neg])
  exact (Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp h

/-! ## The Poisson kernel -/

theorem pker_eq_cauchyPDFReal {s : ℝ} (hs : 0 ≤ s) (ξ : ℝ) :
    pker s ξ = ProbabilityTheory.cauchyPDFReal ξ s.toNNReal := by
  funext t
  rw [ProbabilityTheory.cauchyPDFReal_def, pker, Real.coe_toNNReal _ hs]
  simp only [div_eq_mul_inv, mul_inv]
  ring

theorem pker_nonneg {s : ℝ} (hs : 0 ≤ s) (ξ t : ℝ) : 0 ≤ pker s ξ t :=
  div_nonneg hs (by positivity)

theorem pker_pos {s : ℝ} (hs : 0 < s) (ξ t : ℝ) : 0 < pker s ξ t :=
  div_pos hs (by positivity)

theorem pker_le {s : ℝ} (hs : 0 < s) (ξ t : ℝ) : pker s ξ t ≤ 1 / (Real.pi * s) := by
  rw [pker, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_nonneg Real.pi_pos.le (sq_nonneg (t - ξ))]

theorem continuous_pker {s : ℝ} (hs : 0 < s) (ξ : ℝ) : Continuous (pker s ξ) := by
  unfold pker
  exact continuous_const.div (by fun_prop) (fun t ↦ by positivity)

theorem integrable_pker {s : ℝ} (hs : 0 < s) (ξ : ℝ) : Integrable (pker s ξ) := by
  rw [pker_eq_cauchyPDFReal hs.le]
  exact ProbabilityTheory.integrable_cauchyPDFReal ξ

theorem integral_pker {s : ℝ} (hs : 0 < s) (ξ : ℝ) : ∫ t, pker s ξ t = 1 := by
  rw [pker_eq_cauchyPDFReal hs.le]
  exact ProbabilityTheory.integral_cauchyPDFReal_eq_one ξ (by simpa using hs)

/-! ## Derivatives of the elementary primitives -/

theorem hasDerivAt_log_sq_add (a b t : ℝ) (h : (t - a) ^ 2 + b ^ 2 ≠ 0) :
    HasDerivAt (fun t ↦ Real.log ((t - a) ^ 2 + b ^ 2)) (2 * (t - a) / ((t - a) ^ 2 + b ^ 2)) t := by
  have := ((((hasDerivAt_id' t).sub_const a).pow 2).add_const (b ^ 2)).log h
  refine this.congr_deriv ?_
  simp only [Pi.pow_apply]
  push_cast
  ring

theorem hasDerivAt_arctan_sub_div (a : ℝ) {b : ℝ} (hb : b ≠ 0) (t : ℝ) :
    HasDerivAt (fun t ↦ Real.arctan ((t - a) / b)) (b / ((t - a) ^ 2 + b ^ 2)) t := by
  have := (((hasDerivAt_id' t).sub_const a).div_const b).arctan
  refine this.congr_deriv ?_
  field_simp
  ring

/-! ## The semigroup law -/

theorem semigroup_poly (t a ξ b s : ℝ) :
    (-2 * (a - ξ) * (t - a) + (a - ξ) ^ 2 - b ^ 2 + s ^ 2) * ((t - ξ) ^ 2 + s ^ 2) +
      (2 * (a - ξ) * (t - ξ) + (a - ξ) ^ 2 + b ^ 2 - s ^ 2) * ((t - a) ^ 2 + b ^ 2) =
    ((a - ξ) ^ 2 + (b - s) ^ 2) * ((a - ξ) ^ 2 + (b + s) ^ 2) := by ring

theorem integrable_pker_mul_pker {b s : ℝ} (hb : 0 < b) (hs : 0 < s) (a ξ : ℝ) :
    Integrable fun t ↦ pker b a t * pker s ξ t := by
  refine ((integrable_pker hs ξ).const_mul (1 / (Real.pi * b))).mono'
    ((continuous_pker hb a).mul (continuous_pker hs ξ)).aestronglyMeasurable
    (ae_of_all _ fun t ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (pker_nonneg hb.le _ _) (pker_nonneg hs.le _ _))]
  exact mul_le_mul_of_nonneg_right (pker_le hb a t) (pker_nonneg hs.le _ _)

theorem integral_pker_mul_pker_of_ne {b s : ℝ} (hb : 0 < b) (hs : 0 < s) {a ξ : ℝ}
    (hne : a ≠ ξ) : ∫ t, pker b a t * pker s ξ t = pker (b + s) ξ a := by
  set u := a - ξ with hu
  have hu0 : u ≠ 0 := sub_ne_zero.mpr hne
  set M := u ^ 2 + (b - s) ^ 2 with hM_def
  set N := u ^ 2 + (b + s) ^ 2 with hN_def
  have hM : 0 < M := by positivity
  have hN : 0 < N := by positivity
  have hpi := Real.pi_pos
  set K := b * s / (Real.pi ^ 2 * M * N) with hK
  set K1 := (u ^ 2 - b ^ 2 + s ^ 2) / b with hK1
  set K2 := (u ^ 2 + b ^ 2 - s ^ 2) / s with hK2
  set G : ℝ → ℝ := fun t ↦ K * (-u * (Real.log ((t - a) ^ 2 + b ^ 2) -
      Real.log ((t - ξ) ^ 2 + s ^ 2)) + K1 * Real.arctan ((t - a) / b) +
      K2 * Real.arctan ((t - ξ) / s)) with hG
  have hderiv : ∀ t, HasDerivAt G (pker b a t * pker s ξ t) t := by
    intro t
    have hQ1 : 0 < (t - a) ^ 2 + b ^ 2 := by positivity
    have hQ2 : 0 < (t - ξ) ^ 2 + s ^ 2 := by positivity
    have h := (((((hasDerivAt_log_sq_add a b t hQ1.ne').sub
      (hasDerivAt_log_sq_add ξ s t hQ2.ne')).const_mul (-u)).add
      ((hasDerivAt_arctan_sub_div a hb.ne' t).const_mul K1)).add
      ((hasDerivAt_arctan_sub_div ξ hs.ne' t).const_mul K2)).const_mul K
    convert h using 1
    have hpoly := semigroup_poly t a ξ b s
    rw [← hu] at hpoly
    simp only [pker, hK, hK1, hK2]
    field_simp
    linear_combination (b * s * Real.pi ^ 2) * hpoly
  have htop : Tendsto G atTop (𝓝 (K * (-u * 0 + K1 * (Real.pi / 2) + K2 * (Real.pi / 2)))) :=
    ((((tendsto_log_sub_log_atTop a b ξ s).const_mul (-u)).add
      ((tendsto_arctan_sub_div_atTop hb a).const_mul K1)).add
      ((tendsto_arctan_sub_div_atTop hs ξ).const_mul K2)).const_mul K
  have hbot : Tendsto G atBot
      (𝓝 (K * (-u * 0 + K1 * (-(Real.pi / 2)) + K2 * (-(Real.pi / 2))))) :=
    ((((tendsto_log_sub_log_atBot a b ξ s).const_mul (-u)).add
      ((tendsto_arctan_sub_div_atBot hb a).const_mul K1)).add
      ((tendsto_arctan_sub_div_atBot hs ξ).const_mul K2)).const_mul K
  rw [integral_of_hasDerivAt_of_tendsto hderiv (integrable_pker_mul_pker hb hs a ξ) hbot htop]
  simp only [pker, hK, hK1, hK2]
  rw [← hu, ← hN_def]
  field_simp
  ring

theorem continuous_integral_pker_mul_pker {b s : ℝ} (hb : 0 < b) (hs : 0 < s) (ξ : ℝ) :
    Continuous fun a ↦ ∫ t, pker b a t * pker s ξ t := by
  refine continuous_of_dominated (bound := fun t ↦ 1 / (Real.pi * b) * pker s ξ t)
    (fun a ↦ ((continuous_pker hb a).mul (continuous_pker hs ξ)).aestronglyMeasurable)
    (fun a ↦ ae_of_all _ fun t ↦ ?_) ((integrable_pker hs ξ).const_mul _)
    (ae_of_all _ fun t ↦ ?_)
  · rw [Real.norm_of_nonneg (mul_nonneg (pker_nonneg hb.le _ _) (pker_nonneg hs.le _ _))]
    exact mul_le_mul_of_nonneg_right (pker_le hb a t) (pker_nonneg hs.le _ _)
  · unfold pker
    exact (continuous_const.div (by fun_prop) (fun a ↦ by positivity)).mul continuous_const

/-- **The semigroup law** `∫ P_b(t − a) P_s(t − ξ) dt = P_{b+s}(a − ξ)`. -/
theorem integral_pker_mul_pker {b s : ℝ} (hb : 0 < b) (hs : 0 < s) (a ξ : ℝ) :
    ∫ t, pker b a t * pker s ξ t = pker (b + s) ξ a := by
  have hR : Continuous fun a ↦ pker (b + s) ξ a := continuous_pker (by linarith) ξ
  have h := Continuous.ext_on (dense_compl_singleton ξ)
    (continuous_integral_pker_mul_pker hb hs ξ) hR
    (fun a ha ↦ integral_pker_mul_pker_of_ne hb hs ha)
  exact congrFun h a

end OCS
