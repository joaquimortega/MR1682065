import OrtegaCerdaSeip.Sufficiency.HADensity
import OrtegaCerdaSeip.Sufficiency.HAPerturb

/-!
# M13 (Sufficiency) — the function `H_Λ`

See `blueprint/M13_HA.md`.  Paper, pp. 407–408.

For `Λ` separated, two-sided Carleson, with `D⁺(Λ) < τ/π` and `Λ ∩ ℝ = ∅` (after a vertical
shift, M14), we construct an entire `H` vanishing on `Λ` with
`|H(z)| ≤ C e^{(τ−ε)|Im z|}` and `|H'(λ)| ≥ c e^{(τ−ε)|Im λ|}/(1 + |Im λ|)` (`exists_HA`).

1. **Parameters** (`exists_suffParams`): `ε > 0` with `D⁺ < (τ − 4ε)/π`; `A` with
   `δ_A = Σ_{|η| ≥ A} P_{|η|}(· − ξ) ≤ ε/π` (Carleson, `exists_tsum_poissonKer_high_le`); `R` with
   `Σ_{|η| < A} P_{|η|+R}(· − ξ) ≤ (τ − 3ε)/π` (density, `exists_tsum_poissonKer_low_le`).  Then
   `m = suffWeight τ ε A R Λ` satisfies `ε/π ≤ m ≤ (τ − ε)/π` (`isMultWeight_suffWeight`).
2. **Lemma 3** for `U = U_m` (M07: `multF m 0`, zero set `Γ = multGamma m`).
3. **Perturbation of `Γ`** (p. 408): `γ ↦ γ + iδ_γ`, `|δ_γ| ≤ 1/2`, at distance `≥ d` from `Λ`
   (`exists_perturbation`); `F̃ = e^{−κz+β} ∏ (1 − z/(γ + iδ_γ)) e^{z/γ}` (`perturbedF`), which is
   `F ∏ (1 − z/(γ + iδ_γ))/(1 − z/γ)` off `Γ` (`perturbedF_eq_mul_tprod`; the product converges
   absolutely, NOTEBOOK N-05).  `log|F̃| − U = log min(1, dist(z, Γ̃)) + O(1)`
   (`exists_abs_log_norm_perturbedF_sub_le`).
4. **`F_A` with corrected factors** (`suffE`, M12) and `H = F̃ F_A` (`suffH`).
   Upper bound: `log|H| ≤ log|F̃| − U + Φ + U = O(1) + Ψ + (τ − ε)|Im z|` with `Ψ ≤ C` (M12).
   Lower bound at `λ₀`: `H'(λ₀) = F̃(λ₀) F_A'(λ₀)`, `log|F_A'(λ₀)| = Φ(λ₀) − log 2|η₀| + log|B_{Λ∖λ₀}(λ₀)|`
   (M12), uniform separation of `Λ ∩ ℂ^±` (M06, `exists_neg_le_tsum_log_pseudoHyp`) and
   `Ψ(λ₀) ≥ log min(1, 2|η₀|) − C` (M12).
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ComplexConjugate

noncomputable section

namespace OCS

/-! ## Step 1: the parameters `ε, A, R` -/

/-- **`‖δ_A‖_∞ → 0`** (p. 407; by the Carleson condition, NOTEBOOK N-21):
`Σ_{|η| ≥ A} P_{|η|}(t − ξ) ≤ 6K/(πA)`. -/
theorem exists_tsum_poissonKer_high_le {Λ : Set ℂ} (hC : IsTwoSidedCarlesonSeq Λ) {η : ℝ}
    (hη : 0 < η) :
    ∃ A : ℝ, 0 < A ∧ ∀ t : ℝ,
      ∑' w : ↥(Λ ∩ {v : ℂ | A ≤ |v.im|}), poissonKer |(w : ℂ).im| (w : ℂ).re t ≤ η := by
  sorry

/-- **The density estimate** (p. 408, "by the definition of `D⁺(Λ)`"): if `D⁺(Λ) < d < d'`, then
for `R` large `Σ_{|η| < A} P_{|η|+R}(t − ξ) ≤ d'` for all `t`.  (Layer cake for `P_R`, and
`n⁺_A(r) ≤ d(r + r₀)`.) -/
theorem exists_tsum_poissonKer_low_le {Λ : Set ℂ} {A d d' : ℝ} (hA : 0 < A)
    (hd : upperDensity Λ < ENNReal.ofReal d) (hdd' : d < d') :
    ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ R : ℝ, R₀ ≤ R → ∀ t : ℝ,
      ∑' w : ↥(Λ ∩ {v : ℂ | |v.im| < A}), poissonKer (|(w : ℂ).im| + R) (w : ℂ).re t ≤ d' := by
  sorry

/-- **Choice of `ε, A, R`** (pp. 407–408): `ε/π ≤ m = suffWeight τ ε A R Λ` on `ℝ`. -/
theorem exists_suffParams {τ : ℝ} (hτ : 0 < τ) {Λ : Set ℂ} (hC : IsTwoSidedCarlesonSeq Λ)
    (hD : upperDensity Λ < ENNReal.ofReal (τ / Real.pi)) :
    ∃ ε A R : ℝ, 0 < ε ∧ ε < τ ∧ 0 < A ∧ 0 < R ∧
      ∀ t : ℝ, ε / Real.pi ≤ suffWeight τ ε A R Λ t := by
  sorry

/-- `m` is an admissible weight for Lemma 3: `ε/π ≤ m ≤ (τ − ε)/π`, measurable. -/
theorem isMultWeight_suffWeight {τ ε A R : ℝ} {Λ : Set ℂ} (hΛ : Λ.Countable) (hε : 0 < ε)
    (hR : 0 ≤ R) (hm : ∀ t : ℝ, ε / Real.pi ≤ suffWeight τ ε A R Λ t) :
    IsMultWeight (suffWeight τ ε A R Λ) (ε / Real.pi) ((τ - ε) / Real.pi) := by
  sorry

/-! ## Step 3: perturbation of the zeros of `F` -/

/-- The perturbed zeros `Γ̃ = {γ + iδ_γ : γ ∈ Γ}`. -/
def perturbedGammaC (m : ℝ → ℝ) (δ : ℝ → ℝ) : Set ℂ :=
  (fun t : ℝ ↦ (t : ℂ) + (δ t : ℂ) * I) '' multGamma m

/-- `F̃(z) = e^{−κz+β} ∏_{γ ∈ Γ} (1 − z/(γ + iδ_γ)) e^{z/γ}` (the convergence factors of `F` are
kept, so that `F̃/F = ∏ (1 − z/(γ + iδ_γ))/(1 − z/γ)`). -/
def perturbedF (m : ℝ → ℝ) (C : ℝ) (δ : ℝ → ℝ) (z : ℂ) : ℂ :=
  Complex.exp (-(multKappa m : ℂ) * z + multBeta m C) *
    canonicalProd (perturbedGammaC m δ) (fun w ↦ ((w.re⁻¹ : ℝ) : ℂ)) z

/-- **Choice of the perturbation** (p. 408): `|δ_γ| ≤ 1/2` and `dist(γ + iδ_γ, Λ) ≥ d > 0`.
Only Euclidean separation of `Λ` is used (each vertical segment of length 1 meets at most `N`
discs `D(λ, d)` with `2dN < 1`). -/
theorem exists_perturbation (Γ : Set ℝ) {Λ : Set ℂ} (hsep : IsSeparated Λ) :
    ∃ (δ : ℝ → ℝ) (d : ℝ), 0 < d ∧ (∀ t, |δ t| ≤ 1 / 2) ∧
      ∀ γ ∈ Γ, ∀ w ∈ Λ, d ≤ ‖(γ : ℂ) + (δ γ : ℂ) * I - w‖ := by
  sorry

theorem isGenusOneData_perturbedGammaC {m : ℝ → ℝ} {a b : ℝ} (hw : IsMultWeight m a b)
    {δ : ℝ → ℝ} (hδ : ∀ t, |δ t| ≤ 1 / 2) :
    IsGenusOneData (perturbedGammaC m δ) (fun w ↦ ((w.re⁻¹ : ℝ) : ℂ)) := by
  sorry

theorem differentiable_perturbedF {m : ℝ → ℝ} {a b : ℝ} (hw : IsMultWeight m a b)
    {δ : ℝ → ℝ} (hδ : ∀ t, |δ t| ≤ 1 / 2) (C : ℝ) : Differentiable ℂ (perturbedF m C δ) := by
  sorry

/-- The paper's formula `F̃ = F ∏_{γ ∈ Γ} (1 − z/(γ + iδ_γ))/(1 − z/γ)` off `Γ`; the product
converges absolutely (each factor is `1 + O(|z|/γ²)`, NOTEBOOK N-05). -/
theorem perturbedF_eq_mul_tprod {m : ℝ → ℝ} {a b : ℝ} (hw : IsMultWeight m a b)
    {δ : ℝ → ℝ} (hδ : ∀ t, |δ t| ≤ 1 / 2) (C : ℝ) {z : ℂ} (hz : z ∉ multGammaC m) :
    perturbedF m C δ z = multF m C z *
      ∏' γ : multGamma m, (1 - z / (((γ : ℝ) : ℂ) + (δ γ : ℂ) * I)) / (1 - z / ((γ : ℝ) : ℂ)) := by
  sorry

/-- **Estimate (2)–(3) for `F̃`**: `log|F̃(z)| − U(z) = log min(1, dist(z, Γ̃)) + O(1)` off
`Γ ∪ Γ̃` (from `multF_estimate_two`, `log_norm_multF_sub_multU_eq_multG`, `norm_multG_le` and a
second-order estimate of `log|F̃/F|`). -/
theorem exists_abs_log_norm_perturbedF_sub_le {m : ℝ → ℝ} {a b : ℝ} (hw : IsMultWeight m a b)
    {δ : ℝ → ℝ} (hδ : ∀ t, |δ t| ≤ 1 / 2) (C : ℝ) :
    ∃ K : ℝ, ∀ z : ℂ, z ∉ multGammaC m → z ∉ perturbedGammaC m δ →
      |Real.log ‖perturbedF m C δ z‖ - multU m C z -
          Real.log (min 1 (infDist z (perturbedGammaC m δ)))| ≤ K := by
  sorry

/-- Upper bound `|F̃| ≤ K e^U` off `Γ`. -/
theorem exists_norm_perturbedF_le {m : ℝ → ℝ} {a b : ℝ} (hw : IsMultWeight m a b)
    {δ : ℝ → ℝ} (hδ : ∀ t, |δ t| ≤ 1 / 2) (C : ℝ) :
    ∃ K : ℝ, ∀ z : ℂ, z ∉ multGammaC m → ‖perturbedF m C δ z‖ ≤ K * Real.exp (multU m C z) := by
  sorry

/-- Lower bound `|F̃| ≥ c e^U` at distance `≥ d` from `Γ̃` (off `Γ`). -/
theorem exists_norm_perturbedF_ge {m : ℝ → ℝ} {a b : ℝ} (hw : IsMultWeight m a b)
    {δ : ℝ → ℝ} (hδ : ∀ t, |δ t| ≤ 1 / 2) (C : ℝ) {d : ℝ} (hd : 0 < d) :
    ∃ c : ℝ, 0 < c ∧ ∀ z : ℂ, z ∉ multGammaC m → (∀ γ ∈ perturbedGammaC m δ, d ≤ ‖z - γ‖) →
      c * Real.exp (multU m C z) ≤ ‖perturbedF m C δ z‖ := by
  sorry

/-! ## Uniform separation of `Λ ∩ ℂ^±` -/

/-- **`B^±` are interpolating Blaschke products** (p. 408), in the form used:
`Σ_{λ ≠ λ₀, same side} log ρ(λ₀, λ) ≥ −C` for all `λ₀ ∈ Λ`.  From M06 `exists_uniformSep` for
`Λ ∩ ℂ⁺` and for the reflection of `Λ ∩ ℂ⁻`; pseudo-hyperbolic separation comes from
`IsSeparated.isHypSeparated`. -/
theorem exists_neg_le_tsum_log_pseudoHyp {Λ : Set ℂ} (hsep : IsSeparated Λ)
    (hC : IsTwoSidedCarlesonSeq Λ) (hreal : ∀ w ∈ Λ, w.im ≠ 0) :
    ∃ C : ℝ, ∀ w₀ ∈ Λ,
      -C ≤ ∑' w : sameSide Λ w₀, Real.log (pseudoHyp w₀ w) := by
  sorry

/-! ## Step 4: `H_Λ = F̃ F_A` -/

/-- The paper's `F_A` with the corrected convergence factors `c(h_λ, Re λ)` (NOTEBOOK N-04). -/
def suffE (A R : ℝ) (Λ : Set ℂ) : ℂ → ℂ :=
  canonicalProd Λ fun w ↦ (suffConv A R w : ℂ)

/-- `H_Λ = F̃ F_A` (p. 408), for the density `m = suffWeight τ ε A R Λ` and the perturbation `δ`. -/
def suffH (τ ε A R : ℝ) (Λ : Set ℂ) (δ : ℝ → ℝ) (z : ℂ) : ℂ :=
  perturbedF (suffWeight τ ε A R Λ) 0 δ z * suffE A R Λ z

section suffH

variable {τ ε A R d : ℝ} {Λ : Set ℂ} {δ : ℝ → ℝ}

theorem differentiable_suffH (hsep : IsSeparated Λ) (hC : IsTwoSidedCarlesonSeq Λ)
    (hreal : ∀ w ∈ Λ, w.im ≠ 0) (hε : 0 < ε) (hA : 0 < A) (hR : 0 < R)
    (hm : ∀ t : ℝ, ε / Real.pi ≤ suffWeight τ ε A R Λ t) (hδ : ∀ t, |δ t| ≤ 1 / 2) :
    Differentiable ℂ (suffH τ ε A R Λ δ) := by
  sorry

theorem suffH_eq_zero (hsep : IsSeparated Λ) (hC : IsTwoSidedCarlesonSeq Λ)
    (hreal : ∀ w ∈ Λ, w.im ≠ 0) (hA : 0 < A) (hR : 0 < R) {w : ℂ} (hw : w ∈ Λ) :
    suffH τ ε A R Λ δ w = 0 := by
  sorry

/-- **Upper bound** `|H(z)| ≤ C e^{(τ−ε)|Im z|}` on `ℂ` (off the countable set `Λ ∪ Γ ∪ Γ̃` from
`log|F̃| − U ≤ K`, `log|F_A| ≤ Φ` and `Ψ ≤ C`; everywhere by continuity and density). -/
theorem exists_norm_suffH_le (hsep : IsSeparated Λ) (hC : IsTwoSidedCarlesonSeq Λ)
    (hreal : ∀ w ∈ Λ, w.im ≠ 0) (hε : 0 < ε) (hA : 0 < A) (hR : 0 < R)
    (hm : ∀ t : ℝ, ε / Real.pi ≤ suffWeight τ ε A R Λ t) (hδ : ∀ t, |δ t| ≤ 1 / 2) :
    ∃ C : ℝ, ∀ z : ℂ, ‖suffH τ ε A R Λ δ z‖ ≤ C * Real.exp ((τ - ε) * |z.im|) := by
  sorry

/-- **Lower bound** `|H'(λ)| ≥ c e^{(τ−ε)|Im λ|}/(1 + |Im λ|)` on `Λ` (p. 408). -/
theorem exists_norm_deriv_suffH_ge (hsep : IsSeparated Λ) (hC : IsTwoSidedCarlesonSeq Λ)
    (hreal : ∀ w ∈ Λ, w.im ≠ 0) (hε : 0 < ε) (hA : 0 < A) (hR : 0 < R)
    (hm : ∀ t : ℝ, ε / Real.pi ≤ suffWeight τ ε A R Λ t) (hδ : ∀ t, |δ t| ≤ 1 / 2)
    (hd : 0 < d)
    (hδΛ : ∀ γ ∈ multGamma (suffWeight τ ε A R Λ), ∀ w ∈ Λ,
      d ≤ ‖(γ : ℂ) + (δ γ : ℂ) * I - w‖) :
    ∃ c : ℝ, 0 < c ∧ ∀ w ∈ Λ,
      c * Real.exp ((τ - ε) * |w.im|) / (1 + |w.im|) ≤ ‖deriv (suffH τ ε A R Λ δ) w‖ := by
  sorry

end suffH

/-- **The function `H_Λ`** (pp. 407–408), in the form used on p. 410: for `Λ` separated, two-sided
Carleson, `D⁺(Λ) < τ/π` and `Λ ∩ ℝ = ∅`, there are `0 < ε < τ` and an entire `H` vanishing on `Λ`
with `|H(z)| ≤ C e^{(τ−ε)|Im z|}` and `|H'(λ)| ≥ c e^{(τ−ε)|Im λ|}/(1 + |Im λ|)` on `Λ`. -/
theorem exists_HA {τ : ℝ} (hτ : 0 < τ) {Λ : Set ℂ} (hsep : IsSeparated Λ)
    (hC : IsTwoSidedCarlesonSeq Λ) (hD : upperDensity Λ < ENNReal.ofReal (τ / Real.pi))
    (hreal : ∀ w ∈ Λ, w.im ≠ 0) :
    ∃ (H : ℂ → ℂ) (ε C c : ℝ), 0 < ε ∧ ε < τ ∧ 0 < c ∧ Differentiable ℂ H ∧
      (∀ w ∈ Λ, H w = 0) ∧ (∀ z : ℂ, ‖H z‖ ≤ C * Real.exp ((τ - ε) * |z.im|)) ∧
      ∀ w ∈ Λ, c * Real.exp ((τ - ε) * |w.im|) / (1 + |w.im|) ≤ ‖deriv H w‖ := by
  sorry

end OCS
