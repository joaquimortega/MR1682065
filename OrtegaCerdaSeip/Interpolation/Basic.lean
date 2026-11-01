import OrtegaCerdaSeip.Bernstein.PhragmenLindelof

/-!
# M09 (Interpolation) — Interpolation constants, Beurling's Lemma 1, shifts, half-planes

See `blueprint/M09_InterpBasics.md`, §1.1–§1.5.

* Elementary facts about `IsInterpolatingWithConst τ Λ K` (p. 403): `K ≥ 0`, `K ≥ 1` for non-empty
  `Λ`, the Lean junk value `K(∅) = 0`, monotonicity in `K` and in `Λ` (for non-empty sets).
* **`beurling_lemma1`** (Beurling's Lemma 1, p. 403; quoted without proof in the paper): add
  `(a(x) − f(x)) φ/φ(x)` to an interpolant on `Λ`.  Statement exactly as in
  `comparator/statements.lean`.
* Reflection `z ↦ z̄` and vertical shifts `Λ ↦ Λ + ia` (pp. 403, 407), with explicit constants.
* Restriction to `H^∞` of the half-planes `ℂ⁺_a = {Im z > a}`, `ℂ⁻_a = {Im z < a}` (p. 403):
  `g = f e^{iτz}` (resp. `f e^{-iτz}`), bounded by `K e^{2τ|a|} sup|c|`.

The existence of an interpolation constant (open mapping theorem) is in
`Interpolation/OpenMapping.lean`.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ComplexConjugate

noncomputable section

namespace OCS

/-! ## Two facts about `𝓑_τ` that belong to M02 -/

/-- The zero function lies in every `𝓑_τ`, for every real `τ` (M02's `memBernstein_const` needs
`0 ≤ τ`).  Used for the junk value `K(∅) = 0`. -/
theorem memBernstein_zero (τ : ℝ) : MemBernstein τ (fun _ ↦ (0 : ℂ)) :=
  ⟨differentiable_const _, fun _ _ ↦ ⟨0, fun _ ↦ by simp⟩, ⟨0, fun _ ↦ by simp⟩⟩

/-- Reflection: `f ∈ 𝓑_τ ⇒ f*(z) = conj (f (conj z)) ∈ 𝓑_τ` (`DifferentiableAt.conj_conj`;
`|f*(z)| = |f(z̄)|`, `|z̄| = |z|`, `f*(x) = conj (f x)` on `ℝ`). -/
theorem MemBernstein.conj_comp_conj {τ : ℝ} {f : ℂ → ℂ} (hf : MemBernstein τ f) :
    MemBernstein τ (fun z ↦ conj (f (conj z))) := by
  sorry

/-! ## Beurling's Lemma 1 (p. 403) -/

/-- **Beurling's Lemma 1** (p. 403; quoted without proof in the paper, proved here):
`K(Λ ∪ {x}) ≤ (1 + 2K(Λ)) / ρ(x, Λ)`, with `ρ(x, Λ) ≥ c` witnessed by `φ`. -/
theorem beurling_lemma1 {τ K c : ℝ} (hc : 0 < c) (hK : 0 ≤ K) {Λ : Set ℂ} {x : ℝ}
    (hΛ : IsInterpolatingWithConst τ Λ K) {φ : ℂ → ℂ} (hφ : MemBernstein τ φ)
    (hφ0 : ∀ w ∈ Λ, φ w = 0) (hφ1 : ∀ y : ℝ, ‖φ y‖ ≤ 1) (hφx : c ≤ ‖φ x‖) :
    IsInterpolatingWithConst τ (insert (x : ℂ) Λ) ((1 + 2 * K) / c) := by
  sorry

section Const

variable {τ K : ℝ} {Λ : Set ℂ}

/-! ## Elementary properties of the interpolation constant -/

theorem IsInterpolatingWithConst.isInterpolating (h : IsInterpolatingWithConst τ Λ K) :
    IsInterpolating τ Λ := fun a ⟨M, hM⟩ ↦
  let ⟨f, hf, hfa, _⟩ := h a M hM
  ⟨f, hf, hfa⟩

/-- An interpolation constant is nonnegative (apply the definition to `a = 0`, `M = 1`). -/
theorem IsInterpolatingWithConst.nonneg (h : IsInterpolatingWithConst τ Λ K) : 0 ≤ K := by
  obtain ⟨f, -, -, hf⟩ := h 0 1 (fun _ _ ↦ by simp)
  exact (norm_nonneg _).trans ((hf 0).trans (mul_one K).le)

/-- For non-empty `Λ`, `K ≥ 1`: interpolate `1` at one point `w`, with `M = e^{-τ|Im w|}`, and
apply Phragmén–Lindelöf at `w`. -/
theorem IsInterpolatingWithConst.one_le (hτ : 0 ≤ τ) (h : IsInterpolatingWithConst τ Λ K)
    (hne : Λ.Nonempty) : 1 ≤ K := by
  sorry

/-- The junk value: `∅` is interpolating with constant `0` (and only with `0`). -/
theorem isInterpolatingWithConst_empty (τ : ℝ) : IsInterpolatingWithConst τ ∅ 0 :=
  fun _ _ _ ↦ ⟨fun _ ↦ 0, memBernstein_zero τ, fun _ h ↦ h.elim, fun _ ↦ by simp⟩

/-- Monotonicity in the constant (for non-empty `Λ`, where every admissible `M` is `≥ 0`). -/
theorem IsInterpolatingWithConst.mono (h : IsInterpolatingWithConst τ Λ K) (hne : Λ.Nonempty)
    {K' : ℝ} (hKK' : K ≤ K') : IsInterpolatingWithConst τ Λ K' := by
  sorry

/-- A non-empty subset of an interpolating set is interpolating with the same constant (extend the
data by `0`). -/
theorem IsInterpolatingWithConst.subset (h : IsInterpolatingWithConst τ Λ K) {Λ' : Set ℂ}
    (hsub : Λ' ⊆ Λ) (hne : Λ'.Nonempty) : IsInterpolatingWithConst τ Λ' K := by
  sorry

/-! ## Reflection and vertical shifts (pp. 403, 407) -/

/-- Reflection: `conj '' Λ` is interpolating with the same constant (`f ↦ conj ∘ f ∘ conj`). -/
theorem IsInterpolatingWithConst.image_conj (h : IsInterpolatingWithConst τ Λ K) :
    IsInterpolatingWithConst τ (conj '' Λ) K := by
  sorry

/-- **Vertical shifts.**  `Λ + ia` is interpolating with constant `K e^{2τ|a|}`: the data on `Λ`
grow by at most `e^{τ|a|}` in the weighted norm, and `f(· − ia)` loses another `e^{τ|a|}` on `ℝ`
(M02 `MemBernstein.norm_comp_sub_I_mul_le`). -/
theorem IsInterpolatingWithConst.image_add_ofReal_mul_I (hτ : 0 ≤ τ)
    (h : IsInterpolatingWithConst τ Λ K) (a : ℝ) :
    IsInterpolatingWithConst τ ((fun w ↦ w + (a : ℂ) * I) '' Λ) (K * Real.exp (2 * τ * |a|)) := by
  sorry

theorem IsInterpolating.image_add_ofReal_mul_I (hτ : 0 ≤ τ) (h : IsInterpolating τ Λ) (a : ℝ) :
    IsInterpolating τ ((fun w ↦ w + (a : ℂ) * I) '' Λ) := by
  sorry

/-- `Λ` is interpolating iff `Λ + ia` is. -/
theorem isInterpolating_image_add_ofReal_mul_I_iff (hτ : 0 ≤ τ) (a : ℝ) :
    IsInterpolating τ ((fun w ↦ w + (a : ℂ) * I) '' Λ) ↔ IsInterpolating τ Λ := by
  sorry

/-! ## Restriction to `H^∞` of half-planes (p. 403) -/

/-- **Restriction to `H^∞(ℂ⁺_a)`** (p. 403).  Bounded data `c` on `Λ ∩ ℂ⁺_a` are interpolated by
an entire `g` (namely `g = f e^{iτz}`, `f ∈ 𝓑_τ` interpolating `c(λ) e^{-iτλ}`), bounded by
`K e^{2τ|a|} M` on the closed half-plane `Im z ≥ a`. -/
theorem IsInterpolatingWithConst.exists_hInf_upper (hτ : 0 ≤ τ)
    (h : IsInterpolatingWithConst τ Λ K) (a : ℝ) (c : ℂ → ℂ) {M : ℝ} (hM : 0 ≤ M)
    (hc : ∀ w ∈ Λ, a < w.im → ‖c w‖ ≤ M) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧
      (∀ z : ℂ, a ≤ z.im → ‖g z‖ ≤ K * Real.exp (2 * τ * |a|) * M) ∧
      ∀ w ∈ Λ, a < w.im → g w = c w := by
  sorry

/-- **Restriction to `H^∞(ℂ⁻_a)`** (p. 403): `g = f e^{-iτz}`. -/
theorem IsInterpolatingWithConst.exists_hInf_lower (hτ : 0 ≤ τ)
    (h : IsInterpolatingWithConst τ Λ K) (a : ℝ) (c : ℂ → ℂ) {M : ℝ} (hM : 0 ≤ M)
    (hc : ∀ w ∈ Λ, w.im < a → ‖c w‖ ≤ M) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧
      (∀ z : ℂ, z.im ≤ a → ‖g z‖ ≤ K * Real.exp (2 * τ * |a|) * M) ∧
      ∀ w ∈ Λ, w.im < a → g w = c w := by
  sorry

end Const

end OCS
