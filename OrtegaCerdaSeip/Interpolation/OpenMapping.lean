import OrtegaCerdaSeip.Interpolation.Basic

/-!
# M09 (Interpolation) — The interpolation constant (open mapping theorem)

See `blueprint/M09_InterpBasics.md`, §1.6.

p. 403: "if `Λ` is interpolating, there exists a positive constant `K` such that `f(λ_k) = a_k` can
be solved with `‖f‖ ≤ K sup_k |a_k| e^{-τ|Im λ_k|}`; this follows from an argument based on the
open mapping theorem."

Model.  `𝓑_τ` is realised as the subspace `bernsteinWeighted τ` of the Banach space `ℂ →ᵇ ℂ`,
`g = f e^{-τ|Im z|}` with `f ∈ 𝓑_τ`.  By Phragmén–Lindelöf its norm `sup_ℂ |f| e^{-τ|Im z|}` is
`sup_ℝ |f|`, the paper's norm.  It is closed (locally uniform limits of entire functions are
entire), hence complete.  The restriction map `g ↦ (g(λ))_{λ ∈ Λ}` into `ℓ^∞(Λ)`
(`lp (fun _ : Λ ↦ ℂ) ∞`) is linear, of norm `≤ 1`, and surjective when `Λ` is interpolating;
`ContinuousLinearMap.exists_preimage_norm_le` gives the constant.  The weighted model avoids
choosing the entire extension of a function on `ℝ`.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ComplexConjugate BoundedContinuousFunction

noncomputable section

namespace OCS

/-- `𝓑_τ` in the weighted model: `{g = f e^{-τ|Im z|} : f ∈ 𝓑_τ}` as a subspace of `ℂ →ᵇ ℂ`. -/
def bernsteinWeighted (τ : ℝ) : Submodule ℂ (ℂ →ᵇ ℂ) where
  carrier := {g | ∃ f : ℂ → ℂ, MemBernstein τ f ∧ ∀ z, g z = f z * Real.exp (-τ * |z.im|)}
  add_mem' := by
    rintro g₁ g₂ ⟨f₁, hf₁, h₁⟩ ⟨f₂, hf₂, h₂⟩
    exact ⟨f₁ + f₂, hf₁.add hf₂, fun z ↦ by simp [h₁, h₂, add_mul]⟩
  zero_mem' := ⟨fun _ ↦ 0, memBernstein_zero τ, fun z ↦ by simp⟩
  smul_mem' := by
    rintro c g ⟨f, hf, h⟩
    exact ⟨fun z ↦ c * f z, hf.const_mul c, fun z ↦ by simp [h, mul_assoc]⟩

variable {τ : ℝ}

/-- Every `f ∈ 𝓑_τ` gives an element of the weighted model (bounded by Phragmén–Lindelöf). -/
theorem exists_mem_bernsteinWeighted (hτ : 0 ≤ τ) {f : ℂ → ℂ} (hf : MemBernstein τ f) :
    ∃ g ∈ bernsteinWeighted τ, ∀ z, g z = f z * Real.exp (-τ * |z.im|) := by
  sorry

/-- **Completeness of `𝓑_τ`** (p. 401): the weighted model is closed in `ℂ →ᵇ ℂ`. -/
theorem isClosed_bernsteinWeighted (hτ : 0 ≤ τ) :
    IsClosed (bernsteinWeighted τ : Set (ℂ →ᵇ ℂ)) := by
  sorry

theorem completeSpace_bernsteinWeighted (hτ : 0 ≤ τ) : CompleteSpace (bernsteinWeighted τ) := by
  sorry

/-- **The interpolation constant** (p. 403, open mapping theorem). -/
theorem exists_isInterpolatingWithConst (hτ : 0 ≤ τ) {Λ : Set ℂ} (h : IsInterpolating τ Λ) :
    ∃ K : ℝ, 0 ≤ K ∧ IsInterpolatingWithConst τ Λ K := by
  sorry

theorem isInterpolating_iff_exists_isInterpolatingWithConst (hτ : 0 ≤ τ) (Λ : Set ℂ) :
    IsInterpolating τ Λ ↔ ∃ K : ℝ, IsInterpolatingWithConst τ Λ K :=
  ⟨fun h ↦ (exists_isInterpolatingWithConst hτ h).imp fun _ hK ↦ hK.2,
    fun ⟨_, hK⟩ ↦ hK.isInterpolating⟩

end OCS
