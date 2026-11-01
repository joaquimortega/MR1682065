import OrtegaCerdaSeip.Defs

/-!
# M02 (Bernstein) — Exponential type and the algebra of `𝓑_τ`

See `blueprint/M02_Bernstein.md`, §1.1–§1.2.

Elementary closure properties of `IsExpTypeLE τ` (exponential type `≤ τ`) and of
`MemBernstein τ` (the Bernstein space `𝓑_τ`, p. 401) that do not need the Phragmén–Lindelöf
principle: sums, scalar multiples, products (`𝓑_σ · 𝓑_τ ⊆ 𝓑_{σ+τ}`), finite products,
monotonicity in `τ`, real translations, reflection `z ↦ -z`, multiplication by `e^{icz}`.
Complex translations (which need Phragmén–Lindelöf for the bound on `ℝ`) are in
`Bernstein/PhragmenLindelof.lean`.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ComplexConjugate

noncomputable section

namespace OCS

variable {f g : ℂ → ℂ} {σ τ : ℝ}

/-! ### Exponential type -/

/-- A global bound `|f(z)| ≤ C e^{τ|z|}` gives exponential type `≤ τ`. -/
theorem IsExpTypeLE.of_bound {C : ℝ} (h : ∀ z, ‖f z‖ ≤ C * Real.exp (τ * ‖z‖)) :
    IsExpTypeLE τ f := by
  sorry

/-- The constants in `IsExpTypeLE` can be taken nonnegative (they are automatically so). -/
theorem IsExpTypeLE.exists_nonneg (hf : IsExpTypeLE τ f) {ε : ℝ} (hε : 0 < ε) :
    ∃ C, 0 ≤ C ∧ ∀ z, ‖f z‖ ≤ C * Real.exp ((τ + ε) * ‖z‖) := by
  sorry

theorem IsExpTypeLE.mono (hf : IsExpTypeLE σ f) (h : σ ≤ τ) : IsExpTypeLE τ f := by
  sorry

theorem isExpTypeLE_const (c : ℂ) : IsExpTypeLE 0 (fun _ ↦ c) := by
  sorry

theorem IsExpTypeLE.add (hf : IsExpTypeLE τ f) (hg : IsExpTypeLE τ g) :
    IsExpTypeLE τ (f + g) := by
  sorry

theorem IsExpTypeLE.neg (hf : IsExpTypeLE τ f) : IsExpTypeLE τ (-f) := by
  sorry

theorem IsExpTypeLE.sub (hf : IsExpTypeLE τ f) (hg : IsExpTypeLE τ g) :
    IsExpTypeLE τ (f - g) := by
  sorry

theorem IsExpTypeLE.const_mul (hf : IsExpTypeLE τ f) (c : ℂ) :
    IsExpTypeLE τ (fun z ↦ c * f z) := by
  sorry

/-- Types add under products. -/
theorem IsExpTypeLE.mul (hf : IsExpTypeLE σ f) (hg : IsExpTypeLE τ g) :
    IsExpTypeLE (σ + τ) (f * g) := by
  sorry

/-- Types add under finite products. -/
theorem IsExpTypeLE.prod {ι : Type*} (s : Finset ι) {t : ι → ℝ} {F : ι → ℂ → ℂ}
    (h : ∀ i ∈ s, IsExpTypeLE (t i) (F i)) :
    IsExpTypeLE (∑ i ∈ s, t i) (fun z ↦ ∏ i ∈ s, F i z) := by
  sorry

/-- Translation by any complex number preserves the type. -/
theorem IsExpTypeLE.comp_sub (hf : IsExpTypeLE τ f) (c : ℂ) :
    IsExpTypeLE τ (fun z ↦ f (z - c)) := by
  sorry

/-- Dilation `z ↦ a z` multiplies the type by `|a|`. -/
theorem IsExpTypeLE.comp_const_mul (hf : IsExpTypeLE τ f) (a : ℂ) :
    IsExpTypeLE (‖a‖ * τ) (fun z ↦ f (a * z)) := by
  sorry

/-- `e^{cz}` has type `|c|`. -/
theorem isExpTypeLE_cexp_mul (c : ℂ) : IsExpTypeLE ‖c‖ (fun z ↦ Complex.exp (c * z)) := by
  sorry

/-! ### The Bernstein space -/

theorem MemBernstein.exists_bound (hf : MemBernstein τ f) :
    ∃ M, 0 ≤ M ∧ ∀ x : ℝ, ‖f x‖ ≤ M :=
  let ⟨M, hM⟩ := hf.2.2
  ⟨max M 0, le_max_right _ _, fun x ↦ (hM x).trans (le_max_left _ _)⟩

theorem MemBernstein.mono (hf : MemBernstein σ f) (h : σ ≤ τ) : MemBernstein τ f := by
  sorry

theorem memBernstein_const (c : ℂ) (hτ : 0 ≤ τ) : MemBernstein τ (fun _ ↦ c) := by
  sorry

theorem MemBernstein.add (hf : MemBernstein τ f) (hg : MemBernstein τ g) :
    MemBernstein τ (f + g) := by
  sorry

theorem MemBernstein.neg (hf : MemBernstein τ f) : MemBernstein τ (-f) := by
  sorry

theorem MemBernstein.sub (hf : MemBernstein τ f) (hg : MemBernstein τ g) :
    MemBernstein τ (f - g) := by
  sorry

theorem MemBernstein.const_mul (hf : MemBernstein τ f) (c : ℂ) :
    MemBernstein τ (fun z ↦ c * f z) := by
  sorry

/-- `𝓑_σ · 𝓑_τ ⊆ 𝓑_{σ+τ}`. -/
theorem MemBernstein.mul (hf : MemBernstein σ f) (hg : MemBernstein τ g) :
    MemBernstein (σ + τ) (f * g) := by
  sorry

theorem MemBernstein.prod {ι : Type*} (s : Finset ι) {t : ι → ℝ} {F : ι → ℂ → ℂ}
    (h : ∀ i ∈ s, MemBernstein (t i) (F i)) :
    MemBernstein (∑ i ∈ s, t i) (fun z ↦ ∏ i ∈ s, F i z) := by
  sorry

/-- Real translations `T_a f = f(· - a)` act on `𝓑_τ` (isometrically, p. 413). -/
theorem MemBernstein.comp_sub_ofReal (hf : MemBernstein τ f) (a : ℝ) :
    MemBernstein τ (fun z ↦ f (z - a)) := by
  sorry

theorem norm_comp_sub_ofReal_le {M : ℝ} (hM : ∀ x : ℝ, ‖f x‖ ≤ M) (a x : ℝ) :
    ‖f ((x : ℂ) - a)‖ ≤ M := by
  simpa using hM (x - a)

/-- Reflection `z ↦ -z`. -/
theorem MemBernstein.comp_neg (hf : MemBernstein τ f) : MemBernstein τ (fun z ↦ f (-z)) := by
  sorry

/-- Multiplication by the unimodular-on-`ℝ` factor `e^{icz}`, `c ∈ ℝ`. -/
theorem MemBernstein.mul_cexp (hf : MemBernstein τ f) (c : ℝ) :
    MemBernstein (τ + |c|) (fun z ↦ f z * Complex.exp (I * c * z)) := by
  sorry

end OCS
