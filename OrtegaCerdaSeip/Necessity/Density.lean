import OrtegaCerdaSeip.Necessity.SepCarleson
import OrtegaCerdaSeip.Carleson.Sequences

/-!
# M11 (Necessity) — An interpolating sequence has `D⁺(Λ) < τ/π`

See `blueprint/M11_NecessityDensity.md`.

Paper, §2, pp. 403–405.  The Carleson condition gives `D⁺(Λ ∖ S_A) ≤ K/(2A)`
(`upperDensity_diff_strip_le`), and for wide strips `S_A = {|Im z| < A}`

  (1)  `D⁺(Λ ∩ S_A) ≤ τ/π − (log A)/(4A)`        (`exists_upperDensity_inter_strip_le`).

Proof of (1):
* **Test functions** (Beurling's Lemmas 1 and 2, the latter as the hypothesis `BeurlingLemma2`):
  for every `x ∈ ℝ`, after removing the (at most one) point of `Λ` in `D(x, η/2)` and adding
  `Q + 2` real points within distance `1` of `x`, there is `f ∈ 𝓑_τ` with `f(x) = 1`, vanishing on
  the new sequence, `‖f‖_∞ ≤ M`, `M` independent of `x` (`exists_testFn`).
* **Jensen's formula** on `D(x, A)` (Mathlib `AnalyticOnNhd.circleAverage_log_norm`) and
  `circleAverage |Im| = 2A/π`: `Σ_{λ∈F} k_A(Re λ − x, |Im λ|) + (Q + 1) log A ≤ 2τA/π + log M`
  (`exists_sum_jensenKernel_le`), where `k_A(u, y) = log⁺(A / max(1, |u| + y))` is the paper's
  `∫_1^A m_Λ(x, s) ds/s` per point (the squares of Fig. 1 are `|u| + y < s`).
* **Averaging** over `x ∈ [t − A, t + r + A]` (the paper's convolution and Fubini):
  `∫ k_A(c − x, y) dx ≥ 2(A − 1) − 2y log A` (`integral_jensenKernel_ge`).
* **Carleson** (`Σ_{rect} |Im λ| ≤ Q(r/2 + A)`): `2(A − 1) #(Λ ∩ rect t r A) ≤ (r + 2A)(2τA/π +
  log M − log A)` (`exists_encard_inter_rect_le`).

`theorem1_necessity_density` is exactly the statement of `comparator/statements.lean`.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ComplexConjugate

noncomputable section

namespace OCS

/-! ## Densities -/

/-- `limsup (u + v) ≤ limsup u + limsup v` in `ℝ≥0∞`, for any filter.  (Mathlib's
`ENNReal.limsup_add_le` assumes `CountableInterFilter`, which `atTop : Filter ℝ` is not.) -/
theorem ennreal_limsup_add_le {α : Type*} (f : Filter α) (u v : α → ℝ≥0∞) :
    limsup (u + v) f ≤ limsup u f + limsup v f := by
  sorry

/-- An eventual linear bound `u(r) ≤ αr + β` gives `limsup u(r)/r ≤ α`. -/
theorem limsup_div_le_of_le {u : ℝ → ℝ≥0∞} {α β : ℝ}
    (h : ∀ r : ℝ, 0 < r → u r ≤ ENNReal.ofReal (α * r + β)) :
    limsup (fun r : ℝ ↦ u r / ENNReal.ofReal r) atTop ≤ ENNReal.ofReal α := by
  sorry

/-- Subadditivity of the upper uniform density. -/
theorem upperDensity_union_le (Λ₁ Λ₂ : Set ℂ) :
    upperDensity (Λ₁ ∪ Λ₂) ≤ upperDensity Λ₁ + upperDensity Λ₂ := by
  sorry

/-- **`D⁺(Λ ∖ S_A) ≤ K/(2A)`** (p. 403) from the Carleson condition in the form of M03
(`IsTwoSidedCarlesonSeq.ofReal_mul_encard_le`): `rect t r A' ∖ S_A` lies in the disc
`D(t + r/2, r/2 + A')`, which has at most `K(r/2 + A')/A` points with `|Im| ≥ A`. -/
theorem upperDensity_diff_strip_le {Λ : Set ℂ} {K : ℝ≥0}
    (hC : ∀ x : ℝ, ∀ ρ : ℝ, 0 < ρ → ∀ A : ℝ,
      ENNReal.ofReal A * (Λ ∩ ball (x : ℂ) ρ ∩ {w | A ≤ |w.im|}).encard ≤ K * ENNReal.ofReal ρ)
    {A : ℝ} (hA : 0 < A) :
    upperDensity (Λ \ {z : ℂ | |z.im| < A}) ≤ ENNReal.ofReal (K / (2 * A)) := by
  sorry

/-! ## The Jensen kernel -/

/-- The kernel `k_A(u, y) = log⁺(A / max(1, |u| + y))`.  For a point `λ` and a centre `x`,
`k_A(Re λ − x, |Im λ|) = ∫_1^A χ(λ ∈ square(x, s)) ds/s`, where `square(x, s) = {|Re z − x| + |Im z| < s}`
is the square of Fig. 1 (p. 405) inscribed in `D(x, s)`. -/
def jensenKernel (A u y : ℝ) : ℝ :=
  max 0 (Real.log (A / max 1 (|u| + y)))

theorem jensenKernel_nonneg (A u y : ℝ) : 0 ≤ jensenKernel A u y :=
  le_max_left _ _

theorem jensenKernel_le_log {A : ℝ} (hA : 1 ≤ A) (u y : ℝ) : jensenKernel A u y ≤ Real.log A := by
  sorry

theorem jensenKernel_eq_zero {A u y : ℝ} (hA : 0 < A) (h : A ≤ |u| + y) :
    jensenKernel A u y = 0 := by
  sorry

/-- The square is inscribed in the disc: `|x − z| ≤ |Re z − x| + |Im z|`. -/
theorem jensenKernel_le_log_div {A : ℝ} (hA : 1 ≤ A) {x : ℝ} {z : ℂ} (hz : 0 < ‖(x : ℂ) - z‖)
    (hzA : ‖(x : ℂ) - z‖ ≤ A) :
    jensenKernel A (z.re - x) |z.im| ≤ Real.log (A / ‖(x : ℂ) - z‖) := by
  sorry

theorem continuous_jensenKernel (A y : ℝ) : Continuous fun u ↦ jensenKernel A u y := by
  sorry

/-- **The averaged kernel** (p. 405): `∫ k_A(c − x, y) dx = ∫_1^A 2(s − y)⁺ ds/s ≥ 2(A − 1) − 2y log A`
over any interval containing `[c − A, c + A]`. -/
theorem integral_jensenKernel_ge {A y : ℝ} (hA : 1 ≤ A) (hy : 0 ≤ y) {a b c : ℝ}
    (ha : a ≤ c - A) (hb : c + A ≤ b) :
    2 * (A - 1) - 2 * y * Real.log A ≤ ∫ x in a..b, jensenKernel A (c - x) y := by
  sorry

/-! ## Jensen's formula -/

/-- `(1/2π) ∫_0^{2π} |Im(x + Ae^{iθ})| dθ = 2A/π`. -/
theorem circleAverage_abs_im (x : ℝ) {A : ℝ} (hA : 0 ≤ A) :
    Real.circleAverage (fun z : ℂ ↦ |z.im|) (x : ℂ) A = 2 * A / Real.pi := by
  sorry

/-- **Jensen's inequality for a finite set of zeros** (from Mathlib's
`AnalyticOnNhd.circleAverage_log_norm`; each zero has divisor `≥ 1`, all terms are `≥ 0`). -/
theorem sum_log_div_le_circleAverage {f : ℂ → ℂ} (hf : Differentiable ℂ f) {c : ℂ}
    (hfc : f c ≠ 0) {A : ℝ} (hA : 0 < A) (Z : Finset ℂ) (hZ : ∀ u ∈ Z, f u = 0 ∧ ‖c - u‖ ≤ A) :
    ∑ u ∈ Z, Real.log (A / ‖c - u‖) ≤
      Real.circleAverage (fun z ↦ Real.log ‖f z‖) c A - Real.log ‖f c‖ := by
  sorry

/-- `circleAverage log|f| ≤ log M + 2τA/π` on circles centred on `ℝ`, for `f ∈ 𝓑_τ` with
`|f| ≤ M` on `ℝ` (Phragmén–Lindelöf and `circleAverage_abs_im`). -/
theorem MemBernstein.circleAverage_log_norm_le {τ : ℝ} {f : ℂ → ℂ} (hf : MemBernstein τ f)
    (hτ : 0 ≤ τ) {M : ℝ} (hM1 : 1 ≤ M) (hM : ∀ y : ℝ, ‖f y‖ ≤ M) (x : ℝ) {A : ℝ} (hA : 0 ≤ A) :
    Real.circleAverage (fun z ↦ Real.log ‖f z‖) (x : ℂ) A ≤ Real.log M + 2 * τ * A / Real.pi := by
  sorry

/-- **Jensen's inequality for `𝓑_τ`** (p. 404): `Σ_{u ∈ Z} log(A/|x − u|) ≤ log M + 2τA/π` for a
finite set `Z ⊆ D̄(x, A)` of zeros of `f`, `f(x) = 1`. -/
theorem MemBernstein.sum_log_div_le {τ : ℝ} {f : ℂ → ℂ} (hf : MemBernstein τ f) (hτ : 0 ≤ τ)
    {M : ℝ} (hM : ∀ y : ℝ, ‖f y‖ ≤ M) {x : ℝ} (hfx : f x = 1) {A : ℝ} (hA : 0 < A)
    (Z : Finset ℂ) (hZ : ∀ u ∈ Z, f u = 0 ∧ ‖(x : ℂ) - u‖ ≤ A) :
    ∑ u ∈ Z, Real.log (A / ‖(x : ℂ) - u‖) ≤ Real.log M + 2 * τ * A / Real.pi := by
  sorry

/-! ## Adding real points: Beurling's Lemmas 1 and 2 (pp. 403–404) -/

/-- **Placing the new points** (pigeonhole): `N` real points in `[x + 1/2, x + 1]`, at distance
`≥ h` from each other, from `x` and from an `η`-separated `Λ`, with `h` depending only on `η, N`. -/
theorem exists_finset_real_near {η : ℝ} (hη : 0 < η) (N : ℕ) :
    ∃ h : ℝ, 0 < h ∧ ∀ Λ : Set ℂ, (∀ a ∈ Λ, ∀ b ∈ Λ, a ≠ b → η ≤ ‖a - b‖) → ∀ x : ℝ,
      ∃ P : Finset ℝ, P.card = N ∧ (∀ p ∈ P, h ≤ |p - x| ∧ |p - x| ≤ 1) ∧
        (∀ p ∈ P, ∀ w ∈ Λ, h ≤ ‖(p : ℂ) - w‖) ∧ ∀ p ∈ P, ∀ q ∈ P, p ≠ q → h ≤ |p - q| := by
  sorry

/-- **Iterated Lemma 1** (with Lemma 2 at each step): adding `N` real points, `h`-separated from
each other and from `Λ`, gives an interpolation constant `K'` depending only on `τ, h, K, N`. -/
theorem exists_isInterpolatingWithConst_union (hB : BeurlingLemma2) {τ : ℝ} (hτ : 0 < τ) {h : ℝ}
    (hh : 0 < h) {K : ℝ} (hK : 0 ≤ K) (N : ℕ) :
    ∃ K' : ℝ, 0 ≤ K' ∧ ∀ (Λ : Set ℂ) (P : Finset ℝ), IsInterpolatingWithConst τ Λ K →
      P.card = N → (∀ p ∈ P, ∀ w ∈ Λ, h ≤ ‖(p : ℂ) - w‖) →
      (∀ p ∈ P, ∀ q ∈ P, p ≠ q → h ≤ |p - q|) →
      IsInterpolatingWithConst τ (Λ ∪ (fun p : ℝ ↦ (p : ℂ)) '' ↑P) K' := by
  sorry

/-- **The test function** (p. 404): `f ∈ 𝓑_τ`, `f(x) = 1`, `f = 0` on `Λ` and at `N` real points
within distance `1` of `x` (not in `Λ`), `‖f‖_∞ ≤ M` with `M` independent of `Λ` and `x`. -/
theorem exists_testFn (hB : BeurlingLemma2) {τ : ℝ} (hτ : 0 < τ) {η : ℝ} (hη : 0 < η) {K : ℝ}
    (hK : 0 ≤ K) (N : ℕ) :
    ∃ M : ℝ, ∀ Λ : Set ℂ, IsInterpolatingWithConst τ Λ K →
      (∀ a ∈ Λ, ∀ b ∈ Λ, a ≠ b → η ≤ ‖a - b‖) → ∀ x : ℝ, (∀ w ∈ Λ, η / 2 ≤ ‖(x : ℂ) - w‖) →
      ∃ (f : ℂ → ℂ) (P : Finset ℝ), MemBernstein τ f ∧ f x = 1 ∧ (∀ y : ℝ, ‖f y‖ ≤ M) ∧
        (∀ w ∈ Λ, f w = 0) ∧ P.card = N ∧ ∀ p ∈ P, |p - x| ≤ 1 ∧ f p = 0 ∧ (p : ℂ) ∉ Λ := by
  sorry

/-- **Jensen's formula with the kernel** (p. 404, first two displays): for every `x ∈ ℝ` and every
finite `F ⊆ Λ`, `Σ_{λ∈F} k_A(Re λ − x, |Im λ|) + (N − 1) log A ≤ 2τA/π + log M`.  The point of `Λ`
in `D(x, η/2)` (if any) is removed before applying `exists_testFn`; it costs one `log A`. -/
theorem exists_sum_jensenKernel_le (hB : BeurlingLemma2) {τ : ℝ} (hτ : 0 < τ) {Λ : Set ℂ}
    {K : ℝ} (hK : IsInterpolatingWithConst τ Λ K) {η : ℝ} (hη : 0 < η)
    (hsep : ∀ a ∈ Λ, ∀ b ∈ Λ, a ≠ b → η ≤ ‖a - b‖) (N : ℕ) :
    ∃ M : ℝ, ∀ A : ℝ, 1 ≤ A → ∀ x : ℝ, ∀ F : Finset ℂ, ↑F ⊆ Λ →
      ∑ w ∈ F, jensenKernel A (w.re - x) |w.im| + ((N : ℝ) - 1) * Real.log A ≤
        2 * τ * A / Real.pi + Real.log M := by
  sorry

/-! ## Averaging and the estimate (1) (pp. 404–405) -/

/-- **Averaging over `x`** (the convolution with `(r + 2A)⁻¹ χ_{[t−A, t+r+A]}` and Fubini). -/
theorem sum_le_of_forall_sum_jensenKernel_le {A B t r : ℝ} (hA : 1 ≤ A) (hr : 0 < r)
    (F : Finset ℂ) (hF : ∀ w ∈ F, w ∈ rect t r A)
    (hJ : ∀ x : ℝ, ∑ w ∈ F, jensenKernel A (w.re - x) |w.im| ≤ B) :
    ∑ w ∈ F, (2 * (A - 1) - 2 * |w.im| * Real.log A) ≤ (r + 2 * A) * B := by
  sorry

/-- **The counting form of (1)**: `#(Λ ∩ rect t r A) ≤ (r + 2A)(2τA/π + log M − log A)/(2(A − 1))`,
with `M` independent of `A, t, r`. -/
theorem exists_encard_inter_rect_le (hB : BeurlingLemma2) {τ : ℝ} (hτ : 0 < τ) {Λ : Set ℂ}
    (h : IsInterpolating τ Λ) :
    ∃ M : ℝ, ∀ A : ℝ, 1 < A → ∀ t r : ℝ, 0 < r →
      (Λ ∩ rect t r A).encard ≤ ENNReal.ofReal
        ((r + 2 * A) * ((2 * τ * A / Real.pi + Real.log M - Real.log A) / (2 * (A - 1)))) := by
  sorry

/-- **Estimate (1)** (p. 403), with `C = 1/4`: `D⁺(Λ ∩ S_A) ≤ τ/π − (log A)/(4A)` for wide strips. -/
theorem exists_upperDensity_inter_strip_le (hB : BeurlingLemma2) {τ : ℝ} (hτ : 0 < τ)
    {Λ : Set ℂ} (h : IsInterpolating τ Λ) :
    ∃ A₀ : ℝ, 1 < A₀ ∧ ∀ A : ℝ, A₀ ≤ A →
      upperDensity (Λ ∩ {z : ℂ | |z.im| < A}) ≤
        ENNReal.ofReal (τ / Real.pi - Real.log A / (4 * A)) := by
  sorry

/-- **Theorem 1, necessity of the density condition** (§2, pp. 403–405), assuming Beurling's
Lemma 2. -/
theorem theorem1_necessity_density (hB : BeurlingLemma2) {τ : ℝ} (hτ : 0 < τ) (Λ : Set ℂ)
    (h : IsInterpolating τ Λ) : upperDensity Λ < ENNReal.ofReal (τ / Real.pi) := by
  sorry

end OCS
