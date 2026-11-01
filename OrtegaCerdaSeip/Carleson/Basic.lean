import OrtegaCerdaSeip.Defs

/-!
# M03 (Carleson) — Carleson measures: definitions and transfer lemmas

See `blueprint/M03_Carleson.md` (§1.1–§1.3).

* `IsCarlesonWith ν K`: `ν(D(x,r)) ≤ K r` for every disc centred on `ℝ` (the paper's two-sided
  Carleson measure, p. 409; `IsTwoSidedCarleson ν ↔ ∃ K, IsCarlesonWith ν K`).
* `IsCarlesonLarge ν K`: the same bound for radii `r ≥ 1` only.  Every estimate of M03–M05 needs
  only this weaker property, and it is what the application of Lemma 4 on p. 410 (M14) provides:
  a measure with atoms near `ℝ` is never Carleson at small scales (blueprint M03 §3, G1).
* `expImMeasure ε ν = e^{-ε|Im z|} dν(z)`, the measure in the hypothesis of Lemma 4.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ComplexConjugate

noncomputable section

namespace OCS

/-! ## Definitions -/

/-- `ν` is a *two-sided Carleson measure with constant `K`* (p. 409): `ν(D(x, r)) ≤ K r` for every
disc `D(x, r)` centred on the real axis. -/
def IsCarlesonWith (ν : Measure ℂ) (K : ℝ≥0) : Prop :=
  ∀ x : ℝ, ∀ r : ℝ, 0 < r → ν (ball (x : ℂ) r) ≤ K * ENNReal.ofReal r

/-- *Large-scale* Carleson condition: `ν(D(x, r)) ≤ K r` for every disc centred on the real axis
with radius `r ≥ 1`.  Equivalently `ν(D(x, r)) ≤ K max(r, 1)` for all `r`. -/
def IsCarlesonLarge (ν : Measure ℂ) (K : ℝ≥0) : Prop :=
  ∀ x : ℝ, ∀ r : ℝ, 1 ≤ r → ν (ball (x : ℂ) r) ≤ K * ENNReal.ofReal r

/-- The measure `e^{-ε|Im z|} dν(z)` of the hypothesis of Lemma 4. -/
def expImMeasure (ε : ℝ) (ν : Measure ℂ) : Measure ℂ :=
  ν.withDensity fun z ↦ ENNReal.ofReal (Real.exp (-ε * |z.im|))

/-! ## Elementary properties -/

theorem isTwoSidedCarleson_iff {ν : Measure ℂ} :
    IsTwoSidedCarleson ν ↔ ∃ K, IsCarlesonWith ν K :=
  Iff.rfl

theorem IsCarlesonWith.isCarlesonLarge {ν : Measure ℂ} {K : ℝ≥0} (h : IsCarlesonWith ν K) :
    IsCarlesonLarge ν K :=
  fun x r hr ↦ h x r (zero_lt_one.trans_le hr)

theorem IsCarlesonLarge.mono {ν ν' : Measure ℂ} {K : ℝ≥0} (h : IsCarlesonLarge ν K)
    (h' : ν' ≤ ν) : IsCarlesonLarge ν' K := by
  sorry

theorem IsCarlesonLarge.mono_const {ν : Measure ℂ} {K K' : ℝ≥0} (h : IsCarlesonLarge ν K)
    (hK : K ≤ K') : IsCarlesonLarge ν K' := by
  sorry

/-- For radii `r < 1` the large-scale condition still gives `ν(D(x, r)) ≤ K`. -/
theorem IsCarlesonLarge.measure_ball_le {ν : Measure ℂ} {K : ℝ≥0} (h : IsCarlesonLarge ν K)
    (x : ℝ) (r : ℝ) : ν (ball (x : ℂ) r) ≤ K * ENNReal.ofReal (max r 1) := by
  sorry

/-- A finite measure is large-scale Carleson, with constant its total mass. -/
theorem isCarlesonLarge_of_isFiniteMeasure (ν : Measure ℂ) [IsFiniteMeasure ν] :
    IsCarlesonLarge ν (ν univ).toNNReal := by
  sorry

theorem IsCarlesonLarge.withDensity_le_one {ν : Measure ℂ} {K : ℝ≥0} (h : IsCarlesonLarge ν K)
    {f : ℂ → ℝ≥0∞} (hf : ∀ z, f z ≤ 1) : IsCarlesonLarge (ν.withDensity f) K := by
  sorry

/-- The reflection `z ↦ z̄` preserves the discs centred on `ℝ`. -/
theorem IsCarlesonLarge.map_conj {ν : Measure ℂ} {K : ℝ≥0} (h : IsCarlesonLarge ν K) :
    IsCarlesonLarge (ν.map (starRingEnd ℂ)) K := by
  sorry

/-! ## The measure `e^{-ε|Im z|} dν` -/

theorem expImMeasure_absolutelyContinuous (ε : ℝ) (ν : Measure ℂ) : expImMeasure ε ν ≪ ν :=
  withDensity_absolutelyContinuous _ _

theorem isFiniteMeasure_expImMeasure {ε : ℝ} (hε : 0 ≤ ε) (ν : Measure ℂ) [IsFiniteMeasure ν] :
    IsFiniteMeasure (expImMeasure ε ν) := by
  sorry

theorem expImMeasure_restrict (ε : ℝ) (ν : Measure ℂ) {s : Set ℂ} (hs : MeasurableSet s) :
    expImMeasure ε (ν.restrict s) = (expImMeasure ε ν).restrict s := by
  sorry

theorem expImMeasure_map_conj (ε : ℝ) (ν : Measure ℂ) :
    expImMeasure ε (ν.map (starRingEnd ℂ)) = (expImMeasure ε ν).map (starRingEnd ℂ) := by
  sorry

/-- Damping by `e^{-ε|Im z|}` (`ε ≥ 0`) preserves the Carleson property. -/
theorem IsCarlesonLarge.to_expImMeasure {ε : ℝ} (hε : 0 ≤ ε) {ν : Measure ℂ} {K : ℝ≥0}
    (h : IsCarlesonLarge ν K) : IsCarlesonLarge (expImMeasure ε ν) K := by
  sorry

/-- **Transfer on strips.**  If `ν` is carried by the strip `|Im z| ≤ b` and `e^{-ε|Im z|} dν` is
Carleson with constant `K`, then `ν` is Carleson with constant `e^{εb} K`. -/
theorem IsCarlesonLarge.of_expImMeasure {ε b : ℝ} (hε : 0 ≤ ε) {ν : Measure ℂ} {K : ℝ≥0}
    (h : IsCarlesonLarge (expImMeasure ε ν) K) (hb : ∀ᵐ z ∂ν, |z.im| ≤ b) :
    IsCarlesonLarge ν (Real.toNNReal (Real.exp (ε * b)) * K) := by
  sorry

/-! ## Lebesgue measure on horizontal strips -/

/-- Lebesgue measure on a horizontal strip `a ≤ Im z ≤ b` is a two-sided Carleson measure with
constant `2(b - a)`: the disc `D(x, r)` meets the strip inside a rectangle of area `2r(b - a)`. -/
theorem isCarlesonWith_volume_strip {a b : ℝ} (hab : a ≤ b) :
    IsCarlesonWith (volume.restrict {z : ℂ | a ≤ z.im ∧ z.im ≤ b})
      (Real.toNNReal (2 * (b - a))) := by
  sorry

end OCS
