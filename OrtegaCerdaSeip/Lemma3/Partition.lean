import OrtegaCerdaSeip.Defs

/-!
# M07 (Lemma 3) — the partition, the barycentres and the Peano kernel

See `blueprint/M07_Lemma3.md`, §1.1–§1.4.  Paper, p. 406.

For a weight `m` with `0 < a ≤ m ≤ b`:
* `multPrim m x = ∫_0^x m` is a strictly increasing bijection `ℝ → ℝ`;
* `multPt m j = x_j` with `∫_0^{x_j} m = j` (`x_0 = 0`), so `∫_{I_j} m = 1`, `1/b ≤ |I_j| ≤ 1/a`;
* `multBary m j = γ_j = ∫_{I_j} t m(t) dt`, at distance `≥ a/(2b²)` from both endpoints of `I_j`;
* `multGamma m = Γ = {γ_j : j ∈ ℤ}`: separated (`|γ_j − γ_k| ≥ a/b²`), `0 ∉ Γ`;
* `multPeanoLoc m j` is the paper's `H` on `I_j`:
  `H(x) = (x − γ_j)⁺ − ∫_{x_j}^x (x − t) m(t) dt`, `H(x_j) = H(x_{j+1}) = 0`, `|H| ≤ |I_j|/2`;
  `multPeanoH m` is the global `H` (`= ∫_0^x h`, `h = ∫_0^x dμ`, `μ = ∑ δ_{γ_j} − m dt`);
* the Peano-kernel identity (paper's (4) before summation):
  `g(γ_j) − ∫_{I_j} g m = ∫_{I_j} H g''` (`multErr_eq_integral_peano`).
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ComplexConjugate

noncomputable section

namespace OCS

/-- The hypotheses of Lemma 3 on the weight: `m` measurable and `0 < a ≤ m ≤ b`. -/
structure IsMultWeight (m : ℝ → ℝ) (a b : ℝ) : Prop where
  measurable : Measurable m
  pos : 0 < a
  le : ∀ t, a ≤ m t
  ge : ∀ t, m t ≤ b

/-- `M(x) = ∫_0^x m`. -/
def multPrim (m : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..x, m t

/-- The partition points `x_j = M⁻¹(j)`. -/
def multPt (m : ℝ → ℝ) (j : ℤ) : ℝ :=
  sInf {x : ℝ | (j : ℝ) ≤ multPrim m x}

/-- The index of the interval containing `x`: `j(x) = ⌊M(x)⌋`, so `x ∈ I_{j(x)}`. -/
def multIdx (m : ℝ → ℝ) (x : ℝ) : ℤ :=
  ⌊multPrim m x⌋

/-- The barycentre `γ_j = ∫_{I_j} t m(t) dt`. -/
def multBary (m : ℝ → ℝ) (j : ℤ) : ℝ :=
  ∫ t in multPt m j..multPt m (j + 1), t * m t

/-- The zero set `Γ = {γ_j : j ∈ ℤ}`. -/
def multGamma (m : ℝ → ℝ) : Set ℝ :=
  range (multBary m)

/-- The Peano kernel on `I_j`: `H_j(x) = (x − γ_j)⁺ − ∫_{x_j}^x (x − t) m(t) dt`. -/
def multPeanoLoc (m : ℝ → ℝ) (j : ℤ) (x : ℝ) : ℝ :=
  max (x - multBary m j) 0 - ∫ t in multPt m j..x, (x - t) * m t

/-- The global Peano kernel `H(x) = H_{j(x)}(x)`, the paper's `H = ∫_0^x h`. -/
def multPeanoH (m : ℝ → ℝ) (x : ℝ) : ℝ :=
  multPeanoLoc m (multIdx m x) x

/-- The local error functional `E_j(g) = g(γ_j) − ∫_{I_j} g m`; the paper's
`∫_{I_j} g dμ` with `μ = ∑ δ_{γ_j} − m dt`. -/
def multErr (m : ℝ → ℝ) (g : ℝ → ℝ) (j : ℤ) : ℝ :=
  g (multBary m j) - ∫ t in multPt m j..multPt m (j + 1), g t * m t

/-! ## The primitive `M` -/

theorem IsMultWeight.le_b {m : ℝ → ℝ} {a b : ℝ} (hw : IsMultWeight m a b) : a ≤ b :=
  (hw.le 0).trans (hw.ge 0)

theorem IsMultWeight.intervalIntegrable {m : ℝ → ℝ} {a b : ℝ} (hw : IsMultWeight m a b)
    (x y : ℝ) : IntervalIntegrable m volume x y := by
  sorry

theorem multPrim_sub_bounds {m : ℝ → ℝ} {a b : ℝ} (hw : IsMultWeight m a b) {x y : ℝ}
    (hxy : x ≤ y) :
    a * (y - x) ≤ multPrim m y - multPrim m x ∧ multPrim m y - multPrim m x ≤ b * (y - x) := by
  sorry

theorem continuous_multPrim {m : ℝ → ℝ} {a b : ℝ} (hw : IsMultWeight m a b) :
    Continuous (multPrim m) := by
  sorry

theorem strictMono_multPrim {m : ℝ → ℝ} {a b : ℝ} (hw : IsMultWeight m a b) :
    StrictMono (multPrim m) := by
  sorry

/-! ## The partition -/

theorem multPrim_multPt {m : ℝ → ℝ} {a b : ℝ} (hw : IsMultWeight m a b) (j : ℤ) :
    multPrim m (multPt m j) = j := by
  sorry

theorem multPt_zero {m : ℝ → ℝ} {a b : ℝ} (hw : IsMultWeight m a b) : multPt m 0 = 0 := by
  sorry

theorem strictMono_multPt {m : ℝ → ℝ} {a b : ℝ} (hw : IsMultWeight m a b) :
    StrictMono (multPt m) := by
  sorry

/-- `∫_{I_j} m = 1`. -/
theorem integral_multPt {m : ℝ → ℝ} {a b : ℝ} (hw : IsMultWeight m a b) (j : ℤ) :
    ∫ t in multPt m j..multPt m (j + 1), m t = 1 := by
  sorry

/-- `1/b ≤ |I_j| ≤ 1/a`. -/
theorem multPt_succ_sub_bounds {m : ℝ → ℝ} {a b : ℝ} (hw : IsMultWeight m a b) (j : ℤ) :
    1 / b ≤ multPt m (j + 1) - multPt m j ∧ multPt m (j + 1) - multPt m j ≤ 1 / a := by
  sorry

/-- `|x_j| ≥ |j|/b`. -/
theorem abs_multPt_ge {m : ℝ → ℝ} {a b : ℝ} (hw : IsMultWeight m a b) (j : ℤ) :
    |(j : ℝ)| / b ≤ |multPt m j| := by
  sorry

/-- `x ∈ I_{j(x)} = [x_{j(x)}, x_{j(x)+1})`. -/
theorem multIdx_mem {m : ℝ → ℝ} {a b : ℝ} (hw : IsMultWeight m a b) (x : ℝ) :
    multPt m (multIdx m x) ≤ x ∧ x < multPt m (multIdx m x + 1) := by
  sorry

theorem multIdx_eq_iff {m : ℝ → ℝ} {a b : ℝ} (hw : IsMultWeight m a b) {x : ℝ} {j : ℤ} :
    multIdx m x = j ↔ x ∈ Ico (multPt m j) (multPt m (j + 1)) := by
  sorry

/-! ## The barycentres -/

/-- `γ_j` is at distance `≥ a/(2b²)` from both endpoints of `I_j`. -/
theorem multBary_mem {m : ℝ → ℝ} {a b : ℝ} (hw : IsMultWeight m a b) (j : ℤ) :
    multPt m j + a / (2 * b ^ 2) ≤ multBary m j ∧
      multBary m j + a / (2 * b ^ 2) ≤ multPt m (j + 1) := by
  sorry

/-- `γ_k − γ_j ≥ a/b²` for `j < k`. -/
theorem multBary_sub_ge {m : ℝ → ℝ} {a b : ℝ} (hw : IsMultWeight m a b) {j k : ℤ} (hjk : j < k) :
    a / b ^ 2 ≤ multBary m k - multBary m j := by
  sorry

theorem strictMono_multBary {m : ℝ → ℝ} {a b : ℝ} (hw : IsMultWeight m a b) :
    StrictMono (multBary m) := by
  sorry

/-- `0 ∉ Γ` (`0 = x_0` is an endpoint, `γ_j` is interior). -/
theorem zero_notMem_multGamma {m : ℝ → ℝ} {a b : ℝ} (hw : IsMultWeight m a b) :
    (0 : ℝ) ∉ multGamma m := by
  sorry

/-- `Γ` is separated (for the paper's `σ`). -/
theorem isSeparated_multGamma {m : ℝ → ℝ} {a b : ℝ} (hw : IsMultWeight m a b) :
    IsSeparated ((fun t : ℝ ↦ (t : ℂ)) '' multGamma m) := by
  sorry

/-- `∑_j γ_j⁻² < ∞`. -/
theorem summable_multBary_inv_sq {m : ℝ → ℝ} {a b : ℝ} (hw : IsMultWeight m a b) :
    Summable fun j : ℤ ↦ (multBary m j)⁻¹ ^ 2 := by
  sorry

/-- The nearest points of `Γ` to `z` with `Re z ∈ I_k` are among `γ_{k−1}, γ_k, γ_{k+1}`:
every `γ_j` with `|j − k| ≥ 2` is farther than one of them. -/
theorem norm_sub_multBary_far {m : ℝ → ℝ} {a b : ℝ} (hw : IsMultWeight m a b) (z : ℂ) {j : ℤ}
    (hj : 2 ≤ |j - multIdx m z.re|) :
    (‖z - multBary m (multIdx m z.re + 1)‖ ≤ ‖z - multBary m j‖ ∧ multIdx m z.re < j) ∨
      (‖z - multBary m (multIdx m z.re - 1)‖ ≤ ‖z - multBary m j‖ ∧ j < multIdx m z.re) := by
  sorry

/-! ## The Peano kernel -/

/-- `H(x_j) = 0` on `I_j` (trivial) and `H(x_{j+1}) = 0` (the choice of `γ_j`). -/
theorem multPeanoLoc_endpoints {m : ℝ → ℝ} {a b : ℝ} (hw : IsMultWeight m a b) (j : ℤ) :
    multPeanoLoc m j (multPt m j) = 0 ∧ multPeanoLoc m j (multPt m (j + 1)) = 0 := by
  sorry

/-- `|H| ≤ min(x − x_j, x_{j+1} − x) ≤ |I_j|/2 ≤ 1/(2a)` on `I_j`. -/
theorem abs_multPeanoLoc_le {m : ℝ → ℝ} {a b : ℝ} (hw : IsMultWeight m a b) (j : ℤ) {x : ℝ}
    (hx : x ∈ Icc (multPt m j) (multPt m (j + 1))) : |multPeanoLoc m j x| ≤ 1 / (2 * a) := by
  sorry

theorem abs_multPeanoH_le {m : ℝ → ℝ} {a b : ℝ} (hw : IsMultWeight m a b) (x : ℝ) :
    |multPeanoH m x| ≤ 1 / (2 * a) := by
  sorry

theorem measurable_multPeanoH {m : ℝ → ℝ} {a b : ℝ} (hw : IsMultWeight m a b) :
    Measurable (multPeanoH m) := by
  sorry

/-- On `I_j` the global and the local kernels agree. -/
theorem multPeanoH_eq {m : ℝ → ℝ} {a b : ℝ} (hw : IsMultWeight m a b) {j : ℤ} {x : ℝ}
    (hx : x ∈ Icc (multPt m j) (multPt m (j + 1))) : multPeanoH m x = multPeanoLoc m j x := by
  sorry

/-- **The Peano-kernel identity** (the paper's (4) on one interval, "integrating by parts
twice"): `E_j(g) = g(γ_j) − ∫_{I_j} g m = ∫_{I_j} H g''` for `g ∈ C²` near `I_j`. -/
theorem multErr_eq_integral_peano {m : ℝ → ℝ} {a b : ℝ} (hw : IsMultWeight m a b) (j : ℤ)
    {g g' g'' : ℝ → ℝ}
    (hg : ∀ t ∈ Icc (multPt m j) (multPt m (j + 1)), HasDerivAt g (g' t) t)
    (hg' : ∀ t ∈ Icc (multPt m j) (multPt m (j + 1)), HasDerivAt g' (g'' t) t)
    (hg'' : IntervalIntegrable g'' volume (multPt m j) (multPt m (j + 1))) :
    multErr m g j = ∫ t in multPt m j..multPt m (j + 1), multPeanoLoc m j t * g'' t := by
  sorry

/-- The Peano bound: `|E_j(g)| ≤ (1/(2a)) ∫_{I_j} |g''|`. -/
theorem abs_multErr_le {m : ℝ → ℝ} {a b : ℝ} (hw : IsMultWeight m a b) (j : ℤ)
    {g g' g'' : ℝ → ℝ}
    (hg : ∀ t ∈ Icc (multPt m j) (multPt m (j + 1)), HasDerivAt g (g' t) t)
    (hg' : ∀ t ∈ Icc (multPt m j) (multPt m (j + 1)), HasDerivAt g' (g'' t) t)
    (hg'' : IntervalIntegrable g'' volume (multPt m j) (multPt m (j + 1))) :
    |multErr m g j| ≤ 1 / (2 * a) * ∫ t in multPt m j..multPt m (j + 1), |g'' t| := by
  sorry

end OCS
