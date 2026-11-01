# Planning draft (pre-blueprint) — Ortega-Cerdà & Seip 1999 (MR1682065), written 2026-11-01 ~21:50

Source: J. Ortega-Cerdà, K. Seip, *Multipliers for entire functions and an interpolation problem of Beurling*,
J. Funct. Anal. **162** (1999), 400–415. PDF `literature/1-s2.0-S0022123698933572-main.pdf` (16 pp., journal
pages 400–415; text layer is clean). Page images in the session scratchpad (`ocs/p-XX.png`).
(The Duke 1992 Berndtsson PDF in `literature/` is NOT this project.)

User requests: blueprint (one detailed md per module: proof, Lean statements, deps), git repo, independent-agent
review, implementation, comparator `Challenge.lean`, `formalization.yaml`, `NOTEBOOK.md`, push to
github.com/joaquimortega/MR1682065 (exists, empty, private). THEN: make `../MR1949832` (RMI) unconditional:
`OC.theorem3_weighted : OC.TheoremOCS → …`, where `OC.TheoremOCS` (MR1949832/OrtegaCerdaMultipliers/Defs.lean:150)
is Lemma 4 below with `limsup = 0` (RMI NOTEBOOK N-07).

## Paper content
- B_τ: entire, exponential type ≤ τ, bounded on ℝ; norm ‖f‖ = sup_ℝ |f|. Phragmén–Lindelöf: |f(z)| ≤ ‖f‖e^{τ|Im z|}.
- Interpolating: ∀(a_k) with sup|a_k|e^{−τ|Im λ_k|} < ∞ ∃ f ∈ B_τ, f(λ_k) = a_k. σ(z,ζ) = |z−ζ|/(1+|z−ζ|);
  separated: σ(λ_j,λ_k) ≥ δ; two-sided Carleson: Σ_{λ∈D}|Im λ| ≤ C r(D) for discs D centred on ℝ;
  D⁺(Λ) = lim_{A→∞} lim_{r→∞} n⁺_A(r)/r, n⁺_A(r) = max_t #(Λ ∩ {t<x<t+r, |y|<A}).
- **Theorem 1**: Λ interpolating for B_τ ⟺ separated + two-sided Carleson + D⁺(Λ) < τ/π.
- §2 necessity: (a) Λ∩ℂ_a^± interpolating for H^∞(ℂ_a^±) (g e^{iτz} trick) + Carleson's interpolation theorem
  [G p. 287] ⇒ separated + Carleson. (b) D⁺ < τ/π: interpolation constant K(Λ) (open mapping), Beurling's Lemmas 1, 2
  ([B p. 353], stated WITHOUT proof), Jensen's formula on discs D(x,A), squares inscribed in discs (Fig. 1), averaging
  over x ∈ [−R−A, R+A], Carleson ⇒ estimate (1) D⁺(Λ∩S_A) ≤ τ/π − C log A/A; D⁺(Λ∖S_A) ≤ K/A.
- §3 **Lemma 3** (multiplier lemma): U(z) = ∫[log|1−z/t| + (1−χ_{[−1,1]}(t)) Re(z/t)] m(t) dt + C, m ≃ 1 ⇒ ∃ entire F,
  zero set Γ real, separated, 0 ∉ Γ, with (2) |F|e^{−U} ≃ dist(z,Γ) for |Im z| ≤ 1, (3) |log F − U − iV| ≤ π‖1/m‖_∞/|Im z|.
  Proof: intervals I_j with ∫_{I_j} m = 1, γ_j = barycentre, μ = Σδ_{γ_j} − m dt, h, H primitives (bounded), (4).
  Then the construction of H_A (pp. 407–408): F_A = ∏(1−z/λ_k)e^{z Re(1/λ_k)}, Blaschke products B^± (interpolating,
  by Carleson), w_A, δ_A, Φ = log|F_A/B^±| with Riesz measure 2π(w_A+δ_A)dx, m = τ−ε−πw_A−πδ_A, averaging m_R,
  harmonic h = Φ + U_m − (τ−ε)|Im z| constant (Liouville-type), G = F F_A, perturbation F̃, H_A = F̃ F_A with
  |H_A(z)| ≃ e^{(τ−ε)|Im z|}σ(z,·), |H_A'(λ_k)| ≃ e^{(τ−ε)|Im λ_k|}/(1+|Im λ_k|).
- §4 **Lemma 4**: μ compactly supported, e^{−ε|Im z|}d|μ| two-sided Carleson ⇒ ∃u, ∂̄u = μ,
  limsup |u|e^{−ε|Im z|} < ∞, |u(x)| ≤ C(1 + ∫_{|z−x|<1} d|μ|/|x−z|), C = C(ε, Carleson const). Proof: μ = μ₁ + μ₂
  (|Im| ≤ 10 / ≥ 10); u₁ = (1/π)∫ sin ε(z−ζ)/(ε(z−ζ)²) dμ₁; Jones' formula v₁ for σ = e^{iεz}dμ₂ in ℂ⁺ (properties
  cited from [J]), u₂ = φ e^{−iεz} v₁ (cut-off φ), correction u₃ with the same kernel; u = u₁ + u₂ − u₃.
  Then interpolation on finite Λ' ⊂ Λ (Amar's extension: f = H_A u with ∂̄u = Σ a_k/H_A'(λ_k) δ_{λ_k}) + normal families.
- §5 alternative proof via Earl's interpolating Blaschke products [E], [G pp. 308–313] (iteration).
- §6 **Theorem 2**: Λ sampling for B_τ ⟺ ∃ separated Λ' ⊂ Λ with D⁻(Λ') > τ/π. Sufficiency OMITTED in the paper
  ("in essence identical to Beurling's proof"). Necessity: **Lemma 5** (sampling ⇒ separated sampling subsequence, via
  a Bernstein-type inequality), stability [B, Thm 4 p. 345] (cited) to pass to B_{τ+δ}, then a direct construction
  with G = ∏ sin(π(z−λ_k)/(R−2r)) and Phragmén–Lindelöf.

## Observations so far (NOTEBOOK candidates)
- p. 413–414: normalisation slip: "it is enough to show D⁻(Λ) ≥ τ" and "assume D⁻(Λ) = τ − ε" should be τ/π and
  (τ−ε)/π with D⁻ as defined (the theorem says D⁻ > τ/π).
- Lemma 3 (3): from (4), log F − U − iV = ∫H/(z−t)² dt − ∫H/t² dt; the real constant c₀ = ∫H(t)/t² dt must be
  absorbed by normalising F (multiply by e^{c₀}); otherwise (3) fails for large |Im z|.
- p. 408: "|H_A(z)| ≃ e^{(τ−ε)|Im z|} σ(z, Γ)" — check whether Γ should be Λ (zeros of H_A are Λ ∪ perturbed Γ).
- Lemma 4 as quoted by RMI needs limsup = 0; the proof gives it (u₁, u₃ by dominated convergence, v₁ = O(|z|^{−2})).
- Jones' bound on ℝ reduces to: e^{Re(...)} = e^{A(ζ)}·e^{−P(x, Im ζ)} with A ≤ C·Carleson const and
  P(x,t) = ∫_{Im w ≤ t} Im w/|x−w̄|² d|σ|, so ∫ (Im ζ/|x−ζ|²) e^{−P(x,Im ζ)} d|σ|(ζ) = ∫ e^{−P} dP ≤ 1.

## Strategy (draft)
- New library `OrtegaCerdaSeip`, namespace `OCS`; Lean/Mathlib v4.35.0; copy needed foundations from MR1949832 (OC)
  with provenance lines; do NOT require MR1949832 (it will vendor/require this project → avoid cycles).
- P1 Lemma 4 unconditional, incl. Jones' formula (∂̄v₁ = σ weakly, bounds on the strip 0 ≤ Im z ≤ 2, decay), kernel
  k(w) = sin(εw)/(πεw²) = 1/(πw)·(entire), Pompeiu for weak ∂̄ of measures, Carleson dyadic sums. Also prove
  `OCS.theoremOCS`-shaped statement matching `OC.TheoremOCS` verbatim (for RMI).
- P2 Lemma 3 unconditional (genus-1 canonical product via Mathlib multipliable/uniform products; (4) by double
  integration by parts; (2), (3) with normalisation). Lemma 5 and the D⁻ ≥ τ/π argument (Phragmén–Lindelöf).
- P3 Theorem 1 necessity, conditional on Carleson's interpolation theorem (necessity half) and Beurling Lemma 2
  (Lemma 1 is elementary: prove it). Mathlib has Jensen (`AnalyticOnNhd.circleAverage_log_norm`), PL (half planes,
  strips), Banach open mapping.
- P4 Theorem 1 sufficiency (§3 construction + §4), conditional on Carleson's theorem facts for interpolating
  Blaschke products; BOC `exists_holomorphic_clusterPt` for normal families.
- P5 Theorem 2: necessity conditional on [B, Thm 4]; sufficiency is omitted in the source.
- Skip §5 (alternative proof via Earl).
