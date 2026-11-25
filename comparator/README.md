# Checking the main results with comparator

[comparator](https://github.com/leanprover/comparator) is a trustworthy judge for Lean proofs. It checks that every theorem in `config.json`:
1. is stated in `OCSSolution` exactly as in `OCSChallenge` (all declarations used in the statements must coincide);
2. uses no axioms beyond `propext`, `Quot.sound` and `Classical.choice`;
3. is accepted by the Lean kernel.

## Files

| File | Role |
|---|---|
| `../OCSChallenge.lean` | **The self-contained file with the main results.** It imports only `Mathlib`, contains every definition used in the statements (a verbatim copy of `OrtegaCerdaSeip/Defs.lean`), and states the 18 main theorems with `sorry`. |
| `statements.lean` | The main-theorem statements, copied verbatim into the challenge. |
| `../scripts/make_challenge.py` | Regenerates `OCSChallenge.lean` and `config.json` from `Defs.lean` and `statements.lean`. |
| `../OCSSolution.lean` | `import OrtegaCerdaSeip`. The project proves the theorems with the same names (namespace `OCS`). |
| `config.json` | The comparator configuration (18 theorems). |
| `last_run.log` | The output of the last run (2026-11-25, Lean/Mathlib v4.36.0, after the final quality pass: all 18 theorems accepted). |

## The 18 theorems

| Name | Paper | External hypothesis |
|---|---|---|
| `OCS.theorem1` | Theorem 1: interpolating ⟺ separated + two-sided Carleson + `D⁺ < τ/π` | — |
| `OCS.theorem1_of_beurlingLemma2` | Theorem 1, along the paper's route | `BeurlingLemma2` |
| `OCS.theorem1_sufficiency` | Theorem 1, ⇐ (§§3–4) | — |
| `OCS.theorem1_necessity_separated_carleson` | Theorem 1, ⇒ separation and Carleson (§2) | — |
| `OCS.theorem1_necessity_density` | Theorem 1, ⇒ `D⁺ < τ/π` (§2) | — |
| `OCS.theorem1_necessity_density_of_beurlingLemma2` | the same, along the paper's route | `BeurlingLemma2` |
| `OCS.lemma3` | Lemma 3, the multiplier lemma | — |
| `OCS.lemma4` | Lemma 4, `∂̄u = μ` with uniform bounds on ℝ | — |
| `OCS.theoremOCS` | Lemma 4 in the form quoted by MR1949832 (`OC.TheoremOCS`) | — |
| `OCS.beurling_lemma1` | Beurling's Lemma 1 | — |
| `OCS.lemma5` | Lemma 5 | — |
| `OCS.theorem2_necessity_le` | Theorem 2, ⇒ `D⁻(Λ') ≥ τ/π` | — |
| `OCS.theorem2_necessity` | Theorem 2, ⇒ `D⁻(Λ') > τ/π`, as printed | — |
| `OCS.theorem2_necessity_of_beurlingStability` | the same, along the paper's route | `BeurlingStability` |
| `OCS.theorem2_sufficiency` | Theorem 2, ⇐ (omitted in the paper) | — |
| `OCS.theorem2` | Theorem 2: sampling ⟺ a separated `Λ'` with `D⁻(Λ') > τ/π` | — |
| `OCS.beurling_lemma2` | `BeurlingLemma2`: Beurling's Lemma 2 for complex sequences | — |
| `OCS.beurling_stability` | `BeurlingStability`: Beurling's stability theorem for complex sequences | — |

`BeurlingLemma2` and `BeurlingStability` are `Prop`s defined in `Defs.lean`: the results of Beurling that the paper quotes without proof, in the complex form it uses.
- The three `_of_…` theorems record the paper's route and take them as hypotheses.
- `beurling_lemma2` and `beurling_stability` prove them.
- The unconditional theorems apply the `_of_…` theorems to those proofs.

## How to run

From the repository root:

```sh
lake exe cache get                     # prebuilt Mathlib
python3 scripts/make_challenge.py      # (re)generate OCSChallenge.lean and comparator/config.json
lake build OCSChallenge OCSSolution    # optional: warms the cache
lake comparator --config comparator/config.json
```

`lake comparator` (Lean ≥ 4.35) builds and exports `OCSChallenge` and `OCSSolution` inside a `bwrap` sandbox (bubblewrap must be installed) and runs the Lean kernel on the export.

**Symlinked packages.** The sandbox covers `/home` and binds only the project. If `.lake/packages` is a symlink to a directory outside the project (as during development, where the projects share a prebuilt Mathlib), bind its target read-only through `COMPARATOR_BWRAP`:

```sh
#!/bin/bash
# bwrap-pkgs: /usr/bin/bwrap plus a read-only bind of the shared package directory
PKGS=$(readlink -f "$PWD/.lake/packages")
args=(); done=0
for a in "$@"; do
  if [[ $done == 0 && $a == "--" ]]; then args+=(--ro-bind "$PKGS" "$PKGS"); done=1; fi
  args+=("$a")
done
exec /usr/bin/bwrap "${args[@]}"
```

```sh
COMPARATOR_BWRAP=/path/to/bwrap-pkgs lake comparator --config comparator/config.json
```

Expected final output:

```
Lean default kernel accepts the solution
Your solution is okay!
```
