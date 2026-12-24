# JSP-000568 — Phase Transition for Divisors ≡ 1 (mod m) below exp(m^α) (Erdős Problem #697)

A complete, clean-room, zero-`sorry` Lean 4 formalization of **Erdős Problem #697** (`JSP-000568`, R. R. Hall 1992 `[Ha92]`):

> Let $\delta(m, \alpha)$ be the natural density of positive integers divisible by some $d \equiv 1 \pmod m$ with $1 < d < \exp(m^\alpha)$. Does the limit $\lim_{m \to \infty} \delta(m, \alpha)$ jump from $0$ to $1$ at $\beta = 1 / \log 2$?

The answer is **yes**. This repository proves all solved statements of `FormalConjectures/ErdosProblems/697.lean` unconditionally in Lean 4 (`leanprover/lean4:v4.36.0`, pure 9-package `mathlib4@fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, zero `native_decide`, zero `maxHeartbeats`), using minimal unmodified Apache-2.0 vendored slices of `PaperLib` (17 files) and `TauCeti` (70 files) for unconditional Siegel–Walfisz and Mertens estimates.

## Main Theorems

In [`Challenge.lean`](Challenge.lean) and [`Solution.lean`](Solution.lean) (verbatim match with `FormalConjectures/ErdosProblems/697.lean`, with private `import JSP000568` in `Solution.lean`):

- `Erdos697.density_exists` — for every $m, \alpha$, the natural density exists.
- `Erdos697.hasDensity_δ` — `Erdos697.δ m α` realizes that natural density.
- `Erdos697.erdos_697.variants.delta_lt` — for $m > 0$, $\delta(m, \alpha) < (m^\alpha + 1) / m$.
- `Erdos697.erdos_697.parts.i` — for $\alpha < 1 / \log 2$, $\lim_{m \to \infty} \delta(m, \alpha) = 0$.
- `Erdos697.erdos_697.parts.ii` — for $1 / \log 2 < \alpha$, $\lim_{m \to \infty} \delta(m, \alpha) = 1$.

In [`verification/SemanticBridge.lean`](verification/SemanticBridge.lean):

- `JSP000568Bridge.erdos_697_part_i_unfolded`
- `JSP000568Bridge.erdos_697_part_ii_unfolded`

Both unfold `Set.partialDensity`, `Set.HasDensity`, and `Nat.ModEq` into `Finset.range`, `Finset.filter`, and `Filter.Tendsto`.

## Proof Architecture

| Module | Lines | Role |
|---|---:|---|
| `JSP000568/Density.lean` | 1,772 | Periodic natural density, `density_exists_proof`, `deltaVal`, `delta_lt_proof`, CRT prime-divisibility and Chebyshev tail bounds, elementary symmetric sum sandwiches against $W^r / r!$, and uniform reciprocal prime sums in APs via Siegel–Walfisz and discrete Abel summation. |
| `JSP000568/PartI.lean` | 1,810 | Hall's upper bound ($\alpha < 1 / \log 2 \implies \delta(m, \alpha) \to 0$): `delta_lt_proof` for $\alpha < 1$, and for $1 \le \alpha < 1/\log 2$ decomposition into four negligible bad sets plus a good set bounded by factoring out $P^+(d)$ and applying Siegel–Walfisz. |
| `JSP000568/PartII.lean` | 2,850 | Hall's lower bound ($\alpha > 1 / \log 2 \implies \delta(m, \alpha) \to 1$): slice decomposition over prime divisors in $(z_0, z]$, first and second moments of residue-1 subset products via Siegel–Walfisz and `elemSym` sandwiches, and Chebyshev concentration. |
| `JSP000568.lean` | 26 | Umbrella re-export module (`public import`s `Density`, `PartI`, `PartII`). |
| `verification/SemanticBridge.lean` | 83 | Unfolded pure-Mathlib restatements of Parts (i) and (ii). |
| `Challenge.lean` / `Solution.lean` | 97 / 107 | Palomar comparator pair (`comparator.json`, `enable_nanoda: true`) matching `FormalConjectures/ErdosProblems/697.lean` verbatim (`Set.partialDensity`, `Set.HasDensity`, `Erdos697.δ`, and all 5 theorems). |

## Build & Verification

- **Toolchain**: `leanprover/lean4:v4.36.0` (Lean githash `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`)
- **Dependencies**: pure 9-package `mathlib4` pinned to `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, plus unmodified Apache-2.0 vendored slices of `PaperLib` (`91adefe6461210c45db016e24d90cbff62062886`, 17 files) and `TauCeti` (`d91980bdc255e6e50506be147ad9bcb88eb9fcc0`, 70 files); see [`THIRD_PARTY.md`](THIRD_PARTY.md) and `licenses/`.
- **Immutable Proof Commit A**: `308cca4e2766f9fbb63cd92c05b2f9aedb5e6a18` (104 tracked files incl. `LICENSE`, tree `5da76ac650ffdbc83bf660f7077b8b4bf90356a5`, PR #1 server-signed merge `a9dd3152c63c9faa357e09c756f2cf4ebee27f78`, born-immutable release [`v1.0.0-proof`](https://github.com/haoruilee/jsp-000568-lean/releases/tag/v1.0.0-proof))
- **Reports**: [`verification/lean-verify-report.md`](verification/lean-verify-report.md) and [`verification/multi-kernel-report.md`](verification/multi-kernel-report.md)

```bash
lake build JSP000568 Solution Challenge verification.SemanticBridge
lake env lean --trust=0 -DwarningAsError=true \
  JSP000568/Density.lean JSP000568/PartI.lean JSP000568/PartII.lean \
  JSP000568.lean Solution.lean verification/SemanticBridge.lean
```

*(Note: post-Commit-A updates on `main` modify only documentation, verification reports, the CI workflow, and `formalization.yaml` metadata. Every `.lean` file, `comparator.json`, `lakefile.toml`, `lake-manifest.json`, `lean-toolchain`, `THIRD_PARTY.md`, and `licenses/` file remains bit-for-bit identical to immutable Proof Commit A `308cca4e2766f9fbb63cd92c05b2f9aedb5e6a18`.)*

### Verification & Review Status

- **Automated checks (completed on Commit A `308cca4e2766f9fbb63cd92c05b2f9aedb5e6a18`, release `v1.0.0-proof`):** GitHub Actions CI run [`51305023285`](https://github.com/haoruilee/jsp-000568-lean/actions/runs/51305023285) (`success`), official `audit.py` (`standard_axioms_only`, `inputs_stable: true`), `6/6` `lake env lean --trust=0 -DwarningAsError=true`, `5/5` non-Challenge leaf `leanchecker`, `7/7` target/bridge strict `Expr` equality and `#print axioms` strictly `[propext, Classical.choice, Quot.sound]`, `lake comparator` (`enable_nanoda: true`), `con-ron --verified --jobs=8` (`72,499` declarations, `23.81s`), and `nanoda_bin 0.4.17` (`75,078` declarations, `39.25s`, 1 non-fatal pretty-printer notice `"Unable to print axioms"`).
- **Maintainer review (`@haoruilee`):** reviewed statement parity against `FormalConjectures/ErdosProblems/697.lean` and `FormalConjecturesForMathlib/Data/Set/Density.lean`, transitive axiom/hygiene outputs, and build/CI logs.
- **External review:** independent human/external maintainer review is pending.

## Attribution & Prior Partial Work

- **Mathematical sources**:
  - P. Erdős, *Some unconventional problems in number theory*, Astérisque (1979), 73–82 (`[Er79e]`, tracked as Erdős Problem #697, `https://www.erdosproblems.com/697`).
  - R. R. Hall, *On some conjectures of P. Erdős in Astérisque. I*, J. Number Theory 42 (1992), no. 3, 313–319 (`doi:10.1016/0022-314X(92)90096-8`, `[Ha92]`).
- **Lean 4 formalization**: `@haoruilee` (clean-room formalization). Open `google-deepmind/formal-conjectures` PRs `#8737` and `#9161` and public repositories `gabriellignelli/erdos697-delta-lt` and `mxa-project0/erdos697-delta-lt` cover only `density_exists` / `delta_lt`; `parts.i` and `parts.ii` (`[Ha92]`) were unclaimed in the sources surveyed as of 2026-12-23.
- **License**: Apache-2.0 (see [`LICENSE`](LICENSE) and [`THIRD_PARTY.md`](THIRD_PARTY.md)).
