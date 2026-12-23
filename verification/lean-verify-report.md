# Pre-Submission `lean-verify` Report — JSP-000568 (Erdős Problem #697 / Hall 1992 `[Ha92]`)

## Verdict

**Verification passed.**

At immutable Proof Commit A **`308cca4e2766f9fbb63cd92c05b2f9aedb5e6a18`** (`https://github.com/haoruilee/jsp-000568-lean`, 104 tracked files including `LICENSE`, PR #1 server-signed merge `a9dd3152c63c9faa357e09c756f2cf4ebee27f78`, identical git tree `5da76ac650ffdbc83bf660f7077b8b4bf90356a5`, born-immutable release tag `v1.0.0-proof`), the Lean 4 (`v4.36.0`) formalization completely and unconditionally proves all solved statements of **Erdős Problem #697** (`JSP-000568`: phase transition at $\beta = 1 / \log 2$ for the natural density $\delta(m, \alpha)$ of integers divisible by some $d \equiv 1 \pmod m$ with $1 < d < \exp(m^\alpha)$, R. R. Hall 1992 `[Ha92]`, *J. Number Theory* 42(3), 313–319, `doi:10.1016/0022-314X(92)90096-8`):

1. **Palomar Challenge / Solution Targets (`Challenge.lean` / `Solution.lean`, matching `FormalConjectures/ErdosProblems/697.lean` verbatim)**:
   - `Erdos697.density_exists`
   - `Erdos697.hasDensity_δ`
   - `Erdos697.erdos_697.variants.delta_lt`
   - `Erdos697.erdos_697.parts.i` ($\alpha < 1 / \log 2 \implies \delta(m, \alpha) \to 0$)
   - `Erdos697.erdos_697.parts.ii` ($1 / \log 2 < \alpha \implies \delta(m, \alpha) \to 1$)
   *(Plus verbatim definitions `Set.partialDensity`, `Set.HasDensity`, and `Erdos697.δ`; `Solution.lean` uses a private `import JSP000568` so its public signature scope matches `Challenge.lean`.)*
2. **Unfolded Pure-Mathlib Semantic Bridges (`verification/SemanticBridge.lean`)**:
   - `JSP000568Bridge.erdos_697_part_i_unfolded`
   - `JSP000568Bridge.erdos_697_part_ii_unfolded`
   Both restate Parts (i) and (ii) directly using `Finset.range`, `Finset.filter`, `d % m = 1 % m`, and `Filter.Tendsto`.

All targets build cleanly (`lake build JSP000568 Solution Challenge verification.SemanticBridge`, 18,440 jobs; zero errors, zero warnings outside the four intended `Challenge.lean` `sorry` warnings), pass `lake env lean --trust=0 -DwarningAsError=true` across all 6/6 non-Challenge authored `.lean` files, pass independent `leanchecker` replay across all 5/5 non-Challenge leaf modules (`JSP000568.Density` `3.23s`, `JSP000568.PartI` `3.13s`, `JSP000568.PartII` `3.46s`, `Solution` `3.02s`, `verification.SemanticBridge` `2.77s`, exit code 0), pass `lake comparator` (`enable_nanoda: true`, `"nanoda kernel accepts the solution"`, `"Lean default kernel accepts the solution"`, `"Your solution is okay!"`), pass strict `Expr` equality (`Challenge` vs `Solution`), pass the official `skills/lean-verify/scripts/audit.py` target-scoped audit (`exit_code = 0`, `mechanical_status = "standard_axioms_only"`, `inputs_stable = true` across all 7 declarations), and depend strictly on `[propext, Classical.choice, Quot.sound]`.

*(Note: commits on `main` after `a9dd3152c63c9faa357e09c756f2cf4ebee27f78` add only documentation, verification reports, and the CI workflow; every proof, vendored library, bridge, `Challenge.lean`, `Solution.lean`, `comparator.json`, `formalization.yaml`, toolchain, `THIRD_PARTY.md`, `licenses/`, and manifest file remains bit-for-bit identical to immutable Proof Commit A `308cca4e2766f9fbb63cd92c05b2f9aedb5e6a18`.)*

## Explicit Conclusions

1. **Does the proof address the specified original problem?** **Yes.**
   - Catalog entry `JSP-000568` (`problems/catalog-0501-0600.md`) records Erdős Problem #697 (*"Does the density of integers having a divisor in a prescribed residue class exhibit a phase transition as parameters vary?"*, proposed no later than 1979, solved by `[Ha92]`, *J. Number Theory* 42 (1992), 313–319).
   - `Challenge.lean` and `Solution.lean` match `FormalConjectures/ErdosProblems/697.lean` (plus `Set.partialDensity` and `Set.HasDensity` from `FormalConjecturesForMathlib/Data/Set/Density.lean`) verbatim, and `JSP000568/{Density,PartI,PartII}.lean` prove `density_exists`, `hasDensity_δ`, `delta_lt`, `parts.i`, and `parts.ii` unconditionally.
   - `verification/SemanticBridge.lean` unfolds `Set.partialDensity`, `Set.HasDensity`, and `Nat.ModEq` into `Finset.range`/`Finset.filter` natural density directly.
2. **Did the specified commit actually pass verification?** **Yes.**
   - Checked exact proof tree: Commit A `308cca4e2766f9fbb63cd92c05b2f9aedb5e6a18` and server-signed PR #1 merge `a9dd3152c63c9faa357e09c756f2cf4ebee27f78` (identical tree `5da76ac650ffdbc83bf660f7077b8b4bf90356a5`).
   - `lake build JSP000568 Solution Challenge verification.SemanticBridge` succeeded with 0 errors and only the four intended `Challenge.lean` `sorry` warnings.
   - `lake env lean --trust=0 -DwarningAsError=true` exited with code 0 on all 6 non-Challenge authored `.lean` files (`JSP000568/Density.lean`, `JSP000568/PartI.lean`, `JSP000568/PartII.lean`, `JSP000568.lean`, `Solution.lean`, `verification/SemanticBridge.lean`).
   - `leanchecker` exited with code 0 on all 5 non-Challenge leaf modules (`JSP000568.Density` `3.23s`, `JSP000568.PartI` `3.13s`, `JSP000568.PartII` `3.46s`, `Solution` `3.02s`, `verification.SemanticBridge` `2.77s`).
   - `skills/lean-verify/scripts/audit.py` (`script_sha256: 5db45dddcb4d588bc27e7c7161fbca5cedaa3e73e1c40843d21f5a214323cd07`, `manifest_sha256: a3fe4f4866df16e2fd804e8b4ab64a863fe08793b24ddc5af0f635ddf16d57f9`, run at identical-tree merge `a9dd3152c63c9faa357e09c756f2cf4ebee27f78`) passed `preflight` (`ready_for_target_checks = true`, `exit_code = 0`) and `run` (`exit_code = 0`, `mechanical_status = "standard_axioms_only"`, `inputs_stable = true`) for all 7 declarations.
   - Independent 3-kernel replay (`con-ron --verified --jobs=8` and `nanoda_bin 0.4.17`) also passed; see [`multi-kernel-report.md`](multi-kernel-report.md).
3. **Does it fully prove the target theorem?** **Yes.**
   - Zero `sorry`, zero `admit`, zero custom `axiom` declarations, zero `set_option maxHeartbeats`, and zero `native_decide` / `Lean.ofReduceBool` / `Lean.trustCompiler` dependencies exist anywhere outside `Challenge.lean`.
4. **Does it meet the Lean completeness requirements for this verification?** **Meets.**

## Verification Levels Completed & Provenance

- **Static & statement review**: Completed against `JSP-000568` (`problems/catalog-0501-0600.md`), `https://www.erdosproblems.com/697`, `[Ha92]` (`doi:10.1016/0022-314X(92)90096-8`), and `google-deepmind/formal-conjectures` (`FormalConjectures/ErdosProblems/697.lean`).
- **Clean-room & prior-partial-work note**: Authored independently without copying any external Erdős #697 proof. Open `google-deepmind/formal-conjectures` PRs `#8737` (`density_exists`) and `#9161` (`density_exists` and `delta_lt`), as well as public repositories `gabriellignelli/erdos697-delta-lt` and `mxa-project0/erdos697-delta-lt`, cover only `density_exists` / `delta_lt`; `erdos_697.parts.i` and `erdos_697.parts.ii` (`[Ha92]`) were unclaimed in that queue.
- **Actual Lean execution & transitive axiom audit**: Completed with `leanprover/lean4:v4.36.0` (Lean githash `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`), `lake build`, `#print axioms` (`--trust=0`), `lake comparator`, and `skills/lean-verify/scripts/audit.py`.
- **Trust-zero check & external kernel replay**: `lake env lean --trust=0 -DwarningAsError=true` passed (exit code 0) on all 6 non-Challenge authored `.lean` files, `leanchecker` passed on all 5 non-Challenge leaf modules, and both `con-ron` and `nanoda_bin 0.4.17` accepted the exported environment.
- **Dependency provenance**: `lake-manifest.json` pins the pure 9-package `mathlib4` dependency (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, standard upstream Mathlib `.olean` cache). Two minimal unmodified Apache-2.0 source slices are vendored in-repo for unconditional Siegel–Walfisz and Mertens estimates (documented in `THIRD_PARTY.md`, license texts in `licenses/`):
  - `google-deepmind/formal-papers` (`PaperLib`) @ `91adefe6461210c45db016e24d90cbff62062886` (17 `.lean` files)
  - `TauCetiProject/TauCeti` @ `d91980bdc255e6e50506be147ad9bcb88eb9fcc0` (70 `.lean` files)

## Target & Core File Hashes (Commit `308cca4e2766f9fbb63cd92c05b2f9aedb5e6a18`)

- `LICENSE`: `c71d239df91726fc519c6eb72d318ec65820627232b2f796219e87dcf35d0ab4`
- `THIRD_PARTY.md`: `07afaba6ab40da77664fcae740f12ad46d9020f4e470b6daa0b96bde9e8ae99a`
- `lean-toolchain` (`leanprover/lean4:v4.36.0`): `582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a`
- `lakefile.toml`: `b1667295aee0b07c2f9ac32b32cb5cebb294a9743285730f9b949b8fc2c46d42`
- `lake-manifest.json`: `c9718abd4c46e3af41762f011b28ee61a0e79aaff744235ca24b893ecc32269d`
- `comparator.json`: `8f8b5d662650fbf5dd8c4d94696cc5cd054e4367359ecd187ba5782dd673f6ae`
- `formalization.yaml`: `98e238d7893c249bfd26332d6dd62e85f53c0e75e976a3db380cb971f87603b5`
- `Challenge.lean`: `1acf2182273414832cf611cddf0083a38e45ce76f8ec31ffe995ef4504a3a7b3`
- `Solution.lean`: `562a71d293334422f3482778e51c08f04a738a9979740987650520edd54db6ca`
- `JSP000568.lean`: `cf06e1a65cf311af7a33ed90024a92f2a52559c0b004b0b8eebb04ecf3a97e42`
- `JSP000568/Density.lean`: `ccaced7cc787c3c02aaf4f03404ad2d66928b5041fe9e220d8cce002377227e7`
- `JSP000568/PartI.lean`: `7e98854794751448aef0dbd817da862800ce3c5a0ffd580e29ac1c740ca02699`
- `JSP000568/PartII.lean`: `c36a0028234daa709202d6b841b313dc1b2616da7290c55d107829e1ecaee8c2`
- `verification/SemanticBridge.lean`: `76da1d17b0f64138df99093da50f44793ae8c852cf6a518c5b2dd258226b393a`

*(Remaining 90 tracked files in Commit A: `.gitignore`, `licenses/FormalPapers-Apache-2.0.txt`, `licenses/TauCeti-Apache-2.0.txt`, 17 unmodified `PaperLib` files, and 70 unmodified `TauCeti` files.)*

| Target Declaration | Role | Status | Transitive Axioms |
| --- | --- | --- | --- |
| `Erdos697.density_exists` | `theorem` | `standard_axioms_only` | `propext`, `Classical.choice`, `Quot.sound` |
| `Erdos697.hasDensity_δ` | `theorem` | `standard_axioms_only` | `propext`, `Classical.choice`, `Quot.sound` |
| `Erdos697.erdos_697.variants.delta_lt` | `theorem` | `standard_axioms_only` | `propext`, `Classical.choice`, `Quot.sound` |
| `Erdos697.erdos_697.parts.i` | `theorem` | `standard_axioms_only` | `propext`, `Classical.choice`, `Quot.sound` |
| `Erdos697.erdos_697.parts.ii` | `theorem` | `standard_axioms_only` | `propext`, `Classical.choice`, `Quot.sound` |
| `JSP000568Bridge.erdos_697_part_i_unfolded` | `bridge` | `standard_axioms_only` | `propext`, `Classical.choice`, `Quot.sound` |
| `JSP000568Bridge.erdos_697_part_ii_unfolded` | `bridge` | `standard_axioms_only` | `propext`, `Classical.choice`, `Quot.sound` |
