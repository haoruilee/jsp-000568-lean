# Independent 3-Kernel Verification Report — JSP-000568 (Exact Commit `308cca4e2766`)

This report records independent multi-kernel verification of **exact, unmodified Proof Commit A** (`308cca4e2766f9fbb63cd92c05b2f9aedb5e6a18`, identical tree `5da76ac650ffdbc83bf660f7077b8b4bf90356a5` to server-signed PR #1 merge `a9dd3152c63c9faa357e09c756f2cf4ebee27f78`, born-immutable release `v1.0.0-proof`, Lean `v4.36.0`, `JSP-000568` / Erdős Problem #697 / Hall 1992 `[Ha92]`).

- **Proof Commit A**: `308cca4e2766f9fbb63cd92c05b2f9aedb5e6a18`
- **Exporter**: `leanexport` (`lean4export` `3.1.0`) built on `leanprover/lean4:v4.36.0` (Lean githash `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`)
- **Export format**: `3.1.0` NDJSON (`verification.SemanticBridge -- Erdos697.density_exists Erdos697.hasDensity_δ Erdos697.erdos_697.variants.delta_lt Erdos697.erdos_697.parts.i Erdos697.erdos_697.parts.ii JSP000568Bridge.erdos_697_part_i_unfolded JSP000568Bridge.erdos_697_part_ii_unfolded`, **7/7** target and bridge declarations present; `verification.SemanticBridge` publicly imports `Solution`)
- **Export artifact**: `602,721,515` bytes (`11,225,699` lines), deterministic SHA-256 `e01300185650495264815f62b2bf9510c80dc07254af7f965ca36fbce4717135` (verified identical across two exports: `18.63s` / `7,263,224 KB` RSS and `18.39s` / `7,263,640 KB` RSS; temporary NDJSON deleted after verification)
- **All axioms in export**: `['Classical.choice', 'Quot.sound', 'propext']` (`3` axiom records)
- **Kernel 1 (`Lean v4.36.0` + `leanchecker`)**: **PASS** — `lake env lean --trust=0 -DwarningAsError=true` exit `0` (`0` warnings) on all **6/6** non-Challenge `.lean` files; per-leaf `leanchecker` exit `0` on all **5/5** non-Challenge leaf modules:
  - `JSP000568.Density`: `3.23s`, `6,497,032 KB` RSS
  - `JSP000568.PartI`: `3.13s`, `6,497,588 KB` RSS
  - `JSP000568.PartII`: `3.46s`, `6,506,488 KB` RSS
  - `Solution`: `3.02s`, `6,478,088 KB` RSS
  - `verification.SemanticBridge`: `2.77s`, `6,478,212 KB` RSS
  *(Umbrella `JSP000568.lean` declares zero constants — only `public import`s `JSP000568.Density`, `JSP000568.PartI`, and `JSP000568.PartII` — and passes `--trust=0 -DwarningAsError=true`.)*
- **Kernel 2 (`con-ron --verified --jobs=8`)**: **PASS** — exit `0`, **`23.81s`**, peak RSS **`1,958,816 KB`**, **`con-ron: accepted 72499 declarations (--verified)`**.
- **Kernel 3 (`nanoda_bin 0.4.17`)**: **PASS** — exit `0`, **`39.25s`**, peak RSS **`633,100 KB`** (`use_stdin: false`, `nat_extension: true`, `string_extension: true`, `unpermitted_axiom_hard_error: true`, `print_success_message: true`, `permitted_axioms: ["propext", "Classical.choice", "Quot.sound"]`): **`Checked 75078 declarations with no typechecker errors`** (1 non-fatal pretty-printer notice: `"Unable to print axioms"`).

## Verified Declarations (7/7 Present in Export)

1. `Erdos697.density_exists`
2. `Erdos697.hasDensity_δ`
3. `Erdos697.erdos_697.variants.delta_lt`
4. `Erdos697.erdos_697.parts.i`
5. `Erdos697.erdos_697.parts.ii`
6. `JSP000568Bridge.erdos_697_part_i_unfolded`
7. `JSP000568Bridge.erdos_697_part_ii_unfolded`

## Raw External Kernel Outputs

```text
con-ron: 1 inductive blocks modelled in-process: Lean.Syntax (30 generated records, checked by the fold as declarations and not counted as records of the file)
con-ron: accepted 72499 declarations (--verified)
con_ron_time=23.81s rss=1958816KB
```

```text
Checked 75078 declarations with no typechecker errors, 1 pretty printer errors: [
    "Unable to print axioms",
]
nanoda_time=39.25s rss=633100KB
```
