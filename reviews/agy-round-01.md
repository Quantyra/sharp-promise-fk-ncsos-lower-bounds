# Independent Prepublication Review — Resources and Reproducibility Lens (AGY, `round-01`)

**Paper slug:** `sharp-promise-fk-ncsos-lower-bounds` (`v1.0.0`)  
**Frozen candidate commit:** `fc94779fee071ec3665ca00bc13c7f4a9a0da66a`  
**Immutable frozen copy:** `<FROZEN_SNAPSHOT>`  
**Assigned lens:** Resources and Reproducibility (AGY)

- **Verdict:** `GO-WITH-NOTES`
- **Severity tally:** `BLOCKER: 0 | MAJOR: 0 | MINOR: 2`

---

## Executive Summary

All 8 files in the frozen snapshot match their expected SHA-256 hashes and remained bit-for-bit unmodified throughout auditing. The pure-stdlib zero-float verifier [verify.py](../verify.py) executed cleanly (`exit 0`, zero warnings) across all four tested runtime modes—Python `3.14.10` and `3.13.7`, both `-O -u -B -W error` and `-u -B -W error`—producing a bit-for-bit identical mathematical payload (`920,050` exact checks across Checks `00`–`09`, `67,678` AST nodes, `227` bytecode code objects per mode / `454` aggregate). Two independent isolated Tectonic `0.17.0` rebuilds of [manuscript.tex](../manuscript.tex) with `SOURCE_DATE_EPOCH=1797552000` (`2026-12-18T00:00:00+00:00`) produced a **bit-for-bit SHA-256 identical** 33-page [manuscript.pdf](../manuscript.pdf) with `0` TeX warnings, `0` overfull/underfull boxes, and `0` undefined references/citations. File hygiene (UTF-8 no-BOM, LF-only, single trailing newline, zero trailing whitespace) and leak scanning (all tracked text files plus raw and all 89 FlateDecode-decompressed PDF streams) passed with zero unintended leaks. Epistemic boundaries (`formal_coverage = 0`, informal AI-assisted preprint status, classical tractability disclosures, serial Stage-1 open boundary, and ordinary $\mathrm{BPP}$ vs. $\mathrm{BQP}$ remaining strictly open) are consistently stated across all files. Two minor editorial/table precision issues and three non-blocking release/code notes are documented below.

---

## Numbered Findings

### Finding 1 — `MINOR`: Table 2 (`Check 06`) omits `19`q / `L = 14` for the `n = 5` (`4T`, `d = 2`) control
- **Reference:** [manuscript.tex](../manuscript.tex#L842) (Table 2, `Check~06` row, column 3 `Qubits / L`); compare [verify.py](../verify.py#L4402-L4412) (`Witness 6C`: `w6c_d2_n5_4T`).
- **Explanation:** Row 6 of Table 2 lists `Unbuf. n=7,8,9; buf. n=7,8 (Z, 12T); n=3,5 ctrls` in column 2 and `d = 1, 2, 3, 4` in column 4, while column 3 reports `$11, 23$--$33$q / $7, 15$--$26$`. The `n = 3` control (`w6a_d1_n3`, `d = 1`) has $4 + 7 = 11$ physical qubits ($L = 7$), and the six `n = 7, 8, 9` witnesses span `23`–`33` physical qubits ($L = 15$–`26`), but the `n = 5` 4-$T$ partial-locality control (`w6c_d2_n5_4T`, `d = 2`) has $5 + 14 = 19$ physical qubits and $L = 14$ gates, which falls outside both listed ranges.
- **Recommended fix:** Update column 3 of the `Check~06` row in [manuscript.tex](../manuscript.tex#L842) from `$11, 23$--$33$q / $7, 15$--$26$` to `$11, 19, 23$--$33$q / $7, 14$--$26$`.

### Finding 2 — `MINOR`: Slightly imprecise "untouched" wording for the $t_u = l + 1$ target-wire step in Remark 1
- **Reference:** [manuscript.tex](../manuscript.tex#L293-L299) (Remark 1, `\label{rem:mirror-arch1}`) and [verify.py](../verify.py#L1773-L1781) (`verify_mirror_ghz_arch1_deg2`, `for t_u in range(l_t + 1, r_t)`).
- **Explanation:** For $l := j$ and $r := 2n + 1 - j$ ($j = 1, \dots, n - 1$), the ordered-word identity telescopes $X_j^{(r-1)} \to X_j^{(r-2)} \to \dots \to X_j^{(l+1)} \to X_j^{(l)}$. Gates $U_{l+2}, \dots, U_{r-1}$ leave qubit $j$ untouched, while the final step $t_u = l + 1$ crosses $U_{l+1} = \CNOT_{0 \to j}$, where qubit $j$ is the active *target* wire rather than untouched. The algebraic relation $X_j^{(l+1)} - X_j^{(l)} = 0$ is still exact (since $\CNOT_{0\to j}^\dagger X_j \CNOT_{0\to j} = X_j$), and the ordered-word identity $2I = \sum L_r G_r R_r$ verified in Check 02 is mathematically sound, but saying *"every intervening gate between layers $l + 1$ and $r - 1$ leaves the target wire $X_j$ untouched"* omits the active-target invariance at $U_{l+1}$.
- **Recommended fix:** Clarify [manuscript.tex](../manuscript.tex#L293) to state that gates $U_{l+2}, \dots, U_{r-1}$ leave $X_j$ untouched and $U_{l+1} = \CNOT_{0 \to j}$ fixes its target wire $X_j$ ($X_j^{(l+1)} = X_j^{(l)}$), and adjust the comment at [verify.py](../verify.py#L1773) accordingly.

### Finding 3 — `NOTE`: Pre-release snapshot line in `README.md` awaiting post-Three-Lens release assembly
- **Reference:** [README.md](../README.md#L63).
- **Explanation:** Line 63 reads `Version 1.0.0 (frozen mathematical snapshot pending independent Three-Lens certification and Zenodo archival).` This is expected and intentional in the immutable frozen snapshot prior to post-Three-Lens release assembly, and was the only internal-stage keyword match in the entire repository (alongside benign `frozenset` identifiers in `verify.py` and `Positivstellensatz` matching `lens` in `manuscript.tex`/PDF).
- **Recommended fix:** Replace with final Zenodo DOI and release review-evidence links during the post-Three-Lens release assembly step (no action needed on the mathematical snapshot).

### Finding 4 — `NOTE`: Inline $\mathbb{Q}(\sqrt{2})$ $LDL^\top$ in Check 03 relies on construction-guaranteed symmetry/realness
- **Reference:** [verify.py](../verify.py#L2017-L2038) (`Check 03`, P2c grouped 6-gate $\CCZ$ FK certificate).
- **Explanation:** Unlike `certify_psd_ldlt` ([verify.py](../verify.py#L228-L230)), which explicitly asserts matrix symmetry before pivoting, the inline $56\times 56$ $\Q(\sqrt{2})$ $LDL^\top$ loop validates `dk.as_qsqrt2_pos()` (including `is_real_qsqrt2()`) on every diagonal pivot but does not explicitly assert `A_q2[i][j] == A_q2[j][i]` and `A_q2[i][j].is_real_qsqrt2()` on off-diagonals beforehand. Because `build_fk_hamiltonian_dense` enforces Hermiticity and all six gates in `gates_ccz_fk` are real over $\Q(\sqrt{2})$, the matrix is genuinely real symmetric over $\Q(\sqrt{2})$ by construction.
- **Recommended fix:** Optionally add an explicit pre-loop symmetry and `is_real_qsqrt2()` check on `A_q2` in future revisions for defensive parity with `certify_psd_ldlt`.

### Finding 5 — `NOTE`: Hardcoded section reference (`Section~5`) in Section 3 preamble
- **Reference:** [manuscript.tex](../manuscript.tex#L335).
- **Explanation:** Line 335 writes `in Section~5` as a literal number instead of `\ref{...}`. Section 5 is indeed *Linear Work-Degree Lower Bounds Against Exact-Clock FK (Model II-A)*, so the rendered reference is currently correct.
- **Recommended fix:** Optionally add `\label{sec:exact-clock-lb}` to Section 5 and replace `Section~5` with `Section~\ref{sec:exact-clock-lb}` if the manuscript is revised later.

---

## Verification Scope, Executed Operations, and Receipts

### 1. Frozen Directory Inventory and Immutability Check
Verified both before and after all command executions (exact 8 files, zero subdirectories, zero added/modified bytes):

| File | Bytes | SHA-256 |
|---|---:|---|
| [.zenodo.json](../.zenodo.json) | 8,475 | `4e55d899ba75643a8183d99e328bd9927483a036cf9fd104260dc05a1ac51a61` |
| [CITATION.cff](../CITATION.cff) | 1,616 | `df9d696c2e040cd66203d9ceaf9c06255c0c9122ac054aa0e88950260a2a940f` |
| [LICENSE](../LICENSE) | 18,656 | `9e5f1b3c610b9c2da5c313bf81d577a7d1acec686bdb0384edefa6df0f90cd94` |
| [README.md](../README.md) | 22,716 | `299dfc9c70334aa3af778da96c1e13416b4135b2c9e97c05d970fd91b6623f38` |
| [lean-certification-plan.md](../lean-certification-plan.md) | 16,992 | `90592e29c8494987091ebe3ceb98051902e0f24a1866f1212a335fbf81bf65d8` |
| [manuscript.pdf](../manuscript.pdf) | 373,311 | `1368d181c27ff7f3a7260b609fcd894337f2c051a7c1e7658652f34859647682` |
| [manuscript.tex](../manuscript.tex) | 161,570 | `6eda1d33e282801cb8246878ff15401988fde73000fe7781bcd04fd25bac52fe` |
| [verify.py](../verify.py) | 261,628 | `1f15f93023e4710ddf844a2b7cc6d849e6e0700d949475ba3cc27392ba297dec` |

### 2. Live Exact Python Verification (`verify.py`)
Executed directly inside `<FROZEN_SNAPSHOT>` across all four interpreter/flag combinations:

| Run | Command | Python | Exit Code | Internal Elapsed | Wall Time | Payload Identical |
|---|---|---|---:|---:|---:|---|
| 1 | `python -O -u -B -W error verify.py` | `3.14.10` | `0` | `62.627s` | `63.210s` | Baseline |
| 2 | `python -u -B -W error verify.py` | `3.14.10` | `0` | `64.016s` | `64.294s` | Yes |
| 3 | `python3.13 -O -u -B -W error verify.py` | `3.13.7` | `0` | `46.779s` | `47.547s` | Yes |
| 4 | `python3.13 -u -B -W error verify.py` | `3.13.7` | `0` | `63.068s` | `63.312s` | Yes |

- **Mathematical payload SHA-256** (excluding `python_version` and `elapsed` lines): `2c133c4ba88b8ee52b71a6329cc2349a35f4a092c690fc0e80f0c8cdfec0eaee` (bit-for-bit identical across all 4 runs).
- **Key stdout lines (verified identical across all 4 runs):**
  - `source_sha256       : 1f15f93023e4710ddf844a2b7cc6d849e6e0700d949475ba3cc27392ba297dec`
  - `ast_nodes           : 67678 (0 float/complex, 0 ast.Div, 0 ast.Pow, 0 pow(), 0 bare assert)`
  - `bytecode_code_objs  : 227 per mode / 454 aggregate (optimize=0 and optimize=1 audited)`
  - `formal_coverage     : 0`
  - `ordinary_bpp_vs_bqp : STRICTLY_OPEN`
  - `total_exact_checks  : 920050`
  - `STATUS              : ALL 10 MODULES PASSED (ORDINARY BPP vs BQP REMAINS STRICTLY OPEN)`
- **Independent source audit of [verify.py](../verify.py):** Full 6,372-line read confirmed zero indirect float escape hatches (`getattr`, `builtins`, `__import__`, `from_float`, `limit_denominator`, `math`/`cmath`/`decimal`/`numpy`/`scipy`/`sympy`), zero Python 3.11+-only AST syntax nodes, sound diagonal-pivoting rational `certify_psd_ldlt` + `hermitian_to_real_block` Hermiticity enforcement, sound frontier-exclusion DFS pruning in `certify_connected_cut_bound` (McGee $G_{24}$: `149,207` nodes, $\mu(G_{24}, 6) = 7$), sound spectral $LDL^\top$ Laplacian lower bound on $P_{17}$ ($\mu(P_{17}, 4) \ge 23$), and exact agreement of all module summary metrics with [manuscript.tex](../manuscript.tex) and [README.md](../README.md) (including exact sums `123,548` unbuffered seam checks, `21,008` off-diagonal weight transitions, `31,374` buffered seam checks, `10,894` unshifted $X$-basis checks, and `2,683` repeated-product checks).

### 3. Deterministic Isolated Tectonic PDF Rebuilds
Tool version: `Tectonic 0.17.0` (`tectonic`), environment `SOURCE_DATE_EPOCH=1797552000` (`2026-12-18T00:00:00+00:00`), copying only `manuscript.tex` into clean external scratch directories:

| Build | Command | Exit Code | Wall Time | Pages | Size | Rebuilt SHA-256 | Match Frozen PDF |
|---|---|---:|---:|---:|---:|---|---|
| 1 | `$env:SOURCE_DATE_EPOCH='1797552000'; tectonic.exe --keep-logs manuscript.tex` | `0` | `5.519s` | `33` | `373,311` | `1368d181c27ff7f3a7260b609fcd894337f2c051a7c1e7658652f34859647682` | **BIT-FOR-BIT MATCH** |
| 2 | `$env:SOURCE_DATE_EPOCH='1797552000'; tectonic.exe manuscript.tex` | `0` | `7.087s` | `33` | `373,311` | `1368d181c27ff7f3a7260b609fcd894337f2c051a7c1e7658652f34859647682` | **BIT-FOR-BIT MATCH** |

- **TeX log audit (`manuscript.log`, 433 lines):** `0` LaTeX/package warnings, `0` overfull/underfull `\hbox`/`\vbox` diagnostics, `0` undefined references/citations (`49` `\label`s, `33` referenced, `0` missing; `19` `\bibitem`s, all `19` cited, `0` missing), `0` rendered `(??)` markers in PDF content streams, `33` content page streams, `33` embedded subsetted fonts, deterministic `/CreationDate (D:20261218000000-00'00')`, `/Title` and `/Author` verified inside PDF object streams. (Windows stderr emitted only the benign host-environment `Fontconfig error: Cannot load default config file: No such file: (null)`.)

### 4. File Hygiene, Metadata Consistency, and Leak Scan
- **Encoding & line-ending hygiene (all 7 tracked text files):** `UTF-8` valid = `True`, `BOM` = `False`, `CR (\r)` = `False`, ends with single `\n` (`dbl_nl = False`), `trailing_ws_lines = 0`.
- **Metadata cross-consistency:** Exact title match across [.zenodo.json](../.zenodo.json), [CITATION.cff](../CITATION.cff) (both top-level and `preferred-citation`), [README.md](../README.md), [manuscript.tex](../manuscript.tex) (`pdftitle`), [lean-certification-plan.md](../lean-certification-plan.md), and [verify.py](../verify.py) (`PREPRINT_METADATA`). `.zenodo.json` is valid JSON with clean `<p>` HTML escaping (`0` stray `<`, `>`, or unescaped `&`); all `14` arXiv IDs in `manuscript.tex` match the `14` `10.48550/arXiv.*` `related_identifiers` in `.zenodo.json` and the `14` arXiv `/URI` annotations in `manuscript.pdf` 1-to-1 (plus the ORCID URL). Both SHA-256 digests documented in [README.md](../README.md#L38) and [README.md](../README.md#L49) match the frozen files.
- **Leak scan (all 7 text files + raw PDF non-stream sections + all 89/89 FlateDecode-decompressed PDF streams):** `0` local Windows/POSIX paths, usernames, tool paths, session/paper IDs (`S###`/`P0##`), API keys, emails, model/vendor names, or placeholder DOIs. (Only benign matches: `frozenset` in `verify.py`, `S10`/`S01` clock shift operator labels in `verify.py`, `lens` inside `Positivstellensatz`, and the intentional pre-release snapshot line at [README.md](../README.md#L63).)

---

## Limitations and Operations Not Performed

1. **Python 3.10–3.12 runtime execution:** `verify.py` was statically audited for Python 3.10+ compatibility (pure stdlib, `int.bit_count()`, legacy Python 3.10 bytecode division/power opcode checks, zero Python 3.11+ AST syntax), and live-executed on Python `3.13.7` and `3.14.10`, but Python `3.10`–`3.12` interpreters were not installed on this host and were not live-tested.
2. **External literature / URL resolution:** Per lens separation, no external network calls were made; external verification of cited papers, theorem/equation numbers in primary literature (including `arXiv:2605.29959`), and live URL/DOI resolution are outside this local AGY resources/reproducibility lens and belong to the literature lens.
3. **Visual pixel rendering of PDF pages:** PDF structural integrity, TeX log diagnostics (`0` warnings/overfulls), page count (`33`), embedded fonts, and decompressed stream content were audited programmatically, but rendered page bitmaps were not visually inspected pixel-by-pixel.
4. **Formalization / peer review status:** Confirmed `formal_coverage = 0`; this audit verifies executable arithmetic witnesses, deterministic compilation, metadata hygiene, and internal proof/code alignment, and does not constitute Lean kernel certification or formal human peer review. Ordinary total-language $\mathrm{BPP}$ versus $\mathrm{BQP}$ remains strictly open.
