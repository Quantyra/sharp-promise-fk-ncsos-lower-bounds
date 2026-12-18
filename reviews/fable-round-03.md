# Three-Lens Review, round-03, PROOFS AND QUANTIFIERS lens (fable)

**Paper:** `sharp-promise-fk-ncsos-lower-bounds` v1.0.0, frozen commit `fc94779fee071ec3665ca00bc13c7f4a9a0da66a`

## 1. Verdict

**GO-WITH-NOTES**

## 2. Severity tally

**BLOCKER: 0 | MAJOR: 0 | MINOR: 5**

I re-derived every theorem, the corollary, the remark and the proposition by hand and found no mathematical error in any statement or proof step. The five MINOR findings are one unstated proof step, one scope mismatch between a table and a theorem statement, two verifier-hardening gaps, and notation collisions. I did not execute `verify.py`, so every numeric receipt that the script only prints is unconfirmed by this lens.

## 3. Findings

### MINOR

**1. Theorem 6(b), T-buffer: the proof needs `M_T ≥ 2d`, but the statement only gives `M_T ≥ 2d − 1`.**
- Location: Theorem 6 statement, item (b), and the proof bullet "Case (b): Buffered Z/T families".
- The proof asserts `[L_mid+1−d, L_mid+d] ⊆ [n, L−n]`. With `L_mid = n + M_T/2` and `L − n = n + M_T`, the upper inclusion is equivalent to `M_T ≥ 2d`.
- The claim is true because `M_T = 4(2k+1)` is even, but that parity step is never stated. It is tight when `d ≡ 2 (mod 4)`, e.g. `d = 6`, `M_T = 12`.
- Fix: state `M_T ≥ 2d` (by parity) in the theorem and cite it at the window inclusion.

**2. Table 1 credits Theorem 4 with a lower bound on a circuit the theorem statement does not literally cover.**
- Location: Table 1, row "Serial Stage-1 H_e-Sweep Tseitin", Architecture I column; versus the Theorem 4 circuit definition ("Stage 1: Apply H^{⊗E}") and Proposition 1(2).
- The Step-0 contraction in the proof is layering-agnostic, since each `H_e` gives the same degree-1 identification. The proof therefore does cover the serial sweep, but the statement never says so.
- Fix: add one sentence to the definition of `C_Tseitin(G,b)` or to Theorem 4 saying the result holds for any serialization of Stage 1.

**3. Headline receipts are printed, not asserted (`verify.py:6347–6368`).**
- The script exits 0 regardless of these values. The following are never pinned by `check(...)`:
  - total check count 920,050; AST node count 67,678; code-object counts 227 / 454;
  - LDLᵀ ranks 88, 70 (`:2899–2900`), 47 (`:3058–3059`), 66 for Check 05 (`:3446–3447`), 62 (`:4211–4212`), 66 for the n=3 control (`:4320–4321`);
  - basis size 43 for Check 05 (`:3418`); all seam counts (`:4437–4465`); McGee DFS node count 149,207 (`:4910–4916`); the 10,894 and 2,683 counts (`:5434–5436`).
- The manuscript (abstract, §6.2, Table 2, the per-check paragraphs), README and `.zenodo.json` present these as certified.
- By hand I reproduced the basis sizes 83, 699, 79, 43, 36, 34 and 30, the 465-pair histogram, the 781 count, and the aggregate seam sums (123,548; 21,008; 31,374).
- Fix: pin each quoted receipt with a `check(...)`, or relabel them as observed stdout.

**4. The HZH "single-generator deletion" control is vacuous (`verify.py:1926–1938`).**
- Dropping one nonzero term from a sum equal to `2I` can never still equal `2I`, so this check cannot fail.
- Theorem 3(P1) ("failing under every single-generator deletion") and the README ("5/5 failing deletions") read as evidence that each generator is necessary, which the code does not establish.
- Fix: either reword to "each of the five generators enters with nonzero coefficient", or, for each deleted generator, exhibit a ±1 assignment satisfying the other four relations.

**5. Notation collisions inside proofs.**
- `μ` denotes the endpoint constant (Theorem 2(3)), the mid-range boundary `μ(G, s_min)`, and the phase coefficient `μ(P,Q)`. The last two both appear in Theorem 7 Step 4 (eq. thm7-shifted next to condition thm7-cond).
- `L` is both circuit length and a left multiplier (Architecture I item 2, Theorem 4 Step 6, Theorem 5).
- `b_0..b_4` activation bits in Theorem 4 Step 2 collide with charges `b_v`.
- `χ` is both the backward trajectory `χ_t` and the characters `χ_loc`, `χ_X`, `χ(D)`.
- Proposition 1(1) says "Stage-3 shortcut" and `t_2` for a two-stage circuit.
- Fix: rename (e.g. `κ(P,Q)`, multipliers `A, B`, mask bits `β_i`, "Stage-B").

### NOTE (not in tally)

**6. Theorems 4 and 5 have no finite instance inside their hypotheses.**
- `8d < a` with `d ≥ 1` forces `s_min ≥ 8`, so `m ≥ 32`; Theorem 5 forces `a > 64`, so `m ≥ 256`.
- Every Check 04/05 moment matrix uses a modified `s_min` and a selected or condensed basis (`:2965`, `:3006`, `:3013`, `:3319`). This is disclosed in the manuscript, README and docstring; the all-n claims rest on the written proofs only, which I found sound.
- By contrast, the Theorem 7/8 witnesses are in range. I checked against the `μ` values asserted in Check 07 (`:4869–4916`):

| Witness | Condition | Value vs μ |
|---|---|---|
| P₁₀, d=1 | 2d + 2⌊k/2⌋ < μ | 4 < 5 |
| McGee G₂₄, d=2 | same | 6 < 7 |
| P₁₃, d=3 | same | 12 < 14 |
| K₅,₅, d=2 | 2d + 2 + 2⌊k/2⌋ < μ | 10 < 11 |
| P₁₇, d=3 | same | 16 < 24 |

- The Theorem 6 witnesses (n = 7, 8, 9) are also in range.

**7. Slack constants (true as stated, not tight).**
- The Theorem 1(2) proof already works at `d = 2` in Architecture I.
- Theorem 4 only uses `6d < a`.
- Theorem 5 only needs `D = 4d + 2`.

**8. Check 02 brackets `λ_min(M_L)` for L = 1, 2, 3 (`:1556–1570`); it does not test the cosine closed form exactly.** "Certify λ_min" in §2.2 slightly overstates this.

**9. Rötteler replay.**
- Gate relations come from hardcoded conjugation rules (`:2299–2329`), not matrix conjugation as in the CCZ replay; the statevector run only checks β.
- The four deletion controls (`:2416–2430`) show the fixed replay procedure fails on mutated circuits with β ∈ {−1/2, 0}, which are not sharp-promise instances.

**10. Wrapper wording.**
- README "Exact two-sided intermediate stabilizer extent" refers to bounds, not an exact value.
- "Classical reversible circuits … are P-complete" should read "evaluation of …".

**11. Outside this lens; hand-off to the other lenses.**
- Not checked: the equation and lemma numbers cited from Watson, Bravyi et al. (Prop. 1, Eq. 31) and Rötteler (Thm. 6).
- Not checked: the existence of `klm26` (arXiv:2605.29959), the GitHub URLs, the "Python 3.14.10" version string, the 33-page count and the PDF SHA.
- §6.1 cites neither Parekh–Thompson nor any other quantum-SoS lower-bound literature, so the novelty claims are not calibrated against it.

## 4. Proof audit ledger

All items below were re-derived by hand.

| Result | What I checked | Outcome |
|---|---|---|
| Theorem 1 | Square forms of `H_prop,t`; both Cauchy–Schwarz chains; degree safety of `P' = U_t†Z_iU_t` (the weight-4 element sits in `V_6` and is factored as a product of two `V_3` elements); factor peeling; Architecture I induction | Sound |
| Theorem 2(1) | Gauge conjugation; reducing subspace; complement bound by clock reversal; eigenvector boundary conditions; Perron–Frobenius; constant `4 − 2√2` | Sound |
| Theorem 2(2) | LDLᵀ lift, including cross terms and `d_t ℓ_t = −1/2` | Sound |
| Theorem 2(3) | Both algebraic identities; the telescoping to eq. (mirror-tele); `A_k†A_k`, `B_k†B_k`; endpoint decomposition (forces `μ = α/(2(1+α))`); Poincaré inequality; `λ` values 1/3600, 1/1200, 1/8448, 1/2112; square counts 17 and 22 | Sound |
| Remark 1 | Telescoped term by term to `2I`, unreduced degree ≤ 3 | Sound |
| Theorem 3 | HZH identity; `λ_1 = 1/1088`; CCZ tracking chain; the 17-term identity as ordered words; Rötteler `D`-elimination; Fourier formula and top coefficient; `2^{−M_2}(CCZ) = 11/32` by direct count | Sound |
| Theorem 4 | Step-0 quotient map; sector commutation; mask lemma; `3·supp ≥ min(h,1)·A(J)`; well-definedness and multiplicativity of `χ_loc`; transitivity; rank-1 phase identity; centrality of signed residuals; Y-residual; both boundary cases | Sound |
| Theorem 5 | Extent monotonicity; branch reduction to CCZ ⊗ + ⊗ 0; `2^m` decomposition; all intertwining identities; `W̃ Z_B W̃` formula; degree budgets `8d+4 < 2D`; idle-register handling | Sound |
| Theorem 6 | Legal/illegal clock split; summand formula; Hamming-weight triangle bounds; cross-term annihilation; canonical extension; normalization; every Hamiltonian term; spot value −3/4 at n = 7 | Sound (see finding 1) |
| Corollary 1 | Identical circuit in Theorems 2(3) and 6(a) | Sound |
| Theorem 7 | X-basis formula; boundary-residual bound (`j*` and `k−1−j*` both ≤ ⌊k/2⌋); band and cluster argument (uses `3·s_min < m`); phase cancellation in Step 4; every Step-5 evaluation | Sound |
| Theorem 8 | Intertwining; `S̃†S̃` identity; Clifford-weight budget `D = d+1`; `W X_B W` expansion; Part (3) arithmetic | Sound |
| Proposition 1 | The K₄ Fourier contradiction; the 2×2 minor entries; the K₃,₃ component-parity count `[1,1,0,1,0,0]` | Sound |

The Architecture II versus III comparison in Corollary 1 is between two different filtrations (total weight versus work-only weight). The paper frames it that way, and I have no objection.

## 5. Manuscript versus `verify.py` correspondence

- **Coverage.** Every "Check NN" claim in the manuscript maps to code that computes what is described. I found no hardcoded outcomes and no check that silently returns true, other than finding 4 and the trivially true `e_v == 3` branch at `:2956`.
- **Extrapolation.** No all-n statement is extrapolated from finite checks. The verifier docstring and manuscript both say universal quantification rests on the proofs.
- **Asserted in code.** Ranks 84, 122, 64, 54 and 32 for the Check 08 submatrices; `μ` values for all graphs; Cheeger constants; the 17-term and 2I identities; unreduced-degree budgets; 0 omitted propagation terms at n = 7, 8, 9.
- **Not asserted.** The list in finding 3.

## 6. Wrapper consistency

- **README, `CITATION.cff`, `.zenodo.json`, `lean-certification-plan.md`:** theorem statements, hypotheses (cubic versus k-regular, fixed-k asymptotics, free commutators only for Theorem 4), constants, non-claims and `formal_coverage = 0` all match `manuscript.tex`. I found no overclaim beyond findings 3 and 4 and the wording points in note 10.
- **Bibliography:** all 19 entries are cited, and the 14 arXiv DOIs in `.zenodo.json` match the 14 arXiv-bearing entries.
- **verify.py SHA:** the SHA-256 quoted in the README equals the one in the packet header.
- **Absent by design:** DOI and review-evidence files, as stated in the governance rules.

## 7. Scope, operations and limitations

- **Performed.** A full read of `manuscript.tex`, `README.md`, `CITATION.cff`, `.zenodo.json` and `lean-certification-plan.md` from the packet, and a full read of `verify.py` (lines 1–6373) with the Read tool. All derivations and arithmetic cross-checks were done by hand.
- **Not performed.**
  - I did not execute `verify.py` or any other code, and ran no shell commands.
  - I did not rebuild the PDF.
  - I did no web or literature lookup.
  - I used no subagents, made no git operations, and edited or wrote no files (including no plan file).
- **Limitations.**
  - Exit status, runtime and every stdout-only number are unconfirmed here.
  - File hashes other than the verify.py match above were not recomputed.
  - Correctness of external theorems is taken as cited.
  - This is an informal single-reviewer AI audit, not a formal proof check. Ordinary BPP versus BQP remains strictly open and nothing in the package claims otherwise.
