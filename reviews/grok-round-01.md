I'll start with targeted literature searches on the cited theorems and equation locators, using snippets only.

**Verdict: `GO-WITH-NOTES`**

**Severity tally: `BLOCKER: 0 | MAJOR: 0 | MINOR: 2`**

The frozen snapshot does not over-claim ordinary BPP versus BQP, Lean coverage, peer review, or a Zenodo DOI. The bibliographic identities that search snippets actually resolve match the manuscript. Two statement-level defects remain: a repeated Watson locator mislabel, and a vacuous “consequently” on the linear lower bounds whenever the feasible-degree interval is empty.

## Findings

### 1. MINOR — Watson’s Eq. (4.12) is cited as the endpoint-penalty eigenvalue

**Where:** `manuscript.tex` proof of Theorem 2(1) (the Watson “cf.” sentence), prior-work item 1, and `README.md` Theorem 2 summary.

**What the sources say:** On arXiv:1910.01481, Lemma 4.4 is the Starting Penalty Lemma. Its minimum statement is Eq. (4.11),

\[
\min_k \lambda_0(\Delta(T)+|k\rangle\langle k|)=1-\cos(\pi/(2T)),
\]

attained at \(k=1\) and \(k=T\) for \(T>T_0\). Eq. (4.12) is only the \(k=1\) line of that proof. Lemma 5.8 is the EQMA Clairvoyance Lemma, and Eq. (5.34) really is \(\lambda_0=1-\cos(\pi/(2T))\) on the legal NO subspace of a standard-form Hamiltonian.

**Why it matters:** The numerical value used in Theorem 2(1) agrees with those displays, and the manuscript proves the Model II-A identity itself (gauge, Perron–Frobenius, sine concavity). The citation adjective is still wrong, and Lemma 5.8 is not a verbatim theorem about Model II-A.

**Fix:** Cite Eq. (4.11) for the min-over-endpoints formula and Eq. (4.12) only as the \(k=1\) evaluation. Keep Lemma 5.8 / Eq. (5.34) as the standard-form deterministic NO-case comparison. Say explicitly that Theorem 2(1) is proved in the exact-clock model in this paper.

### 2. MINOR — “Consequently \(d^*\ge\ldots\)” is not entailed when no positive degree is feasible

**Where:** Theorem 4 (`d^*\ge\lceil a/8\rceil`), the Theorem 5 contrapositive \(64r\ge a\), and Theorem 7(2) (`d^*_{\mathrm{Cl}}\ge\lceil(\mu-2\lfloor k/2\rfloor)/2\rceil` for every \(k\)-regular \(G\) with \(m\ge 4\)). Theorem 8 uses the same pattern.

**What fails:** Each proof shows a pseudo-expectation only for degrees inside a strict inequality (`8d<a`, `8(4d+4)<a`, `2d+2\lfloor k/2\rfloor<\mu`). If that integer range contains no \(d\ge 1\), the universal claim is vacuous and does not imply a positive lower bound.

This emptiness is the typical small-graph case, not an edge curiosity. For cubic \(G\), \(a=\min(h(G),1)(\lfloor m/4\rfloor+1)\). On \(K_{3,3}\) one has \(h=5/3\) and \(a=2\), so \(\lceil a/8\rceil=1\) and \(8d<a\) has no \(d\ge 1\). On Petersen, \(a=3\). On Heawood, \(a=4\). The same gap hits \(K_4\) in Theorem 7: \(\mu(K_4,1)=4\) and \(2d+2<4\) has no \(d\ge 1\), while the displayed bound is still \(d^*\ge 1\). The witness captions already say the Petersen sufficient range is empty. The theorem sentences do not.

Where the range is nonempty, the contrapositive is valid. On fixed-\(k\) expanders, \(a\) and \(\mu\) grow and \(d^*=\Omega(n)\) is the right asymptotic. The factor \(\min(h,1)\) and the constants \(1/8\), \(1/32\), and \(1/2\) are absorbed by \(\Omega\) for bounded-degree families. The loose inequalities \(64r\ge a\) and \((2+2\lfloor k/2\rfloor)d^*\ge\mu\) do follow from the sharp cutoff once some \(d\ge 1\) has actually been ruled in.

**Fix:** Split the claim. Feasibility: a normalized PSD pseudo-expectation exists for every integer \(d\ge 1\) obeying the cutoff. Lower bound: if that cutoff admits some \(d\ge 1\), then \(d^*\) is at least one more than the largest such \(d\). State \(\Omega(h(G)n)\) only for fixed-\(k\) families with \(h(G)\) bounded away from zero, or write \(\Omega(\min(h(G),1)\,n)\).

## Prior-work checks that held

Snippets match the bibliography and the attributions in the prior-work section.

| Item | Snippet result |
|---|---|
| Kitaev–Shen–Vyalyi, GSM 47, AMS, 2002 | Authors, year, title, and series match. Domain-wall / circuit-to-Hamiltonian attribution is the standard one. |
| Kempe–Kitaev–Regev, SIAM J. Comput. 35 (2006), arXiv:quant-ph/0406180 | They prove 2-local Hamiltonian is QMA-complete. The manuscript assigns them that theorem. |
| Navascués–Pironio–Acín, New J. Phys. 10 (2008) 073013, arXiv:0803.4290 | Title and journal match `npa08`. |
| Pironio–Navascués–Acín, SIAM J. Optim. 20 (2010) 2157–2180, arXiv:0903.4368 | Title and journal match `pna10`. This is the ncSoS hierarchy; the 2008 paper is the Bell-correlation hierarchy. The joint “NPA / ncSoS” wording matches that split. |
| Grigoriev, Theoret. Comput. Sci. 259 (2001) 613–622 | Linear Positivstellensatz degree lower bound for Tseitin on constant-degree expanders. The archived text uses an \(r\)-regular expander (example \(r=6\)), which the manuscript correctly calls constant-degree. |
| Schoenebeck, FOCS 2008, pp. 593–602 | \(\Omega(n)\)-level Lasserre lower bounds for random \(k\)-XOR, \(k\ge 3\), and predicates implied by those XOR constraints. |
| Rötteler, arXiv:0811.3208, SODA 2010 | Theorem 6 is the bent-function hidden-shift oracle algorithm. Maiorana–McFarland duality is a later lemma in the same HTML. The cubic \(f(x,y)=x\cdot y+y_0 y_1 y_2\) circuit is this paper’s instantiation. |
| Bravyi–Browne–Calpin–Campbell–Gosset–Howard, Quantum 3 (2019) 181, arXiv:1808.00128 | Proposition 1 is multiplicativity of stabilizer extent for factors on at most 3 qubits. Eq. (31) is \(\xi(\lvert\mathrm{CCZ}\rangle)=16/9\). The manuscript applies both only after computational-basis projections isolate 3-qubit \(\lvert\mathrm{CCZ}\rangle\) factors. The matching upper bound \(\xi\le 2^m\) is this paper’s decomposition. |
| Hastings–O’Donnell, arXiv:2110.10701, STOC 2022 | Fermionic / SYK low-degree SoS. The manuscript describes it that way. |
| Klep–Leijenhorst–Magron, arXiv:2605.29959 | Title and abstract match: even-weight Pauli Hamiltonians, NPA-type error \(C(k)\xi^{n,4}_{d+1}/n\), Krawtchouk root, one-ancilla reduction. |
| Feynman 1985/1986, Gottesman arXiv:quant-ph/9807006, Aaronson–Gottesman arXiv:quant-ph/0406196, Bravyi–Gosset arXiv:1601.07601, Raghavendra–Weitz arXiv:1702.05139, Leone–Oliviero–Hamma arXiv:2106.12587, van Dam–Hallgren–Ip arXiv:quant-ph/0211140 | Author/year/arXiv strings in the bibliography and `.zenodo.json` `related_identifiers` agree with the snippets. |

Queries aimed at Parekh–Thompson and at Bene Watts–Kothari–Schaeffer–Tal together with “NPA” or “quantum sum-of-squares” did not return a paper whose stated theorem is this sharp-promise, three-architecture FK degree classification. Those names are absent from `manuscript.tex`. That absence is not, on the snippets retrieved, a misattribution. It also does not certify novelty.

## Adversarial scope checks that held

- **BPP versus BQP.** The abstract, the non-claims list, `README.md`, `CITATION.cff`, `.zenodo.json`, and `lean-certification-plan.md` all say the same thing: sharp-promise \(\beta\in\{+1,-1\}\) is a restricted decision problem, ordinary total-language BPP versus BQP is open, `formal_coverage = 0`, the work is AI-assisted, and it is not Lean-checked or externally peer-reviewed. `.zenodo.json` has no DOI for this preprint. `CITATION.cff` types it as `unpublished`.
- **Classical tractability.** Clifford Tseitin is placed in P by Gottesman–Knill. The white-box disentangler \(W_e=\mathrm{Toffoli}_{e_B,e_C\to e_A}\) is disclosed in the body and the README. The \(T\)-buffer is described as single-qubit phases on GHZ. The lower bounds are about three ncSoS architectures, not about arbitrary BPP algorithms.
- **Theorem 1.** Degree 3 is tied to \(\{X,\mathrm{CNOT},\mathrm{Toffoli}\}\) and to conjugated \(Z\)-polynomials of weight at most 3. Untouched wires stay weight 1 under \(U^\dagger Z_i U\). The text already says that gate grouping or unbounded-arity reversible gates can change the filtration. Architecture II is marked “not established” for this family.
- **Theorem 2(1).** For \(\beta=-1\), \(H_{\mathrm{in}}\) is the Hamming-weight operator, so its kernel is exactly \(\lvert 0^n\rangle\) and the complement is bounded by 1. The legal history line reduces to \(\Delta_{\mathrm{path}}+\lvert L\rangle\langle L\rvert\), and clock reversal matches the input-penalty form on the complement. The constants check: \(2\sin^2(\pi/(4N))\ge(4-2\sqrt{2})/N^2>1/N^2\) for \(N\ge 2\), using \(\sin x/x\ge\sin(\pi/8)/(\pi/8)\) on \((0,\pi/8]\).
- **Mirror-GHZ.** With \(E=C H\), \(E^\dagger Z_0 E=X_0 Z_1\cdots Z_{n-1}\) on the data register. On \(\lvert 0\rangle\) the extra \(Z\)’s disappear, so the final computational state is \(\lvert 10^{n-1}\rangle\lvert 0\rangle_{\mathrm{anc}}\), as used in Theorem 6. The prefix states \(\lvert w^{(s)}\rangle=1^s 0^{n-s}\) match the CNOT sweep. Weight \(<s\) kills \(\langle 0^n\rvert P\lvert w^{(s)}\rangle\).
- **Theorem 6.** For \(n\ge 7\), \(d=\lfloor(n-1)/2\rfloor\ge 3\), so \(2d\ge 6\) and every 5-local propagation term splits into factors of weight at most 3. Illegal clock strings are exactly those with a `01` substring, and the diagonal clock penalty is then at least 1. The \(Z\)-buffer window \([n,n+2d-1]\) is exactly the full-GHZ buffer. \(M_T=8\lceil(2d-5)/8\rceil+4\) is a multiple of 4 but not of 8, so \(\zeta_8^{M_T}=-1\), and \(M_T\ge 2d-1\). Each \(T\), on any qubit, multiplies only the \(\lvert 1^n\rangle\) branch by \(\zeta_8\).
- **Extent.** Greedy matchings obey \(\lvert M\rvert\ge\lvert E\rvert/(2k-1)\). For cubic graphs \(\lvert E\rvert/5\ge m/4\). Proposition 1 applies to the post-measurement 3-qubit factors. \(\xi\le 2^m\) is the \(\ell_1\) bound from the \(2^m\)-term graph-state decomposition after \(H^{\otimes V}\).
- **Open boundary.** Serial Stage-1 \(H_e\)-sweep Exact-Clock FK is marked open in the abstract, the classification table, Proposition 1, the README, and the Zenodo description.
- **Small-graph arithmetic.** \(h(K_{3,3})=5/3\) is the \(\lvert S\rvert=3\) ratio with two vertices in one part. The 4 full masks plus 27 partial masks are the 31 masks named in Check 04.

## Verification scope

**Searches actually run (snippets only; no URL fetch):**

1. `Watson arXiv:1910.01481 Lemma 4.4 equation 4.12 endpoint penalty path clock`
2. `Bravyi Browne Calpin Campbell Gosset Howard Quantum 2019 arXiv:1808.00128 Proposition 1 equation 31 stabilizer extent CCZ 16/9`
3. `Kitaev Shen Vyalyi 2002 Classical and Quantum Computation Feynman-Kitaev Hamiltonian domain wall`
4. `Kempe Kitaev Regev 2006 The Complexity of the Local Hamiltonian Problem 5-local QMA-complete`
5. `Pironio Navascués Acín SIOPT 2010 convergent hierarchy semidefinite programs NPA`
6. `Grigoriev 2001 linear degree Positivstellensatz Tseitin expander`
7. `Schoenebeck FOCS 2008 linear level Lasserre random k-XOR`
8. `Rötteler arXiv:0811.3208 bent functions hidden shift Maiorana-McFarland`
9. `Hastings O'Donnell STOC 2022 optimizing strongly interacting fermionic Hamiltonians`
10. `Parekh Thompson Watts Kothari Schaeffer Tal quantum sum of squares NPA`
11. `site:arxiv.org/html/1910.01481 Lemma 5.8 equation 5.34`
12. `site:arxiv.org/html/1808.00128 "16/9" stabilizer extent CCZ Proposition`
13. `Parekh Thompson "quantum sum of squares" arXiv`
14. `Watts Kothari Schaeffer Tal "quantum SoS" OR NPA QMA`
15. `Pironio Navascués Acín SIAM Journal on Optimization 2010 0903.4368`
16. `site:arxiv.org/abs/2605.29959 Klep Leijenhorst Magron Krawtchouk`
17. `site:arxiv.org/html/0811.3208 Theorem 6 bent Maiorana-McFarland`
18. `Bene Watts Kothari Schaeffer Tal quantum sum-of-squares OR NPA hierarchy QMA`

**Files read:** `manuscript.tex` (front matter, architecture definitions, Theorems 1–2 and 4–7 proofs and statements, prior-work section, bibliography, witness table), `README.md`, `CITATION.cff`, `.zenodo.json`, and the opening `formal_coverage` statements of `lean-certification-plan.md`.

**Not performed:** no URL fetch, no shell, no `verify.py` execution, no Tectonic rebuild, no git operation, no edit, no subagent. The \(920{,}050\) exact checks, the AST/bytecode self-audit, and the PDF hash were not re-run by this lens. Watson Eqs. (5.13)–(5.14), the STOC 2022 page range 776–789, Bravyi–Gosset Appendix F, and the numerical values \(2^{-M_2}\in\{11/32,7/16,3/4\}\) were not resolved by the snippets above. Those are unverified locators, not contradictions. Snippet gaps are not novelty proofs, and arXiv HTML equation numbers can differ from a later PDF.
