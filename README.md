# Certified Upper Bound `227/500 = 0.454` for Unrestricted Finite Additive 2-Bases (Erdős Problem #791)

[![Bound](https://img.shields.io/badge/Upper%20Bound-227%2F500%20%3D%200.4540-brightgreen)](#headline-result)
[![Dual](https://img.shields.io/badge/Dual%20Constant-c%20%E2%89%A5%20500%2F227%20%E2%89%88%202.2026-blue)](#headline-result)
[![Lean 4](https://img.shields.io/badge/Lean%204.12.0-Init%20only%20%7C%20zero%20sorry-informational)](#step-3-lean-4-verification-and-exact-scope)
[![Erdős #791](https://img.shields.io/badge/Erd%C5%91s%20Problem-%23791-orange)](https://www.erdosproblems.com/791)

**Paper (Full Technical Version):** [`paper/main.pdf`](paper/main.pdf) ([LaTeX source](paper/main.tex))  
**Accessible Overview (For Non-Math / CS Readers):** [`docs/EXPLAINER_PAPER.pdf`](docs/EXPLAINER_PAPER.pdf) ([Markdown](docs/EXPLAINER_PAPER.md) | [LaTeX](docs/EXPLAINER_PAPER.tex))

## A note from Chengxi Li

I am a PhD student in the Department of Computer Science and Engineering at The Chinese University of Hong Kong. I started this project to get better at using AI. I worked with GPT-6.2 Astra and Gemini 4 Neon to develop the argument and prepare materials that others could use to check it. I am sharing the result without seeking personal academic credit for the mathematical bound.

OpenAI and Anthropic have inspired me through the research materials they share on GitHub. In that spirit, I have published the paper, verification code, and full certificate here. I hope other researchers will find them useful, whether to check the proof, improve the bound, or adapt the method to another problem.

---

## Headline Result

For a finite set $A \subset \mathbb{Z}_{\ge 0}$ of cardinality $|A| = k$, we call $A$ an **unrestricted finite additive 2-basis** for $[0, N]$ if $\{0, 1, \dots, N\} \subseteq A + A = \{a + a' : a, a' \in A\}$ (repeated summands allowed). Let $R(k)$ be the largest such $N$, and equivalently let $g(n)$ be the minimum cardinality of a finite additive 2-basis for $[0, n]$ (**Rohrbach's problem** / **Erdős Problem #791**).

Using a non-Fourier **32-bin monotone cumulative-mass reduction** and an exact rational branch-and-bound certificate covering the entire continuous simplex, we prove:

$$R(k) \le \left\lfloor \frac{227}{500} k^2 + 16(k + 2) \right\rfloor \qquad (\forall\, k \ge 1)$$

and consequently

$$\sigma := \limsup_{k \to \infty} \frac{R(k)}{k^2} \le \frac{227}{500} = 0.4540, \qquad c := \liminf_{n \to \infty} \frac{g(n)^2}{n} \ge \frac{500}{227} \approx 2.20264317.$$

This improves Yu's 2015 journal bound of $0.4585$ by $9/2000$. Alzahrani's
2016 master's thesis reports $0.4550452314$ on p. 21 and $0.45504$ in the
abstract. The improvements over those figures are $5226157/5000000000$
and $13/12500$, respectively. The bound $500/227$ exceeds $2.20$.
The exact asymptotic constant in Erdős Problem #791 remains open.
[Yu (2015)](https://doi.org/10.1016/j.jnt.2015.04.007) · [Alzahrani (2016)](https://rave.ohiolink.edu/etdc/view?acc_num=kent1479595346428957)

---

## Independent Verification & Reproduction

The certificate comparisons use exact integer and rational arithmetic. The two Python checkers run on Python 3.9 or newer with the standard library. Verification is independent of the search program and its optimizer.

### Step 1: Download the 185 MB Proof Shard (GitHub Release Asset)

The offline review ZIP includes the proof shard. For a Git checkout, download the [proof shard](https://github.com/Baigker/erdos-791-additive-2-bases/releases/download/v1.0-0.4540/finish32_4540a.tree.jsonl.gz) (185,331,800 bytes) into the extracted repository. From its root on Linux, run

```bash
curl -fL --output results/upper/finish32_4540a.tree.jsonl.gz \
  https://github.com/Baigker/erdos-791-additive-2-bases/releases/download/v1.0-0.4540/finish32_4540a.tree.jsonl.gz
sha256sum -c SHA256SUMS.txt
```

Expected key SHA-256 digests:
- `verify_upper_standalone.py`: `c3137747b11a9bfdf10d192a930d173d72b16490e7d8624c01cfa9805e616bb5` (Git blob `c921886d68a77381ec63b232a0fb28b96a672a0d`)
- `results/UPPER_RECORD_CERTIFICATE.json`: `b68f18678eb4963c75441f2d72253b32c9e39d02af0ac8211d985058a320ea3c`
- `results/upper/finish32_4540a.tree.jsonl.gz`: `846622ac8d56f808dae63c1c8263a04a59c3917c74f985864a4fd7daab6bf604`

### Step 2: Run the Two Independent Python Checkers (Standard Library Only)

```bash
# Checker 1: Standalone exact-arithmetic verifier (assertions required; PyPy 3 recommended, ~17.5 min)
python3 verify_upper_standalone.py results/UPPER_RECORD_CERTIFICATE.json

# Checker 2: Independent mass-pair expansion auditor (~11 min on PyPy 3)
python3 upper/independent_audit.py results/UPPER_RECORD_CERTIFICATE.json

# Optional: Audit finite-grid primal lower bounds & second-moment SDP obstructions
python3 upper/phase1_audit.py

# Optional: Exhaustively verify the finite reduction across all 32,687 bases for 1 <= N <= 16 (26,149,600 checks)
python3 upper/finite_bins_audit.py --limit 16 --output /tmp/finite-bins-16.json
```

Expected fields from `verify_upper_standalone.py`:
```json
{
  "verified": true,
  "upper": "227/500",
  "decimal_display": "0.454000000000",
  "yu_minus_bound": "9/2000",
  "alzahrani_benchmark_minus_bound": "13/12500",
  "nodes": {"S": 596735, "A": 439964, "B2": 156772, "R": 85889}
}
```

### Step 3: Lean 4 Verification and Exact Scope

Use Lean 4.12.0 as pinned in `lean/lean-toolchain`. The proof imports `Init`. The executable checker uses Lean’s bundled JSON parser, `gzip` and `sha256sum`.

```bash
cd lean
lean -DwarningAsError=true UpperBoundTheorem.lean
lean --run ReplayRecord.lean ../results/UPPER_RECORD_CERTIFICATE.json
```

1. **`lean/UpperBoundTheorem.lean` (411 lines, Lean 4 kernel proof, zero `sorry`):**
   - Formally proves Theorem 1 (`finite_bin_histogram`), the prefix-sum quadratic identity (`windowMass_eq_prefix`), the explicit finite-$k$ bound `500*N ≤ 227*|A|^2 + 8000*(|A|+2)` (`record_range_of_grid`), and the rational-$\varepsilon$ asymptotic bound (`record_asymptotic_of_grid`) assuming `GridUpper 32 227 500`.
   - `#print axioms` reports only standard Lean axioms: `propext`, `Classical.choice`, `Quot.sound`.
2. **`lean/ReplayRecord.lean` (214 lines, third independent exact integer checker):**
   - Independently checks the root box, splits (`S`), interval leaves (`A`), McCormick product leaves (`B2`), shard SHA-256, and complete stream consumption. Compiled to native code, it replays the full 185 MB shard and outputs:
     ```text
     227/500 verified: S=596735 A=439964 B2=156772 R=85889
     ```
3. **Exact scope statement:** The Lean 4 kernel formally verifies the reduction from `GridUpper 32 227 500` to both the finite-$k$ and asymptotic bounds. The soundness of the branch-and-bound leaf rules (Theorem 2) is proved in `paper/main.pdf`, and `GridUpper 32 227 500` itself is audited by the three independent exact integer checkers (`verify_upper_standalone.py`, `upper/independent_audit.py`, and `lean/ReplayRecord.lean`) rather than constructed as a Lean kernel proof term.

---

## What the 32-bin model can prove

An exact feasible distribution gives $C_{32} \ge 140962936527368233/312500000000000000 > 0.45108$.
Thus the certified upper bound $0.454$ is within $0.00292$ of the 32-bin optimum,
and this grid cannot yield an upper bound of $0.450$. The optional phase-one
audit checks the supplied distributions and 44 mixtures on the stated grids.
These witnesses describe the relaxation.

## Repository Layout

```text
.
├── README.md                              # Project overview & reproduction commands
├── CITATION.cff                           # Citation metadata (GitHub BibTeX button)
├── LICENSE                                # MIT License
├── SHA256SUMS.txt                         # Cryptographic digests of all core files & release shard
├── verify_upper_standalone.py             # Checker 1: frozen stdlib-only exact verifier
├── paper/
│   ├── main.pdf                           # Full technical manuscript (compiled PDF)
│   └── main.tex                           # LaTeX source (self-contained)
├── docs/
│   ├── EXPLAINER_PAPER.pdf                # Accessible English overview (compiled PDF)
│   ├── EXPLAINER_PAPER.md                 # Accessible English overview (Markdown)
│   └── EXPLAINER_PAPER.tex                # LaTeX source for the accessible overview
├── lean/
│   ├── lean-toolchain                     # leanprover/lean4:v4.12.0
│   ├── UpperBoundTheorem.lean             # Kernel proof of Theorem 1 & record corollaries
│   └── ReplayRecord.lean                  # Checker 3: Lean 4 exact integer certificate replay
├── upper/
│   ├── independent_audit.py               # Checker 2: independent mass-pair expansion audit
│   ├── finite_bins_audit.py               # Exhaustive 32,687-basis finite-N endpoint audit
│   └── phase1_audit.py                    # Audit of primal C_M bounds & SDP mixtures
└── results/
    ├── UPPER_RECORD_CERTIFICATE.json      # Certificate manifest (M=32, D=65536, c=227/500)
    └── upper/
        ├── finish32_4540a.manifest.json   # Mirror manifest
        ├── finish32_4540a.clean-replay.json # Recorded isolated verification transcript
        ├── primal.jsonl                   # Exact rational lower-bound witnesses on C_M
        ├── intermediate_primal.jsonl      # Additional grid primal witnesses
        ├── finer_primal.jsonl             # High-resolution primal witnesses (up to M=256)
        └── mixture_*.json                 # Exact rank-one mixture obstructions for global SDP
        # (Download finish32_4540a.tree.jsonl.gz from GitHub Release v1.0-0.4540)
```

---

## Citation

If you use this result, verification code, or Lean 4 formalization, please use GitHub's **"Cite this repository"** button (powered by [`CITATION.cff`](CITATION.cff)) or:

```bibtex
@misc{li2026additive2bases,
  author       = {Chengxi Li},
  title        = {Certified Finite-Bin Upper Bounds for Unrestricted Additive Two-Bases},
  year         = {2026},
  month        = dec,
  url          = {https://github.com/Baigker/erdos-791-additive-2-bases},
  note         = {Certified upper bound 227/500 = 0.454 for Erd\H{o}s Problem \#791 with Lean 4 formalization and exact rational certificate}
}
```
