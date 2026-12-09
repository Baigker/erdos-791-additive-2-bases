# Certified Upper Bounds `89/200 = 0.445` and `9/20 = 0.450` for Unrestricted Finite Additive 2-Bases (Erdős Problem #791) — Release `v2.0`

[![Flagship Bound](https://img.shields.io/badge/Flagship%20Bound-89%2F200%20%3D%200.4450-brightgreen)](#headline-results)
[![Dual Constant](https://img.shields.io/badge/Dual%20Constant-c%20%E2%89%A5%20200%2F89%20%E2%89%88%202.2472-blue)](#headline-results)
[![Compact 3/3](https://img.shields.io/badge/Compact%203%2F3%20Lean%2BPy-9%2F20%20%3D%200.4500-teal)](#headline-results)
[![Lean 4 Verified Checker](https://img.shields.io/badge/Lean%204.12.0-Verified%20Checker%20%7C%2088%20theorems%20%7C%200%20sorry-informational)](#lean-4-verified-checker)
[![Erdős #791](https://img.shields.io/badge/Erd%C5%91s%20Problem-%23791-orange)](https://www.erdosproblems.com/791)

**Full Technical Paper (`v2.0`):** [`paper/main.pdf`](paper/main.pdf) ([LaTeX source](paper/main.tex))  
**Accessible Overview (For Non-Math / CS Readers):** [`docs/EXPLAINER_PAPER.pdf`](docs/EXPLAINER_PAPER.pdf) ([Markdown](docs/EXPLAINER_PAPER.md) | [LaTeX](docs/EXPLAINER_PAPER.tex))

---

## Headline Results

For a finite set $A \subset \mathbb{Z}_{\ge 0}$ of cardinality $|A| = k$, we call $A$ an **unrestricted finite additive 2-basis** for $[0, N]$ if $\{0, 1, \dots, N\} \subseteq A + A = \{a + a' : a, a' \in A\}$ (repeated summands allowed). Let $R(k)$ be the largest such $N$, and equivalently let $g(n)$ be the minimum cardinality of a finite additive 2-basis for $[0, n]$ (**Rohrbach's problem** / **Erdős Problem #791**).

Combining a constructive **Pure-$\mathbb{N}$ Prefix Descent Theorem** ($\gamma = 999/1000$, shrinking the continuous root box volume by `25,489×` at $M=40$ and `620,545×` at $M=48$) with **sparse exact integer-square cuts (`Type-Z`)** inside monotone branch-and-bound, we establish:

### 1. Flagship World Record (`M = 48`, `19.4 GB`, 579 shards)
$$\sigma := \limsup_{k \to \infty} \frac{R(k)}{k^2} \le \frac{89}{200} = \mathbf{0.4450}, \qquad c := \liminf_{n \to \infty} \frac{g(n)^2}{n} \ge \frac{200}{89} \approx \mathbf{2.247191}.$$
- Improves Gang Yu's peer-reviewed journal record (`0.4585`, *J. Number Theory* 2015) by **`27/2000 = 0.0135`** — a larger single leap than Yu (2015) achieved over Habsieger (2014)!
- Improves Sultan M. Alzahrani's thesis record (`0.45504`, 2016) by **`251/25000 = 0.01004`**.
- Lean 4 `ReplayRecordV2` stopped during shard 345 of 579. The full Lean replay is incomplete.
- Passed **both independent zero-float Python checkers in full** (`verify_upper_v2_standalone.py`: 4.4 h; `upper/independent_audit_v2.py`: 7.8 h) with identical exact counts (`S=2,927,362`, `A=637,034`, `B2=2,290,329`, `R=620,431`; $A+B2 = S+1$).

### 2. Compact 3/3 Lean+Python Replayed Milestone (`M = 40`, `1.2 GB`, 39 shards)
$$\sigma \le \frac{9}{20} = \mathbf{0.4500}, \qquad c \ge \frac{20}{9} \approx \mathbf{2.222222}.$$
- Passed **all three independent checkers in full**: `verify_upper_v2_standalone.py` (`17.5 min`), `upper/independent_audit_v2.py` (`29.1 min`), AND the compiled Lean 4.12.0 Verified Checker `ReplayRecordV2` (`62.3 min`), all reporting identical counts (`S=453,153`, `A=159,720`, `B2=293,434`, `R=44,215`).

*(Our previous `v1.0` unconstrained certificate on $M=32$ also gives the explicit finite-$k$ inequality $R(k) \le \lfloor \frac{227}{500} k^2 + 16(k+2)\rfloor$ for all $k \ge 1$.)*

> **Scope clarification:** All bounds above are for **unrestricted** finite additive 2-bases ($A \subset \mathbb{Z}_{\ge 0}$, Erdős #791), strictly distinct from *restricted* 2-bases ($A \subseteq [0, n/2]$, where Yu 2009 proved `0.419822`), *difference bases* ($A - A$), and *Sidon / $C_{1a}$ autoconvolution suprema*.

---

## Record Progression (Unrestricted Finite Additive 2-Bases)

| Year | Author(s) & Source | Upper bound on $\sigma$ ($\downarrow$) | Lower bound on $c = 1/\sigma$ ($\uparrow$) | Notes |
|---:|---|---:|---:|---|
| — | Trivial unordered pair count | `0.50000` | `2.0000` | All $k \ge 1$ |
| 1937 | H. Rohrbach (*Math. Z.*) | `0.4992` | `2.0016` | First nontrivial improvement |
| 1960 | L. Moser (*Acta Arith.*) | `0.4903` | `2.0394` | Fourier exponential-sum method |
| 1969 | W. Klotz (*J. Reine Angew. Math.*) | `0.4802` | `2.0825` | Combinatorial + harmonic bounds |
| 2006 | C. S. Güntürk & M. B. Nathanson (*Acta Arith.*) | `0.4789` | `2.0881` | Two-variable harmonic method |
| 2009 | G. Yu (*Proc. Amer. Math. Soc.*) | `0.46972` | `2.1289` | Unrestricted bound (`0.419822` is restricted) |
| 2014 | L. Habsieger (*Trans. Amer. Math. Soc.*) | `0.46906` | `2.1319` | Also archived as `hal-02072709` |
| 2015 | G. Yu (*J. Number Theory* 156, 95–104) | `0.45850` | `2.1810` | Prior peer-reviewed journal record |
| 2016 | S. M. Alzahrani (Kent State Univ. M.S. thesis) | `0.45504` / `0.455045` | `2.1976` | Prior sharpest bound in literature |
| 2026 | This project, `v1.0` (`M = 32`, finite-$k$) | `227/500 = 0.45400` | `2.2026` | First proof with $c > 2.20$ |
| 2026 | This work, `v2.0` (`M = 40`, 3/3 Lean+Py) | `9/20 = 0.45000` | `2.2222` | Compact `1.2 GB` certificate, 3/3 replayed |
| **2026** | **This work, `v2.0` (`M = 48`, flagship)** | **`89/200 = 0.44500`** | **`200/89 ≈ 2.2472`** | **Two full Python replays; partial Lean replay** |

*(For reference, the best known lower bound on $\liminf R(k)/k^2$ is $85/294 \approx 0.289116$, i.e. $c \le 3.4588$, by J. Kohonen, 2017.)*

---

## Lean 4 Verified Checker

Unlike `v1.0` (where Lean 4 proved only Theorem 1), **`v2.0` proves BOTH the Prefix Descent Reduction AND the complete soundness of the exact integer certificate checker inside the Lean 4.12.0 kernel (`import Init` only, zero Mathlib):**

```bash
cd lean
lean -DwarningAsError=true UpperBoundV2.lean
lean -DwarningAsError=true KernelCalibrationV2.lean
```

- **`lean/UpperBoundV2.lean` (1,569 lines, 88 theorems, zero `sorry`, zero `native_decide`):**
  - `prefix_descent_asymptotic`: constructive pure-`Nat` proof of Theorem 1V2 ($\gamma = 999/1000$).
  - `root_box_sound`, `split_sound`, `leafA_sound`, `leafB2_sound` (including arbitrary positive integer `scale` and signed integer `squares`), `checkTree_sound`, and `certified_asymptotic`: formally proves that any tree accepted by the boolean checkers implies the asymptotic Erdős #791 upper bound.
  - `#print axioms` lists ONLY the three standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- [`lean/calibration8/DirectKernel.lean`](lean/calibration8/DirectKernel.lean) uses the sorting lemmas from `lean/KernelCalibrationV2.lean` and proves the complete `M=8, 49/100` calibration tree (including 7 nonempty integer-square leaves) as a **closed, zero-hypothesis Lean kernel theorem** (`actualCalibrationAsymptotic`).
  The exact calibration proof sources match the hashes in [the kernel receipt](results/upper_v2/kernel_calibration8.json). To rebuild from the repository root with Lean 4.12.0 on your path, run:

  ```bash
  (
    set -eu
    work=$(mktemp -d)
    trap 'rm -rf -- "$work"' EXIT
    cp lean/UpperBoundV2.lean lean/KernelCalibrationV2.lean lean/calibration8/*.lean "$work/"
    cd "$work"
    export LEAN_PATH="$PWD"
    for source in UpperBoundV2.lean KernelCalibrationV2.lean FixtureData.lean FixtureTactic.lean Product*.lean DirectKernel.lean; do
      lean -j1 -DwarningAsError=true --root=. -o "${source%.lean}.olean" "$source"
    done
  )
  ```

- **`lean/ReplayRecordV2.lean` (285 lines):** Directly imports `UpperBoundV2` and executes the exact kernel-proved `checkRoot`, `checkSplit`, `checkLeafA`, and `checkLeafB2` functions over strict integer-only JSON and TOCTOU-safe private shard snapshots.

---

## Instant Local Check + Full Certificate Replay

### 1. Instant Local Checks (Zero Large Downloads Required, `< 10 seconds`)

The `M=8` and `M=16` calibration certificates (containing 7 and 53 nonempty `Type-Z` square leaves) are bundled directly in this repository:

```bash
sha256sum -c SHA256SUMS.txt
python3 verify_upper_v2_standalone.py results/upper_v2/calibration8.manifest.json
python3 verify_upper_v2_standalone.py results/upper_v2/calibration16.manifest.json
python3 upper/independent_audit_v2.py results/upper_v2/calibration16.manifest.json
python3 upper/phase1_audit.py
python3 upper/finite_bins_audit.py --output /tmp/erdos791-finite-bins.json
```

### 2. Full Replay of `9/20 = 0.4500` (`1.2 GB`, 39 shards) & `89/200 = 0.4450` (`19.4 GB`, 579 shards)

Download [`record_4500.tar`](https://github.com/Baigker/erdos-791-additive-2-bases/releases/download/v2.0-0.4450/record_4500.tar) from [the GitHub Release](https://github.com/Baigker/erdos-791-additive-2-bases/releases/tag/v2.0-0.4450). Its SHA-256 is `4fa9fd8d8eafae330a4794d05c5fc32e7e383011090439de57a0cee22b7d6420`. Each certificate manifest also gives the SHA-256 of every shard.

Download all ten parts of the M=48 archive to the same directory: [01](https://github.com/Baigker/erdos-791-additive-2-bases/releases/download/v2.0-0.4450/record_4450.tar.part-01) · [02](https://github.com/Baigker/erdos-791-additive-2-bases/releases/download/v2.0-0.4450/record_4450.tar.part-02) · [03](https://github.com/Baigker/erdos-791-additive-2-bases/releases/download/v2.0-0.4450/record_4450.tar.part-03) · [04](https://github.com/Baigker/erdos-791-additive-2-bases/releases/download/v2.0-0.4450/record_4450.tar.part-04) · [05](https://github.com/Baigker/erdos-791-additive-2-bases/releases/download/v2.0-0.4450/record_4450.tar.part-05) · [06](https://github.com/Baigker/erdos-791-additive-2-bases/releases/download/v2.0-0.4450/record_4450.tar.part-06) · [07](https://github.com/Baigker/erdos-791-additive-2-bases/releases/download/v2.0-0.4450/record_4450.tar.part-07) · [08](https://github.com/Baigker/erdos-791-additive-2-bases/releases/download/v2.0-0.4450/record_4450.tar.part-08) · [09](https://github.com/Baigker/erdos-791-additive-2-bases/releases/download/v2.0-0.4450/record_4450.tar.part-09) · [10](https://github.com/Baigker/erdos-791-additive-2-bases/releases/download/v2.0-0.4450/record_4450.tar.part-10). The [archive checksums](https://github.com/Baigker/erdos-791-additive-2-bases/releases/download/v2.0-0.4450/SHA256SUMS-archives.txt) cover the individual parts and both complete tar files. The complete M=48 tar is also prepared for deposit with Zenodo or Hugging Face.

```bash
cat record_4450.tar.part-0[1-9] record_4450.tar.part-10 > record_4450.tar
sha256sum -c SHA256SUMS-archives.txt
```

The complete `record_4450.tar` is 19,438,796,800 bytes and has SHA-256 `9899f9cac50e5c0e60084cf85960ce04e6b23b463caa1ab9b8376834dfcd8608`. For a single certificate, check its entries in the checksum list.

From the repository root, unpack each available tar with `tar -xf record_4500.tar -C results/upper_v2` or `tar -xf record_4450.tar -C results/upper_v2`. The tar files contain their respective `record_4500/` and `record_4450/` directories.

```bash
# 9/20 = 0.4500 (1.2 GB, 39 shards) — ~17.5 min on PyPy 3
python3 verify_upper_v2_standalone.py results/UPPER_RECORD_4500_CERTIFICATE.json
python3 upper/independent_audit_v2.py results/UPPER_RECORD_4500_CERTIFICATE.json
# Lean 4 Verified Checker replay (~62 min compiled):
# LEAN="$(command -v lean)" bash upper/build_lean_v2.sh
# results/upper_v2/ReplayRecordV2 results/UPPER_RECORD_4500_CERTIFICATE.json

# 89/200 = 0.4450 (19.4 GB, 579 shards) — ~4.4 h on PyPy 3
python3 verify_upper_v2_standalone.py results/UPPER_RECORD_4450_CERTIFICATE.json
python3 upper/independent_audit_v2.py results/UPPER_RECORD_4450_CERTIFICATE.json
```

Key immutable SHA-256 digests:
- `verify_upper_v2_standalone.py`: `e07eeac0c0952c23eb9cfc07477dfbb841cec310ced9feb5c93d1246e9e09908` (Git blob `f294f56d84b1c6a95e4ce64799eb274507b10a14`)
- `upper/independent_audit_v2.py`: `a652b8758d5907031aa4774b7e37a3270491d0813b105aeeaa722c1d49dd5d61`
- `results/UPPER_RECORD_4500_CERTIFICATE.json`: `9302d830ca490938c43eb294c7bec35eaec49c48001df342cb847c012db38608`
- `results/UPPER_RECORD_4450_CERTIFICATE.json`: `20f02a1eff25abfad93fff09cb55145d5ee24b9e3ebaf549bd2f10b2aa49fb04`

*(Transparent audit note: For `89/200 = 0.4450`, both independent zero-float Python checkers completed 100% of all 579 shards with identical node counts; the compiled Lean 4 binary `ReplayRecordV2` reached shard `tree-344.jsonl.gz` (shard 345 of 579) before the campaign was concluded by the author, and can be run to completion on the archived shards by any verifier.)*

---

## Citation

Please use GitHub's **"Cite this repository"** button (powered by [`CITATION.cff`](CITATION.cff)) or:

```bibtex
@misc{li2026additive2basesv2,
  author       = {Chengxi Li},
  title        = {Certified Finite-Bin Upper Bounds via Prefix Descent and Integer-Square Cuts for Unrestricted Additive Two-Bases},
  year         = {2026},
  month        = dec,
  note         = {Certified upper bounds 89/200 = 0.445 and 9/20 = 0.450 for Erd\H{o}s Problem \#791 with Lean 4 Verified Checker and exact integer certificates}
}
```
