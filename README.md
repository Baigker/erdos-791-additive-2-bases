# A verified upper bound of 89/200 = 0.4450 for Erdős Problem #791

For an unrestricted finite additive 2-basis, let $R(k)$ be the largest $N$ for which a set $A$ of $k$ nonnegative integers represents every integer from $0$ through $N$ as a sum of two elements of $A$. Repeated summands are allowed. The certificate establishes

$$\limsup_{k\to\infty}\frac{R(k)}{k^2}\le\frac{89}{200}=0.4450.$$

Equivalently, if $g(n)$ is the smallest size of a basis for $[0,n]$, then $\liminf_{n\to\infty} g(n)^2/n\ge 200/89\approx 2.247191$. The proof combines prefix descent with exact integer-square cuts on a grid of $M=48$ bins, with $D=65{,}536$ and $\gamma=999/1000$. [Technical paper](paper/main.pdf) · [Accessible overview](docs/EXPLAINER_PAPER.pdf) · [Erdős Problem #791](https://www.erdosproblems.com/791)

## Record progression

The table traces upper bounds on $\sigma=\limsup_{k\to\infty}R(k)/k^2$ for unrestricted finite additive 2-bases. The decimal values in the column for $c=1/\sigma$ are reciprocals rounded to four decimal places.

| Year | Author(s) & Source | Upper bound on $\sigma$ ($\downarrow$) | Lower bound on $c = 1/\sigma$ ($\uparrow$) | Notes |
|---:|---|---:|---:|---|
| — | Trivial unordered pair count | `0.50000` | `2.0000` | All $k \ge 1$ |
| 1937 | H. Rohrbach (*Math. Z.*) | `0.4992` | `2.0032` | First nontrivial improvement |
| 1960 | L. Moser (*Acta Arith.*) | `0.4903` | `2.0396` | Fourier exponential-sum method |
| 1969 | W. Klotz (*J. Reine Angew. Math.*) | `0.4802` | `2.0825` | Combinatorial + harmonic bounds |
| 2006 | C. S. Güntürk & M. B. Nathanson (*Acta Arith.*) | `0.4789` | `2.0881` | Two-variable harmonic method |
| 2009 | G. Yu (*Proc. Amer. Math. Soc.*) | `0.46972` | `2.1289` | Unrestricted bound (`0.419822` is restricted) |
| 2014 | L. Habsieger (*Trans. Amer. Math. Soc.*) | `0.46906` | `2.1319` | Also archived as `hal-02072709` |
| 2015 | G. Yu (*J. Number Theory* 156, 95–104) | `0.45850` | `2.1810` | Prior peer-reviewed journal record |
| 2016 | S. M. Alzahrani (Kent State Univ. M.S. thesis) | `0.45504` / `0.455045` | `2.1976` | Prior sharpest bound in literature |
| 2026 | This project, `v1.0` (`M = 32`, finite-$k$) | `227/500 = 0.45400` | `2.2026` | First proof with $c > 2.20$ |
| **2026** | **This work, `v2.0` (`M = 48`)** | **`89/200 = 0.4450`** | **`200/89 ≈ 2.2472`** | **Two independent exact-integer replays of all 579 shards** |

The technical paper lists the sources for each historical result. [Bibliography](paper/main.pdf) · [Yu (2015)](https://doi.org/10.1016/j.jnt.2015.04.007) · [Alzahrani (2016)](https://rave.ohiolink.edu/etdc/view?acc_num=kent1479595346428957)

## Verification evidence

**Two independent exact-integer Python checkers replayed all 579 shards.** Both returned `verified: true` for $89/200$ and agreed on every node count. The standalone verifier took 15,863.345 seconds and the independent audit took 27,991.443 seconds. [Replay log](results/upper_v2/bank_4450_replays.log) · [Certificate manifest and shard hashes](results/UPPER_RECORD_4450_CERTIFICATE.json)

| Splits (S) | Interval leaves (A) | Product-bound leaves (B2) | Fragment references (R) |
| ---: | ---: | ---: | ---: |
| 2,927,362 | 637,034 | 2,290,329 | 620,431 |

Readers can independently verify the bound using the published proof shards, the SHA-256 hashes in the manifest, and the replay commands below. [Lean soundness proof](lean/UpperBoundV2.lean) · [Native replay source](lean/ReplayRecordV2.lean)

## Download and replay the certificate

Download the ten archive parts and the checksum file to the repository root. [01](https://github.com/Baigker/erdos-791-additive-2-bases/releases/download/v2.0-0.4450/record_4450.tar.part-01) · [02](https://github.com/Baigker/erdos-791-additive-2-bases/releases/download/v2.0-0.4450/record_4450.tar.part-02) · [03](https://github.com/Baigker/erdos-791-additive-2-bases/releases/download/v2.0-0.4450/record_4450.tar.part-03) · [04](https://github.com/Baigker/erdos-791-additive-2-bases/releases/download/v2.0-0.4450/record_4450.tar.part-04) · [05](https://github.com/Baigker/erdos-791-additive-2-bases/releases/download/v2.0-0.4450/record_4450.tar.part-05) · [06](https://github.com/Baigker/erdos-791-additive-2-bases/releases/download/v2.0-0.4450/record_4450.tar.part-06) · [07](https://github.com/Baigker/erdos-791-additive-2-bases/releases/download/v2.0-0.4450/record_4450.tar.part-07) · [08](https://github.com/Baigker/erdos-791-additive-2-bases/releases/download/v2.0-0.4450/record_4450.tar.part-08) · [09](https://github.com/Baigker/erdos-791-additive-2-bases/releases/download/v2.0-0.4450/record_4450.tar.part-09) · [10](https://github.com/Baigker/erdos-791-additive-2-bases/releases/download/v2.0-0.4450/record_4450.tar.part-10) · [Archive checksums](https://github.com/Baigker/erdos-791-additive-2-bases/releases/download/v2.0-0.4450/SHA256SUMS-archives.txt)

Run these commands from the repository root. They reassemble the tar, check it and its ten parts, then replay the certificate with both Python implementations.

```bash
set -e
cat record_4450.tar.part-0[1-9] record_4450.tar.part-10 > record_4450.tar
grep -F '  record_4450.tar' SHA256SUMS-archives.txt | sha256sum -c -
tar -xf record_4450.tar -C results/upper_v2
python3 verify_upper_v2_standalone.py results/UPPER_RECORD_4450_CERTIFICATE.json
python3 upper/independent_audit_v2.py results/UPPER_RECORD_4450_CERTIFICATE.json
```

| File | SHA-256 |
| --- | --- |
| `record_4450.tar` (19,438,796,800 bytes) | `9899f9cac50e5c0e60084cf85960ce04e6b23b463caa1ab9b8376834dfcd8608` |
| `results/UPPER_RECORD_4450_CERTIFICATE.json` | `20f02a1eff25abfad93fff09cb55145d5ee24b9e3ebaf549bd2f10b2aa49fb04` |

To run the native checker on the same certificate, use Lean 4.12.0 and a C compiler.

```bash
LEAN="$(command -v lean)" bash upper/build_lean_v2.sh
results/upper_v2/ReplayRecordV2 results/UPPER_RECORD_4450_CERTIFICATE.json
```

## Local checks and Lean calibration

The repository includes small calibration trees that exercise the checkers before downloading the full certificate.

```bash
sha256sum -c SHA256SUMS.txt
python3 verify_upper_v2_standalone.py results/upper_v2/calibration8.manifest.json
python3 verify_upper_v2_standalone.py results/upper_v2/calibration16.manifest.json
python3 upper/independent_audit_v2.py results/upper_v2/calibration16.manifest.json
python3 upper/phase1_audit.py
python3 upper/finite_bins_audit.py --output /tmp/erdos791-finite-bins.json
```

The M=8 calibration also has a closed Lean kernel proof. [Calibration theorem](lean/calibration8/DirectKernel.lean)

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

## Citation

Chengxi Li, *Certified Finite-Bin Upper Bounds via Prefix Descent and Integer-Square Cuts for Unrestricted Additive Two-Bases*, December 2026. [Paper](paper/main.pdf) · [Citation metadata](CITATION.cff)
