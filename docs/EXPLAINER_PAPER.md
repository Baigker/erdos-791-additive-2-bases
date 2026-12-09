# An Upper Bound of `89/200 = 0.4450` for Additive Two-Bases

### An Accessible Guide to Our Prefix-Descent Proof and Lean 4 Verified Checker for Erdős Problem #791

> **Intended Audience:** Researchers and advisors outside pure number theory (computer science, AI, and optimization).  
> **Formatted PDF of This Guide:** [`docs/EXPLAINER_PAPER.pdf`](EXPLAINER_PAPER.pdf) ([LaTeX source](EXPLAINER_PAPER.tex))  
> **Full Technical Paper:** [`paper/main.pdf`](../paper/main.pdf) ([LaTeX source](../paper/main.tex))  
> **The bound on the 48-bin grid.** $\sigma := \limsup R(k)/k^2 \le \mathbf{89/200 = 0.4450}$, equivalently $c := \liminf g(n)^2/n \ge \mathbf{200/89 \approx 2.247191}$ — improving Yu (2015, `0.4585`) by **`0.0135`** and Alzahrani (2016, `0.45504`) by **`0.01004`**!
>
> **Lean 4 verified checker.** Both the reduction theorem AND the full certificate checker soundness (`checkRoot`, `checkSplit`, `checkLeafA`, `checkLeafB2` with integer squares) are formally proved inside the Lean 4.12.0 kernel (`Init` only, 88 theorems, zero `sorry`, zero `native_decide`).

---

## 1. What Is the Problem? (Explained in One Minute)

Imagine designing $k$ postage stamp denominations (always including a `0` stamp, representing "use at most one stamp"). Every envelope may carry **at most two stamps**, with repeated denominations allowed.

**Question:** *How long an unbroken range of integer postage values $0, 1, 2, \dots, N$ can you represent using $k$ denominations?*

- **$k = 3$:** $A = \{0, 1, 2\}$ sums pairwise to `0, 1, 2, 3, 4` ($N = 4$).
- **$k = 4$:** $A = \{0, 1, 3, 4\}$ sums pairwise to every integer `0` through `8` ($N = 8$).

Let $R(k)$ be the largest achievable $N$ for $k$ elements, and let $g(n)$ be the minimum number of elements needed to cover $[0, n]$. Because $k$ elements form only $\frac{k(k+1)}{2} \approx 0.5\,k^2$ unordered pairs, $R(k)$ can never exceed roughly $0.5\,k^2$. In 1937, Hans Rohrbach asked — in what became **Erdős Problem #791**: *as $k \to \infty$, what is the true asymptotic efficiency limit $\sigma = \limsup R(k)/k^2$ (equivalently $c = \liminf g(n)^2/n = 1/\sigma$)?*

Today the exact constant remains open, trapped between Kohonen's construction lower bound ($\sigma \ge 85/294 \approx 0.2891$) and impossibility upper bounds — proving that **no** finite 2-basis in the universe can asymptotically beat $\sigma$.

---

## 2. Historical Record Progression (1937–2026)

The reciprocal bounds in the final column are rounded to four decimal places.

| Year | Author(s) (unrestricted 2-bases only) | Upper bound on $\sigma$ ($\downarrow$) | Lower bound on $c = 1/\sigma$ ($\uparrow$) |
|---:|---|---:|---:|
| — | Trivial unordered pair count | `0.50000` | `2.0000` |
| 1937 | H. Rohrbach (*Math. Z.*) | `0.4992` | `2.0032` |
| 1960 | L. Moser (*Acta Arith.*) | `0.4903` | `2.0396` |
| 1969 | W. Klotz (*Crelle*) | `0.4802` | `2.0825` |
| 2006 | Güntürk & Nathanson (*Acta Arith.*) | `0.4789` | `2.0881` |
| 2009 | G. Yu (*Proc. AMS*, unrestricted) | `0.46972` | `2.1289` |
| 2014 | L. Habsieger (*Trans. AMS*) | `0.46906` | `2.1319` |
| 2015 | G. Yu (*J. Number Theory*; prior journal record) | `0.45850` | `2.1810` |
| 2016 | S. M. Alzahrani (M.S. thesis; sharpest prior) | `0.45504` | `2.1976` |
| 2026 | This project, `v1.0` (`M = 32`, finite-$k$ bound) | `227/500 = 0.45400` | `2.2026` |
| **2026** | **This work, `v2.0` (`M = 48`)** | **`89/200 = 0.4450`** | **`200/89 ≈ 2.2472`** |

*(Scope note: A distinct problem called **restricted** 2-bases forces all denominations into $[0, N/2]$, where Yu 2009 proved `0.419822`. All numbers above are for the standard **unrestricted** problem, Erdős #791.)*

---

## 3. How Does the Proof Reach $89/200$?

A prefix-restricted distribution already exceeds the target $89/200$ on the 32-bin grid. The certificate uses 48 bins. Three features made it possible to close that grid.

1. **Pure-$\mathbb{N}$ Prefix Descent Theorem (`620,545×` smaller search space!):**
   Suppose a 2-basis covering $[0, N]$ puts unusually few stamps in an initial prefix $[0, \frac{s}{M} N)$. Because sums of nonnegative numbers never shrink, those prefix stamps alone must cover $[0, \lceil \frac{s}{M} N \rceil - 1]$, creating a **strictly more efficient** smaller 2-basis! Repeating this elementary descent step (using pure natural-number induction, zero calculus or topology) proves we only need to refute distributions obeying the much tighter prefix floor $F_s \ge \sqrt{0.999\, s/M}$. Before the first branch split, the volume of the 48-bin root box is smaller by a factor of **620,545**.
2. **Sparse Exact Integer-Square Cuts (`Type-Z` leaves):**  
   In `v1.0`, plain McCormick LP relaxations (`B2`) stalled on curved regions while dense SDP matrices (`Type-C`) were bulky and slow to verify. In `v2.0`, we extract just 1–5 negative-eigenvalue directions inside HiGHS and add nonnegative integer squares $w_r (\sum_i u^{(r)}_i X_i)^2 \ge 0$ directly into the `B2` polynomial expansion. This takes **5 lines** of integer code in the verifier and requires no matrix factorization. In the 48-bin spot audit, 83.8% of the sampled new B2 leaves used these squares.
3. **Incremental LP Reuse & Depth-32 Subtree Parallelism:**  
   Reusing one HiGHS model across square-cut rounds boosted volume closure speed by **+61%**. When global depth-first search stalled in a deep low-volume pocket on $M=48$, partitioning the open frontier into 1,093 independent depth-32 subtrees across 32 physical cores drove `32,215` open boxes straight down to `0` (`2,927,362` total splits).

---

## 4. Upgraded Formal Verification: A True Lean 4 Verified Checker

In `v1.0`, Lean 4 proved Theorem 1 (the discrete-to-continuous reduction), while Theorem 2 (soundness of the B&B certificate rules) lived on paper. In `v2.0`, we closed that gap inside the Lean 4 kernel:

- **`lean/UpperBoundV2.lean` (1,569 lines, Lean 4.12.0, `Init` only):** Formally proves **both** the Pure-$\mathbb{N}$ Prefix Descent Theorem AND the **full soundness of the certificate checker** (`checkRoot`, `checkSplit`, `checkLeafA`, `checkLeafB2` with integer `scale` and `squares`). All **88 theorems** have zero `sorry`, zero `native_decide`, and depend only on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
- **[`lean/calibration8/DirectKernel.lean`](../lean/calibration8/DirectKernel.lean):** Proves the complete `M = 8, 49/100` calibration tree (including 7 square leaves) as a closed, zero-hypothesis Lean kernel theorem.
- **Independent replay of the $89/200$ certificate.** Two exact-integer Python checkers each read all 579 shards (19.4 GB). The standalone checker took 4.4 hours and the independent audit took 7.8 hours. They agreed on 2,927,362 splits, 637,034 interval leaves, 2,290,329 product-bound leaves and 620,431 fragment references.

---

## 5. Key Takeaways for Computer Science and AI4Math

1. **Mathematical insight beats brute-force compute:** Two clean mathematical inventions (Prefix Descent + 5-line Type-Z integer squares) turned an intractable 48-D nonconvex optimization problem into a clean closure.
2. **Zero-trust verification eliminates AI hallucination:** AI reasoning helped design the theorems and engineer the C++20/HiGHS engine, yet *nothing* from the AI or floating-point solvers is trusted in the final proof. The verification logic itself is machine-proved inside the Lean 4 kernel, and the certificates are audited from scratch in pure integer arithmetic.
3. **Practical reproducibility:** Readers can try the bundled calibration examples and independently replay the full $89/200$ certificate using the [archive parts, SHA-256 checksums and commands](../README.md#download-and-replay-the-certificate). The repository also includes the Lean checker and its soundness proof.
