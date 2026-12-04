# How to Check an Upper Bound for Finite Additive Two-Bases

### An Accessible Guide to Our Certified Upper Bound `227/500 = 0.454` for Erdős Problem #791

> **Intended Audience:** Researchers and advisors outside pure number theory (computer science, AI, optimization, and engineering).  
> **Formatted PDF of This Guide:** [`docs/EXPLAINER_PAPER.pdf`](EXPLAINER_PAPER.pdf) ([LaTeX source](EXPLAINER_PAPER.tex))  
> **Full Technical Paper:** [`paper/main.pdf`](../paper/main.pdf)  
> **Result.** The new upper bound is $227/500=0.454$ for unrestricted finite additive 2-bases. It improves the bounds reported by Yu (2015) and Alzahrani (2016). Equivalently, $\liminf g(n)^2/n\ge 500/227>2.20$.

---

## 1. What is the problem?

Imagine designing a set of **$k$ postage stamp denominations** (always including a `0` stamp, permitting a sum with fewer than two positive stamps). Suppose every envelope can hold **at most two stamps** (repeated denominations allowed).

**Question:** *How long an unbroken range of integer postage values $0, 1, 2, \dots, N$ can you represent using $k$ denominations?*

Two tiny examples:
- **$k = 3$:** Choose $A = \{0, 1, 2\}$. Pairwise sums produce `0, 1, 2, 3, 4` ($0+0=0,\ 0+1=1,\ 0+2=2,\ 1+2=3,\ 2+2=4$), covering `[0, 4]` with $N = 4$.
- **$k = 4$:** Choose $A = \{0, 1, 3, 4\}$. Pairwise sums produce every integer from `0` through `8` (e.g. $2=1+1,\ 5=1+4,\ 6=3+3,\ 7=3+4,\ 8=4+4$), covering `[0, 8]` with $N = 8$.

In number theory, such a set $A \subset \mathbb{Z}_{\ge 0}$ with $\{0, 1, \dots, N\} \subseteq A + A$ is called an **unrestricted finite additive 2-basis**. Let **$R(k)$** be the maximum achievable $N$ for $k$ elements, and equivalently let **$g(n)$** be the minimum number of elements needed to cover $[0, n]$.

### Why does the constant matter?
With $k$ numbers, there are only $\frac{k(k+1)}{2} \approx 0.5\,k^2$ unordered pairs, so $R(k)$ can **never** exceed roughly $0.5\,k^2$. In practice, many sums collide (such as $1+3 = 2+2 = 4$), wasting capacity. Rohrbach studied the size of additive bases in 1937. One way to express the estimation question in **Erdős Problem #791** is

> **As $k \to \infty$, what is the true asymptotic ratio $\sigma := \limsup_{k\to\infty} R(k)/k^2$ (equivalently $c := \liminf_{n\to\infty} g(n)^2/n = 1/\sigma$)?**

Two kinds of bounds constrain the unknown constant:
- **Lower bound (construction):** "Here is an explicit family achieving at least this efficiency." Kohonen obtained $\sigma \ge 85/294 \approx 0.2891$ (Kohonen, 2017).
- **Upper bound (impossibility theorem — our focus):** "An upper bound applies to every sequence of bases whose sizes tend to infinity."

---

## 2. Comparison with earlier bounds

Yu reported $\sigma\le0.4585$ in 2015. Alzahrani's 2016 thesis gives
$0.4550452314$ on p. 21 and $0.45504$ in the abstract. All three values
refer to unrestricted bases. A construction in the other direction
(Kohonen, 2017) gives $\liminf R(k)/k^2\ge85/294$.
The exact value of $\sigma$ remains open.

For every $k\ge1$ the certificate also gives
$$R(k)\le\left\lfloor(227/500)k^2+16(k+2)\right\rfloor.$$
Dividing by $k^2$ and letting $k$ grow makes the second term vanish.

## 3. Core Idea in Three Steps (A Computer Science View)

Instead of Fourier analysis, we reframe the problem as a **continuous global optimization problem with an exact machine-checkable proof**:

```text
Any finite additive 2-basis A (infinitely many discrete possibilities)
       │
       ▼  [Step 1: Histogram Reduction — formally proved in Lean 4 kernel]
32-bin continuous probability histogram p = (p_0, ..., p_31) with 528 quadratic constraints
       │
       ▼  [Step 2: Branch-and-Bound on 31 Free Coordinates + LP Relaxation — C++20 / HiGHS, ~8 hours]
Split the threshold root box into 596,736 boxes, each with an exact integer refutation (185 MB)
       │
       ▼  [Step 3: Exact verification of the certificate]
2 independent Python stdlib checkers + 1 compiled Lean 4 checker  ==>  matching leaf counts and bound
```

### Step 1: Compressing Infinitely Many Discrete Sets into a 32-Bin Histogram
Take any $k$-element set $A$ covering $[0, N]$, no matter how large $k$ and $N$ are. Divide $[0, N]$ into $M = 32$ equal buckets and assign every $x$ the index $\min(\lfloor 32x/N\rfloor,31)$ and let $p_i = |A_i| / k$ be the fraction of elements in bucket $i$. Every 2-basis in the universe maps to a probability vector $p = (p_0, \dots, p_{31})$ ($\sum p_i = 1$).

Now apply basic **supply–demand counting (the pigeonhole principle)** to any contiguous target window $[a, b)$:
- **Demand:** Roughly $\frac{b-a}{32} N$ integers in $[aN/32, bN/32)$ must be represented as $x + y$.
- **Supply:** If $x + y$ falls inside this window, the bucket indices $i, j$ of $x$ and $y$ must satisfy $a - 1 \le i + j < b$.

Requiring supply to cover demand on all $\binom{33}{2} = 528$ sub-intervals simultaneously yields **Theorem 1**:
$$\sigma \le C_{32} := \max_{p \in \Delta_{31}} \min_{0 \le a < b \le 32} \frac{32}{2(b-a)} \sum_{a-1 \le i+j < b} p_i p_j.$$

**Plain-English translation:** If every 32-bin probability distribution has at least one bottleneck window whose normalized supply is strictly below `227/500 = 0.454`, then the asymptotic range ratio is at most `0.454`. Lean 4 checks the finite counting inequality and its asymptotic implication given the grid bound (`lean/UpperBoundTheorem.lean`, zero `sorry`).

### Step 2: Covering the threshold root box via Branch-and-Bound
Heuristic optimizers (gradient descent, neural nets) cannot prove global upper bounds because they could miss a hidden peak. Instead, we switch to **monotone cumulative coordinates** $F_s = p_0 + \dots + p_{s-1}$ ($0 = F_0 \le F_1 \le \dots \le F_{32} = 1$) and recursively split the space like a high-dimensional **KD-tree**:

1. **Initial root box:** Any distribution reaching `0.454` cannot put too little mass near `0` (small sums fail) or too much mass near `0` (large sums fail). Exact integer-squared inequalities trim infeasible margins immediately.
2. **Monotone splitting:** Splitting a box $[L, U]$ along coordinate $F_j$ projects both child boxes to preserve monotonicity, guaranteeing 100% coverage with zero gaps.
3. **Two pruning weapons that close every single leaf box:**
   - **Weapon A — Fast Monotone Interval Pruning (`73.7%` of leaves, `439,964` boxes):** The cumulative pair count $S_s(F)$ is provably *monotone increasing* in $F$. On any box $[L, U]$, the supply of window $[a, b)$ is bounded above by $S_b(U) - S_{\max(0,a-1)}(L)$ — just two corner evaluations eliminate nearly three-quarters of all boxes.
   - **Weapon B2 — McCormick LP Relaxation (`26.3%` of leaves, `156,772` boxes):** On harder boxes, a linear programming solver (HiGHS) finds nonnegative integer weights combining multiple windows and nonnegative linear/product brackets (McCormick envelopes) that tightly bound the quadratic terms $F_i F_j$. Expanding the polynomial and evaluating positive terms at $U$ and negative terms at $L$ produces one exact integer inequality refuting the entire box.

After ~8 hours on 36 CPU threads, the C++20/HiGHS engine partitioned the root box in 31 free coordinates into **596,735 splits** and **596,736 certified leaves** (`439,964 + 156,772`), leaving zero unexplored space.

### Step 3: Replaying the certificate
The checkers replay the certificate without calling the search program.
- AI architectural design and C++20/HiGHS only *discover* a 185 MB decision tree of exact integers.
- The proof comparisons use exact arithmetic. Three independent checkers audit the 185 MB certificate from scratch in pure arbitrary-precision integer/rational arithmetic:
  1. **`verify_upper_standalone.py`** (268 lines, Python standard library only): replays all 596,736 leaves (~17.5 min on PyPy 3).
  2. **`upper/independent_audit.py`**: re-implements window expansion directly over ordered mass pairs $(F_{i+1}-F_i)(F_{j+1}-F_j)$ (~11 min on PyPy 3).
  3. **Lean 4.12.0 (`lean/`):** `UpperBoundTheorem.lean` proves the finite-bin counting inequality, and derives the finite and asymptotic corollaries from the explicit grid hypothesis (zero `sorry`, standard axioms only); `ReplayRecord.lean` compiles to a third independent native integer checker outputting the exact same counts (`S=596735 A=439964 B2=156772 R=85889`).
- Additionally, `upper/finite_bins_audit.py` exhaustively checks all **32,687** actual finite 2-bases for $1 \le N \le 16$ across **26,149,600** window inequalities with zero exceptions.

---

## 4. What the computation establishes

A feasible 32-bin distribution attains a value above $0.45108$, so this model's
optimum is within $0.00292$ of the certified upper bound. A distribution on
a finer grid supplies a lower bound on that grid's optimum. A smaller upper
bound would require a new proof covering the corresponding domain.

## 5. Verification scope

- **Question: Is the entire proof verified inside the Lean 4 kernel?**  
  We state the boundary transparently: the Lean 4 kernel formally proves Theorem 1 and the implication from `GridUpper 32 227 500` to both the finite-$k$ and asymptotic record theorems (zero `sorry`). The mathematical soundness of the tree rules is proved in the technical paper. Three executable checkers evaluate the certificate. A kernel proof term for the grid hypothesis remains a separate task.
