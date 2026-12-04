"""Exhaust the bin reduction on small integer bases, including nonintegral endpoints."""
import argparse
import json
from pathlib import Path
import time


def cumulative(counts):
    totals = [0]
    for count in counts:
        totals.append(totals[-1] + count)
    return totals


def audit(limit, grids):
    result = {}
    for n in range(1, limit + 1):
        bases = []
        domain = (1 << (n + 1)) - 1
        for mask in range(1, 1 << (n + 1), 2):
            members = [x for x in range(n + 1) if mask & (1 << x)]
            sums = 0
            for x in members:
                sums |= mask << x
            if sums & domain == domain:
                bases.append(members)
        windows = 0
        for m in grids:
            atom = [min(m - 1, x * m // n) for x in range(n + 1)]
            endpoints = [(i * n + m - 1) // m for i in range(m + 1)]
            intervals = [(a, b, max(a - 1, 0), endpoints[a], endpoints[b])
                         for b in range(1, m + 1) for a in range(b)]
            for members in bases:
                physical = [0] * n
                diagonal = [0] * n
                binned = [0] * m
                for x in members:
                    if 2 * x < n:
                        diagonal[2 * x] += 1
                    for y in members:
                        if x + y < n:
                            physical[x + y] += 1
                        h = atom[x] + atom[y]
                        if h < m:
                            binned[h] += 1
                count, same, outer = map(cumulative, (physical, diagonal, binned))
                for a, b, d, first, end in intervals:
                    actual = count[end] - count[first]
                    available = outer[b] - outer[d]
                    demand = 2 * (end - first) - (same[end] - same[first])
                    assert demand <= actual <= available, (members, n, m, a, b)
                    assert 2 * n * (b - a) <= m * (available + len(members) + 2)
                windows += len(intervals)
        result[n] = {"bases": len(bases), "windows_checked": windows}
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--limit", type=int, default=12)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    grids = [2, 3, 4, 5, 8, 11, 16, 32]
    start = time.monotonic()
    counts = audit(args.limit, grids)
    result = {"N_max": args.limit, "bin_counts": grids, "per_N": counts,
              "total_bases": sum(row["bases"] for row in counts.values()),
              "total_windows_checked": sum(row["windows_checked"] for row in counts.values()),
              "seconds": time.monotonic() - start}
    args.output.write_text(json.dumps(result, indent=1) + "\n")
    print(result["total_bases"], result["total_windows_checked"])


if __name__ == "__main__":
    main()
