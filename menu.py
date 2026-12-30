"""Run python -B menu.py under Python 3.11+. Standard library only.

Exhaust all nonconstant labelled monotone functions on one to four fair bits.
Each probe costs one. A menu of at most m permutations is fixed before the
input. For each input an oracle chooses one listed order and at most g extra
positions to inspect first. These extra probes are paid once, then omitted
from the scan. The observed values alone must certify the answer. With
skipping, the scan pays only for positions relevant to the residual function.

The oracle sees the full input, so the minimum can beat any adaptive tree.
This finite experiment has no free selector bits. It checks the cost definitions
and makes no claim about the asymptotic bounds.
"""

from fractions import Fraction
from functools import cache
from itertools import combinations, permutations


def monotone_tables(n):
    """Bit x of the integer table is the answer on input x."""
    rows = range(1 << n)
    edges = [(1 << i, sum(1 << x for x in rows if not x & (1 << i)))
             for i in range(n)]
    # Reject a 1-to-0 edge when the corresponding input bit is raised.
    for table in range(1, (1 << len(rows)) - 1):
        if all(not (table & low & ~(table >> bit)) for bit, low in edges):
            yield table


def best_menu(vectors):
    """Return optimal totals for m=1 and m=2. Sum *after* choosing per input."""
    one = min(map(sum, vectors))
    two = one
    for u, v in combinations(vectors, 2):
        two = min(two, sum(map(min, u, v)))
    return one, two


def costs(n, table):
    """Return adaptive total and (paid, skipping) totals indexed by (m,g).

    Divide every total by 2**n for its expectation. A bit of a row mask
    represents one complete input that agrees with the observations so far.
    """
    inputs = range(1 << n)
    bits = tuple(1 << i for i in range(n))
    all_rows = (1 << len(inputs)) - 1
    ones = {i: sum(1 << x for x in inputs if x & i) for i in bits}
    # Lower endpoints of edges where changing bit i changes the answer.
    pivot = {i: (table ^ (table >> i)) & ~ones[i] & all_rows for i in bits}

    def determined(rows):
        return rows & table in (0, rows)

    @cache
    def adaptive(rows):
        if determined(rows):
            return 0
        return rows.bit_count() + min(
            adaptive(rows & col) + adaptive(rows & ~col)
            for col in ones.values() if 0 < (rows & col) < rows
        )

    @cache
    def fixed(seen):
        # Independent check for m=1,g=0. Count ambiguous observed patterns
        # before choosing the next position, shared by all these patterns.
        yes = {x & seen for x in inputs if (table >> x) & 1}
        no = {x & seen for x in inputs if not (table >> x) & 1}
        undecided = len(yes & no) << (n - seen.bit_count())
        if not undecided:
            return 0
        return undecided + min(fixed(seen | i) for i in bits if not seen & i)

    def scan(order, x, extra):
        rows = all_rows
        if extra:
            rows &= ones[extra] if x & extra else ~ones[extra]
        paid_rows = rows
        paid = skipping = int(bool(extra))
        for i in order:
            if determined(rows):
                break
            if i == extra:
                continue
            answers = ones[i] if x & i else ~ones[i]
            paid += 1
            # Both ends of every surviving i-edge are still possible. An
            # irrelevant answer can be revealed for free in the simulation.
            if rows & pivot[i]:
                skipping += 1
                paid_rows &= answers
            rows &= answers
        if not determined(paid_rows) or not 1 <= skipping <= paid <= n:
            raise AssertionError((n, hex(table), order, x, extra))
        return paid, skipping

    vectors = {g: ([], []) for g in (0, 1)}
    for order in permutations(bits):
        direct = []
        oracle = []
        for x in inputs:
            ordinary = scan(order, x, 0)
            choices = [ordinary] + [scan(order, x, i) for i in bits]
            direct.append(ordinary)
            oracle.append(tuple(map(min, zip(*choices))))
        for g, paths in enumerate((direct, oracle)):
            for group, vector in zip(vectors[g], zip(*paths)):
                group.append(vector)

    totals = {}
    for g, (paid, skipping) in vectors.items():
        for m, pair in enumerate(zip(best_menu(paid), best_menu(skipping)), 1):
            totals[m, g] = pair
    a = adaptive(all_rows)
    if totals[1, 0][0] != fixed(0) or totals[1, 0][1] < a:
        raise AssertionError(("baseline", n, hex(table)))
    for (m, g), (p, s) in totals.items():
        if not (s <= p and p <= totals[1, g][0] and s <= totals[1, g][1]
                and p <= totals[m, 0][0] and s <= totals[m, 0][1]):
            raise AssertionError(("monotonicity", n, hex(table), totals))
    return a, totals


def check_all():
    print("Maxima of expected-cost ratios and counts strictly cheaper than A")
    print(" n  tables  m  g    paid/A  skip/A   paid<A  skip<A")
    for n, count in enumerate((1, 4, 18, 166), 1):
        results = [costs(n, table) for table in monotone_tables(n)]
        if len(results) != count:
            raise AssertionError((n, len(results), count))
        for m, g in ((1, 0), (2, 0), (1, 1), (2, 1)):
            ratios = [(Fraction(t[m, g][0], a), Fraction(t[m, g][1], a))
                      for a, t in results]
            paid, skipping = zip(*ratios)
            print(f"{n:2} {count:7} {m:2} {g:2} {str(max(paid)):>9} {str(max(skipping)):>7}"
                  f" {sum(v < 1 for v in paid):8} {sum(v < 1 for v in skipping):7}")


def example(name, n, table):
    a, results = costs(n, table)
    print(f"\n{name}   A = {Fraction(a, 1 << n)}")
    for (m, g), (p, s) in results.items():
        print(f"  m={m} g={g}   paid={Fraction(p, 1 << n)}   skip={Fraction(s, 1 << n)}")
    return a, results


if __name__ == "__main__":
    check_all()
    # OR has two singleton witnesses on input 11 but needs both zeros on 00.
    a, results = example("x1 OR x2", 2, 0b1110)
    if (a, results[1, 0], results[2, 0], results[1, 1]) != (6, (6, 6), (5, 5), (5, 5)):
        raise AssertionError("OR example")
    pairs = sum(1 << x for x in range(16) if x & 3 == 3 or x & 12 == 12)
    example("(x1 AND x2) OR (x3 AND x4)", 4, pairs)