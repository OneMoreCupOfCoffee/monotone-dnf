"""Run with Python 3.10+ and no dependencies: python -B exact.py

Exhaust all labelled monotone truth tables through five independent fair bits.
A chooses the next test adaptively. B pays for a fixed prefix up to determination.
Both stop when every completion agrees. All costs internally are sums over
the 2**n inputs. Divide by 2**n for expectations. Bit x of a table holds f(x).

The second calculation enumerates trees and orders independently. These
finite checks test the cost models and do not establish an asymptotic bound.
"""

from fractions import Fraction
from functools import cache
from itertools import permutations, product


@cache
def monotone(n):
    """The two restrictions at the last variable must satisfy low <= high."""
    if n == 0:
        return (0, 1)
    smaller = monotone(n - 1)
    return tuple(lo | (hi << (1 << (n - 1)))
                 for lo in smaller for hi in smaller if not lo & ~hi)


@cache
def split(n, f, i):
    """Remove bit i and pack the two restricted tables."""
    step = 1 << i
    mask = (1 << step) - 1
    lo = hi = 0
    for offset in range(0, 1 << (n - 1), step):
        lo |= ((f >> (2 * offset)) & mask) << offset
        hi |= ((f >> (2 * offset + step)) & mask) << offset
    return lo, hi


@cache
def adaptive(n, f):
    if f in (0, (1 << (1 << n)) - 1):
        return 0
    return (1 << n) + min(sum(adaptive(n - 1, g) for g in split(n, f, i))
                          for i in range(n))


def fixed(n, f):
    # Each prefix set S induces one residual function per assignment to S.
    @cache
    def residuals(s):
        if not s:
            return (f,)
        bit = s & -s
        i = bit.bit_length() - 1   # no smaller variable has been removed
        k = n - s.bit_count() + 1
        return tuple(g for h in residuals(s ^ bit) for g in split(k, h, i))

    @cache
    def best(s):
        k = n - s.bit_count()
        if k == 0:
            return 0
        tables = residuals(s)
        full = (1 << (1 << k)) - 1
        undecided = sum(g not in (0, full) for g in tables)
        # All inputs consistent with an undecided prefix pay for one test.
        later = min(best(s | (1 << i)) for i in range(n) if not s & (1 << i))
        return (undecided << k) + later

    return best(0)


# Independent checks below do not call split, adaptive, residuals or best.
@cache
def complete_trees(rows, variables):
    """All full trees, recorded as the sets of input rows at internal nodes."""
    if not variables:
        return ((),)
    root = sum(1 << x for x in rows)
    trees = []
    for i in variables:
        rest = tuple(j for j in variables if j != i)
        branches = [complete_trees(tuple(x for x in rows if x >> i & 1 == v), rest)
                    for v in (0, 1)]
        trees.extend((root,) + left + right for left, right in product(*branches))
    return tuple(trees)


@cache
def tree_minimum(n, f):
    if n <= 4:
        # Every early-stopping tree can be extended to a complete tree.
        # A node costs one test per input precisely if both outputs occur.
        trees = complete_trees(tuple(range(1 << n)), tuple(range(n)))
        return min(sum(rows.bit_count() for rows in tree if rows & f and rows & ~f)
                   for tree in trees)
    # At five bits exhaust the 5 * 576**2 choices as Cartesian products.
    # For each root the two subtree scores add, so minimize each factor.
    if n != 5:
        raise ValueError("Tree enumeration supports at most five variables")
    if f == 0 or f.bit_count() == 32:
        return 0
    scores = []
    for i in range(n):
        total = 32
        for value in (0, 1):
            rows = [x for x in range(32) if x >> i & 1 == value]
            child = sum(((f >> x) & 1) << j for j, x in enumerate(rows))
            total += tree_minimum(4, child)
        scores.append(total)
    return min(scores)


@cache
def simulate(n, f):
    """For one order, evaluate every input without optimizing over prefixes."""
    values = [(f >> x) & 1 for x in range(1 << n)]
    b = 0
    for x, answer in enumerate(values):
        # B must distinguish x from every input y with the opposite verdict.
        # The lowest differing bit gives the first distinguishing position.
        differences = (x ^ y for y, other in enumerate(values) if answer != other)
        b += max(((d & -d).bit_length() for d in differences), default=0)
    return b


@cache
def orders(n):
    # Relabel the truth table so simulate can always use the natural order.
    return tuple((tuple(i + 1 for i in order),
                  tuple(sum(((x >> j) & 1) << i for j, i in enumerate(order))
                        for x in range(1 << n)))
                 for order in permutations(range(n)))


def order_minima(n, f):
    scores = []
    for order, mapping in orders(n):
        table = sum(((f >> y) & 1) << x for x, y in enumerate(mapping))
        scores.append((simulate(n, table), order))
    return min(scores)


def check_all():
    print("n     tables       max B/A")
    for n, (count, target) in enumerate(zip((2, 3, 6, 20, 168, 7581),
                                              (None, 1, 1, 1, Fraction(25,21), Fraction(53,43)))):
        functions = monotone(n)
        if len(functions) != count or len(set(functions)) != count:
            raise AssertionError(f"Incorrect monotone table count at n={n}")
        largest = None
        for f in functions:
            a = adaptive(n, f)
            b = fixed(n, f)
            bb, _ = order_minima(n, f)
            aa = tree_minimum(n, f)
            if (a, b) != (aa, bb) or a > b:
                raise AssertionError((n, hex(f), (a, b), (aa, bb)))
            if a:
                largest = max(largest or 0, Fraction(b, a))
        if largest != target:
            raise AssertionError((n, largest, target))
        print(f"{n} {count:10} {str(largest or '-'):>13}")


def example(n, terms, costs):
    masks = [sum(1 << (i - 1) for i in term) for term in terms]
    f = sum(1 << x for x in range(1 << n) if any(x & t == t for t in masks))
    a = adaptive(n, f)
    b, first = order_minima(n, f)
    if (a, b) != costs:
        raise AssertionError((a, b, costs))
    print(f"Terms {terms}")
    print(f"  A={Fraction(a, 1 << n)}  B={Fraction(b, 1 << n)} via {first}")


if __name__ == "__main__":
    check_all()
    print("Both costs agree with independent enumeration.")
    example(4, [(1, 2), (3, 4)], (42,50))
    example(5, [(1, 2), (1, 3), (2, 4, 5), (3, 4, 5)], (86,106))
