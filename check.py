"""Finite consistency checks for the paper. No input files, packages or network."""
from itertools import product


def require(condition, label):
    if not condition:
        raise ArithmeticError(label)


def signs(word):
    return tuple(sum(1 << i for i, v in enumerate(word) if v == a)
                 for a in (2, 0))


def batches(table):
    # In this calculation use just the three-valued truth tables.
    n = len(table)
    unknown = (1,) * n
    seen = {unknown}
    todo = [unknown]
    ends = set()
    while todo:
        state = todo.pop()
        free = [i for i in range(n) if state[i] == 1]
        terminal = True
        for mask in range(1, 1 << len(free)):
            batch = [x for i, x in enumerate(free) if mask & (1 << i)]
            for value in (0, 2):
                nxt = tuple(value if x in batch else state[x] for x in range(n))
                view = state if value == 2 else nxt
                if all(min(max(2 - e, y) for e, y in zip(table[x], view)) == value
                       for x in batch):
                    terminal = False
                    if nxt not in seen:
                        seen.add(nxt)
                        todo.append(nxt)
        if terminal:
            ends.add(state)
    require(len(ends) == 1, 'terminal states')
    return signs(ends.pop())


def compose(rows):
    squared = []
    for row in rows:
        out = 0
        for i, following in enumerate(rows):
            if row & (1 << i):
                out |= following
        squared.append(out)
    return tuple(squared)


def doubling(yes, no):
    # Compute the dual guard via walks that avoid known negative edges.
    n = len(yes)
    possible = tuple(((1 << n) - 1) ^ row for row in no)
    for _ in range((n - 1).bit_length()):
        possible, yes = compose(possible), compose(yes)
    return (sum(1 << i for i, r in enumerate(possible) if not r),
            sum(1 << i for i, r in enumerate(yes) if r))


def parallel(yes, no, initial):
    n = len(yes)
    all_bits = (1 << n) - 1
    current = initial + (0, (0,) * n)
    for _ in range(n*n + 4*n + 1):
        pt, pf, qt, qf, truth, reach = current
        cycles = sum(1 << j for j, row in enumerate(reach) if row & (1 << j))
        neg = sum(1 << i for i, row in enumerate(reach) if row & cycles)
        plus = sum(1 << i for i, row in enumerate(no) if (row | truth) == all_bits)
        paths = []
        for i, row in enumerate(reach):
            new = row | yes[i]
            for j in range(n):
                if row & (1 << j):
                    new |= yes[j]
            paths.append(new)
        nxt = (pt | truth, pf | neg, qt | pf, qf, truth | plus, tuple(paths))
        if nxt == current:
            return current
        current = nxt
    raise ArithmeticError('round bound')


def singleton(e, initial, final):
    # Enumerate both signs independently, including inconsistent expansions.
    seed = signs((e,)) + initial + (0, 0)
    got = seed[:2] + final[:5] + final[5]
    intersection = [1] * 8
    found = False
    for row in product((0, 1), repeat=8):
        a, b, pt, pf, qt, qf, t, r = row
        if not all(i <= j for i, j in zip(seed, row)):
            continue
        if b <= t and a <= r and t <= pt and r <= pf and pf <= qt:
            found |= row == got
            intersection = [i & j for i, j in zip(intersection, row)]
    require(found and tuple(intersection) == got, 'least expanded model')


def small():
    edges = full = singles = 0
    for n in range(1, 4):
        words = tuple(product(range(3), repeat=n))
        for table in product(words, repeat=n):
            yes, no = zip(*(signs(row) for row in table))
            t, f = batches(table)
            require((t, f) == doubling(yes, no), 'fixed-size guards')
            require(parallel(yes, no, (0, 0, 0, 0))[:5] == (t, f, f, 0, t),
                    'reset seed')
            edges += 1
            if n <= 2:
                for p, q in product(words, repeat=2):
                    initial = signs(p) + signs(q)
                    pt, pf, qt, qf = initial
                    final = parallel(yes, no, initial)
                    require(final[:5] == (pt | t, pf | f, qt | pf | f, qf, t),
                            'initial signs and join')
                    full += 1
                    if n == 1:
                        singleton(table[0][0], initial, final)
                        singles += 1
    require((edges, full, singles) == (19767, 6588, 27), 'small coverage')
    print('Batches, doubling, binary rules:', edges, 'edge inputs;', full, 'full inputs')
    print('Singleton least models:', singles, 'seeds x 256 expansions')


def compare(size, arcs, prediction):
    # Independent checks: orbit repetition and iterated predecessor.
    nxt = dict(arcs)
    require(len(nxt) == len(arcs), 'not functional')
    alive = set(range(size))
    for _ in range(size):
        alive = {x for x, y in arcs if y in alive}
    repeats = set()
    for start in range(size):
        seen = set()
        v = start
        while v in nxt and v not in seen:
            seen.add(v)
            v = nxt[v]
        if v in seen:
            repeats.add(start)
    require(repeats == alive == prediction, 'reset or parity family')


def families():
    targets = strings = 0
    for n in range(51):
        for c in range(n + 1):
            arcs = [(i, i + 2) for i in range(n - 1)] + [(n, c)]
            live = set(range(n % 2, n + 1, 2)) if (n - c) % 2 == 0 else set()
            compare(n + 1, arcs, live)
            targets += 1
    for length in range(1, 9):
        for word in product((0, 1), repeat=length):
            arcs = [(2*i+j, 2*i+2+(j ^ bit))
                    for i, bit in enumerate(word) for j in (0, 1)]
            arcs.append((2*length + 1, 0))
            path = {2*i + (sum(word[:i]) % 2) for i in range(length + 1)}
            compare(2*length + 2, arcs, path if sum(word) % 2 else set())
            strings += 1
    require((targets, strings) == (1326, 510), 'family coverage')
    print('Exact live sets:', targets, 'reset targets;', strings, 'bit strings')


if __name__ == '__main__':
    small()
    families()
