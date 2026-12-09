#!/usr/bin/env python3
"""Exact arithmetic and finite combinatorial checks for linear equitable DP-coloring."""

import argparse
from collections import Counter, deque
from fractions import Fraction
from itertools import combinations, permutations, product
import json
import os
from pathlib import Path
import random
import subprocess
import sys
import tempfile


def ceildiv(a, b):
    return -(-a // b)


def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask -= bit


def submasks(mask):
    sub = mask
    while True:
        yield sub
        if not sub:
            return
        sub = (sub - 1) & mask


def pop(mask):
    return bin(mask).count("1")


def polynomial_sum(p, q, scale=1):
    result = list(p) + [0] * max(0, len(q) - len(p))
    for j, value in enumerate(q):
        result[j] += scale * value
    return result


def polynomial_product(*factors):
    result = [1]
    for factor in factors:
        out = [0] * (len(result) + len(factor) - 1)
        for i, a in enumerate(result):
            for j, b in enumerate(factor):
                out[i + j] += a * b
        result = out
    return result


def arithmetic():
    # x = x0 + t. Positive coefficients certify the full half-line t >= 0.
    c = Fraction(7, 2)
    assert polynomial_sum([Fraction(1, 4)], [0, 1, -1], -1) == polynomial_product(
        [-Fraction(1, 2), 1], [-Fraction(1, 2), 1])
    certificates = []
    for C, R, floor in [(100, Fraction(1), 5), (200, Fraction(3, 2), 6),
                         (332, Fraction(2), 2)]:
        x = C / R
        den = polynomial_product([x - 5, 1], [x - 5, 1])
        row = polynomial_sum(den, [x, 1], 16 * c * R)
        slot = polynomial_sum(den, [x - 1, 1], 4 * c)
        coeff = polynomial_sum(polynomial_product([c], den, den, den, den),
                               polynomial_product(row, row, slot, slot), -1)
        margin = coeff[0] / den[0] ** 4
        assert len(coeff) == 9 and min(coeff) > 0 and margin > Fraction(floor, 1000)
        certificates.append(dict(k_over_degree=C, maximum_R=str(R), minimum_x=str(x),
                                 margin=str(margin), positive_coefficients=list(map(str, coeff))))
    # Write n-d = 4u+j. Pairs below are the slope and constant in u.
    # The integral slope divides before rounding, so these four identities
    # cover every order simultaneously, including both parities of T.
    rounding_certificates = []
    for j in range(4):
        T = (2, ceildiv(j, 2))
        floor_half = (2, j // 2)
        gain = (1, ceildiv(T[1], 2))
        min_support = (1, 1 + ceildiv(j, 4))
        max_rare_loss = (1, ceildiv(j, 4) - 1)
        assert tuple(a + b for a, b in zip(T, floor_half)) == (4, j)
        assert gain[0] == 1 and 4 * gain[1] >= j
        assert min_support == (gain[0], gain[1] + 1)
        assert 4 * max_rare_loss[1] < j
        assert 2 * max_rare_loss[1] <= floor_half[1]
        # h_H >= n-T+1. Four times h_H-A-d is at least 4u + this constant.
        assert 3 * j - 4 * T[1] + 4 > 0
        rounding_certificates.append(dict(residue=j, T=list(T), good_row_gain_before_conflicts=list(gain),
                                          minimum_frequent_support=list(min_support)))
    cases = Counter()
    def check(n, k, degree, C, mult_num, mult_den):
        m = ceildiv(n, k)
        d, N = m * degree, m * k
        r, s = n - (m - 1) * k, N - n
        assert 1 <= r <= k and s == k - r and k >= C * degree and n >= k
        assert N * mult_den <= mult_num * n and 100 * d <= n
        four_a, four_l = n - d, n - 5 * d
        T = ceildiv(four_a, 2)
        rare_loss = (four_a - 1) // 4
        support = ceildiv(four_a, 4) + 1
        h_min_H = n - T + 1
        assert 4 * h_min_H >= four_a + 4 * d and support > d
        assert 4 * (support - d - 1) >= four_l > 0
        assert 4 * (support - d - 2) >= four_l - 4
        b_max = min(n - T, T * rare_loss // (T // 2 + 1))
        h = n - T - b_max
        assert b_max <= four_a // 2 and h >= d and h + 1 - d >= 1
        assert 4 * (T - T // 2 - d) >= four_l
        assert n - T - four_a // 2 == d
        # L^2 is four_l^2 / 16. Clear every denominator in the criterion.
        den = four_l ** 2
        row_num, slot_num = 16 * N * d, 4 * four_a * d
        assert (2 * den + 7 * row_num) ** 2 * (2 * den + 7 * slot_num) ** 2 < 56 * den ** 4
        cases[str(C)] += 1
    for degree in range(1, 25):
        for C, nr, dr in [(100, 1, 1), (200, 3, 2), (332, 2, 1)]:
            for extra in (0, 1, 7):
                k = C * degree + extra
                for m in (1, 2, 3, 4, 7, 31):
                    if m == 1 or C == 100:
                        residues = [k]
                    elif degree <= 3 and extra <= 1 and m <= 4:
                        residues = range(1, k + 1)
                    else:
                        residues = sorted({1, 2, k // 3, ceildiv(k, 3), k // 2, k - 1, k})
                    for r in residues:
                        n = (m - 1) * k + r
                        if dr * m * k <= nr * n:
                            check(n, k, degree, C, nr, dr)
    padded = 0
    for k in (100, 101, 200, 332):
        for n in range(1, 4 * k + 1):
            m = ceildiv(n, k)
            assert 0 <= m * k - n < k and ceildiv(m * k, k) == m
            assert (n <= k) == (m == 1)
            padded += 1
    for degree in range(1, 501):
        k = 1 + ceildiv(256 * degree, 27)
        assert 27 * (k - 2) < 256 * degree <= 27 * (k - 1)
        assert k <= 10 * degree if degree >= 2 else k == 11
    assert (1 + Fraction(1, 3)) ** 4 == Fraction(256, 81)
    return dict(half_line_certificates=certificates, ceiling_residues=rounding_certificates,
                integer_boards=dict(cases),
                padded_orders=padded, plain_thresholds=500)


def matroids():
    stats = Counter()
    # The independent-subset maximum is computed by deletion, independently of rank.
    for m, k, r, colors, contractions in [
            (2, 6, 2, 8, False), (3, 4, 1, 5, False),
            (2, 3, 1, 4, True), (2, 3, 2, 4, True), (2, 3, 3, 4, True),
            (3, 2, 1, 3, True), (3, 2, 2, 3, True), (1, 3, 3, 5, True)]:
        size = m * colors
        ground = (1 << size) - 1
        groups = [((1 << m) - 1) << (m * i) for i in range(colors)]
        n, s = (m - 1) * k + r, k - r
        independent = []
        ranks = []
        for u in range(ground + 1):
            full = sum(u & group == group for group in groups)
            ok = full <= r
            independent.append(ok)
            best = pop(u) if ok else max(ranks[u ^ (1 << i)] for i in bits(u))
            assert best == pop(u) - max(0, full - r) and best >= min(n, pop(u) - s)
            ranks.append(best)
        stats["subset_ranks"] += ground + 1
        if not contractions:
            continue
        for fixed in range(ground + 1):
            t = pop(fixed)
            if not independent[fixed] or t >= n:
                continue
            available = ground ^ fixed
            loops = sum(1 << i for i in bits(available) if not independent[fixed | (1 << i)])
            assert pop(loops) <= s
            extension_ranks = {}
            for u in reversed(list(submasks(available))):
                best = (pop(u) if independent[fixed | u] else
                        max(extension_ranks[u ^ (1 << i)] for i in bits(u)))
                assert best == ranks[fixed | u] - t
                assert ranks[fixed | u] == ranks[fixed | u | loops]
                extension_ranks[u] = best
                stats["contracted_ranks_and_closures"] += 1
            for u in range(ground + 1):
                if independent[u] and pop(u) > t:
                    assert (u & available) & ~loops
                    stats["augmentation_pairs"] += 1
    # Rado's inequalities versus exhaustive representatives, for every ordered
    # family on four available slots in each of two nontrivial contractions.
    for fixed, slots, h in [({0}, (1, 2, 3, 4), 3), ({0, 1}, (2, 3, 4, 5), 2)]:
        boards = [tuple(slots[i] for i in bits(u)) for u in range(16)]
        rank = []
        for board in boards:
            rank.append(max(len(rep) for size in range(len(board) + 1)
                            for rep in combinations(board, size) if quota_ok(fixed | set(rep), 2, 1)))
        for masks in product(range(16), repeat=h):
            hall = True
            for sub in range(1, 1 << h):
                union = 0
                for i in bits(sub):
                    union |= masks[i]
                if rank[union] < pop(sub):
                    hall = False
                    break
            realizes = any(len(set(f)) == h and quota_ok(fixed | set(f), 2, 1)
                           for f in product(*(boards[mask] for mask in masks)))
            assert realizes == hall
            stats["independent_transversal_tests"] += 1
    return dict(stats)


def integral_transversal(board, fixed, m, r):
    """Integral flow. Ordinary capacity per name and one shared quota arc."""
    slots = sorted(set().union(*board.values()))
    colors = sorted({a // m for a in slots})
    rows = {u: i + 3 for i, u in enumerate(board)}
    col = {a: 3 + len(rows) + i for i, a in enumerate(slots)}
    name = {c: 3 + len(rows) + len(col) + i for i, c in enumerate(colors)}
    source, sink, quota = 0, 1, 2
    adj = [[] for _ in range(3 + len(rows) + len(col) + len(name))]
    ends, capacity = [], []
    def arc(x, y, amount):
        i = len(ends)
        ends.extend((y, x))
        capacity.extend((amount, 0))
        adj[x].append(i)
        adj[y].append(i + 1)
    counts = Counter(a // m for a in fixed)
    arc(quota, sink, r - sum(value == m for value in counts.values()))
    for u in board:
        arc(source, rows[u], 1)
        for a in sorted(board[u]):
            arc(rows[u], col[a], 1)
    for a in slots:
        arc(col[a], name[a // m], 1)
    for c in colors:
        arc(name[c], sink, max(0, m - 1 - counts[c]))
        arc(name[c], quota, int(counts[c] < m))
    while True:
        level = [-1] * len(adj)
        level[source] = 0
        queue = deque([source])
        while queue:
            x = queue.popleft()
            for i in adj[x]:
                y = ends[i]
                if capacity[i] and level[y] < 0:
                    level[y] = level[x] + 1
                    queue.append(y)
        if level[sink] < 0:
            break
        current = [0] * len(adj)
        def send(x):
            if x == sink:
                return True
            while current[x] < len(adj[x]):
                i = adj[x][current[x]]
                if capacity[i] and level[ends[i]] == level[x] + 1 and send(ends[i]):
                    capacity[i] -= 1
                    capacity[i ^ 1] += 1
                    return True
                current[x] += 1
            return False
        while send(source):
            pass
    by_node = {node: a for a, node in col.items()}
    return {u: by_node[ends[i]] for u, node in rows.items() for i in adj[node]
            if ends[i] in by_node and capacity[i] == 0}


def quota_ok(slots, m, r):
    return sum(v == m for v in Counter(a // m for a in slots).values()) <= r


def board_case(k, n, degree, mode, rng, random_order, stats):
    m, r = ceildiv(n, k), (n - 1) % k + 1
    N, s, d = m * k, k - r, m * degree
    a4, l4 = n - d, n - 5 * d
    assert l4 > 0
    T = ceildiv(a4, 2)
    lists = [list(range(k)) for _ in range(n)]
    for u, row in enumerate(lists):
        if mode == "private":
            row[-1] = k + u
        elif mode == "mixed":
            lists[u] = rng.sample(range(k + 7), k)
        elif mode == "quota" and u < min(k // 2, n):
            row[-1] = k + u // 2
        elif mode == "exception" and u <= T:
            if u:
                row[-1] = k + u
            else:
                count = min(T, k)
                row[-count:] = range(k + 1, k + count + 1)
        elif mode == "skew":
            row[-1] = k + int(u == 0)
    edges = set()
    vertices = list(range(n))
    for _ in range(degree):
        rng.shuffle(vertices)
        edges.update(tuple(sorted((u, v))) for u, v in zip(vertices[::2], vertices[1::2]))
    neighbors = [[] for _ in range(n)]
    for index, (u, v) in enumerate(sorted(edges)):
        targets = lists[v][:]
        rng.shuffle(targets)
        matching = dict(zip(lists[u], targets))
        if index % 5 == 1:
            matching.clear()
        elif index % 3 == 0:
            matching = {c: y for j, (c, y) in enumerate(matching.items()) if j % 3}
        stats["empty_edge_matchings"] += not matching
        stats["proper_partial_matchings"] += 0 < len(matching) < k
        neighbors[u].append((v, matching))
        neighbors[v].append((u, {y: c for c, y in matching.items()}))
    board = {u: {m * c + i for c in row for i in range(m)} for u, row in enumerate(lists)}
    fixed, fixed_rows, loss = set(), {}, Counter()
    def loops():
        counts = Counter(a // m for a in fixed)
        if m == 1 or sum(v == m for v in counts.values()) < r:
            return set()
        return {c * m + i for c, v in counts.items() if v == m - 1 for i in range(m)} - fixed
    def fix(u, a, rare):
        assert a in board[u] and a not in fixed and a not in loops()
        fixed.add(a)
        fixed_rows[u] = a
        del board[u]
        deletions = 0
        for v, row in board.items():
            if a in row:
                row.remove(a)
                loss[v] += int(rare)
                deletions += 1
        if rare:
            assert 4 * deletions < a4
        for v, matching in neighbors[u]:
            if v in board and a // m in matching:
                c = matching[a // m]
                board[v].difference_update(range(m * c, m * c + m))
        assert quota_ok(fixed, m, r)
        count = len(loops())
        assert count <= s
        stats["maximum_contracted_loops"] = max(stats["maximum_contracted_loops"], count)
    while len(fixed) < T:
        support = Counter(a for row in board.values() for a in row)
        rare = sorted(a for a in support.keys() - loops() if 4 * (support[a] - 1) < a4)
        if not rare:
            break
        a = rng.choice(rare) if random_order else rare[0]
        options = [u for u in board if a in board[u]]
        fix(rng.choice(options) if random_order else max(options), a, True)
    t, h = len(fixed), len(board)
    assert min(map(len, board.values())) >= N - t - d
    assert 4 * sum(map(len, board.values())) >= 4 * h * N - t * (a4 + 4 * d)
    if t < T:
        stats["case_H"] += 1
        stats["zero_rare_fixes"] += t == 0
        assert max(map(len, board.values())) >= N - t
        assert all(4 * (support[a] - 1) >= a4 for a in support.keys() - loops())
    else:
        stats["case_U"] += 1
        assert 4 * sum(loss[u] for u in board) < T * a4
        poor = [u for u in board if 2 * loss[u] > T]
        b = len(poor)
        stats["boards_with_exceptional_rows"] += b > 0
        stats["zero_exceptional_rows"] += b == 0
        assert b <= a4 // 2 and n - T - b >= d
        for j, u in enumerate(poor):
            legal = sorted(board[u] - loops())
            assert len(legal) >= n - T - j - d >= 1
            fix(u, legal[0], False)
        assert min(map(len, board.values())) >= N - T // 2 - b - d
    result = integral_transversal(board, fixed, m, r)
    slots = fixed | set(result.values())
    assert result.keys() == board.keys() and len(slots) == n and quota_ok(slots, m, r)
    # Independently reconstruct every raw residual row from the input and fixed entries.
    for u, row in board.items():
        forbidden = {c for v, mapping in neighbors[u] if v in fixed_rows
                     for c, y in mapping.items() if y == fixed_rows[v] // m}
        rebuilt = {m * c + i for c in lists[u] if c not in forbidden for i in range(m)} - fixed
        assert row == rebuilt and result[u] in row
    for u, a in fixed_rows.items():
        assert all(mapping.get(a // m) != fixed_rows[v] // m
                   for v, mapping in neighbors[u] if v in fixed_rows)
    support = Counter(a for row in board.values() for a in row)
    holder = {a: u for u, a in result.items()}
    for u in list(board)[:4]:
        a = result[u]
        after_release = slots - {a}
        choices = 0
        for target in board[u]:
            if target in holder:
                choices += a in board[holder[target]]
            else:
                choices += quota_ok(after_release | {target}, m, r)
        assert 4 * choices >= max(l4, 4 * (support[a] - d - 1)) + 4
        stats["prepared_switch_counts"] += 1
    stats["flow_certified_boards"] += 1
    if n <= 9:
        atoms = [(u, v, a, z) for u in board for v, match in neighbors[u] if v in board and u < v
                 for a in board[u] for z in board[v] if a != z and match.get(a // m) == z // m]
        check_prepared_atoms(board, fixed, m, r, atoms, support, d, a4, l4, N, stats)


def check_prepared_atoms(board, fixed, m, r, atoms, support, d, a4, l4, N, stats):
    order = list(board)
    ell = {a: max(Fraction(l4, 4), support[a] - d - 1) for a in support}
    states = [dict(zip(order, f)) for f in product(*(sorted(board[u]) for u in order))
              if len(set(f)) == len(f) and quota_ok(fixed | set(f), m, r)]
    assert states
    row_mass, slot_mass = Counter(), Counter()
    masks = [sum(1 << i for i, f in enumerate(states) if (f[u], f[v]) == (a, b))
             for u, v, a, b in atoms]
    universe = (1 << len(states)) - 1
    for i, (u, v, a, b) in enumerate(atoms):
        p = Fraction(1) / max(ell[a] * (ell[b] + 1), ell[b] * (ell[a] + 1))
        for x in (u, v):
            row_mass[x] += p
        for x in (a, b):
            slot_mass[x] += p
        disjoint = [j for j, (w, z, c, e) in enumerate(atoms)
                    if {w, z}.isdisjoint((u, v)) and {c, e}.isdisjoint((a, b))]
        whole = 0
        for j in disjoint:
            whole |= masks[j]
        for avoided in [0, whole] + [masks[j] for j in disjoint[:6]]:
            cond = universe ^ avoided
            if cond:
                assert pop(cond & masks[i]) * p.denominator <= pop(cond) * p.numerator
                stats["prepared_conditional_probabilities"] += 1
    L = Fraction(l4, 4)
    assert all(v <= N * d / L ** 2 for v in row_mass.values())
    assert all(v <= Fraction(a4, 4) * d / L ** 2 for v in slot_mass.values())
    stats["prepared_atom_loads"] += len(row_mass) + len(slot_mass)


def preparation():
    rng = random.Random(17321)
    stats = Counter()
    modes = ("plain", "private", "mixed", "quota", "exception", "skew")
    for k, n in [(24, 24), (24, 25), (24, 26), (24, 38), (24, 48), (24, 49)]:
        for mode in modes:
            for random_order in (False, True):
                board_case(k, n, 1 + int(random_order), mode, rng, random_order, stats)
    for n in (6, 7):
        for mode in modes:
            board_case(n, n, 1, mode, rng, False, stats)
    for mode in ("plain", "exception", "skew"):
        board_case(100, 100, 1, mode, rng, False, stats)
    for _ in range(12):
        board_case(30, rng.choice((30, 31, 34, 58, 60, 61)), 1,
                   rng.choice(modes), rng, True, stats)
    for k, n in [(332, 333), (200, 401)]:
        board_case(k, n, 1, "plain", rng, False, stats)
    # A one-row contraction with a saturated quota and four forbidden slots.
    fixed = {0, 1, 2, 4, 6, 8}
    board = {0: {3, 5, 7, 9, 10, 11}}
    assert {a for a in board[0] if not quota_ok(fixed | {a}, 2, 1)} == {3, 5, 7, 9}
    assert integral_transversal(board, fixed, 2, 1)[0] in {10, 11}
    stats["one_row_contraction"] = 1
    assert min(stats[x] for x in ("case_H", "case_U", "boards_with_exceptional_rows",
                                  "zero_exceptional_rows", "zero_rare_fixes",
                                  "prepared_conditional_probabilities")) > 0
    assert stats["maximum_contracted_loops"] >= 5
    return dict(stats)


def restore(state, u, old):
    out = list(state)
    if old in state:
        out[state.index(old)] = state[u]
    out[u] = old
    return tuple(out)


def switches():
    rng = random.Random(260517783)
    stats = Counter()
    for test in range(65):
        m, k = 2, 3
        r = 1 + test % 2
        n, h = k + r, 3 + test % 2
        fixed = set(rng.sample(range(8), n - h))
        board = [sorted(set(rng.sample(range(8), rng.randrange(4, 8))) - fixed) for _ in range(h)]
        omega = {f for f in product(*board) if len(set(f)) == h and quota_ok(fixed | set(f), m, r)}
        if not omega:
            continue
        a, b = rng.choice(sorted(omega))[:2]
        other = [(i, j, x, y) for i, j in combinations(range(2, h), 2) for x in board[i]
                 for y in board[j] if len({x, y, a, b}) == 4]
        forbidden = rng.sample(other, min(5, len(other)))
        cond = {f for f in omega if all((f[i], f[j]) != (x, y) for i, j, x, y in forbidden)}
        moves_cache = {}
        def moves(f, i, reserved):
            key = (f, i, reserved)
            if key in moves_cache:
                return moves_cache[key]
            good, bad_free = [], 0
            for target in board[i]:
                out = list(f)
                if target in f:
                    j = f.index(target)
                    if j == reserved or f[i] not in board[j]:
                        continue
                    out[j] = f[i]
                out[i] = target
                g = tuple(out)
                if g in omega:
                    good.append((target, g))
                else:
                    assert target not in f
                    bad_free += 1
            assert bad_free <= k - r
            support = sum(f[i] in row for row in board)
            base = support + len(board[i]) - bad_free - h
            assert len(good) >= base - int(reserved is not None)
            assert sum(g != f for _, g in good) >= base - 1 - int(reserved is not None)
            moves_cache[key] = good
            stats["local_move_counts"] += 1
            return good
        for first, second in ((0, 1), (1, 0)):
            images = set()
            for start in sorted(cond):
                if start[:2] != (a, b):
                    continue
                old, other_old = start[first], start[second]
                saturated = sum(v == m for v in Counter(t // m for t in fixed | set(start)).values())
                stats["saturated_starts"] += saturated == r
                for x, mid in moves(start, first, second):
                    assert mid in cond and mid[second] == other_old
                    assert restore(mid, first, old) == start
                    assert all(i == first or mid[i] == old for i in range(h) if mid[i] != start[i])
                    for y, out in moves(mid, second, None):
                        assert out in cond and out not in images
                        assert all(i == second or out[i] == other_old
                                   for i in range(h) if out[i] != mid[i])
                        back = restore(out, second, other_old)
                        assert back == mid and restore(back, first, old) == start
                        assert (back[first], out[second]) == (x, y)
                        images.add(out)
                        stats["decoded_paths"] += 1
                        stats["y_equals_first_old"] += y == old
                        stats["y_equals_first_old_occupied"] += y == old and old in mid
                        stats["y_equals_first_old_free"] += y == old and old not in mid
                        stats["free_then_occupied"] += x not in start and y in mid and y != other_old
                        stats["occupied_then_free"] += x in start and x != old and y not in mid
                        stats["second_exchanges_with_first"] += y == mid[first]
                        stats["identity_steps"] += (x == old) + (y == other_old)
            assert len(images) <= len(cond)
            stats["conditioned_orders"] += 1
    # A nonneighbor on forced rows can have probability one.
    forced = [f for f in permutations(range(4)) if f[2:] == (2, 3)]
    assert forced and not [f for f in forced if f[2:] != (2, 3)]
    stats["zero_denominator_families"] = 1
    stats["inverse_collisions"] = 0
    for field in ("y_equals_first_old_occupied", "y_equals_first_old_free",
                  "free_then_occupied", "occupied_then_free",
                  "second_exchanges_with_first", "identity_steps", "saturated_starts"):
        assert stats[field] > 0
    assert stats["decoded_paths"] >= 5000
    return dict(stats)


def cluster_induction():
    # Finite probability models with overlapping events. Compute the actual worst
    # nonneighbor conditioning, then check all the ratios in the induction.
    checked = strict = 0
    universe = (1 << 24) - 1
    masks = [0b11, 0b110, 0b11000, 0b110000]
    for graph in range(1 << 6):
        closed = [1 << i for i in range(4)]
        for bit, (i, j) in enumerate(combinations(range(4), 2)):
            if graph >> bit & 1:
                closed[i] |= 1 << j
                closed[j] |= 1 << i
        independent = [all((s & closed[i]) == (1 << i) for i in bits(s)) for s in range(16)]
        z, avoided = [], []
        for s in range(16):
            z.append(sum(Fraction(1, 3) ** pop(j) for j in submasks(s) if independent[j]))
            left = universe
            for i in bits(s):
                left &= ~masks[i]
            avoided.append(left)
        for i in range(4):
            p = max(Fraction(pop(avoided[t] & masks[i]), pop(avoided[t]))
                    for t in submasks(15 ^ closed[i]))
            assert p * z[closed[i]] <= Fraction(1, 3)
            strict += p > Fraction(pop(masks[i]), 24)
        for s in range(1, 16):
            for i in bits(s):
                u = s ^ (1 << i)
                assert Fraction(pop(avoided[s]), pop(avoided[u])) >= z[15 ^ s] / z[15 ^ u]
                checked += 1
    assert strict
    return dict(event_graphs=64, induction_ratios=checked, inflated_conditionals=strict)


def plain_blocks():
    stats = Counter()
    for k in (2, 3, 4):
        edges = [(0, 1), (1, k), (0, k + 1), (k, k + 1)]
        degree = max(Counter(u for edge in edges for u in edge).values())
        atoms = []
        for i, (u, v) in enumerate(edges):
            for a in range(k):
                b = (a + 1 + (i == 1)) % k
                if i == 2 and a == 0:
                    continue
                if u // k != v // k or a != b:
                    atoms.append((u, v, a, b))
        states = [f + g for f in permutations(range(k)) for g in permutations(range(k))]
        resources = [{("r", u), ("r", v), ("s", u // k, a), ("s", v // k, b)}
                     for u, v, a, b in atoms]
        masks = [sum(1 << i for i, f in enumerate(states) if (f[u], f[v]) == (a, b))
                 for u, v, a, b in atoms]
        all_states = (1 << len(states)) - 1
        masses = Counter()
        for i, (u, v, a, b) in enumerate(atoms):
            den = k * (k - 1) if u // k == v // k else k * k
            assert pop(masks[i]) * den == len(states)
            for item in resources[i]:
                masses[item] += Fraction(1, den)
            others = [j for j in range(len(atoms)) if resources[i].isdisjoint(resources[j])]
            avoided = [all_states]
            for j in others:
                avoided += [w & ~masks[j] for w in avoided]
            for w in avoided:
                if w:
                    assert pop(w & masks[i]) * den <= pop(w)
                    stats["exact_conditionings"] += 1
            stats["internal_atoms" if u // k == v // k else "cross_block_atoms"] += 1
        assert max(masses.values()) <= Fraction(degree, k - 1)
    return dict(stats)


def affine_graph(q):
    adj = [set() for _ in range(2 * q * q)]
    for slope, intercept, x in product(range(q), repeat=3):
        line = q * q + q * slope + intercept
        point = q * x + (slope * x + intercept) % q
        adj[line].add(point)
        adj[point].add(line)
    assert all(len(row) == q for row in adj)
    assert all(len(row & other) <= 1 for row, other in combinations(adj, 2))
    return adj


def certify_exterior(adj, selected, j):
    """Construct the singleton edge matchings and independently test the Hall defect."""
    X = set(selected)
    k = len(X)
    exterior = sorted(set(range(len(adj))) - X)
    colors = {v: i % k for i, v in enumerate(exterior)}
    counts = [sum(c == i for c in colors.values()) for i in range(k)]
    assert max(counts) - min(counts) <= 1
    pairs = {}
    available = {}
    obstructed = []
    for u in selected:
        neighbors = sorted(adj[u] - X)
        if len(neighbors) >= j:
            obstructed.append(u)
            for c, v in enumerate(neighbors[:j]):
                pairs[u, v] = (c, colors[v])
        available[u] = set(range(k)) - {pairs[u, v][0] for v in neighbors if (u, v) in pairs}
    assert all(u in X and v in exterior and v in adj[u] and colors[v] == y
               for (u, v), (x, y) in pairs.items())
    assert len(obstructed) > k - j
    assert len(set().union(*(available[u] for u in obstructed))) <= k - j
    matched = {}
    def augment(u, seen):
        for c in sorted(available[u] - seen):
            if c in seen:
                continue
            seen.add(c)
            if c not in matched or augment(matched[c], seen):
                matched[c] = u
                return True
        return False
    assert sum(augment(u, set()) for u in selected) < k


def peeling():
    stats = Counter()
    rng = random.Random(18178)
    for q in (2, 3, 5, 7, 11):
        adj = affine_graph(q)
        stats["prime_incidence_graphs"] += 1
        for b in sorted({q // 2, ceildiv(q, 3)}):
            limit = b * (q - b + 1) - b * (b - 1) // 2
            assert 2 * (limit - 1) <= len(adj)
            for k in range(b, limit):
                if q <= 3:
                    sets = combinations(range(len(adj)), k)
                else:
                    sets = [list(range(k)), list(range(len(adj) - k, len(adj)))]
                    sets += [rng.sample(range(len(adj)), k) for _ in range(4)]
                for subset in sets:
                    certify_exterior(adj, subset, b)
                    stats["affine_exterior_covers"] += 1
        if q == 3:  # Girth at least six here. Exhaust all X up to binom(3,2)+1.
            for k in range(1, 5):
                for subset in combinations(range(len(adj)), k):
                    X = set(subset)
                    e = sorted(len(adj[u] - X) for u in X)
                    j = next(i for i in range(1, k + 1) if e[i - 1] >= i)
                    certify_exterior(adj, subset, j)
                    stats["exhaustive_high_girth_exteriors"] += 1
    # The involutions on the truncated word ball from the general construction.
    for degree in range(2, 5):
        g = degree * (degree - 1) // 2 + 1
        words, level = [()], [()]
        for _ in range(g):
            level = [(c,) + w for w in level for c in range(degree) if not w or w[0] != c]
            words.extend(level)
        index = {w: i for i, w in enumerate(words)}
        gen = []
        for c in range(degree):
            perm = list(range(len(words)))
            for i, w in enumerate(words):
                if len(w) < g and (not w or w[0] != c):
                    j = index[(c,) + w]
                    perm[i], perm[j] = j, i
            assert all(perm[perm[i]] == i for i in range(len(words)))
            gen.append(perm)
        for w in words[1:]:
            pos = 0
            for c in reversed(w):
                pos = gen[c][pos]
            assert pos != 0 and pos == index[w]
            stats["nontrivial_reduced_products"] += 1
    for degree in range(2, 501):
        def cutoff(b):
            return b * (degree - b + 1) - b * (b - 1) // 2
        b = ceildiv(degree, 3)
        assert cutoff(b) == max(cutoff(i) for i in range(1, degree + 1))
        assert 8 * cutoff(degree // 2) == (degree * degree + 6 * degree
                                           if degree % 2 == 0 else degree * degree + 8 * degree - 9)
    return dict(stats)


def involutions():
    stats = Counter()
    for n in range(1, 7):
        edges = list(combinations(range(n), 2))
        palette = []
        for perm in permutations(range(n)):
            if all(perm[perm[i]] == i for i in range(n)):
                pairs = [(i, perm[i]) for i in range(n) if i < perm[i]]
                palette.append((perm, pairs, [i for i in range(n) if perm[i] == i]))
        for mask in range(1 << len(edges)):
            stats["labeled_graphs"] += 1
            graph_edges = [edges[j] for j in bits(mask)]
            degree = [0] * n
            adj = [set() for _ in range(n)]
            for u, v in graph_edges:
                degree[u] += 1
                degree[v] += 1
                adj[u].add(v)
                adj[v].add(u)
            if 2 * max(degree) >= n:
                continue
            stats["graphs_in_degree_range"] += 1
            def pair(rows):
                if len(rows) < 2:
                    return []
                u = rows[0]
                for j, v in enumerate(rows[1:], 1):
                    if v not in adj[u]:
                        tail = pair(rows[1:j] + rows[j + 1:])
                        if tail is not None:
                            return [(u, v)] + tail
                return pair(rows[1:]) if len(rows) % 2 else None
            matching = pair(list(range(n)))
            assert matching is not None and len(matching) == n // 2
            for perm, pairs, fixed in palette:
                coloring = {}
                for (a, b), (u, v) in zip(pairs, matching):
                    coloring[u], coloring[v] = a, b
                for u, a in zip(sorted(set(range(n)) - coloring.keys()), fixed):
                    coloring[u] = a
                assert len(set(coloring.values())) == n
                assert all(perm[coloring[u]] != coloring[v] for u, v in graph_edges)
                stats["graph_involution_pairs"] += 1
    return dict(stats)


def counterexamples():
    stats, skew = Counter(), {}
    for k in range(2, 8):
        common = set(range(k - 1))
        lists = [common | {k - 1}] + [common | {k}] * (k - 1)
        num = den = 0
        for f in permutations(range(k + 1), k):
            if all(a in row for a, row in zip(f, lists)):
                den += 1
                num += f[0] == k - 1
        assert Fraction(num, den) == Fraction(k, 2 * k - 1)
        skew[str(k)] = [num, den]
    for first, second in product(combinations(range(3), 2), repeat=2):
        states = [(a, b) for a, b in product(first, second) if a != b]
        for i in (0, 1):
            for a, b in product((first, second)[i], (first, second)[1 - i]):
                if a == b:
                    continue
                kept = [f for f in states if f[1 - i] != b]
                if not kept:
                    continue
                base = Fraction(sum(f[i] == a for f in states), len(states))
                after = Fraction(sum(f[i] == a for f in kept), len(kept))
                joint = Fraction(sum(f[i] == a and f[1 - i] == b for f in states), len(states))
                other_prob = Fraction(sum(f[1 - i] == b for f in states), len(states))
                stats["positively_correlated_disjoint_cells"] += joint > base * other_prob
                stats["restricted_board_conditionings"] += 1
                stats["increased_cell_probabilities"] += after > base
                if (first, second, i, a, b) == ((0, 1), (0, 2), 0, 1, 2):
                    assert (base, after) == (Fraction(2, 3), 1)
    # All labeled graphs on three vertices, nonempty target classes, all 3-name
    # assignments, and all partial matchings on their edges. If the target
    # class meets a neighbor there is no counterexample for that target.
    names = range(3)
    matchings = [dict(zip(left, right)) for length in range(4)
                 for left in combinations(names, length) for right in permutations(names, length)]
    edges = list(combinations(range(3), 2))
    for mask in range(8):
        es = [edges[j] for j in bits(mask)]
        for colors in product(names, repeat=3):
            candidates = [(u, c) for u in names for c in names
                          if c in colors and c != colors[u]
                          and any(u in edge for edge in es)
                          and all(colors[v if w == u else w] != c
                                  for w, v in es if u in (w, v))]
            if not candidates:
                continue
            valid = [[p for p in matchings if p.get(colors[u]) != colors[v]] for u, v in es]
            for choice in product(*valid):
                for u, c in candidates:
                    blocked = any(p.get(c if x == u else colors[x]) ==
                                  (c if y == u else colors[y])
                                  for (x, y), p in zip(es, choice) if u in (x, y))
                    stats["cross_color_cut_tests"] += 1
                    stats["blocked_targets_without_cut_edge"] += blocked
    assert all(stats[key] for key in ("increased_cell_probabilities", "blocked_targets_without_cut_edge",
                                      "positively_correlated_disjoint_cells"))
    # Deleting two equal-colored dummy rows can destroy strong equity.
    counts = Counter((0, 0, 1, 1, 2, 2)[:4])
    assert max(counts.values()) == 2 and sum(v == 2 for v in counts.values()) > 1
    for k in range(1, 5):
        choices = list(combinations(range(k + 1), k))
        for n in range(1, 6):
            for lists in product(choices, repeat=n):
                counts = Counter()
                for start in range(0, n, k):
                    used = set()
                    for row in lists[start:start + k]:
                        a = min(set(row) - used)
                        used.add(a)
                        counts[a] += 1
                m = ceildiv(n, k)
                assert max(counts.values()) <= m and sum(v == m for v in counts.values()) <= (n - 1) % k + 1
                stats["edgeless_list_boards"] += 1
    return dict(stats, private_slot_counts=skew)


def small_boundaries():
    stats = Counter()
    # Exhaust all two choices for the third row, all endpoint triples from four
    # names, and all partial matchings between the two triples.
    colors = range(4)
    for left, right in product(combinations(colors, 3), repeat=2):
        for j in range(4):
            for domain, image in product(combinations(left, j), permutations(right, j)):
                matching = dict(zip(domain, image))
                bad = {t for t in colors if not any(a != t and b != t and a != b
                       and matching.get(a) != b for a in left for b in right)}
                assert len(bad) <= 1
                for w in combinations(colors, 2):
                    assert not bad.issuperset(w)
                    stats["degree_one_terminal_triples"] += 1
    assert integral_transversal({}, set(), 1, 1) == {}
    stats["empty_graph"] = 1
    for k in (2, 3, 4):
        for n in range(1, 2 * k + 1):
            m = ceildiv(n, k)
            N = m * k
            rows = [tuple((a + (v % 3)) % (k + 2) for a in range(k)) for v in range(N)]
            edges = [(i, i + 1, {rows[i][j]: rows[i + 1][(j + 1) % k]
                                  for j in range(k) if (i + j) % 3}) for i in range(n - 1)]
            examples = 0
            for f in product(*rows):
                if max(Counter(f).values()) > m or any(p.get(f[u]) == f[v] for u, v, p in edges):
                    continue
                restricted = f[:n]
                assert max(Counter(restricted).values()) <= ceildiv(n, k)
                if n <= k:
                    assert len(set(restricted)) == n
                    stats["injective_restrictions"] += 1
                stats["bounded_restrictions"] += 1
                examples += 1
            assert examples
    return dict(stats)


def compute():
    return dict(arithmetic=arithmetic(), slot_matroid=matroids(), preparation=preparation(),
                switches=switches(), conditional_cluster_expansion=cluster_induction(),
                plain_blocks=plain_blocks(), peeling=peeling(), involutions=involutions(),
                counterexamples=counterexamples(), small_boundaries=small_boundaries())


def main():
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, default=Path(__file__).resolve().parents[1] /
                        "verification_summary.json", help="destination for the checked JSON")
    parser.add_argument("--worker", action="store_true", help=argparse.SUPPRESS)
    args = parser.parse_args()
    os.environ["OMP_NUM_THREADS"] = "1"
    if args.worker:
        print(json.dumps(compute(), sort_keys=True, indent=2))
        return
    runs = []
    for seed in ("1", "42"):
        env = dict(os.environ, PYTHONHASHSEED=seed)
        runs.append(subprocess.check_output([sys.executable, str(Path(__file__).resolve()),
                                             "--worker"], env=env))
    if runs[0] != runs[1]:
        raise RuntimeError("The two hash seeds produced different JSON.")
    # Replace only a complete, checked file. Concurrent runs produce identical bytes.
    with tempfile.NamedTemporaryFile(dir=str(args.output.parent), delete=False) as tmp:
        tmp.write(runs[0])
        staged = Path(tmp.name)
    try:
        staged.chmod(0o644)
        os.replace(str(staged), str(args.output))
    finally:
        if staged.exists():
            staged.unlink()
    print("Verified both hash seeds (1, 42). Wrote " + args.output.name)


if __name__ == "__main__":
    main()
