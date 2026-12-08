"""Compute the worked examples shown on the site.

The construction follows the Lean development:
  * grid TT n l: integer vectors with n coordinates in [0, l] summing to l;
  * order <_i: compare the i-th coordinate, break ties lexicographically
    on the whole vector (Lean: toLex (x i, x));
  * dominance: sigma is dominant for C if for every y there is i in C
    with y <=_i x for all x in sigma;
  * coloring: the least i with x_i <= f(x)_i.
"""
from itertools import combinations
from fractions import Fraction as F
import json, sys

def grid(n, l):
    pts = []
    def rec(prefix, left, k):
        if k == n - 1:
            pts.append(tuple(prefix + [left])); return
        for a in range(left + 1):
            rec(prefix + [a], left - a, k + 1)
    rec([], l, 0)
    return sorted(pts)

def key(i):
    return lambda x: (x[i], x)

def leq(i, y, x):            # y <=_i x
    return (y[i], y) <= (x[i], x)

def dominant(T, sigma, C):
    if not C: return False
    return all(any(all(leq(i, y, x) for x in sigma) for i in C) for y in T)

def rooms_and_doors(T, n):
    I = range(n)
    rooms, doors = [], []
    for k in range(0, n + 1):
        for sigma in combinations(T, k):
            for m in (k, k + 1):
                if m == 0 or m > n: continue
                for C in combinations(I, m):
                    if dominant(T, sigma, C):
                        (rooms if m == k else doors).append((frozenset(sigma), frozenset(C)))
    return rooms, doors

def doors_of(room, n):
    sigma, C = room
    out = [(sigma - {x}, C) for x in sigma]
    out += [(sigma, C | {j}) for j in range(n) if j not in C]
    return out

def fmt_pt(x): return "(" + ",".join(map(str, x)) + ")"
def fmt(cell):
    s, C = cell
    return "{" + ", ".join(fmt_pt(x) for x in sorted(s)) + "}", "{" + ",".join(str(i + 1) for i in sorted(C)) + "}"

if __name__ == "__main__":
    n, l = int(sys.argv[1]), int(sys.argv[2])
    T = grid(n, l)
    rooms, doors = rooms_and_doors(T, n)
    print(len(T), "points;", len(rooms), "rooms;", len(doors), "doors")
    for r in sorted(rooms, key=lambda r: (len(r[0]), sorted(r[1]), sorted(r[0]))):
        print("room", *fmt(r))


# ---------------------------------------------------------------------
# Colorings, the walk through the building, and the figures.

A = [[F(1, 10), F(6, 10), F(5, 10)],
     [F(6, 10), F(1, 10), F(2, 10)],
     [F(3, 10), F(3, 10), F(3, 10)]]        # columns sum to 1

def f(p):                                   # p: point of the simplex
    return tuple(sum(A[r][k] * p[k] for k in range(3)) for r in range(3))

def color(x, l):                            # least i with x_i <= f(x)_i
    p = tuple(F(a, l) for a in x)
    y = f(p)
    return min(i for i in range(3) if p[i] <= y[i])

def colorful(cell, c):
    s, C = cell
    return {c[x] for x in s} == set(C)

def typed_nc(cell, c, i):
    s, C = cell
    return set(C) - {c[x] for x in s} == {i}

def walk(T, n, c, i, rooms):
    roomset = set(rooms)
    door = (frozenset(), frozenset({i}))
    path, seen = [door], {door}
    while True:
        # rooms having `door` as a door
        nxt = [r for r in roomset if door in doors_of(r, n) and r not in seen]
        assert len(nxt) == 1, nxt
        room = nxt[0]; path.append(room); seen.add(room)
        if colorful(room, c):
            return path
        ds = [d for d in doors_of(room, n) if typed_nc(d, c, i) and d not in seen]
        assert len(ds) == 1, ds
        door = ds[0]; path.append(door); seen.add(door)


# ---------------------------------------------------------------------
# Path following without listing all rooms: the rooms through a door are
# computed as in the proof of the internal-door lemma.

def rooms_through(T, door):
    tau, D = door
    if not tau:                                  # outside door (empty, {i})
        (i,) = tuple(D)
        return [(frozenset({max(T, key=key(i))}), D)]
    mins = {k: min(tau, key=key(k)) for k in D}
    a, b = [k for k in D if sum(mins[j] == mins[k] for j in D) == 2]
    out = []
    for i in (a, b):
        M = [y for y in T if all((mins[k][k], mins[k]) < (y[k], y) for k in D if k != i)]
        if not M:
            out.append((tau, D - {i}))
        else:
            out.append((tau | {max(M, key=key(i))}, D))
    return out

def fast_walk(T, n, c, i):
    door = (frozenset(), frozenset({i}))
    room = rooms_through(T, door)[0]
    path = [door, room]
    while not colorful(room, c):
        ds = [d for d in doors_of(room, n) if typed_nc(d, c, i) and d != door]
        door = ds[0]
        room = [r for r in rooms_through(T, door) if r != room][0]
        path += [door, room]
    return path
