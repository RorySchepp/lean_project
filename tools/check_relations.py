#!/usr/bin/env python3
"""Numerically sanity-check the relations of Figure 1 (Bian-Selinger, arXiv:2105.14047).

This is NOT a proof; it only guards against transcription errors when the
relations are copied into lean/UnDi/Statement/Relations.lean. For every
relation family and every admissible choice of indices in dimension n, it
multiplies out both sides as complex matrices and compares them.

Conventions follow the paper and the Lean statement:
  * i_[j]    = one-level matrix with i at (j, j)
  * X_[j,k]  = two-level matrix of type [[0,1],[1,0]] at rows/cols j < k
  * K_[j,k]  = two-level matrix of type 1/(1+i) [[1,1],[1,-1]]
  * a word w1 w2 ... wm denotes the matrix product w1 * w2 * ... * wm.

Usage: python3 tools/check_relations.py [n]   (default n = 5)
"""
import itertools
import sys

import numpy as np

I = 1j


def one_level(n, z, j):
    m = np.eye(n, dtype=complex)
    m[j, j] = z
    return m


def two_level(n, u, j, k):
    assert j < k
    m = np.eye(n, dtype=complex)
    m[j, j], m[j, k], m[k, j], m[k, k] = u[0][0], u[0][1], u[1][0], u[1][1]
    return m


XU = [[0, 1], [1, 0]]
KU = [[1 / (1 + I), 1 / (1 + I)], [1 / (1 + I), -1 / (1 + I)]]


def check(n):
    E = np.eye(n, dtype=complex)
    i_ = lambda j: one_level(n, I, j)
    X = lambda j, k: two_level(n, XU, j, k)
    K = lambda j, k: two_level(n, KU, j, k)
    mp = np.linalg.matrix_power

    def prod(*ms):
        r = E
        for m in ms:
            r = r @ m
        return r

    R = range(n)
    dist = lambda *xs: len(set(xs)) == len(xs)
    families = {
        1: [(mp(i_(j), 4), E) for j in R],
        2: [(mp(X(j, k), 2), E) for j in R for k in R if j < k],
        3: [(mp(K(j, k), 8), E) for j in R for k in R if j < k],
        4: [(i_(j) @ i_(k), i_(k) @ i_(j)) for j in R for k in R if j != k],
        5: [(i_(j) @ X(k, l), X(k, l) @ i_(j)) for j, k, l in itertools.product(R, R, R)
            if k < l and dist(j, k, l)],
        6: [(i_(j) @ K(k, l), K(k, l) @ i_(j)) for j, k, l in itertools.product(R, R, R)
            if k < l and dist(j, k, l)],
        7: [(X(j, k) @ X(l, m), X(l, m) @ X(j, k)) for j, k, l, m in itertools.product(R, R, R, R)
            if j < k and l < m and dist(j, k, l, m)],
        8: [(X(j, k) @ K(l, m), K(l, m) @ X(j, k)) for j, k, l, m in itertools.product(R, R, R, R)
            if j < k and l < m and dist(j, k, l, m)],
        9: [(K(j, k) @ K(l, m), K(l, m) @ K(j, k)) for j, k, l, m in itertools.product(R, R, R, R)
            if j < k and l < m and dist(j, k, l, m)],
        10: [(i_(k) @ X(j, k), X(j, k) @ i_(j)) for j in R for k in R if j < k],
        11: [(X(k, l) @ X(j, k), X(j, k) @ X(j, l)) for j, k, l in itertools.product(R, R, R)
             if j < k < l],
        12: [(X(j, l) @ X(k, l), X(k, l) @ X(j, k)) for j, k, l in itertools.product(R, R, R)
             if j < k < l],
        13: [(K(k, l) @ X(j, k), X(j, k) @ K(j, l)) for j, k, l in itertools.product(R, R, R)
             if j < k < l],
        14: [(K(j, l) @ X(k, l), X(k, l) @ K(j, k)) for j, k, l in itertools.product(R, R, R)
             if j < k < l],
        15: [(K(j, k) @ mp(i_(k), 2), X(j, k) @ K(j, k)) for j in R for k in R if j < k],
        16: [(K(j, k) @ mp(i_(k), 3), prod(i_(k), K(j, k), i_(k), K(j, k)))
             for j in R for k in R if j < k],
        17: [(prod(K(j, k), i_(j), i_(k)), prod(i_(j), i_(k), K(j, k)))
             for j in R for k in R if j < k],
        18: [(prod(K(j, k), K(j, k), i_(j), i_(k)), E) for j in R for k in R if j < k],
        19: [(prod(K(j, k), K(l, m), K(j, l), K(k, m)), prod(K(j, l), K(k, m), K(j, k), K(l, m)))
             for j, k, l, m in itertools.product(R, R, R, R)
             if j < k and l < m and j < l and k < m and dist(j, k, l, m)],
    }
    ok = True
    for num, insts in families.items():
        bad = sum(1 for a, b in insts if not np.allclose(a, b))
        status = "ok" if bad == 0 else f"FAILED ({bad} instances)"
        print(f"relation ({num:2d}): {len(insts):4d} instances, {status}")
        ok &= bad == 0 and (len(insts) > 0 or n < 4)
    return ok


if __name__ == "__main__":
    n = int(sys.argv[1]) if len(sys.argv) > 1 else 5
    sys.exit(0 if check(n) else 1)
