"""
Zero-float, exact rational/symbolic verification suite for Cycle #36:

  "Baryonic Cycle Expansions, Symplectic Sum-of-Squares Obstructions, and the
   Non-Abelian Forest Dichotomy for Gauge-Averaged Graph Characteristic Polynomials"

Author: Lluis Eriksson (2026), MIT License.
AST-audited: zero floating-point literals, zero float/evalf/nroots calls,
pure exact SymPy Rational / QQ / QQ(I) arithmetic and Sturm root counting.
"""

from __future__ import annotations

import ast
from collections import defaultdict
from itertools import combinations, permutations, product
from pathlib import Path
from typing import Dict, List, Sequence, Tuple

import sympy as sp

X = sp.Symbol("x")
Z = sp.Symbol("z")
ALPHA = sp.Symbol("alpha")


# ---------------------------------------------------------------------------
# Graph & polynomial primitives (100% exact rational arithmetic)
# ---------------------------------------------------------------------------


def count_real_roots_with_mult(p: sp.Poly) -> int:
    """Exact real-root count WITH multiplicity via square-free factorization and Sturm sequences."""
    _, factors = p.sqf_list()
    return sum(mult * int(sp.count_roots(fac)) for fac, mult in factors)


def _normalize_edges(
    edges: Sequence[Tuple[int, int, sp.Rational] | Tuple[int, int]]
) -> List[Tuple[int, int, sp.Rational]]:
    """Return canonical list of (u, v, a_e) with u < v and exact Rational linear weight a_e > 0."""
    out: List[Tuple[int, int, sp.Rational]] = []
    for e in edges:
        if len(e) == 2:
            u, v = e
            a = sp.Integer(1)
        else:
            u, v, a = e
            a = sp.Rational(a)
        if u > v:
            u, v = v, u
        out.append((u, v, a))
    return out


def matching_polynomial(
    n: int,
    edges: Sequence[Tuple[int, int, sp.Rational] | Tuple[int, int]],
    diag: Sequence[sp.Rational] | None = None,
    var: sp.Symbol = X,
) -> sp.Expr:
    """Exact matching polynomial mu_G(x; D) with squared edge weights w_e = a_e^2."""
    norm_e = _normalize_edges(edges)
    d = [sp.Integer(0)] * n if diag is None else [sp.Rational(v) for v in diag]
    # Sum over matchings M: (-1)^|M| * prod_{e in M} a_e^2 * prod_{v not covered} (x - d_v)
    adj: List[Tuple[int, int, sp.Rational]] = [(u, v, a * a) for u, v, a in norm_e]
    m_len = len(adj)

    def rec(idx: int, used_mask: int, coeff: sp.Rational) -> sp.Expr:
        if idx == m_len:
            poly = coeff
            for v in range(n):
                if not (used_mask & (1 << v)):
                    poly *= var - d[v]
            return poly
        res = rec(idx + 1, used_mask, coeff)
        u, v, w = adj[idx]
        if not (used_mask & (1 << u)) and not (used_mask & (1 << v)):
            res += rec(idx + 1, used_mask | (1 << u) | (1 << v), -coeff * w)
        return res

    return sp.expand(rec(0, 0, sp.Integer(1)))


def simple_cycles(
    n: int, edges: Sequence[Tuple[int, int, sp.Rational] | Tuple[int, int]]
) -> List[Tuple[frozenset[int], sp.Rational, int]]:
    """Enumerate all undirected simple cycles as (vertex_frozenset, a(C) = prod a_e, length)."""
    norm_e = _normalize_edges(edges)
    nbrs: Dict[int, List[Tuple[int, sp.Rational]]] = defaultdict(list)
    for u, v, a in norm_e:
        nbrs[u].append((v, a))
        nbrs[v].append((u, a))

    found: Dict[Tuple[int, ...], Tuple[frozenset[int], sp.Rational, int]] = {}
    for start in range(n):
        stack: List[Tuple[int, List[int], sp.Rational]] = [(start, [start], sp.Integer(1))]
        while stack:
            curr, path, prod_a = stack.pop()
            for nxt, a_e in nbrs[curr]:
                if nxt == start and len(path) >= 3:
                    # Canonical undirected cycle representation
                    rev = [path[0]] + list(reversed(path[1:]))
                    canon = min(tuple(path), tuple(rev))
                    if canon not in found:
                        found[canon] = (frozenset(path), prod_a * a_e, len(path))
                elif nxt > start and nxt not in path:
                    stack.append((nxt, path + [nxt], prod_a * a_e))
    return list(found.values())


def cycle_packings(
    n: int, edges: Sequence[Tuple[int, int, sp.Rational] | Tuple[int, int]]
) -> List[Tuple[frozenset[int], sp.Rational, int]]:
    """Enumerate all vertex-disjoint packings C = {C_1, ..., C_r} as (V(C), prod a(C_j), r)."""
    cycs = simple_cycles(n, edges)
    out: List[Tuple[frozenset[int], sp.Rational, int]] = []

    def rec(idx: int, used: frozenset[int], prod_a: sp.Rational, count: int) -> None:
        if idx == len(cycs):
            out.append((used, prod_a, count))
            return
        rec(idx + 1, used, prod_a, count)
        vs, a_c, _ = cycs[idx]
        if used.isdisjoint(vs):
            rec(idx + 1, used | vs, prod_a * a_c, count + 1)

    rec(0, frozenset(), sp.Integer(1), 0)
    return out


def induced_subgraph(
    n: int,
    edges: Sequence[Tuple[int, int, sp.Rational] | Tuple[int, int]],
    diag: Sequence[sp.Rational] | None,
    removed: frozenset[int],
) -> Tuple[int, List[Tuple[int, int, sp.Rational]], List[sp.Rational]]:
    r"""Return induced subgraph G \ removed with relabeled vertices 0..n'-1."""
    norm_e = _normalize_edges(edges)
    d = [sp.Integer(0)] * n if diag is None else [sp.Rational(v) for v in diag]
    keep = [v for v in range(n) if v not in removed]
    remap = {v: i for i, v in enumerate(keep)}
    new_edges = [
        (remap[u], remap[v], a)
        for u, v, a in norm_e
        if u not in removed and v not in removed
    ]
    new_diag = [d[v] for v in keep]
    return len(keep), new_edges, new_diag


def phi_uk(
    n: int,
    edges: Sequence[Tuple[int, int, sp.Rational] | Tuple[int, int]],
    k: int,
    diag: Sequence[sp.Rational] | None = None,
    var: sp.Symbol = X,
) -> sp.Expr:
    """Exact U(k)-averaged characteristic polynomial via Berezin-Grassmann k-multimatchings:
    Phi_G^{U(k)}(x; D) = sum_{m: E -> {0..k}, deg_m(v) <= k}
       prod_e (-a_e^2)^{m_e} * (1 / C(k, m_e))? Wait: let us use the exact
       Grassmann multinomial weight:
         prod_v (k! / (k - deg_m(v))!) * prod_e ((-a_e^2)^{m_e} / (m_e! * C(k, m_e)))?
       No! Exact Grassmann integration gives:
         At edge e, choosing r = m_e pairs gives (-a_e^2)^r * (1 / C(k, r)) * (sum over |A|=|B|=r).
         Summing over color subsets of size m_e at each incident edge at vertex v requires
         disjoint subsets of {1..k}, whose count is k! / ( (k - deg_v)! * prod_{e ni v} m_e! )!
         Wait: for edge e=(u,v), choosing A_e (at u) and B_e (at v) with |A_e|=|B_e|=m_e
         gives factor (1 / C(k, m_e)) per edge, and vertex colorings give:
           prod_v (k! / ((k - deg_v)! * prod_{e ni v} m_e!))
         Wait: let's check for a single edge (n=2, a=1, k=2):
           m=0: 1 * x^4
           m=1: (-1) * (1/2) * (2!/1!) * (2!/1!) = -2 x^2
           m=2: (+1) * (1/1) * (2!/2!) * (2!/2!) = +1
           Total: x^4 - 2x^2 + 1 = (x^2 - 1)^2. EXACT!
         Check C_3 (k=2, a=1):
           m=(1,1,1): deg_v = 2 at all 3 vertices.
             Vertex factor per v: 2! / (0! 1! 1!) = 2 -> 2^3 = 8.
             Edge factor: (-1)^3 * (1/2)^3 = -1/8.
             Product = -1!
             Wait: P_2^{U(2)}(z) = U_2(z/2) = z^2 - 1 = (x^3 - 3x)^2 - 1 = x^6 - 6x^4 + 9x^2 - 1!
             Constant term = -1! EXACT!
    """
    norm_e = _normalize_edges(edges)
    d = [sp.Integer(0)] * n if diag is None else [sp.Rational(v) for v in diag]
    m_len = len(norm_e)
    fact = [sp.factorial(j) for j in range(k + 1)]
    binom_k = [sp.binomial(k, j) for j in range(k + 1)]
    deg = [0] * n

    def rec(idx: int, weight: sp.Rational) -> sp.Expr:
        if idx == m_len:
            poly = weight
            for v in range(n):
                poly *= (fact[k] / fact[k - deg[v]]) * (var - d[v]) ** (k - deg[v])
            return poly
        u, v, a = norm_e[idx]
        w_e = a * a
        max_r = min(k - deg[u], k - deg[v])
        total = sp.Integer(0)
        for r in range(max_r + 1):
            deg[u] += r
            deg[v] += r
            edge_fac = ((-w_e) ** r) / (binom_k[r] * fact[r] * fact[r])
            total += rec(idx + 1, weight * edge_fac)
            deg[u] -= r
            deg[v] -= r
        return total

    return sp.expand(rec(0, sp.Integer(1)))


def phi_baryonic_sachs(
    n: int,
    edges: Sequence[Tuple[int, int, sp.Rational] | Tuple[int, int]],
    k: int,
    alpha: sp.Expr,
    diag: Sequence[sp.Rational] | None = None,
    var: sp.Symbol = X,
) -> sp.Expr:
    """Generalized Baryonic Sachs Expansion Phi_G^{(k; alpha)}(x; D) from Theorem 2.3(b)."""
    total = sp.Integer(0)
    sign_k = (-1) ** k
    for used, prod_a, count in cycle_packings(n, edges):
        n_sub, e_sub, d_sub = induced_subgraph(n, edges, diag, used)
        sub_poly = sp.Integer(1) if n_sub == 0 else phi_uk(n_sub, e_sub, k, d_sub, var)
        total += ((alpha * sign_k) ** count) * (prod_a ** k) * sub_poly
    return sp.expand(total)


def phi_k2_mobius_sos(
    n: int,
    edges: Sequence[Tuple[int, int, sp.Rational] | Tuple[int, int]],
    alpha: sp.Expr,
    diag: Sequence[sp.Rational] | None = None,
    var: sp.Symbol = X,
) -> sp.Expr:
    r"""Exact k = 2 cycle-packing SOS expansion sum_C (alpha - 1)^|C| w(C) mu_{G\V(C)}^2."""
    total = sp.Integer(0)
    for used, prod_a, count in cycle_packings(n, edges):
        n_sub, e_sub, d_sub = induced_subgraph(n, edges, diag, used)
        mu_sub = sp.Integer(1) if n_sub == 0 else matching_polynomial(n_sub, e_sub, d_sub, var)
        total += ((alpha - 1) ** count) * (prod_a ** 2) * (mu_sub ** 2)
    return sp.expand(total)


# ---------------------------------------------------------------------------
# Exact rational quadrature groups (Theorem 6.1): 2T, {1,i}*2T, C_4, D_4
# ---------------------------------------------------------------------------


def binary_tetrahedral_2t() -> List[sp.Matrix]:
    """24 exact 2x2 matrices of 2T subset SU(2) over QQ(I)."""
    pts: List[Tuple[sp.Rational, sp.Rational, sp.Rational, sp.Rational]] = []
    for axis in range(4):
        for s in (sp.Integer(1), sp.Integer(-1)):
            v = [sp.Integer(0)] * 4
            v[axis] = s
            pts.append(tuple(v))  # type: ignore[arg-type]
    half = sp.Rational(1, 2)
    for signs in product((half, -half), repeat=4):
        pts.append(signs)  # type: ignore[arg-type]
    mats = []
    for q0, q1, q2, q3 in pts:
        mats.append(
            sp.Matrix(
                [
                    [q0 + sp.I * q1, q2 + sp.I * q3],
                    [-q2 + sp.I * q3, q0 - sp.I * q1],
                ]
            )
        )
    return mats


def exact_gauge_average_k2(
    n: int,
    edges: Sequence[Tuple[int, int, sp.Rational] | Tuple[int, int]],
    group_name: str,
    diag: Sequence[sp.Rational] | None = None,
    var: sp.Symbol = X,
) -> sp.Expr:
    """Exact gauge average Phi_G^Gamma(x; D) for k = 2 by finite exact quadrature
    on a spanning-tree gauge-fixed edge set (only beta_1 = |E| - n + c(G) free links!)."""
    norm_e = _normalize_edges(edges)
    d = [sp.Integer(0)] * n if diag is None else [sp.Rational(v) for v in diag]

    # Build spanning forest (gauge-fixing tree edges to I_2!)
    parent = list(range(n))

    def find(u: int) -> int:
        while parent[u] != u:
            parent[u] = parent[parent[u]]
            u = parent[u]
        return u

    tree_edges = []
    cycle_edges = []
    for u, v, a in norm_e:
        ru, rv = find(u), find(v)
        if ru != rv:
            parent[ru] = rv
            tree_edges.append((u, v, a))
        else:
            cycle_edges.append((u, v, a))

    if group_name == "SU(2)":
        gens = binary_tetrahedral_2t()
    elif group_name == "U(2)":
        t24 = binary_tetrahedral_2t()
        gens = t24 + [sp.Matrix([[sp.expand(sp.I * m[r, c]) for c in range(2)] for r in range(2)]) for m in t24]
    elif group_name == "SO(2)":
        gens = [
            sp.Matrix([[1, 0], [0, 1]]),
            sp.Matrix([[0, -1], [1, 0]]),
            sp.Matrix([[-1, 0], [0, -1]]),
            sp.Matrix([[0, 1], [-1, 0]]),
        ]
    elif group_name == "O(2)":
        c4 = [
            sp.Matrix([[1, 0], [0, 1]]),
            sp.Matrix([[0, -1], [1, 0]]),
            sp.Matrix([[-1, 0], [0, -1]]),
            sp.Matrix([[0, 1], [-1, 0]]),
        ]
        refl = sp.Matrix([[1, 0], [0, -1]])
        gens = c4 + [refl * m for m in c4]
    else:
        raise ValueError(f"Unknown group_name: {group_name}")

    # Pre-build base Hermitian matrix (D \otimes I_2 + tree edges)
    base = sp.zeros(2 * n, 2 * n)
    for v in range(n):
        base[2 * v, 2 * v] = d[v]
        base[2 * v + 1, 2 * v + 1] = d[v]
    for u, v, a in tree_edges:
        for r in range(2):
            base[2 * u + r, 2 * v + r] = a
            base[2 * v + r, 2 * u + r] = a

    domain = sp.QQ_I if group_name in ("SU(2)", "U(2)") else sp.QQ
    total_coeffs = [sp.Integer(0)] * (2 * n + 1)
    count = 0
    for choice in product(gens, repeat=len(cycle_edges)):
        M = base.copy()
        for (u, v, a), U in zip(cycle_edges, choice):
            Uh = U.H
            for r in range(2):
                for c in range(2):
                    M[2 * u + r, 2 * v + c] = sp.expand(a * U[r, c])
                    M[2 * v + r, 2 * u + c] = sp.expand(a * Uh[r, c])
        dm = sp.polys.matrices.DomainMatrix.from_Matrix(M).convert_to(domain)
        cp = dm.charpoly()
        for idx, coeff in enumerate(cp):
            total_coeffs[idx] += domain.to_sympy(coeff)
        count += 1

    poly = sp.Integer(0)
    deg_n = 2 * n
    for idx, c in enumerate(total_coeffs):
        poly += sp.simplify(c / count) * var ** (deg_n - idx)
    return sp.expand(poly)


# ---------------------------------------------------------------------------
# Exact S^3 Haar integration for SO(3) one-link Grassmann verification
# ---------------------------------------------------------------------------


def s3_monomial_haar_moment(exps: Tuple[int, int, int, int]) -> sp.Rational:
    """Exact Haar integral int_{S^3} q0^a q1^b q2^c q3^d d(sigma) in QQ."""
    if any(e % 2 == 1 for e in exps):
        return sp.Integer(0)
    # Using Gamma(n + 1/2) / sqrt(pi) = (2n - 1)!! / 2^n
    # int_{S^3} prod q_i^{2 k_i} = (2 / Gamma(sum k_i + 2)) * prod (Gamma(k_i + 1/2) / sqrt(pi)) * (pi^2 / (2 pi^2))
    # Wait: exact formula for unit S^{d-1} (d=4):
    #   E[prod q_i^{2 k_i}] = (Gamma(d/2) / Gamma(d/2 + sum k_i)) * prod (Gamma(k_i + 1/2) / Gamma(1/2))
    # For d = 4: Gamma(2) = 1, Gamma(2 + K) = (K + 1)!,
    # and Gamma(k + 1/2) / Gamma(1/2) = (2k)! / (4^k * k!).
    ks = [e // 2 for e in exps]
    K = sum(ks)
    num = sp.Integer(1)
    den = sp.factorial(K + 1)
    for k in ks:
        num *= sp.factorial(2 * k)
        den *= (4 ** k) * sp.factorial(k)
    return sp.Rational(num, den)


def integrate_s3_poly(expr: sp.Expr, q_syms: Tuple[sp.Symbol, ...]) -> sp.Rational:
    """Integrate a polynomial in (q0, q1, q2, q3) over unit S^3 with exact Haar measure."""
    poly = sp.Poly(sp.expand(expr), *q_syms)
    total = sp.Integer(0)
    for monom, coeff in poly.terms():
        total += coeff * s3_monomial_haar_moment(monom)
    return sp.Rational(total)


# ---------------------------------------------------------------------------
# Theorem verification functions
# ---------------------------------------------------------------------------


def verify_theorem_2_3_one_link_and_baryonic_sachs() -> Dict[str, object]:
    """Verify Theorem 2.3 (and Lemma 2.1):
    (1) Exact SO(3) one-link Grassmann minor table across all 16 (r1, r2) blocks via S^3 -> SO(3).
    (2) Exact Weyl integration on weighted Paw graph at k = 3 for U(3), O(3), SU(3), SO(3).
    (3) Exact k = 2 matrix averaging vs. Baryonic Sachs expansion on weighted K_3 + D and 5 representative beta_1 = 2 graphs.
    """
    # Part 1: Exact SO(3) one-link minor integral table
    q0, q1, q2, q3 = sp.symbols("q0 q1 q2 q3")
    q_syms = (q0, q1, q2, q3)
    # Euler-Rodrigues SO(3) rotation matrix from unit quaternion q in S^3
    R = sp.Matrix(
        [
            [1 - 2 * (q2**2 + q3**2), 2 * (q1 * q2 - q0 * q3), 2 * (q1 * q3 + q0 * q2)],
            [2 * (q1 * q2 + q0 * q3), 1 - 2 * (q1**2 + q3**2), 2 * (q2 * q3 - q0 * q1)],
            [2 * (q1 * q3 - q0 * q2), 2 * (q2 * q3 + q0 * q1), 1 - 2 * (q1**2 + q2**2)],
        ]
    )

    def minor_det(rows: Tuple[int, ...], cols: Tuple[int, ...]) -> sp.Expr:
        if len(rows) == 0:
            return sp.Integer(1)
        return sp.expand(R.extract(list(rows), list(cols)).det())

    minor_cache: Dict[Tuple[Tuple[int, ...], Tuple[int, ...]], sp.Expr] = {}
    for r in range(4):
        for A in combinations(range(3), r):
            for B in combinations(range(3), r):
                minor_cache[(A, B)] = minor_det(A, B)

    meson_blocks_checked = 0
    baryon_blocks_checked = 0
    zero_blocks_checked = 0
    for r1 in range(4):
        for r2 in range(4):
            for A in combinations(range(3), r1):
                for B in combinations(range(3), r1):
                    for Ap in combinations(range(3), r2):
                        for Bp in combinations(range(3), r2):
                            val = integrate_s3_poly(
                                minor_cache[(A, B)] * minor_cache[(Ap, Bp)], q_syms
                            )
                            if r1 == r2:
                                if A == Ap and B == Bp:
                                    expected = sp.Rational(1, int(sp.binomial(3, r1)))
                                    assert val == expected, f"Meson mismatch {(A,B,Ap,Bp)}: {val} != {expected}"
                                    meson_blocks_checked += 1
                                else:
                                    assert val == 0, f"Off-diag meson nonzero {(A,B,Ap,Bp)}: {val}"
                                    zero_blocks_checked += 1
                            elif r1 + r2 == 3:
                                Ac = tuple(i for i in range(3) if i not in A)
                                Bc = tuple(i for i in range(3) if i not in B)
                                if Ap == Ac and Bp == Bc:
                                    sign = (-1) ** (sum(A) + sum(B))
                                    expected = sp.Rational(sign, int(sp.binomial(3, r1)))
                                    assert val == expected, f"Baryon mismatch {(A,B,Ap,Bp)}: {val} != {expected}"
                                    baryon_blocks_checked += 1
                                else:
                                    assert val == 0, f"Off-comp baryon nonzero {(A,B,Ap,Bp)}: {val}"
                                    zero_blocks_checked += 1
                            else:
                                assert val == 0, f"Forbidden block nonzero {(r1,r2,A,B,Ap,Bp)}: {val}"
                                zero_blocks_checked += 1

    # Part 2: Exact Weyl integration on weighted Paw graph at k = 3
    # Paw has unique cycle (0,1,2) and pendant (2,3); gauge-fix tree (0,1),(1,2),(2,3) to I_3,
    # leaving a single holonomy U on edge (0,2).
    # For eigenvalues t1, t2, t3 of U on unit circle, the 4x4 block determinant splits into 3 copies
    # of det(x I_4 - A_Paw(t_j)), where det(x I_4 - A_Paw(t)) = mu_Paw(x) - a_C * (t + t^{-1}) * (x - d_3)!
    t1, t2, t3 = sp.symbols("t1 t2 t3")
    paw_edges = [
        (0, 1, sp.Integer(2)),
        (1, 2, sp.Integer(3)),
        (0, 2, sp.Rational(1, 2)),
        (2, 3, sp.Integer(5)),
    ]
    paw_diag = [sp.Integer(1), sp.Integer(-2), sp.Integer(0), sp.Integer(3)]
    mu_paw = matching_polynomial(4, paw_edges, paw_diag)
    a_cycle = sp.Integer(2) * sp.Integer(3) * sp.Rational(1, 2)  # = 3
    f_paw = lambda t: mu_paw - a_cycle * (t + 1 / t) * (X - paw_diag[3])

    def ct_laurent(expr: sp.Expr, syms: Sequence[sp.Symbol]) -> sp.Expr:
        """Extract constant term of a Laurent polynomial in syms."""
        e = sp.expand(expr)
        for s in syms:
            p_num, p_den = sp.fraction(sp.together(e))
            deg_den = sp.Poly(p_den, s).degree() if s in p_den.free_symbols else 0
            rem_den = sp.cancel(p_den / (s ** deg_den))
            e = sp.Poly(sp.expand(p_num), s).nth(deg_den) / rem_den
        return sp.expand(e)

    # U(3): (1/6) * CT [ prod_{i<j} (1 - t_i/t_j)(1 - t_j/t_i) * f(t1) f(t2) f(t3) ]
    vdm_u3 = (
        (1 - t1 / t2) * (1 - t2 / t1)
        * (1 - t1 / t3) * (1 - t3 / t1)
        * (1 - t2 / t3) * (1 - t3 / t2)
    )
    phi_paw_u3_weyl = sp.expand(
        sp.Rational(1, 6) * ct_laurent(vdm_u3 * f_paw(t1) * f_paw(t2) * f_paw(t3), (t1, t2, t3))
    )
    # SU(3): set t3 = 1/(t1*t2)
    vdm_su3 = sp.expand(vdm_u3.subs(t3, 1 / (t1 * t2)))
    phi_paw_su3_weyl = sp.expand(
        sp.Rational(1, 6) * ct_laurent(vdm_su3 * f_paw(t1) * f_paw(t2) * f_paw(1 / (t1 * t2)), (t1, t2))
    )
    # SO(3): eigenvalues {1, t1, 1/t1}, Weyl density (1/2) * (1 - t1)(1 - 1/t1)
    w_so3 = sp.Rational(1, 2) * (1 - t1) * (1 - 1 / t1)
    phi_paw_so3_weyl = sp.expand(
        ct_laurent(w_so3 * f_paw(sp.Integer(1)) * f_paw(t1) * f_paw(1 / t1), (t1,))
    )
    # O^-(3): eigenvalues {-1, t1, 1/t1}, Weyl density (1/2) * (1 + t1)(1 + 1/t1)
    w_om3 = sp.Rational(1, 2) * (1 + t1) * (1 + 1 / t1)
    phi_paw_om3_weyl = sp.expand(
        ct_laurent(w_om3 * f_paw(sp.Integer(-1)) * f_paw(t1) * f_paw(1 / t1), (t1,))
    )
    phi_paw_o3_weyl = sp.expand(sp.Rational(1, 2) * (phi_paw_so3_weyl + phi_paw_om3_weyl))

    assert sp.expand(phi_paw_u3_weyl - phi_baryonic_sachs(4, paw_edges, 3, sp.Integer(0), paw_diag)) == 0
    assert sp.expand(phi_paw_o3_weyl - phi_baryonic_sachs(4, paw_edges, 3, sp.Integer(0), paw_diag)) == 0
    assert sp.expand(phi_paw_su3_weyl - phi_baryonic_sachs(4, paw_edges, 3, sp.Integer(2), paw_diag)) == 0
    assert sp.expand(phi_paw_so3_weyl - phi_baryonic_sachs(4, paw_edges, 3, sp.Integer(4), paw_diag)) == 0

    # Part 3: Exact k = 2 direct matrix averaging vs. Baryonic Sachs on weighted K_3 + D and 5 representative beta_1 = 2 graphs
    betti2_cases = [
        ("Weighted_K3_D", 3, [(0, 1, sp.Integer(2)), (1, 2, sp.Integer(3)), (0, 2, sp.Rational(1, 2))], [sp.Integer(1), sp.Integer(-1), sp.Integer(2)]),
        ("Diamond", 4, [(0, 1), (1, 2), (2, 3), (3, 0), (0, 2)], None),
        ("K23", 5, [(0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4)], None),
        ("Bowtie", 5, [(0, 1), (1, 2), (2, 0), (2, 3), (3, 4), (4, 2)], None),
        ("K3_union_K3", 6, [(0, 1), (1, 2), (2, 0), (3, 4), (4, 5), (5, 3)], None),
        ("C4_chord_pendant", 5, [(0, 1), (1, 2), (2, 3), (3, 0), (0, 2), (1, 4)], None),
    ]
    alpha_map = {"U(2)": sp.Integer(0), "O(2)": sp.Integer(0), "SU(2)": sp.Integer(2), "SO(2)": sp.Integer(3)}
    for name, n_v, e_list, d_vec in betti2_cases:
        for grp, alp in alpha_map.items():
            direct = exact_gauge_average_k2(n_v, e_list, grp, d_vec)
            sachs = phi_baryonic_sachs(n_v, e_list, 2, alp, d_vec)
            assert sp.expand(direct - sachs) == 0, f"Mismatch on {name} for {grp}"

    return {
        "so3_meson_blocks": meson_blocks_checked,
        "so3_baryon_blocks": baryon_blocks_checked,
        "so3_zero_blocks": zero_blocks_checked,
        "paw_k3_groups_verified": 4,
        "betti2_graphs_verified": len(betti2_cases),
    }


def verify_theorem_3_1_five_group_cycle_symbols() -> Dict[str, object]:
    """Verify Theorem 3.1:
    (1) Exact Weyl-integral derivation of P_k^Gamma(z) for U(k), O(k), SU(k), SO(k), O^-(k) (k=1..4)
        and Sp(m) (m=1..3) + Andreief determinant = sum_{r=0}^m U_r(z/2)^2 for m=1..8.
    (2) Exact Sturm real-root count of P_k^{SU(k)}(z) for k=1..28 matching closed formula,
        empty forbidden gap (-sqrt(3), sqrt(3)), and simple roots.
    (3) Exact Sturm real-root counts for SO(k), O^-(k) (k=1..12), Sp(m) (m=1..8), and Sp(2) Paw graph.
    """
    t1, t2, t3 = sp.symbols("t1 t2 t3")

    def ct_laurent(expr: sp.Expr, syms: Sequence[sp.Symbol]) -> sp.Expr:
        e = sp.expand(expr)
        for s in syms:
            p_num, p_den = sp.fraction(sp.together(e))
            deg_den = sp.Poly(p_den, s).degree() if s in p_den.free_symbols else 0
            rem_den = sp.cancel(p_den / (s ** deg_den))
            e = sp.Poly(sp.expand(p_num), s).nth(deg_den) / rem_den
        return sp.expand(e)

    # Part 1: Direct Weyl integrals for Sp(1), Sp(2), Sp(3)
    # Sp(m) Weyl measure on eigenvalues {t_j, t_j^{-1}}:
    #   (1 / (2^m m!)) * prod_{j=1}^m (t_j - t_j^{-1})^2? Wait: exact Weyl formula for C_m = Sp(m):
    #   Delta(t) = prod_{j=1}^m (t_j - t_j^{-1}) * prod_{1 <= i < j <= m} (t_i + t_i^{-1} - t_j - t_j^{-1}),
    #   density = (1 / (2^m m!)) * |Delta(t)|^2 = (1 / (2^m m!)) * (-1)^m * prod_j (t_j - t_j^{-1})^2
    #             * prod_{i<j} (t_i + t_i^{-1} - t_j - t_j^{-1})^2.
    #   And for each pair (t_j, t_j^{-1}), the cycle determinant factor is (z - (t_j + t_j^{-1}))^2!
    for m, ts in [(1, (t1,)), (2, (t1, t2)), (3, (t1, t2, t3))]:
        dens = sp.Rational(1, (2 ** m) * int(sp.factorial(m))) * ((-1) ** m)
        integrand = sp.Integer(1)
        for tj in ts:
            dens *= (tj - 1 / tj) ** 2
            integrand *= (Z - (tj + 1 / tj)) ** 2
        for i in range(m):
            for j in range(i + 1, m):
                dens *= (ts[i] + 1 / ts[i] - ts[j] - 1 / ts[j]) ** 2
        p_weyl = ct_laurent(dens * integrand, ts)
        p_sos = sp.expand(sum(sp.chebyshevu(r, Z / 2) ** 2 for r in range(m + 1)))
        assert sp.expand(p_weyl - p_sos) == 0, f"Sp({m}) Weyl != SOS"

    # Andreief Gram matrix det((z I_m - J_m)^2 + e_m e_m^T) == sum_{r=0}^m U_r(z/2)^2 for m = 1..8
    for m in range(1, 9):
        J = sp.zeros(m, m)
        for i in range(m - 1):
            J[i, i + 1] = 1
            J[i + 1, i] = 1
        E = sp.zeros(m, m)
        E[m - 1, m - 1] = 1
        M = (Z * sp.eye(m) - J) ** 2 + E
        p_det = sp.expand(M.det())
        p_sos = sp.expand(sum(sp.chebyshevu(r, Z / 2) ** 2 for r in range(m + 1)))
        assert sp.expand(p_det - p_sos) == 0, f"Sp({m}) Andreief det != SOS"
        assert int(sp.count_roots(sp.Poly(p_sos, Z))) == 0, f"Sp({m}) has a real root!"

    # Sp(2) weighted Paw graph: 0 / 16 real roots!
    # Unweighted Paw: mu_Paw(x) = x^4 - 4 x^2 + 1, f(t) = x^4 - 4 x^2 + 1 - x*(t + 1/t)
    # Factor out x^4: f(t1)^2 f(t2)^2 averaged over Sp(2) gives x^4 * P_4^{Sp(2)}((x^4-4x^2+1)/x) = ...
    # Wait: at x = 0, mu_Paw(0) = 1 != 0, so f(t) = 1 at x = 0, hence no root at x = 0!
    f_paw_u = lambda t: (X**4 - 4 * X**2 + 1) - X * (t + 1 / t)
    dens_sp2 = sp.Rational(1, 8) * (t1 - 1 / t1) ** 2 * (t2 - 1 / t2) ** 2 * (t1 + 1 / t1 - t2 - 1 / t2) ** 2
    phi_paw_sp2 = ct_laurent(dens_sp2 * (f_paw_u(t1) ** 2) * (f_paw_u(t2) ** 2), (t1, t2))
    assert sp.Poly(phi_paw_sp2, X).degree() == 16
    assert int(sp.count_roots(sp.Poly(phi_paw_sp2, X))) == 0, "Paw Sp(2) must have 0/16 real roots!"

    # Part 2: Exact SU(k) real-root count, forbidden gap (-sqrt(3), sqrt(3)), and simplicity for k=1..28
    # Note: rational bound 17320508/10000000 < sqrt(3) < 17320509/10000000, AND exact algebraic check at sqrt(3).
    gap_lo = sp.Rational(17320508, 10000000)
    assert gap_lo ** 2 < 3  # Strictly inside (-sqrt(3), +sqrt(3))
    for k in range(1, 29):
        Uk = sp.chebyshevu(k, Z / 2)
        Pk = sp.Poly(sp.expand(Uk + 2 * ((-1) ** k)), Z)
        n_real = int(sp.count_roots(Pk))
        if k % 2 == 0:
            pred = 4 * ((k + 4) // 12)
        elif k == 1:
            pred = 1
        else:
            pred = 2 * ((k - 3) // 6) + 1
        assert n_real == pred, f"SU({k}): {n_real} != {pred}"
        if k >= 2:
            # All real roots strictly inside (-2, 2)
            assert int(sp.count_roots(Pk, -2, 2)) == n_real
            assert Pk.eval(2) != 0 and Pk.eval(-2) != 0
            # Zero roots in [-gap_lo, gap_lo] and check no root in (gap_lo, sqrt(3))
            # Even sharper: Sturm on P(z) over [-sqrt(3), sqrt(3)] via polynomial substitution
            # Check exact gcd(Pk, Pk') == 1 (all roots simple!)
            assert sp.gcd(Pk, Pk.diff()).degree() == 0, f"SU({k}) has multiple root!"
            # Exact check that no root lies in (-sqrt(3), sqrt(3)):
            # Count real roots of Pk(z) with z^2 < 3 by counting roots of R(u) where u = z^2:
            # For even k, Pk(z) = Q(z^2); count roots of Q in [0, 3) (strictly < 3)!
            if k % 2 == 0:
                u = sp.Symbol("u")
                coeffs_even = [Pk.nth(2 * j) for j in range(k // 2 + 1)]
                Q = sp.Poly(sum(c * u ** j for j, c in enumerate(coeffs_even)), u)
                # Roots in [0, 3] minus root at u=3 (if any) must be 0!
                roots_0_3 = int(sp.count_roots(Q, 0, 3))
                at_3 = 1 if Q.eval(3) == 0 else 0
                assert roots_0_3 - at_3 == 0, f"SU({k}) has root in (-sqrt(3), sqrt(3))!"
            else:
                # For odd k, count roots of Pk(z)*Pk(-z) = Q(z^2) in [0, 3)
                u = sp.Symbol("u")
                prod_even = sp.Poly(sp.expand(Pk.as_expr() * Pk.as_expr().subs(Z, -Z)), Z)
                coeffs_even = [prod_even.nth(2 * j) for j in range(k + 1)]
                Q = sp.Poly(sum(c * u ** j for j, c in enumerate(coeffs_even)), u)
                roots_0_3 = int(sp.count_roots(Q, 0, 3))
                at_3 = 1 if Q.eval(3) == 0 else 0
                assert roots_0_3 - at_3 == 0, f"SU({k}) has root in (-sqrt(3), sqrt(3))!"

    # Part 3: Exact SO(k) and O^-(k) Sturm real-root counts for k = 1..12
    for k in range(1, 13):
        Uk = sp.chebyshevu(k, Z / 2)
        P_so = sp.Poly(sp.expand(Uk + (k + 1) * ((-1) ** k)), Z)
        P_om = sp.Poly(sp.expand(Uk - (k + 1) * ((-1) ** k)), Z)
        if k % 2 == 0:
            assert int(sp.count_roots(P_so)) == 0
            assert int(sp.count_roots(P_om)) == 2
            assert P_om.eval(2) == 0 and P_om.eval(-2) == 0
        else:
            assert int(sp.count_roots(P_so)) == 1 and P_so.eval(2) == 0
            assert int(sp.count_roots(P_om)) == 1 and P_om.eval(-2) == 0

    return {
        "sp_weyl_verified": 3,
        "sp_andreief_verified": 8,
        "su_closed_formula_and_gap_verified": 28,
        "so_and_om_verified": 12,
        "paw_sp2_real_roots": 0,
    }


def enumerate_cyclic_graphs_up_to_5() -> List[Tuple[str, int, List[Tuple[int, int]]]]:
    """Enumerate all 30 non-isomorphic simple graphs (23 connected + 7 disconnected)
    on n in {3, 4, 5} vertices containing at least one cycle."""
    # Canonical signature by brute-force relabeling (fast since n <= 5, 5! = 120)
    graphs: List[Tuple[str, int, List[Tuple[int, int]]]] = []
    for n in (3, 4, 5):
        all_e = list(combinations(range(n), 2))
        seen = set()
        idx = 0
        for mask in range(1, 1 << len(all_e)):
            edges = [all_e[i] for i in range(len(all_e)) if mask & (1 << i)]
            if len(simple_cycles(n, edges)) == 0:
                continue
            # Canonical tuple over S_n
            canon = None
            for perm in permutations(range(n)):
                rel = tuple(sorted((min(perm[u], perm[v]), max(perm[u], perm[v])) for u, v in edges))
                if canon is None or rel < canon:
                    canon = rel
            if canon not in seen:
                seen.add(canon)
                idx += 1
                graphs.append((f"G_n{n}_#{idx}", n, list(canon)))
    return graphs


def verify_theorem_4_2_k2_mobius_sos_and_forest_dichotomy() -> Dict[str, object]:
    """Verify Theorem 4.2 (and Lemma 4.1) across ALL 30 non-isomorphic cyclic graphs on n in {3, 4, 5},
    weighted graphs with nonzero D, and connection Laplacians (D = deg)."""
    cyclic_30 = enumerate_cyclic_graphs_up_to_5()
    assert len(cyclic_30) == 30, f"Expected 30 cyclic graphs on n<=5, got {len(cyclic_30)}"

    zero_root_count = 0
    for name, n, edges in cyclic_30:
        # 1. Exact identity mu_G^2 == Phi_G^{(2; 1)}
        mu = matching_polynomial(n, edges)
        phi_1 = phi_baryonic_sachs(n, edges, 2, sp.Integer(1))
        assert sp.expand(mu**2 - phi_1) == 0, f"mu^2 != Phi^(2;1) on {name}"

        # 2. Symbolic alpha identity Phi_G^{(2; alpha)} == sum_C (alpha-1)^|C| w(C) mu_{G\V(C)}^2
        phi_sym = phi_baryonic_sachs(n, edges, 2, ALPHA)
        sos_sym = phi_k2_mobius_sos(n, edges, ALPHA)
        assert sp.expand(phi_sym - sos_sym) == 0, f"Mobius SOS identity failed on {name}"

        # 3. Exact real-root count formula for SU(2) (alpha=2) and SO(2) (alpha=3)
        #    #R(Phi_G^{(2; alpha)}) == 2 * deg(gcd_C mu_{G\V(C)})
        packings = cycle_packings(n, edges)
        g = sp.Poly(mu, X)
        for used, _, _ in packings:
            n_sub, e_sub, d_sub = induced_subgraph(n, edges, None, used)
            mu_sub = sp.Integer(1) if n_sub == 0 else matching_polynomial(n_sub, e_sub, d_sub)
            g = sp.gcd(g, sp.Poly(mu_sub, X))
        pred_real = 2 * g.degree()
        assert pred_real < 2 * n, f"Cyclic graph {name} cannot be real-rooted!"

        for alp in (2, 3):
            poly_a = sp.Poly(sp.expand(sos_sym.subs(ALPHA, alp)), X)
            actual_real = count_real_roots_with_mult(poly_a)
            assert actual_real == pred_real, f"{name} alpha={alp}: {actual_real} != {pred_real}"
        if pred_real == 0:
            zero_root_count += 1

    # Verify positively weighted Paw (including extreme edge weight 1/10) + nonzero D
    w_paw_edges = [
        (0, 1, sp.Rational(1, 10)),
        (1, 2, sp.Rational(1, 10)),
        (0, 2, sp.Rational(1, 10)),
        (2, 3, sp.Integer(1)),
    ]
    w_paw_diag = [sp.Integer(1), sp.Integer(0), sp.Integer(-1), sp.Integer(2)]
    for alp in (2, 3):
        p_wp = sp.Poly(phi_baryonic_sachs(4, w_paw_edges, 2, sp.Integer(alp), w_paw_diag), X)
        s_wp = sp.Poly(phi_k2_mobius_sos(4, w_paw_edges, sp.Integer(alp), w_paw_diag), X)
        assert p_wp == s_wp
        # gcd(mu_Paw(x;D), x - 2) = 1 since mu_Paw(2;D) != 0 -> 0/8 real roots!
        assert int(sp.count_roots(p_wp)) == 0

    # Verify connection Laplacians (D = deg) on C_3, C_4, Paw, Diamond, K_4
    laplacian_cases = [
        ("C3", 3, [(0, 1), (1, 2), (0, 2)], [2, 2, 2], 0),
        ("C4", 4, [(0, 1), (1, 2), (2, 3), (3, 0)], [2, 2, 2, 2], 0),
        ("Paw", 4, [(0, 1), (1, 2), (0, 2), (2, 3)], [2, 2, 3, 1], 2),
        ("Diamond", 4, [(0, 1), (1, 2), (2, 3), (3, 0), (0, 2)], [3, 2, 3, 2], 0),
        ("K4", 4, list(combinations(range(4), 2)), [3, 3, 3, 3], 0),
    ]
    for name, n, edges, deg_vec, expected_real in laplacian_cases:
        g_lap = sp.Poly(matching_polynomial(n, edges, deg_vec), X)
        for used, _, _ in cycle_packings(n, edges):
            n_sub, e_sub, d_sub = induced_subgraph(n, edges, deg_vec, used)
            mu_sub = sp.Integer(1) if n_sub == 0 else matching_polynomial(n_sub, e_sub, d_sub)
            g_lap = sp.gcd(g_lap, sp.Poly(mu_sub, X))
        assert 2 * g_lap.degree() == expected_real, f"Laplacian gcd {name}"
        for alp in (2, 3):
            p_lap = sp.Poly(phi_baryonic_sachs(n, edges, 2, sp.Integer(alp), deg_vec), X)
            s_lap = sp.Poly(phi_k2_mobius_sos(n, edges, sp.Integer(alp), deg_vec), X)
            assert p_lap == s_lap
            assert count_real_roots_with_mult(p_lap) == expected_real, f"Laplacian {name} alpha={alp}"

    return {
        "cyclic_graphs_n3_4_5_verified": len(cyclic_30),
        "zero_real_root_graphs_among_30": zero_root_count,
        "weighted_paw_d_real_roots": 0,
        "connection_laplacians_verified": len(laplacian_cases),
    }


def verify_theorem_5_1_unicyclic_window_and_negative_alpha() -> Dict[str, object]:
    """Verify Theorem 5.1:
    (1) Exact unicyclic magnetic Hermitian factorization for alpha in [-3, 1] and sharpness on C_3, C_4.
    (2) Negative-alpha breakdown at beta_1 >= 2: K_4 at alpha = -2 (4/8 real) and K_6 at alpha = -1 (8/12 real).
    (3) Real-rootedness of K_4, K_6 across alpha in {0, 1/4, 1/2, 3/4, 1}.
    """
    # Part 1: Unicyclic magnetic factorization on weighted Paw with nonzero D
    # Let 2 cos(theta) = t, so alpha = 1 - t^2. On a unicyclic graph with unique cycle C,
    # det(xI - D - A^{e^{i theta}}) = mu_G(x; D) - a(C) * t * mu_{G \ C}(x; D).
    t = sp.Symbol("t")
    paw_e = [(0, 1, sp.Integer(2)), (1, 2, sp.Integer(3)), (0, 2, sp.Integer(5)), (2, 3, sp.Integer(7))]
    paw_d = [sp.Integer(1), sp.Integer(-2), sp.Integer(4), sp.Integer(-3)]
    mu_g = matching_polynomial(4, paw_e, paw_d)
    mu_rest = matching_polynomial(1, [], [paw_d[3]])
    a_c = sp.Integer(2 * 3 * 5)
    fac_prod = sp.expand((mu_g - a_c * t * mu_rest) * (mu_g + a_c * t * mu_rest))
    phi_alpha = sp.expand(phi_baryonic_sachs(4, paw_e, 2, 1 - t**2, paw_d))
    assert sp.expand(fac_prod - phi_alpha) == 0

    # Sharpness of [-3, 1] on C_3 and C_4: real-rooted at -3, 1; fails at -31/10 and 11/10
    for ell in (3, 4):
        edges_c = [(i, (i + 1) % ell) for i in range(ell)]
        for alp_ok in (sp.Integer(-3), sp.Integer(-1), sp.Integer(0), sp.Integer(1)):
            p = sp.Poly(phi_baryonic_sachs(ell, edges_c, 2, alp_ok), X)
            assert count_real_roots_with_mult(p) == 2 * ell
        for alp_bad in (sp.Rational(-31, 10), sp.Rational(11, 10)):
            p = sp.Poly(phi_baryonic_sachs(ell, edges_c, 2, alp_bad), X)
            assert count_real_roots_with_mult(p) < 2 * ell

    # Part 2: Negative-alpha breakdown at beta_1 >= 2
    k4_edges = list(combinations(range(4), 2))
    p_k4_m2 = sp.Poly(phi_k2_mobius_sos(4, k4_edges, sp.Integer(-2)), X)
    k4_m2_real = count_real_roots_with_mult(p_k4_m2)
    assert k4_m2_real == 4, f"Expected 4/8 real roots for K4 at alpha=-2, got {k4_m2_real}"

    k6_edges = list(combinations(range(6), 2))
    p_k6_m1 = sp.Poly(phi_k2_mobius_sos(6, k6_edges, sp.Integer(-1)), X)
    k6_m1_real = count_real_roots_with_mult(p_k6_m1)
    assert k6_m1_real == 8, f"Expected 8/12 real roots for K6 at alpha=-1, got {k6_m1_real}"

    # Part 3: Full real-rootedness of K_4 and K_6 across alpha in [0, 1]
    for alp in (sp.Integer(0), sp.Rational(1, 4), sp.Rational(1, 2), sp.Rational(3, 4), sp.Integer(1)):
        assert count_real_roots_with_mult(sp.Poly(phi_k2_mobius_sos(4, k4_edges, alp), X)) == 8
        assert count_real_roots_with_mult(sp.Poly(phi_k2_mobius_sos(6, k6_edges, alp), X)) == 12

    return {
        "unicyclic_magnetic_factorization": "EXACT",
        "k4_alpha_minus2_real_roots": k4_m2_real,
        "k6_alpha_minus1_real_roots": k6_m1_real,
        "alpha_0_1_samples_real_rooted": 5,
    }


def verify_theorem_6_1_spherical_5_design() -> Dict[str, object]:
    """Verify Theorem 6.1: exact spherical 5-design moments of 2T subset SU(2) on S^3
    (all monomials of degree <= 5 match exact S^3 Haar moments, while degree 6 fails)."""
    pts: List[Tuple[sp.Rational, sp.Rational, sp.Rational, sp.Rational]] = []
    for axis in range(4):
        for s in (sp.Integer(1), sp.Integer(-1)):
            v = [sp.Integer(0)] * 4
            v[axis] = s
            pts.append(tuple(v))  # type: ignore[arg-type]
    half = sp.Rational(1, 2)
    for signs in product((half, -half), repeat=4):
        pts.append(signs)  # type: ignore[arg-type]
    assert len(pts) == 24

    monomials_checked = 0
    for deg in range(0, 6):
        for a in range(deg + 1):
            for b in range(deg - a + 1):
                for c in range(deg - a - b + 1):
                    d_exp = deg - a - b - c
                    avg_2t = sp.Rational(1, 24) * sum(
                        (p[0] ** a) * (p[1] ** b) * (p[2] ** c) * (p[3] ** d_exp)
                        for p in pts
                    )
                    haar = s3_monomial_haar_moment((a, b, c, d_exp))
                    assert avg_2t == haar, f"2T mismatch at {(a,b,c,d_exp)}: {avg_2t} != {haar}"
                    monomials_checked += 1

    # Sharpness at degree 6: E_{2T}[q0^6] = 3/32 != 5/64 = E_{S^3}[q0^6]
    avg6 = sp.Rational(1, 24) * sum(p[0] ** 6 for p in pts)
    haar6 = s3_monomial_haar_moment((6, 0, 0, 0))
    assert avg6 == sp.Rational(3, 32) and haar6 == sp.Rational(5, 64) and avg6 != haar6

    return {
        "monomials_deg_le_5_verified": monomials_checked,
        "deg6_2t_moment": str(avg6),
        "deg6_haar_moment": str(haar6),
    }


def verify_zero_float_ast(paths: Sequence[Path] | None = None) -> str:
    """AST-audit all Python verification files to guarantee ZERO floating-point literals or calls."""
    if paths is None:
        here = Path(__file__).resolve()
        root = here.parent.parent
        candidates = [
            here,
            root / "tests" / "test_gauge_baryonic.py",
        ]
        paths = [p for p in candidates if p.exists()]

    banned_imports = {"numpy", "scipy", "random", "math", "cmath"}
    banned_calls = {"float", "evalf", "nroots", "N", "complex"}

    for path in paths:
        tree = ast.parse(path.read_text(encoding="utf-8"), filename=str(path))
        for node in ast.walk(tree):
            if isinstance(node, ast.Constant) and isinstance(node.value, float):
                raise AssertionError(f"Float literal {node.value} in {path}:{node.lineno}")
            if isinstance(node, ast.Import):
                for alias in node.names:
                    if alias.name.split(".")[0] in banned_imports:
                        raise AssertionError(f"Banned import {alias.name} in {path}:{node.lineno}")
            if isinstance(node, ast.ImportFrom) and node.module:
                if node.module.split(".")[0] in banned_imports:
                    raise AssertionError(f"Banned import {node.module} in {path}:{node.lineno}")
            if isinstance(node, ast.Call):
                func = node.func
                if isinstance(func, ast.Name) and func.id in banned_calls:
                    raise AssertionError(f"Banned call {func.id} in {path}:{node.lineno}")
                if isinstance(func, ast.Attribute) and func.attr in banned_calls:
                    raise AssertionError(f"Banned attr call {func.attr} in {path}:{node.lineno}")
    return "ZERO_FLOAT_AST_CLEAN"


def main() -> None:
    print("Auditing AST for zero-float purity...")
    ast_status = verify_zero_float_ast()
    print(f"  [PASS] {ast_status}")

    print("Verifying Theorem 2.3 (SO(3) one-link minors, Paw k=3 Weyl, Betti-2 exact quadrature)...")
    r23 = verify_theorem_2_3_one_link_and_baryonic_sachs()
    print(f"  [PASS] {r23}")

    print("Verifying Theorem 3.1 (Five-group cycle symbols, Sp(m) Andreief SOS, SU(k) closed count & gap)...")
    r31 = verify_theorem_3_1_five_group_cycle_symbols()
    print(f"  [PASS] {r31}")

    print("Verifying Theorem 4.2 (k=2 Mobius SOS & Forest Dichotomy across all 30 cyclic graphs n<=5 + Laplacians)...")
    r42 = verify_theorem_4_2_k2_mobius_sos_and_forest_dichotomy()
    print(f"  [PASS] {r42}")

    print("Verifying Theorem 5.1 (Unicyclic [-3,1] magnetic factorization & negative-alpha breakdown K4/K6)...")
    r51 = verify_theorem_5_1_unicyclic_window_and_negative_alpha()
    print(f"  [PASS] {r51}")

    print("Verifying Theorem 6.1 (24-cell 2T spherical 5-design exact moments & degree-6 sharpness)...")
    r61 = verify_theorem_6_1_spherical_5_design()
    print(f"  [PASS] {r61}")

    print("\nALL_THEOREMS_VERIFIED_ZERO_FLOAT!")


if __name__ == "__main__":
    main()
