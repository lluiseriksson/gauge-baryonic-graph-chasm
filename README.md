# Baryonic Cycle Expansions, Symplectic Sum-of-Squares Obstructions, and the Non-Abelian Forest Dichotomy for Gauge-Averaged Graph Characteristic Polynomials

**Author:** Lluis Eriksson (Independent Researcher, Östersund, Sweden)  
**Manuscript license:** CC-BY-4.0 · **Code & Lean 4 formalization license:** MIT

## Overview

For any positively edge-weighted simple graph $G = (V, E, a)$ ($a_e > 0$, $w_e := a_e^2$) on $n$ vertices, any real diagonal vertex potential $D = \operatorname{diag}(d_1, \dots, d_n)$ (encompassing adjacency matrices $D = 0$, signless connection Laplacians, and---whenever $-I_k \in \Gamma$ or $G$ is bipartite---connection Laplacians $L = D\otimes I_k - A_G^{\{U_e\}}$ with $D = \operatorname{diag}(\sum_{v\sim u} a_{uv})$), and any compact Lie subgroup $\Gamma \le \mathrm{U}(k)$, define the gauge-averaged graph characteristic polynomial
$$\Phi_G^{\Gamma}(x; D) := \mathbb{E}_{\{U_e \sim \operatorname{Haar}(\Gamma)\}_{e \in E}}\!\left[\det\!\left(x I_{nk} - D \otimes I_k - A_G^{\{U_e\}}\right)\right],$$
where $(A_G^{\{U_e\}})_{uv} = a_e U_e$ and $(A_G^{\{U_e\}})_{vu} = a_e U_e^*$.

We establish five structural theorems across all five classical compact Lie group families $\Gamma \in \{\mathrm{U}(k), \mathrm{O}(k), \mathrm{SU}(k), \mathrm{SO}(k), \mathrm{Sp}(m)\}$:

1. **Theorem 2.3 ($\mathrm{O}(k) \equiv \mathrm{U}(k)$ Equivalence & Generalized Baryonic Sachs Expansion):** Recovering Hall–Puder–Sawin's Property `(P1)` equivalence $\Phi_G^{\mathrm{O}(k)}(x; D) \equiv \Phi_G^{\mathrm{U}(k)}(x; D)$ via Berezin–Grassmann integration and Pauli exclusion, we extend the expansion to the non-`(P1)` groups $\mathrm{SU}(k)$ and $\mathrm{SO}(k)$, proving the unified baryonic cycle-packing expansion $\Phi_G^{(k;\,\alpha)}(x; D)$ with $\alpha(\mathrm{U}(k)) = \alpha(\mathrm{O}(k)) = 0$, $\alpha(\mathrm{SU}(k)) = 2$, and $\alpha(\mathrm{SO}(k)) = k + 1$ (from Jacobi–Laplace complementary-minor duality).
2. **Theorem 3.1 (Five-Group Cycle Symbols, Symplectic Sum-of-Squares Obstruction & Exact $\mathrm{SU}(k)$ Real-Root Count):** On any unweighted cycle $C_\ell$ ($\ell \ge 3$) with $z = 2 T_\ell(x/2) = \mu_{C_\ell}(x)$,
   - $P_k^{\mathrm{U}(k)}(z) = P_k^{\mathrm{O}(k)}(z) = U_k(z/2)$ (all $k$ roots real in $(-2,2)$),
   - $P_k^{\mathrm{SU}(k)}(z) = U_k(z/2) + 2(-1)^k$ exhibits a universal **baryonic forbidden spectral gap** $(-\sqrt{3}, +\sqrt{3})$ free of real roots for all $k \ge 2$, with exact closed real-root count $4\lfloor(k+4)/12\rfloor$ (even $k \ge 2$) and $2\lfloor(k-3)/6\rfloor + 1$ (odd $k \ge 3$) (asymptotic real fraction $1/3$),
   - $P_k^{\mathrm{SO}(k)}(z) = U_k(z/2) + (k+1)(-1)^k$ has $0$ real roots for even $k \ge 2$ and $1$ real root ($z = +2$) for odd $k \ge 1$,
   - $P_{2m}^{\mathrm{Sp}(m)}(z) = \det((z I_m - J_m)^2 + e_m e_m^T) = \sum_{r=0}^m U_r(z/2)^2 \ge 1$ for all $z \in \mathbb{R}$, yielding **zero real roots** for every $m \ge 1$.
3. **Theorem 4.2 ($k = 2$ Cycle-Packing Möbius Identity, Sum-of-Squares Representation & All-Graphs Forest Dichotomy):** For every $(G, a, D)$ and every $\alpha \in \mathbb{R}$,
   $$\Phi_G^{(2;\,\alpha)}(x; D) = \sum_{\mathcal{C}} (\alpha - 1)^{|\mathcal{C}|} w(\mathcal{C})\, \mu_{G \setminus V(\mathcal{C})}(x; D)^2.$$
   Consequently, for every $\alpha > 1$ (including $\mathrm{SU}(2)$ and $\mathrm{SO}(2)$), $\Phi_G^{(2;\,\alpha)}(x; D)$ has exact real-root count $2\deg\gcd_{\mathcal{C}} \mu_{G \setminus V(\mathcal{C})}(\cdot; D)$, is real-rooted **if and only if $G$ is a forest**, and has **zero real roots** whenever $G$ admits a $2$-factor.
4. **Theorem 5.1 (Unicyclic Real-Rootedness Window $[-3, 1]$ & Negative-$\alpha$ Breakdown):** Every positively weighted unicyclic graph with arbitrary $D$ is real-rooted for all $\alpha \in [-3, 1]$ via an exact magnetic Hermitian factorization; beyond $\beta_1 = 1$, negative-$\alpha$ real-rootedness breaks down ($\Phi_{K_4}^{(2;\,-2)}$ has $4/8$ real roots; $\Phi_{K_6}^{(2;\,-1)}$ has $8/12$).
5. **Theorem 6.1 (Exact Rational Spherical 5-Design Quadrature):** The $24$-element binary tetrahedral group $2T \subset \mathrm{SU}(2)$ (regular $24$-cell), $\{1, i\}\cdot 2T \subset \mathrm{U}(2)$, $C_4 \subset \mathrm{SO}(2)$, and $D_4 \subset \mathrm{O}(2)$ integrate $\Phi_G^{\Gamma}(x; D)$ with $100\%$ exactness over $\mathbb{Q}(i)$ and $\mathbb{Q}$.

## Verification

- **Lean 4.36.0 (`lean/GaugeBaryonic.lean`, `lean/AuditAxioms.lean`):** 38 standalone algebraic, Chebyshev, symplectic SOS/determinant, Möbius, and 24-cell spherical 5-design (all 126 monomials of degree $\le 5$ + degree-6 sharpness) kernel theorems, zero Mathlib, zero `sorry`, `-DwarningAsError=true`, core axioms only (`propext`, `Classical.choice`, `Quot.sound`).
- **Zero-Float SymPy & Pytest (`scripts/verify_gauge_baryonic.py`, `tests/test_gauge_baryonic.py`):** AST-audited (`ZERO_FLOAT_AST_CLEAN`), exact rational/symbolic & Sturm root-counting verification across all five theorems.

```bash
# 1. Verify Lean 4.36.0 formalization
cd lean
lean -DwarningAsError=true -o GaugeBaryonic.olean GaugeBaryonic.lean
LEAN_PATH=. lean -DwarningAsError=true AuditAxioms.lean

# 2. Run zero-float SymPy & pytest suite
cd ..
python scripts/verify_gauge_baryonic.py
pytest -v --import-mode=importlib tests/test_gauge_baryonic.py
```
