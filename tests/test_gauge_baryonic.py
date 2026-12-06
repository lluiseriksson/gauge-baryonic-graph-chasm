"""Pytest suite for Cycle #36 zero-float exact verification."""

import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
for sub in ("scripts", "src/python"):
    p = ROOT / sub
    if p.exists() and str(p) not in sys.path:
        sys.path.insert(0, str(p))

import verify_gauge_baryonic as vgb  # noqa: E402


def test_zero_float_ast() -> None:
    assert vgb.verify_zero_float_ast() == "ZERO_FLOAT_AST_CLEAN"


def test_theorem_2_3_one_link_and_baryonic_sachs() -> None:
    res = vgb.verify_theorem_2_3_one_link_and_baryonic_sachs()
    assert res["so3_meson_blocks"] == 20
    assert res["so3_baryon_blocks"] == 20
    assert res["paw_k3_groups_verified"] == 4
    assert res["betti2_graphs_verified"] == 6


def test_theorem_3_1_five_group_cycle_symbols() -> None:
    res = vgb.verify_theorem_3_1_five_group_cycle_symbols()
    assert res["sp_weyl_verified"] == 3
    assert res["sp_andreief_verified"] == 8
    assert res["su_closed_formula_and_gap_verified"] == 28
    assert res["so_and_om_verified"] == 12
    assert res["paw_sp2_real_roots"] == 0


def test_theorem_4_2_k2_mobius_sos_and_forest_dichotomy() -> None:
    res = vgb.verify_theorem_4_2_k2_mobius_sos_and_forest_dichotomy()
    assert res["cyclic_graphs_n3_4_5_verified"] == 30
    assert res["weighted_paw_d_real_roots"] == 0
    assert res["connection_laplacians_verified"] == 5


def test_theorem_5_1_unicyclic_window_and_negative_alpha() -> None:
    res = vgb.verify_theorem_5_1_unicyclic_window_and_negative_alpha()
    assert res["unicyclic_magnetic_factorization"] == "EXACT"
    assert res["k4_alpha_minus2_real_roots"] == 4
    assert res["k6_alpha_minus1_real_roots"] == 8
    assert res["alpha_0_1_samples_real_rooted"] == 5


def test_theorem_6_1_spherical_5_design() -> None:
    res = vgb.verify_theorem_6_1_spherical_5_design()
    assert res["monomials_deg_le_5_verified"] == 126
    assert res["deg6_2t_moment"] == "3/32"
    assert res["deg6_haar_moment"] == "5/64"
