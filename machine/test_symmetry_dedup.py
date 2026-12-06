"""Tests for symmetry-aware deduplication and covariance-defect scoring."""

import json
import unittest

from machine.constructors import construct
from machine.discovery_export import export_batch, validate_export
from machine.planner import (
    covariance_defect,
    dedup_up_to_permutation,
    pareto_rank,
    plan,
    plan_chain,
    restrict_symmetry,
)
from machine.priced_calculus import CodeState, DistanceLedger, Row, apply_operation


class ConstructorSymmetryMetadataTests(unittest.TestCase):
    def test_group_algebra_polynomial_emits_zero_defect_symmetry(self):
        # [[14, 2, 3]]-style GB code over Z_7
        res = construct({
            "constructor": "L-GROUP-ALGEBRA",
            "P": 7,
            "f": [0, 1, 3],
            "g": [0, 2, 3],
        })
        self.assertIn("symmetry", res)
        sym = res["symmetry"]
        self.assertEqual(sym["kind"], "qubit-permutations")
        self.assertEqual(sym["group_order"], 7)
        self.assertEqual(len(sym["generators"]), 1)
        self.assertEqual(covariance_defect(res["state"], sym), 0.0)

    def test_lifted_product_emits_zero_defect_symmetry(self):
        res = construct({
            "constructor": "L-LIFTED",
            "group": [5],
            "A": [[[0], [1]], [[2], [0]]],
            "B": [[[0], [3]]],
        })
        self.assertIn("symmetry", res)
        sym = res["symmetry"]
        self.assertEqual(sym["group_order"], 5)
        self.assertEqual(covariance_defect(res["state"], sym), 0.0)

    def test_lifted_product_nonabelian_center_symmetry(self):
        # D_4 has center Z_2 of order 2.
        # Generators of D_4 on 4 vertices: r = (1, 2, 3, 0), s = (0, 3, 2, 1)
        d4 = {"generators": [(1, 2, 3, 0), (0, 3, 2, 1)]}
        res = construct({
            "constructor": "L-LIFTED",
            "group": d4,
            "A": [[[0], [1]]],
            "B": [[[0]]],
        })
        self.assertIn("symmetry", res)
        sym = res["symmetry"]
        self.assertEqual(sym["group_order"], 2)
        self.assertEqual(len(sym["generators"]), 1)
        self.assertEqual(covariance_defect(res["state"], sym), 0.0)

    def test_balanced_product_emits_zero_defect_symmetry(self):
        # Cyclic repetition code of length 3 over Z_3
        H = [[1, 1, 0], [0, 1, 1], [1, 0, 1]]
        shift = [(1, 2, 0)]
        action = {
            "rows": shift,
            "cols": shift,
        }
        res = construct({
            "constructor": "L-BALANCED",
            "group": [3],
            "H1": H,
            "action1": action,
            "H2": H,
            "action2": action,
        })
        self.assertIn("symmetry", res)
        sym = res["symmetry"]
        self.assertEqual(sym["group_order"], 3)
        self.assertEqual(covariance_defect(res["state"], sym), 0.0)


class SymmetryDedupAndCovarianceTests(unittest.TestCase):
    def _gb14(self):
        res = construct({
            "constructor": "L-GROUP-ALGEBRA",
            "P": 7,
            "f": [0, 1, 3],
            "g": [0, 2, 3],
        })
        return res["state"], res["symmetry"]

    def test_dedup_up_to_permutation_works_above_n8_with_symmetry(self):
        state, sym = self._gb14()
        self.assertEqual(state.n(), 14)
        g = sym["generators"][0]
        # Delete two different X rows in the same Z_7 orbit
        x_rows = state.sector_rows("X")
        child0 = apply_operation(state, {"op": "C-DELETE-CHECK", "row_id": x_rows[0].id})
        child1 = apply_operation(state, {"op": "C-DELETE-CHECK", "row_id": x_rows[1].id})
        # Also delete two rows for an inequivalent child
        child2 = apply_operation(child0, {"op": "C-DELETE-CHECK", "row_id": x_rows[1].id})

        # Without symmetry, n > 8 keeps all 3
        self.assertEqual(len(dedup_up_to_permutation([child0, child1, child2])), 3)
        # With symmetry, child0 and child1 collapse into one orbit representative
        deduped = dedup_up_to_permutation([child0, child1, child2], symmetry=sym)
        self.assertEqual(len(deduped), 2)
        self.assertIs(deduped[0], child0)
        self.assertIs(deduped[1], child2)

    def test_covariance_defect_increases_when_symmetry_is_broken(self):
        state, sym = self._gb14()
        self.assertEqual(covariance_defect(state, sym), 0.0)
        x_rows = state.sector_rows("X")
        child = apply_operation(state, {"op": "C-DELETE-CHECK", "row_id": x_rows[0].id})
        defect = covariance_defect(child, sym)
        self.assertIsNotNone(defect)
        self.assertGreater(defect, 0.0)
        self.assertLessEqual(defect, 1.0)
        residual = restrict_symmetry(sym, child)
        self.assertEqual(residual["generators"], [])

    def test_plan_prunes_orbit_equivalent_moves_and_exports_defect(self):
        state, sym = self._gb14()
        ledger = DistanceLedger.for_constructed(state)
        raw_results = plan(state, ledger, target=2, reduce_by_domination=False)
        sym_results = plan(state, ledger, target=2, reduce_by_domination=False, symmetry=sym)
        # Orbit pruning strictly reduces the number of candidate moves at n=14
        self.assertLess(len(sym_results), len(raw_results))
        for cand in sym_results:
            self.assertIn("covariance_defect", cand)
            self.assertIsInstance(cand["covariance_defect"], float)
        doc = export_batch(state, ledger, sym_results, target=2)
        validate_export(doc)
        json.dumps(doc)
        for cand_doc in doc["candidates"]:
            self.assertIn("covariance_defect", cand_doc)

    def test_pareto_rank_uses_covariance_defect_as_secondary_tiebreaker(self):
        s1 = CodeState((0, 1), (), frozenset())
        l1 = DistanceLedger.for_constructed(s1)
        c_high = {
            "state": s1, "ledger": l1, "verdict": "re-measure",
            "n": 10, "k": 2, "w": 1, "connectivity": 1,
            "covariance_defect": 0.5,
        }
        c_low = {
            "state": s1, "ledger": l1, "verdict": "re-measure",
            "n": 10, "k": 2, "w": 1, "connectivity": 1,
            "covariance_defect": 0.1,
        }
        ranked = pareto_rank([c_high, c_low])
        self.assertIs(ranked[0], c_low)
        self.assertIs(ranked[1], c_high)

    def test_plan_chain_forwards_symmetry(self):
        state, sym = self._gb14()
        ledger = DistanceLedger.for_constructed(state)
        chain = plan_chain(state, ledger, target=2, depth=1, symmetry=sym)
        self.assertTrue(len(chain) > 0)
        self.assertIn("covariance_defect", chain[0])

    def test_split_by_locality_skips_orbit_dedup(self):
        from machine.planner import dedup_up_to_permutation

        state, sym = self._gb14()
        c1 = {"state": state, "locality": {"radius_squared": "1", "class": "planar-r1"}}
        c2 = {"state": state, "locality": {"radius_squared": "4", "class": "planar-r2"}}
        kept = dedup_up_to_permutation([c1, c2], split_by_locality=True, symmetry=sym)
        self.assertEqual(len(kept), 2)
        deduped = dedup_up_to_permutation([c1, c2], split_by_locality=False, symmetry=sym)
        self.assertEqual(len(deduped), 1)


if __name__ == "__main__":
    unittest.main()
