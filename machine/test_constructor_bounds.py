"""Tests for machine/constructor_bounds.py."""

import unittest

from machine.constructor_bounds import (
    enrich_constructor_spec,
    enrich_constructor_specs,
    hgp_constructor_cell,
    lifted_product_lower_bounds,
    monomial_lower_bounds,
    pp_scale_intervals,
)
from machine.constructors import construct
from machine.intervals import DistanceLedger
from machine.planner import constructor_candidates
from machine.priced_calculus import CodeState, Malformed


class ConstructorBoundsTests(unittest.TestCase):
    def test_hgp_enrichment_enables_planner_screening(self):
        # 3-bit repetition code H = [[1, 1, 0], [0, 1, 1]] has d=3, d^T=inf.
        rep3 = [[1, 1, 0], [0, 1, 1]]
        spec = {"constructor": "L-HGP", "H1": rep3, "H2": rep3}
        enriched = enrich_constructor_spec(spec, lift_witnesses=True)
        self.assertIn("constructor_cell", enriched)
        self.assertEqual(enriched["constructor_cell"]["d1"], 3)
        self.assertEqual(enriched["constructor_cell"]["d1_T"], "inf")

        res = construct(enriched)
        ledger = res["ledger"]
        self.assertEqual(ledger.full.lower, 3)
        self.assertEqual(ledger.full.upper, 3)
        self.assertEqual(ledger.decide(3), "certify")
        self.assertEqual(ledger.decide(4), "prune")
        # Consumer boundary: never promoted to proved.
        self.assertTrue(all(c.get("status") != "proved" for c in ledger.conditions))

        # Verify constructor_candidates screens the enriched constructor_spec instead of re-measure.
        parent = CodeState.from_challenge({"n": 2, "k": 0, "checks": {"X": [[0, 1]], "Z": [[0, 1]]}})
        parent_ledger = DistanceLedger.for_constructed(parent)
        entries = constructor_candidates(
            parent, parent_ledger, enrich_constructor_specs([spec]), 3, "frontier", None
        )
        self.assertEqual(len(entries), 1)
        self.assertEqual(entries[0]["candidate"]["verdict"], "certify")

    def test_monomial_enrichment_uses_monomial_distance_formula(self):
        # m=3, delta=<{0},{1},{2}>, gamma=<{}> -> [[7,1,3]] monomial code.
        spec = {
            "constructor": "L-MONOMIAL",
            "m": 3,
            "delta": [[0], [1], [2]],
            "gamma": [[]],
        }
        enriched = enrich_constructor_spec(spec, lift_witnesses=True)
        res = construct(enriched)
        self.assertEqual(res["ledger"].sector["Z"].lower, 3)
        self.assertEqual(res["ledger"].full.lower, 3)
        self.assertTrue(all(c.get("status") != "proved" for c in res["ledger"].conditions))

    def test_pp_scale_and_lifted_bounds_remain_conditional_inputs(self):
        iv = pp_scale_intervals(d_lo=4, d_hi=6, source="test-pp-scale")
        self.assertEqual(iv["d"]["lower"], 4)
        self.assertEqual(iv["d"]["upper"], 6)

        lb = lifted_product_lower_bounds(d_X=5, d_Z=7, source="test-lifted")
        self.assertEqual(lb["d"]["value"], 5)
        self.assertEqual(lb["X"]["value"], 5)
        self.assertEqual(lb["Z"]["value"], 7)

        # Direct HGP cell with explicit distances (no classical search needed).
        cell = hgp_constructor_cell([[1, 1]], [[1, 1]], d1=2, d2=2, d1_T="inf", d2_T="inf")
        self.assertIsNotNone(cell)
        self.assertEqual(cell["constructor"], "L-HGP")
        self.assertEqual(cell["d1"], 2)

    def test_hgp_enrichment_omits_cell_when_sector_has_no_finite_bound(self):
        # H1 = [[0, 1, 0]], H2 = [[1, 0], [1, 1]] gives d1=1 and d2=d1_T=d2_T="inf",
        # so the X sector has both bounds "inf"; enrichment must leave the cell off
        # rather than making a valid L-HGP spec fail construct().
        spec = {"constructor": "L-HGP", "H1": [[0, 1, 0]], "H2": [[1, 0], [1, 1]]}
        self.assertIsNone(hgp_constructor_cell(spec["H1"], spec["H2"]))
        enriched = enrich_constructor_spec(spec)
        self.assertNotIn("constructor_cell", enriched)
        res = construct(enriched)
        self.assertIn("state", res)
        self.assertEqual(DistanceLedger.for_constructed(res["state"]).full.lower, 0)

    def test_hgp_exceeding_max_classical_cols_raises_malformed(self):
        with self.assertRaises(Malformed):
            hgp_constructor_cell([[1, 0, 1]], [[1, 1]], max_classical_cols=2)

    def test_caller_supplied_bounds_require_source(self):
        with self.assertRaises(Malformed):
            pp_scale_intervals(d_lo=4)
        with self.assertRaises(Malformed):
            lifted_product_lower_bounds(d=5)
        with self.assertRaises(Malformed):
            enrich_constructor_spec({"constructor": "L-LIFTED"}, lifted_bounds={"d": 9})
        with self.assertRaises(Malformed):
            enrich_constructor_spec({"constructor": "PP-SCALE"}, pp_scale_bounds={"d_lo": 7})


if __name__ == "__main__":
    unittest.main()
