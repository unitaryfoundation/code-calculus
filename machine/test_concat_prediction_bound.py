"""`predict_concat_params` never predicts a distance below the child's.

The frontier search skips a concatenation whose predicted ``(n, k, d, w)``
the board already dominates, so a predicted ``d`` below the true distance
drops exactly the children that could beat the board. The bound used to be
``d(outer) * d(inner)`` per sector, which holds only when the inner code
has one logical qubit: with ``k_in > 1`` an outer logical selects a specific
inner logical class, which can be heavier than the inner distance. The
prediction now also reads the outer ledger's witnesses through the
consecutive grouping these tests build.
"""

import unittest

from machine.compositional_pool import _concat_sector_upper, predict_concat_params
from machine.constructors import construct
from machine.intervals import DistanceLedger
from machine.oracle import exact_distances
from machine.planner import tighten_ledger_with_search
from machine.seeder import seed_parents
from machine.tower_prices import tower_level_data


def _with_ledger(state):
    ledger, _ = tighten_ledger_with_search(state, DistanceLedger.for_constructed(state))
    return state, ledger


def _concat(outer, inner):
    k_in = tower_level_data(inner)["k_in"]
    labels = list(outer.Q)
    groups = [tuple(labels[i:i + k_in]) for i in range(0, len(labels), k_in)]
    return construct({"constructor": "A-CONCAT", "outer": outer,
                      "inner": inner, "groups": groups})["state"]


class ConcatPredictionBoundTests(unittest.TestCase):
    def test_bootstrap_pair_is_not_under_predicted(self):
        # A-CONCAT of the [[12,2,2]] L-BOOTSTRAP preset with itself is a
        # [[72,2,5]] code: the board's SAT certifier (qldpc-challenge
        # verify/sat_certify.py) proves no logical lighter than 5 on either
        # side, and its heuristic finds a validated weight-5 logical (pre-v0.3.3
        # campaign K4, 2026-12-05). The old bound predicted d <= 4.
        boot = [p["state"] for p in seed_parents(
            constructors=["L-BOOTSTRAP"], limit_per_constructor=3)
            if (p["n"], p["k"]) == (12, 2)][0]
        state, ledger = _with_ledger(boot)
        self.assertEqual(tower_level_data(state)["k_in"], 2)
        n, k, d_upper, _w = predict_concat_params(state, ledger, state, ledger)
        self.assertEqual((n, k), (72, 2))
        self.assertGreaterEqual(d_upper, 5)
        # The class-weight bound alone gives 2 * 5 = 10; the outer ledger's
        # weight-2 witnesses select classes of weight 5 on one block.
        self.assertLess(d_upper, 10)

    def test_single_logical_inner_never_exceeds_the_product_bound(self):
        # k_in = 1: the only nonzero class is the inner distance, so the
        # class-weight bound is d(outer) * d(inner); the witness bound can
        # only lower it.
        outers = [p["state"] for p in seed_parents(
            constructors=["L-CLIFFORD-IMAGE", "L-SHEAF"],
            limit_per_constructor=1)]
        inner = construct({"constructor": "L-HGP",
                           "H1": [[1, 1, 0], [0, 1, 1]],
                           "H2": [[1, 1]]})["state"]
        self.assertEqual(tower_level_data(inner)["k_in"], 1)
        inner, inner_ledger = _with_ledger(inner)
        for outer in outers:
            outer, outer_ledger = _with_ledger(outer)
            pred = predict_concat_params(outer, outer_ledger, inner, inner_ledger)
            expected = min(outer_ledger.sector[s].upper * inner_ledger.sector[s].upper
                           for s in ("X", "Z"))
            self.assertLessEqual(pred[2], expected)

    def test_witness_bound_never_raises_the_class_weight_bound(self):
        # Over the small seeded pairs with k_in = 1, the prediction is never
        # larger than the class-weight bound used before the witness bound.
        small = []
        for parent in seed_parents(seed=0, limit_per_constructor=3):
            state = parent["state"]
            if state.k() > 0 and state.n() <= 12:
                small.append(_with_ledger(state))
        checked = 0
        for inner, inner_ledger in small:
            level = tower_level_data(inner)
            if level.get("status") != "computed" or level["k_in"] != 1:
                continue
            for outer, outer_ledger in small:
                pred = predict_concat_params(outer, outer_ledger, inner, inner_ledger)
                before = _concat_sector_upper(outer_ledger, level)
                if pred is None or before is None:
                    continue
                checked += 1
                self.assertIsNotNone(pred[2])
                self.assertLessEqual(pred[2], before)
        self.assertGreater(checked, 0)

    def test_prediction_bounds_every_small_seeded_child(self):
        # Every seeded pair whose child the oracle can settle.
        small = []
        for parent in seed_parents(seed=0, limit_per_constructor=3):
            state = parent["state"]
            if state.k() > 0 and state.n() <= 12:
                small.append(_with_ledger(state))
        checked = 0
        for outer, outer_ledger in small:
            for inner, inner_ledger in small:
                pred = predict_concat_params(outer, outer_ledger, inner, inner_ledger)
                if pred is None or pred[2] is None or pred[0] > 16:
                    continue
                exact = exact_distances(_concat(outer, inner))["d"]
                if exact is None:
                    continue
                checked += 1
                self.assertGreaterEqual(pred[2], exact)
        self.assertGreater(checked, 0)


if __name__ == "__main__":
    unittest.main()
