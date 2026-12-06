"""The move-family registry (`machine/move_families.py`).

The registry is the one place a family is declared. `candidate_moves` and
`plan` dispatch through it: with no ``families`` the legacy keywords give the
same batches as before, and ``families`` selects by taxonomy ID, including
leaving a default family out.
"""

import unittest
from collections import Counter

from machine.move_families import (
    BY_ID,
    DEFAULT_FAMILIES,
    FAMILIES,
    resolve_families,
)
from machine.planner import candidate_moves, plan
from machine.priced_calculus import Malformed
from machine.test_planner_reach import ledger, toric


def _ops(state, **kwargs):
    return [op for op in candidate_moves(state, **kwargs)]


def _families(state, **kwargs):
    return Counter(op["op"] for op in candidate_moves(state, **kwargs))


class RegistryTests(unittest.TestCase):

    def test_every_family_is_an_admitted_operation(self):
        import json
        import os
        here = os.path.dirname(os.path.abspath(__file__))
        with open(os.path.join(here, "operation_registry.json")) as fh:
            admitted = {op["id"] for op in json.load(fh)["operations"]}
        self.assertTrue(set(BY_ID) <= admitted)
        self.assertEqual(len(BY_ID), len(FAMILIES))

    def test_defaults_are_the_six_default_families(self):
        self.assertEqual(DEFAULT_FAMILIES, {
            "C-DELETE-CHECK", "E-PEEL", "E-PUNCTURE", "E-EXTEND", "E-GRAFT",
            "E-LOCAL-HADAMARD"})
        self.assertEqual(set(resolve_families(None)), DEFAULT_FAMILIES)

    def test_configurations_are_checked(self):
        self.assertEqual(resolve_families({"C-ADD-CHECK": {"budget": 4}}),
                         {"C-ADD-CHECK": {"max_weight": 8, "budget": 4}})
        for bad in ({"C-ADD-CHECK": {"budget": 0}},
                    {"C-ADD-CHECK": {"budgets": 3}},
                    {"C-ADD-CHECK": 7},
                    ["X-GAUGING"],
                    "E-PEEL"):
            with self.assertRaises(Malformed):
                resolve_families(bad)


class DispatchTests(unittest.TestCase):

    def test_legacy_keywords_give_the_same_batch_as_the_registry(self):
        state = toric(2)
        self.assertEqual(_ops(state), _ops(state, families=[
            "C-DELETE-CHECK", "E-PEEL", "E-PUNCTURE", "E-EXTEND", "E-GRAFT"]))
        self.assertEqual(
            _ops(state, add_check={"budget": 5}, rebase=True),
            _ops(state, families={
                "C-DELETE-CHECK": True, "E-PEEL": True, "E-PUNCTURE": True,
                "C-ADD-CHECK": {"budget": 5}, "E-EXTEND": True, "E-GRAFT": True,
                "P-REBASE": True}))

    def test_families_can_leave_a_default_family_out(self):
        state = toric(2)
        self.assertEqual(set(_families(state, families=["E-PEEL"])), {"E-PEEL"})
        self.assertEqual(_ops(state, families=[]), [])

    def test_plan_proposes_only_the_selected_families(self):
        state = toric(3)
        results = plan(state, ledger(0, 3), 2, families=["C-ADD-CHECK"],
                       structural=False, reduce_by_domination=False)
        self.assertTrue(results)
        self.assertEqual({r["operation"]["op"] for r in results}, {"C-ADD-CHECK"})
        legacy = plan(state, ledger(0, 3), 2, add_check=True,
                      structural=False, reduce_by_domination=False)
        self.assertIn("E-PEEL", {r["operation"]["op"] for r in legacy})


if __name__ == "__main__":
    unittest.main()
