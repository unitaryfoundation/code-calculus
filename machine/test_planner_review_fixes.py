"""Regression tests for planner constructor screening and diagnostics fixes."""

import unittest

from machine.intervals import DistanceLedger, Interval
from machine.planner import bounded_sector_search, constructor_candidates, plan
from machine.priced_calculus import CodeState, Malformed, Row

HGP_REP = {"constructor": "L-HGP", "H1": [[1, 1]], "H2": [[1, 1]]}
NON_SURVIVED = ("apply_fail", "bare_qubit", "k_zero", "disconnected", "derive_fail",
                "min_upper", "deep_refuted", "screened", "dominated",
                "over_budget", "survived")


class PlannerScreeningAndDiagnosticsTests(unittest.TestCase):
    def _state(self):
        return CodeState(
            (0, 1, 2, 3),
            (Row("a1", "X", (0, 1, 2, 3)), Row("b1", "Z", (0, 1, 2, 3))),
            frozenset({"a1", "b1"}),
        )

    def test_disconnected_constructor_screened_when_include_disconnected_false(self):
        state = self._state()
        ledger = DistanceLedger(
            Interval(2, 2),
            {"X": Interval(2, 2), "Z": Interval(2, 2)},
        )
        res = bounded_sector_search(
            state,
            ledger,
            "X",
            target=3,
            max_depth=1,
            budget=1,
            sector_swap=False,
            include_disconnected=False,
            constructor_specs=[
                {"constructor": "L-FREE", "qubits": [0, 1]},
                {"constructor": "L-FREE", "qubits": [0]},
            ],
        )
        # Disconnected L-FREE([0, 1]) must be screened out before consuming budget,
        # so the second (1-qubit connected) spec is still evaluated within budget=1.
        records = res["constructor_candidates"]
        self.assertEqual(len(records), 2)
        self.assertFalse(records[0]["connected"])
        self.assertEqual(records[0]["screened"], "disconnected")
        self.assertTrue(records[1]["connected"])
        self.assertNotIn("screened", records[1])

    def _entry(self, spec):
        ledger = DistanceLedger(
            Interval(2, 2),
            {"X": Interval(2, 2), "Z": Interval(2, 2)},
        )
        return constructor_candidates(self._state(), ledger, [spec], target=3,
                                      objective="distance",
                                      target_sector="X")[0]

    def test_refused_ledger_input_is_not_a_failed_derivation(self):
        entry = self._entry(dict(HGP_REP, constructor_cell={
            "constructor": "L-HGP", "d2": 2, "source": "bad"}))
        self.assertTrue(entry["derived"])
        self.assertIn("ledger_refused", entry)
        self.assertNotIn("candidate", entry)
        self.assertNotIn("reason", entry)

    def test_failed_derivation_keeps_its_reason(self):
        entry = self._entry(dict(HGP_REP, H1="not a matrix",
                                 constructor_cell={"constructor": "L-HGP"}))
        self.assertFalse(entry["derived"])
        self.assertIn("reason", entry)
        self.assertNotIn("ledger_refused", entry)

    def test_supplied_interval_survives_a_second_ledger_input(self):
        interval = {"X": {"lower": 2, "upper": 2, "source": "test"}}
        alone = self._entry(dict(HGP_REP, intervals=interval))
        paired = self._entry(dict(HGP_REP, intervals=interval, lower_bounds={
            "Z": {"value": 1, "source": "test"}}))
        for entry in (alone, paired):
            x = entry["candidate"]["ledger"].sector["X"]
            self.assertEqual((x.lower, x.upper), (2, 2))

    def test_plan_refuses_a_ledger_with_zero_upper_endpoint(self):
        ledger = DistanceLedger(
            Interval(0, 0),
            {"X": Interval(0, 0), "Z": Interval(0, 0)},
        )
        with self.assertRaisesRegex(Malformed, "ledger"):
            plan(self._state(), ledger)

    def test_plan_does_not_double_count_e_local_hadamard_survived(self):
        state = CodeState(
            (0, 1, 2, 3),
            (Row("a1", "X", (0, 1, 2, 3)), Row("b1", "Z", (0, 1))),
            frozenset({"a1", "b1"}),
        )
        ledger = DistanceLedger(
            Interval(1, 2),
            {"X": Interval(3, 4), "Z": Interval(1, 2)},
        )
        diag = {}
        plan(
            state,
            ledger,
            target=3,
            sector_targeted=True,
            target_sector="Z",
            sector_swap=True,
            diagnostics=diag,
        )
        had = diag["E-LOCAL-HADAMARD"]
        self.assertEqual(had["enumerated"], 1)
        # Every enumerated swap is accounted for exactly once.
        self.assertEqual(sum(had[r] for r in NON_SURVIVED), had["enumerated"])


def _k_zero_state():
    """The valid [[4, 0]] state X(0,1,2,3), X(0,1), Z(0,1), Z(2,3)."""
    rows = (Row("a1", "X", (0, 1, 2, 3)), Row("a2", "X", (0, 1)),
            Row("b1", "Z", (0, 1)), Row("b2", "Z", (2, 3)))
    return CodeState((0, 1, 2, 3), rows, frozenset(r.id for r in rows))


def _open_ledger():
    return DistanceLedger(Interval(1, None),
                          {"X": Interval(1, None), "Z": Interval(1, None)})


GLUE_CERT = {"move_word_A": "U", "move_word_B": "U", "evidence": "test_seam"}
FILTER_COUNTERS = ("filtered_disconnected", "filtered_trivial",
                   "filtered_incompatible", "errors")


class PR864ReviewFollowUpTests(unittest.TestCase):
    """Follow-ups from a review of the planner."""

    def test_column_cnot_k_zero_child_is_counted_not_a_key_error(self):
        from machine.planner import DROP_REASONS
        diag = {}
        plan(_k_zero_state(), _open_ledger(), None,
             families=["C-COLUMN-CNOT"], diagnostics=diag, structural=False,
             reduce_display=False)
        cnot = diag["C-COLUMN-CNOT"]
        self.assertGreater(cnot["enumerated"], 0)
        self.assertEqual(cnot["k_zero"], cnot["enumerated"])
        for reason in DROP_REASONS:
            self.assertIn(reason, cnot)
        self.assertEqual(cnot["over_weight_cap"], 0)
        self.assertIsNone(cnot["blocking"])

    def test_every_on_demand_family_record_has_the_full_shape(self):
        from machine.planner import (new_applicability_record,
                                     new_family_record)
        template = set(new_applicability_record()["E-PEEL"])
        self.assertEqual(set(new_family_record()), template)
        self.assertEqual(set(new_family_record(over_weight_cap=0)),
                         template | {"over_weight_cap"})

    def test_local_hadamard_k_zero_child_is_dropped_once(self):
        from unittest import mock

        from machine import planner as planner_mod
        state = _k_zero_state()
        swap = {"applied": True, "state": state, "ledger": _open_ledger(),
                "operation": {"op": "E-LOCAL-HADAMARD", "qubits": [0]}}
        layout = {"coordinates": [[0, 0], [1, 0], [2, 0], [6, 0]]}
        diag = {}
        with mock.patch.object(planner_mod, "sector_swap_exploitation",
                               return_value=swap):
            plan(state, _open_ledger(), 3, sector_targeted=True,
                 target_sector="Z", sector_swap=True, diagnostics=diag,
                 layout=layout, max_radius=0)
        had = diag["E-LOCAL-HADAMARD"]
        self.assertEqual(had["enumerated"], 1)
        self.assertEqual(had["k_zero"], 1)
        self.assertEqual(had["locality"], 0)

    def _assert_accounting(self, res):
        self.assertEqual(
            len(res["filtered"]),
            sum(res["stats"][key] for key in FILTER_COUNTERS),
            [f["reason"] for f in res["filtered"]])

    def test_compositional_search_counts_every_filtered_record(self):
        from machine.planner import compositional_search
        from machine.test_compositional_search import (_four_qubit_css_code,
                                                       _rep_code)
        rep = _rep_code(3, sector="Z")
        css = _four_qubit_css_code()
        pool = [(rep, DistanceLedger.for_constructed(rep)),
                (css, DistanceLedger.for_constructed(css)),
                (rep, DistanceLedger.for_constructed(rep))]
        for options in ({}, {"seam_certificate": lambda *_: GLUE_CERT},
                        {"seam_checks": lambda _l, _r: []},
                        {"seam_checks": [("Z", (0, 1))]}):
            with self.subTest(options=sorted(options)):
                res = compositional_search(pool, **options)
                self.assertTrue(res["filtered"])
                self._assert_accounting(res)

    def test_e_glue_skips_are_incompatibilities(self):
        from machine.planner import compositional_search
        from machine.test_compositional_search import _rep_code
        rep = _rep_code(3, sector="Z")
        pool = [(rep, DistanceLedger.for_constructed(rep))] * 2
        for seam_checks, reason in (
                (lambda _l, _r: [], "no_seam_checks"),
                ([("Z", (0, 1))], "static_seam_checks_overlapping_namespaces")):
            with self.subTest(reason=reason):
                res = compositional_search(pool, operations=("E-GLUE",),
                                           seam_checks=seam_checks)
                self.assertEqual([f["reason"] for f in res["filtered"]],
                                 [reason])
                self.assertEqual(res["stats"]["filtered_incompatible"], 1)
                self._assert_accounting(res)

    def test_e_glue_filtered_child_keeps_sigma(self):
        from machine.planner import compositional_search
        from machine.test_compositional_search import _rep_code
        rep = _rep_code(3, sector="Z")
        pool = [(rep, DistanceLedger.for_constructed(rep))] * 2
        # A seam on the left parent only leaves the glued child disconnected.
        res = compositional_search(
            pool, operations=("E-GLUE",),
            seam_checks=lambda _l, _r: [("X", (0, 1, 2))],
            seam_certificate=lambda *_: GLUE_CERT)
        self.assertEqual([f["reason"] for f in res["filtered"]],
                         ["disconnected"])
        self.assertEqual(res["filtered"][0]["sigma"], {0: 3, 1: 4, 2: 5})
        self._assert_accounting(res)

    def test_e_glue_unrenamable_right_layout_records_layout_error(self):
        from machine.layout_provider import provide_layout
        from machine.planner import compositional_search
        from machine.test_compositional_search import _rep_code
        rep = _rep_code(3, sector="Z")
        pool = [
            {"state": rep, "ledger": DistanceLedger.for_constructed(rep),
             "layout": provide_layout(rep)},
            {"state": rep, "ledger": DistanceLedger.for_constructed(rep),
             "layout": {"coordinates": [[0, 0]]}},
        ]
        res = compositional_search(pool, operations=("E-GLUE",),
                                   seam_certificate=lambda *_: GLUE_CERT)
        self.assertEqual(len(res["candidates"]), 1)
        cand = res["candidates"][0]
        self.assertNotIn("layout", cand)
        self.assertIn("layout_error", cand)


if __name__ == "__main__":
    unittest.main()
