"""The challenge verifier adapter speaks the board modules' real contract.

`make_challenge_verifier` (machine/experiments/challenge_verifier_adapter.py)
was written against stub modules and crashed on the board's own
``heuristic_distance.estimate`` (``KeyError: 'distance'``): both board
verifiers read the claim from ``doc["distance"]["d"]`` and report per-side
blocks, not ``distance``/``witnesses``. The stub tests here mirror that
contract; the last class runs the real module when ``QLDPC_CHALLENGE_DIR``
names a checkout and numpy is installed.
"""

import importlib
import importlib.util
import os
import sys
import unittest

from machine.experiments.challenge_verifier_adapter import (
    make_challenge_verifier,
    state_to_challenge_doc,
)
from machine.intervals import validate_witness
from machine.oracle import exact_distances
from machine.seeder import seed_parents


def _sheaf_18():
    """The `[[18,2,3]]` `L-SHEAF` seed: small enough for the oracle."""
    parents = seed_parents(constructors=["L-SHEAF"], limit_per_constructor=2)
    state = parents[1]["state"]
    assert (state.n(), state.k()) == (18, 2)
    return state


class _Heuristic:
    """`estimate` as the board defines it; records the claims it was given."""

    def __init__(self, d, sides):
        self.d, self.sides, self.claims = d, sides, []

    def estimate(self, doc, **_kw):
        self.claims.append(int(doc["distance"]["d"]))
        return {"d_heuristic": self.d, "sides": self.sides}


class _Sat:
    """`certify` as the board defines it: per-side status, `d_exact`."""

    def __init__(self, statuses, witness=None):
        self.statuses, self.witness, self.claims = statuses, witness, []

    def certify(self, doc, **_kw):
        d = int(doc["distance"]["d"])
        self.claims.append(d)
        sides = {}
        for side, status in self.statuses.items():
            sides[side] = {"value": d, "exact": status == "UNSAT",
                           "status": status}
            if status == "SAT":
                sides[side]["witness"] = self.witness
        return {"d": d, "sides": sides,
                "d_exact": all(s == "UNSAT" for s in self.statuses.values())}


class StubContractTests(unittest.TestCase):
    def setUp(self):
        self.state = _sheaf_18()
        self.qs = list(self.state.Q)

    def test_doc_carries_the_claim_only_when_given(self):
        self.assertNotIn("distance", state_to_challenge_doc(self.state))
        self.assertEqual(state_to_challenge_doc(self.state, 3)["distance"],
                         {"d": 3})

    def test_heuristic_witnesses_are_read_from_sides(self):
        h = _Heuristic(3, {"X": {"lightest_found": 3, "witness": [0, 1, 2]}})
        out = make_challenge_verifier(heuristic_module=h)(self.state)
        self.assertEqual(h.claims, [self.state.n()])  # vacuous claim
        self.assertEqual(out["distance"], 3)
        self.assertEqual(out["witnesses"], {"X": self.qs[:3]})
        self.assertIsNone(out["passes"])

    def test_target_is_the_claim_and_a_lighter_find_fails_it(self):
        h = _Heuristic(2, {"Z": {"lightest_found": 2, "witness": [4, 5]}})
        out = make_challenge_verifier(target=3, heuristic_module=h)(self.state)
        self.assertEqual(h.claims, [3])
        self.assertIs(out["passes"], False)

    def test_weight_without_witness_still_bounds_the_distance(self):
        h = _Heuristic(4, {})
        out = make_challenge_verifier(heuristic_module=h)(self.state)
        self.assertEqual(out["distance"], 4)
        self.assertIsNone(out["witnesses"])

    def test_sat_unsat_at_target_passes(self):
        h = _Heuristic(3, {"X": {"lightest_found": 3, "witness": [0, 1, 2]}})
        s = _Sat({"X": "UNSAT", "Z": "UNSAT"})
        out = make_challenge_verifier(target=3, heuristic_module=h,
                                      sat_module=s)(self.state)
        self.assertEqual(s.claims, [3])
        self.assertIs(out["passes"], True)
        self.assertIn("sat_certify.certify", out["source"])

    def test_sat_without_target_certifies_the_heuristic_weight(self):
        h = _Heuristic(3, {"X": {"lightest_found": 3, "witness": [0, 1, 2]}})
        s = _Sat({"X": "UNSAT", "Z": "UNSAT"})
        out = make_challenge_verifier(heuristic_module=h,
                                      sat_module=s)(self.state)
        self.assertEqual(s.claims, [3])
        self.assertIsNone(out["passes"])
        self.assertTrue(out["source"].endswith("+exact"))

    def test_sat_refutation_fails_and_keeps_its_witness(self):
        h = _Heuristic(None, {})
        s = _Sat({"X": "SAT"}, witness=[6, 7])
        out = make_challenge_verifier(target=3, heuristic_module=h,
                                      sat_module=s)(self.state)
        self.assertIs(out["passes"], False)
        self.assertEqual(out["distance"], 2)
        self.assertEqual(out["witnesses"], {"X": [self.qs[6], self.qs[7]]})

    def test_a_raising_heuristic_is_recorded_not_raised(self):
        class Broken:
            @staticmethod
            def estimate(doc, **_kw):
                raise RuntimeError("boom")

        out = make_challenge_verifier(target=3, heuristic_module=Broken)(self.state)
        self.assertIsNone(out["passes"])
        self.assertIsNone(out["distance"])
        self.assertIn("heuristic_distance.estimate:error:RuntimeError", out["source"])

    def test_a_raising_certifier_is_recorded_not_raised(self):
        class Broken:
            @staticmethod
            def certify(doc, **_kw):
                raise ValueError("pairing set spans 1 of 2 logical classes")

        h = _Heuristic(3, {"X": {"lightest_found": 3, "witness": [0, 1, 2]}})
        out = make_challenge_verifier(target=3, heuristic_module=h,
                                      sat_module=Broken)(self.state)
        self.assertIsNone(out["passes"])
        self.assertEqual(out["distance"], 3)
        self.assertIn("sat_certify.certify:error:ValueError", out["source"])

    def test_sat_is_skipped_once_the_heuristic_refutes_the_target(self):
        h = _Heuristic(2, {"Z": {"lightest_found": 2, "witness": [4, 5]}})
        s = _Sat({"X": "UNSAT", "Z": "UNSAT"})
        out = make_challenge_verifier(target=3, heuristic_module=h,
                                      sat_module=s)(self.state)
        self.assertEqual(s.claims, [])
        self.assertIs(out["passes"], False)
        self.assertNotIn("sat_certify", out["source"])

    def test_sat_timeout_decides_nothing(self):
        h = _Heuristic(None, {})
        s = _Sat({"X": "TIMEOUT", "Z": "TIMEOUT"})
        out = make_challenge_verifier(target=3, heuristic_module=h,
                                      sat_module=s)(self.state)
        self.assertIsNone(out["passes"])
        self.assertIsNone(out["distance"])


_CHECKOUT = os.environ.get("QLDPC_CHALLENGE_DIR")
_VERIFY = os.path.join(_CHECKOUT, "verify") if _CHECKOUT else None
_REAL = bool(
    _VERIFY
    and os.path.exists(os.path.join(_VERIFY, "heuristic_distance.py"))
    and importlib.util.find_spec("numpy") is not None)


@unittest.skipUnless(_REAL, "needs QLDPC_CHALLENGE_DIR with verify/ and numpy")
class RealBoardModuleTests(unittest.TestCase):
    """The board's own `heuristic_distance` through the adapter."""

    @classmethod
    def setUpClass(cls):
        # Import the board's module without leaving it importable by name:
        # a later test in the same process asks `_load_optional` for
        # "heuristic_distance" and must not find it (CI ran both files in one
        # xdist worker). Snapshot sys.path and sys.modules, restore both.
        path_before = list(sys.path)
        modules_before = set(sys.modules)

        def _restore():
            sys.path[:] = path_before
            for name in set(sys.modules) - modules_before:
                del sys.modules[name]

        cls.addClassCleanup(_restore)
        sys.path.insert(0, _VERIFY)
        cls.module = importlib.import_module("heuristic_distance")

    def test_real_estimate_runs_and_its_witnesses_validate(self):
        state = _sheaf_18()
        exact = exact_distances(state)["d"]
        verifier = make_challenge_verifier(
            heuristic_module=self.module,
            heuristic_kwargs={"trials": 400, "seed": 0, "fast_trials": 0,
                              "fold_trials": 0})
        out = verifier(state)
        self.assertEqual(out["source"], "heuristic_distance.estimate")
        self.assertIsNotNone(out["distance"])
        self.assertGreaterEqual(out["distance"], exact)
        self.assertTrue(out["witnesses"])
        for side, labels in out["witnesses"].items():
            self.assertTrue(validate_witness(state, side, labels, len(labels)))


if __name__ == "__main__":
    unittest.main()
