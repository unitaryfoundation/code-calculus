"""Designed-input samplers, two-block group covers and weight-aware pullbacks."""

import random
import unittest

from machine.composite_sources import PullbackSource, _even_partitions, _pullback_shape
from machine.constructor_samplers import classical_distance
from machine.constructors import construct
from machine.designed_samplers import (
    CYCLIC_CODES,
    DESIGNED,
    TwoBlockLiftSource,
    bb_form_specs,
    cyclic_parity_check,
    designed_source,
    girth6_shifts,
    has_four_cycle,
)
from machine.intervals import DistanceLedger

BB72 = {"constructor": "L-GROUP-ALGEBRA", "group": [6, 6],
        "a": [(3, 0), (0, 1), (0, 2)], "b": [(0, 3), (1, 0), (2, 0)]}


class CyclicCodeTests(unittest.TestCase):

    def test_library_codes_have_their_stated_parameters(self):
        for name, (n, generator, d) in CYCLIC_CODES.items():
            H = cyclic_parity_check(n, generator)
            self.assertEqual(len(H), len(generator) - 1, name)
            if n <= 23:  # exhaustive distance is cheap up to here
                self.assertEqual(classical_distance(H, n), d, name)


class GirthTests(unittest.TestCase):

    def test_four_cycles_are_detected(self):
        self.assertTrue(has_four_cycle(7, [[0, 0], [0, 0]]))
        self.assertFalse(has_four_cycle(7, [[0, 0, 0], [0, 1, 3]]))

    def test_girth6_shifts_have_no_four_cycle(self):
        rng = random.Random(1)
        for l in (7, 11, 16):
            shifts = girth6_shifts(rng, l, 3, 4)
            self.assertIsNotNone(shifts)
            self.assertFalse(has_four_cycle(l, shifts))


class SamplerTests(unittest.TestCase):

    def test_bb_form_contains_the_72_qubit_code(self):
        specs = list(bb_form_specs(6, 6))
        self.assertEqual(len(specs), 6 * 15 * 6 * 15)
        self.assertIn(BB72, specs)
        self.assertEqual((construct(BB72)["state"].n(), construct(BB72)["state"].k()), (72, 12))

    def test_designed_sources_build_codes_with_logicals(self):
        for name in DESIGNED:
            source = designed_source(name, range(120, 300, 24), [])
            out = source.propose(3, beam=[], rng=random.Random(5))
            self.assertTrue(out, name)
            for candidate in out:
                candidate["state"].validate()
                self.assertGreaterEqual(candidate["state"].k(), 1)
                self.assertEqual(candidate["source"], name)


class LiftTests(unittest.TestCase):

    def test_lifts_of_a_kept_two_block_code_are_its_group_covers(self):
        result = construct(BB72)
        beam = [{"state": result["state"], "label": "bb72",
                 "ledger": DistanceLedger.for_constructed(result["state"]),
                 "provenance": {"constructor": "L-GROUP-ALGEBRA", "spec": BB72}}]
        source = TwoBlockLiftSource()
        out = source.propose(8, beam=beam, rng=random.Random(0))
        self.assertTrue(out)
        for candidate in out:
            self.assertEqual(candidate["state"].n(), 144)
            self.assertEqual(candidate["provenance"]["cover_of"], "bb72")
        # A second call does not re-enqueue the same parent.
        before = len(source.queue)
        source.propose(0, beam=beam, rng=random.Random(0))
        self.assertEqual(len(source.queue), before)


class PullbackTests(unittest.TestCase):

    def _factors(self):
        from machine.test_planner_reach import toric
        states = [toric(2), toric(3)]
        return [{"state": s, "ledger": DistanceLedger.for_constructed(s), "label": str(i)}
                for i, s in enumerate(states)]

    def test_predicted_shape_matches_the_built_pullback(self):
        factors = self._factors()
        left, right = factors[0]["state"], factors[1]["state"]
        parts1, parts2 = _even_partitions(left), _even_partitions(right)
        self.assertTrue(parts1 and parts2)
        self.assertEqual(len(parts1[0]), 1)  # the constant map comes first
        classes1, classes2 = parts1[0], parts2[0]
        n, weight = _pullback_shape(left, right, classes1, classes2)
        phi1 = {q: 0 for q in left.Q}
        phi2 = {q: 0 for q in right.Q}
        from machine.composite_sources import _free_code
        child = construct({"constructor": "A-PULLBACK", "left": left, "right": right,
                           "interface": _free_code(1), "phi1": phi1, "phi2": phi2})["state"]
        self.assertEqual(child.n(), n)
        self.assertLessEqual(max(len(r.support) for r in child.rows), weight)

    def test_pullbacks_respect_the_weight_cap(self):
        source = PullbackSource(self._factors(), max_n=500, weight_cap=12)
        out = source.propose(4, beam=[], rng=random.Random(2))
        for candidate in out:
            self.assertLessEqual(max(len(r.support) for r in candidate["state"].rows), 12)


if __name__ == "__main__":
    unittest.main()
