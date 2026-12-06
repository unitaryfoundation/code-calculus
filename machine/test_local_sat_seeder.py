"""Tests for machine/local_sat_seeder.py."""

import unittest

from machine.layout import layout_is_honest
from machine.layout_provider import locality_block
from machine.local_sat_seeder import (
    MIN_DISTANCE_SCREEN_MAX_N,
    SEEDS_FAMILY,
    synthesize_local_sat_seeds,
)
from machine.oracle import ORACLE_N_CEILING


class LocalSatSeederTests(unittest.TestCase):
    def test_2d_grid_synthesizes_valid_css_seed_with_unverified_distance(self):
        seeds = synthesize_local_sat_seeds(
            (3, 3),
            radius=1,
            min_weight=2,
            max_weight=4,
            min_k=1,
            count=2,
            solver="builtin",
        )
        self.assertGreaterEqual(len(seeds), 1)
        for seed in seeds:
            seed.state.validate()
            self.assertEqual(seed.n, 9)
            self.assertGreaterEqual(seed.k, 1)
            # Distance must remain [0, +inf) until verified.
            self.assertEqual(seed.ledger.full.lower, 0)
            self.assertIsNone(seed.ledger.full.upper)
            # Layout metadata is honest and compatible with layout_provider.locality_block.
            self.assertTrue(layout_is_honest(seed.layout["coordinates"], seed.layout["layers"]))
            self.assertTrue(seed.layout["metrics"]["honest"])
            self.assertTrue(seed.layout["metrics"]["planar"])
            self.assertEqual(seed.layout["provenance"]["family"], SEEDS_FAMILY)
            block = locality_block(seed.layout)
            self.assertEqual(len(block["coordinates"]), 9)
            self.assertEqual(block["layers"], 1)

    def test_3d_grid_synthesizes_honest_3d_seed(self):
        seeds = synthesize_local_sat_seeds(
            (2, 2, 2),
            radius=1,
            min_weight=2,
            max_weight=4,
            min_k=1,
            count=1,
            solver="builtin",
        )
        self.assertEqual(len(seeds), 1)
        seed = seeds[0]
        self.assertEqual(seed.n, 8)
        self.assertTrue(layout_is_honest(seed.layout["coordinates"], seed.layout["layers"]))
        self.assertFalse(seed.layout["metrics"]["planar"])
        self.assertEqual(seed.layout["metrics"]["locality_class"], "unrestricted")

    def test_witnesses_tighten_upper_endpoint_via_validate_witness(self):
        seeds = synthesize_local_sat_seeds(
            (2, 2),
            radius=1,
            min_weight=2,
            max_weight=4,
            min_k=1,
            count=1,
            solver="builtin",
        )
        self.assertEqual(len(seeds), 1)
        seed = seeds[0]
        # Find a non-trivial logical X operator by brute force on n=4 to test witness attachment.
        x_masks = [r.mask for r in seed.state.sector_rows("X")]
        z_masks = [r.mask for r in seed.state.sector_rows("Z")]
        from machine.priced_calculus import in_span
        witness_support = None
        for mask in range(1, 1 << seed.n):
            if all((mask & zm).bit_count() % 2 == 0 for zm in z_masks) and not in_span(mask, x_masks):
                witness_support = [q for q in range(seed.n) if (mask >> q) & 1]
                break
        self.assertIsNotNone(witness_support)
        with_wit = synthesize_local_sat_seeds(
            (2, 2),
            radius=1,
            min_weight=2,
            max_weight=4,
            min_k=1,
            count=1,
            witnesses={"X": [witness_support]},
            solver="builtin",
        )
        self.assertEqual(with_wit[0].ledger.sector["X"].upper, len(witness_support))
        self.assertEqual(with_wit[0].ledger.full.lower, 0)

    def test_unsatisfiable_constraints_return_empty_list(self):
        # radius=0 means neighborhoods of size 1, incompatible with min_weight=3.
        seeds = synthesize_local_sat_seeds(
            (2, 2),
            radius=0,
            min_weight=3,
            max_weight=4,
            solver="builtin",
        )
        self.assertEqual(seeds, [])


class MinDistanceScreenTests(unittest.TestCase):
    """``min_distance`` screens only seeds the oracle can settle."""

    def test_large_grid_is_dropped_unless_unscreened_is_allowed(self):
        # 3 x 7 = 21 qubits, above the oracle's ceiling: the screen used to
        # call the oracle anyway and raise OracleTooLarge. It cannot run, so
        # by default nothing passes it; allow_unscreened returns the seeds,
        # marked as unscreened.
        self.assertGreater(21, ORACLE_N_CEILING)
        self.assertEqual(synthesize_local_sat_seeds(
            (3, 7), radius=1, count=1, min_distance=1), [])
        seeds = synthesize_local_sat_seeds((3, 7), radius=1, count=1,
                                           min_distance=1,
                                           allow_unscreened=True)
        self.assertTrue(seeds)
        for seed in seeds:
            self.assertEqual(seed.n, 21)
            self.assertFalse(seed.distance_screened)

    def test_small_grid_is_screened(self):
        seeds = synthesize_local_sat_seeds((4, 4), radius=1, count=1,
                                           min_distance=1)
        self.assertTrue(seeds)
        self.assertLessEqual(seeds[0].n, MIN_DISTANCE_SCREEN_MAX_N)
        self.assertTrue(seeds[0].distance_screened)

    def test_k0_seed_is_skipped_not_compared_with_none(self):
        # min_k=0 admits k = 0 seeds, whose oracle distance is None; the
        # screen used to raise TypeError comparing it with min_distance. On
        # this grid the first seeds are k = 0, so seeds with k > 0 coming
        # back shows the k = 0 ones were skipped, not that none existed.
        unfiltered = synthesize_local_sat_seeds((2, 3), radius=1, min_k=0,
                                                count=4)
        self.assertTrue(any(seed.k == 0 for seed in unfiltered))
        seeds = synthesize_local_sat_seeds((2, 3), radius=1, min_k=0,
                                           min_distance=1, count=4)
        self.assertTrue(seeds)
        self.assertTrue(all(seed.k > 0 and seed.distance_screened
                            for seed in seeds))

    def test_without_min_distance_nothing_is_screened(self):
        seeds = synthesize_local_sat_seeds((4, 4), radius=1, count=1)
        self.assertTrue(seeds)
        self.assertFalse(seeds[0].distance_screened)


if __name__ == "__main__":
    unittest.main()
