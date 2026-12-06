"""Tests for machine/experiments/decision_router_benchmark.py."""

import unittest

from machine.decision_router import DecisionRouter, FixedAllocationBaseline
from machine.experiments.decision_router_benchmark import (
    UCBDecisionModel,
    run_benchmark,
)


class DecisionRouterBenchmarkTests(unittest.TestCase):
    def test_ucb_policy_plugs_into_decision_router_and_learns(self):
        ucb = UCBDecisionModel()
        router = DecisionRouter({"baseline": FixedAllocationBaseline(), "ucb": ucb}, default="ucb")
        self.assertEqual(router.backend_names(), ["baseline", "ucb"])

        report = run_benchmark(rounds=2, budget=2)
        self.assertIn("baseline", report["backends"])
        self.assertIn("ucb", report["backends"])
        self.assertGreater(report["ucb_arms_learned"], 0)
        for backend in ("baseline", "ucb"):
            bstats = report["backends"][backend]
            self.assertEqual(bstats["steps"], 4)
            self.assertGreaterEqual(bstats["compute_seconds"], 0.0)
            self.assertGreaterEqual(bstats["cumulative_regret"], 0.0)
            self.assertGreaterEqual(bstats["improvements_per_cpu_hour"], 0.0)


if __name__ == "__main__":
    unittest.main()
