"""K6 allocation benchmark: scheduling and summary logic.

These tests exercise the bookkeeping of the ``k6`` subcommand of
``machine/experiments/v033_campaign_pilot.py`` on synthetic queues. They need
no board checkout and run no verifier.
"""

import unittest

from machine.experiments.v033_campaign_pilot import (
    k6_allocate,
    k6_family_queues,
    k6_seed_metrics,
    summarize_k6,
)


def _family(name, size):
    """One synthetic parent batch with ``size`` re-measure candidates."""
    cands = [{"id": "c%d" % i, "rank": i, "verdict": "re-measure",
              "operation": {"op": "C-DELETE-CHECK"}} for i in range(size)]
    export = {"parent": {"digest": "digest-" + name}, "candidates": cands}
    return {"family": name, "export": export,
            "queue": [(c, {"index": i}) for i, c in enumerate(cands)]}


def _evaluate(rewarding):
    def evaluate(batch, cand, _res):
        hit = batch["family"] in rewarding
        return {"point": [10, 1, 3, int(cand["rank"])], "admissible": hit,
                "strict": hit, "meets_target": hit,
                "reward": 1.0 if hit else 0.0}
    return evaluate


class K6AllocationTests(unittest.TestCase):
    def test_family_queue_interleaves_parents_in_planner_order(self):
        a1, a2 = _family("A", 3), _family("A", 1)
        a2["export"]["parent"]["digest"] = "digest-A2"
        queues = k6_family_queues([a1, a2, _family("B", 0)])
        self.assertEqual(sorted(queues), ["A"])  # an empty family has no queue
        order = [(b["export"]["parent"]["digest"], c["id"])
                 for b, c, _ in queues["A"]]
        self.assertEqual(order, [("digest-A", "c0"), ("digest-A2", "c0"),
                                 ("digest-A", "c1"), ("digest-A", "c2")])

    def test_fixed_split_is_equal_and_passes_on_unused_share(self):
        queues = k6_family_queues([_family("A", 10), _family("B", 10),
                                   _family("C", 1)])
        calls = k6_allocate(queues, 9, "fixed", _evaluate(set()),
                            family_order=["A", "B", "C"])
        self.assertEqual(len(calls), 9)
        self.assertEqual(k6_seed_metrics(calls)["calls_by_family"],
                         {"A": 4, "B": 4, "C": 1})
        # The budget never exceeds the pool.
        self.assertEqual(len(k6_allocate(queues, 50, "fixed",
                                         _evaluate(set()))), 21)

    def test_ucb_moves_budget_toward_the_rewarding_family(self):
        queues = k6_family_queues([_family("A", 40), _family("B", 40)])
        fixed = k6_allocate(queues, 30, "fixed", _evaluate({"B"}),
                            family_order=["A", "B"])
        ucb = k6_allocate(queues, 30, "ucb", _evaluate({"B"}),
                          family_order=["A", "B"])
        self.assertEqual(len(fixed), len(ucb))  # equal verifier budget
        self.assertEqual(k6_seed_metrics(fixed)["calls_by_family"]["B"], 15)
        self.assertGreater(k6_seed_metrics(ucb)["calls_by_family"]["B"], 20)
        with self.assertRaises(ValueError):
            k6_allocate(queues, 1, "greedy", _evaluate(set()))

    def test_seed_metrics_count_distinct_points_per_call(self):
        calls = [
            {"family": "A", "point": [8, 2, 2, 4], "admissible": True,
             "strict": True, "meets_target": True},
            {"family": "A", "point": [8, 2, 2, 4], "admissible": True,
             "strict": True, "meets_target": True},
            {"family": "B", "point": [9, 1, 3, 6], "admissible": True,
             "strict": False, "meets_target": False},
            {"family": "B", "point": [9, 0, None, 6], "admissible": False,
             "strict": False, "meets_target": False},
        ]
        m = k6_seed_metrics(calls)
        self.assertEqual(m["calls"], 4)
        self.assertEqual(m["strict"], [(8, 2, 2, 4)])
        self.assertEqual(m["strict_per_call"], 0.25)
        self.assertEqual(m["admissible_per_call"], 0.5)
        self.assertEqual(m["meets_target_per_call"], 0.5)
        self.assertEqual(k6_seed_metrics([])["strict_per_call"], 0.0)

    @staticmethod
    def _report(fixed, ucb):
        def alloc(v):
            return {"strict_per_call": v, "admissible_per_call": v,
                    "meets_target_per_call": v, "calls": 10}
        return {"seeds": [{"seed": i, "violations": [],
                           "allocations": {"fixed": alloc(f),
                                           "ucb": alloc(u)}}
                          for i, (f, u) in enumerate(zip(fixed, ucb))]}

    def test_summary_recommends_ucb_only_beyond_the_spread(self):
        clear = summarize_k6(self._report([0.1, 0.2, 0.1, 0.2, 0.1],
                                          [0.5, 0.6, 0.5, 0.6, 0.5]))
        self.assertAlmostEqual(clear["gain"], 0.4)
        self.assertGreater(clear["gain"], clear["spread"])
        self.assertEqual(clear["recommendation"], "ucb")
        self.assertAlmostEqual(
            clear["per_allocation"]["fixed"]["strict_per_call"]["mean"], 0.14)

        noisy = summarize_k6(self._report([0.0, 0.4, 0.0, 0.4, 0.0],
                                          [0.1, 0.5, 0.1, 0.5, 0.1]))
        self.assertAlmostEqual(noisy["gain"], 0.1)
        self.assertLess(noisy["gain"], noisy["spread"])
        self.assertEqual(noisy["recommendation"], "fixed")

        tie = summarize_k6(self._report([0.0] * 5, [0.0] * 5))
        self.assertEqual(tie["recommendation"], "fixed")
        self.assertTrue(tie["passed"])

    def test_summary_collects_violations(self):
        report = self._report([0.0], [0.0])
        report["seeds"][0]["violations"] = [{"violation": "I1: x"}]
        summary = summarize_k6(report)
        self.assertFalse(summary["passed"])
        self.assertEqual(summary["violations"], [{"violation": "I1: x",
                                                  "seed": 0}])


if __name__ == "__main__":
    unittest.main()
