"""The reduced-product closure experiment runs, and its committed report is its output.

`machine/experiments/reduced_product_closure.py` reads the pinned replay
snapshot and writes `reduced_product_closure.json`. Nothing ran it, so when
`DistanceLedger.decide` began refusing a target of 0 the generator crashed
before writing anything, and the committed report went stale unnoticed.
"""

import json
import os
import sys
import unittest

HERE = os.path.dirname(os.path.abspath(__file__))
EXPERIMENTS = os.path.join(HERE, "experiments")
if EXPERIMENTS not in sys.path:
    sys.path.insert(0, EXPERIMENTS)

import reduced_product_closure as closure  # noqa: E402

SNAPSHOT = os.path.join(EXPERIMENTS, "pinned_challenge_replay.json")
REPORT = os.path.join(EXPERIMENTS, "reduced_product_closure.json")


class ReducedProductClosureTests(unittest.TestCase):

    def test_targets_are_positive(self):
        self.assertTrue(closure.TARGETS)
        self.assertTrue(all(isinstance(t, int) and t >= 1 for t in closure.TARGETS))

    def test_committed_report_is_the_generator_output(self):
        with open(SNAPSHOT) as fh:
            result = closure.run(json.load(fh))
        with open(REPORT) as fh:
            committed = json.load(fh)
        self.assertEqual(json.loads(json.dumps(result, sort_keys=True)), committed)


if __name__ == "__main__":
    unittest.main()
