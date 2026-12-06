"""Pinned-replay snapshot check (deliverable 3)."""

import hashlib
import os
import unittest

HERE = os.path.dirname(os.path.abspath(__file__))

PINNED_SHA256 = "319e34564254e8995121d513b8eb667d4eb49d6ef1a324a3cff90961596a6796"
REPLAY_PATH = os.path.join(HERE, "experiments", "pinned_challenge_replay.json")


class PinnedReplayTests(unittest.TestCase):
    def test_pinned_replay_hash_unchanged(self):
        with open(REPLAY_PATH, "rb") as f:
            actual = hashlib.sha256(f.read()).hexdigest()
        if actual != PINNED_SHA256:
            raise AssertionError(
                "the pinned report changed and requires an explicit, disjoint PR to re-pin: "
                "expected %s, got %s" % (PINNED_SHA256, actual)
            )


if __name__ == "__main__":
    unittest.main()
