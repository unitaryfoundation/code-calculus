"""Factor witnesses through the `E-GLUE` seam (unblocked half).

The glued code is the direct sum with seam checks added, so a factor's
witness is a candidate upper bound in the child and nothing more: an X seam
check can anticommute with a factor's Z witness, and a seam row can pull a
factor witness into the glued span. `DistanceLedger.glue` carries both
factors' witnesses into the child and keeps those that revalidate there
(`spec/JUDGMENT_LAYER.md` §2c), which is the instance-wise reading of the
seam equality recorded in `spec/OPERATIONAL_SEMANTICS.md` §4.31: a surviving
minimum-weight Z witness closes the Z interval, and every upper endpoint,
the Z sector's included, comes from surviving witnesses. The seam
certificate sets no endpoint (`spec/JUDGMENT_LAYER.md` §2e, maintainer
decision 2026-12-05).
"""

import itertools
import random
import unittest

from machine.constructors import lift_glue_witnesses
from machine.glue_class_pairs import random_css, random_seams
from machine.oracle import exact_distances
from machine.priced_calculus import (
    CodeState,
    DistanceLedger,
    Interval,
    NoDerivation,
    Row,
    apply_operation,
    validate_witness,
)
from machine.witness_search import coset_witness

# A supplied seam certificate. The consumer checks its shape and move-word
# equality only and requires it for admission; it is recorded evidence for
# the family-level reading of `spec/OPERATIONAL_SEMANTICS.md` §4.31 and sets
# no ledger endpoint (`spec/JUDGMENT_LAYER.md` §2e).
CERTIFICATE = {"move_words": ["UD", "UD"], "evidence": "test seam"}


def contains(interval, value):
    """Whether a distance value (None for +inf) lies in an interval whose
    upper endpoint None means +inf."""
    if value is None:
        return interval.upper is None
    return interval.lower <= value and (interval.upper is None
                                        or value <= interval.upper)


def minimum_witnesses(state, side):
    """Every minimum-weight `side` logical of a small state, by enumeration."""
    for weight in range(1, len(state.Q) + 1):
        found = []
        for support in itertools.combinations(state.Q, weight):
            try:
                validate_witness(state, side, support, weight)
            except NoDerivation:
                continue
            found.append(support)
        if found:
            return weight, found
    return None, []


def exact_ledger(state):
    """The state's exact ledger carrying all its minimum-weight witnesses."""
    weights = {}
    witnesses = {}
    for side in ("X", "Z"):
        weights[side], witnesses[side] = minimum_witnesses(state, side)
    ledger = DistanceLedger(Interval(min(weights.values()), min(weights.values())),
                            {side: Interval(weights[side], weights[side])
                             for side in ("X", "Z")})
    for side in ("X", "Z"):
        for support in witnesses[side]:
            ledger.record_witness(state, side, support, source="factor minimum")
    return ledger


def factor(labels, row_id):
    """A two-qubit factor with one Z row on both qubits: k = 1, d_X = 2, d_Z = 1."""
    a, b = labels
    state = CodeState((a, b), (Row(row_id, "Z", (a, b)),), frozenset((row_id,)))
    state.validate()
    return state


def ledger_for(state, z_upper=1):
    """The factor's exact ledger with its two minimum-weight witnesses."""
    a, b = state.Q
    ledger = DistanceLedger(Interval(1, 1), {"X": Interval(2, 2), "Z": Interval(1, z_upper)})
    ledger.record_witness(state, "X", (a, b), source="factor X witness")
    ledger.record_witness(state, "Z", (a,), source="factor Z witness")
    return ledger


class GlueWitnessTransportTests(unittest.TestCase):
    def setUp(self):
        self.left = factor((0, 1), "b1")
        self.right = factor((2, 3), "b2")

    def glue(self, seam, z_upper=1):
        left_ledger = ledger_for(self.left, z_upper)
        right_ledger = ledger_for(self.right, z_upper)
        operation = {"op": "E-GLUE", "right_state": self.right,
                     "seam_checks": [seam], "seam_certificate": CERTIFICATE}
        child = apply_operation(self.left, operation)
        operation["right_ledger"] = right_ledger
        return child, left_ledger.propagate(operation, child)

    def test_an_x_seam_keeps_the_x_witnesses_and_drops_the_z_witnesses(self):
        child, ledger = self.glue(("X", [0, 1, 2, 3]))
        self.assertEqual(sorted(w["support"] for w in ledger.witnesses["X"]),
                         [[0, 1], [2, 3]])
        self.assertEqual(ledger.witnesses["Z"], [])
        for witness in ledger.witnesses["X"]:
            validate_witness(child, "X", tuple(witness["support"]), witness["value"])
            self.assertEqual(witness["source"],
                             "factor witness revalidated in the glued child")
        # The X upper endpoint comes from the surviving factor witnesses, and
        # [2, 2] is the child's true d_X. No factor Z witness survives the X
        # seam and the seam certificate sets no endpoint (§2e), so the Z
        # upper endpoint stays +inf and the full upper endpoint is the X
        # witness's 2. Both intervals contain the true d_Z = d = 2 (next
        # test). Before the 2026-12-05 decision the certificate set the Z
        # upper endpoint to min(1, 1) = 1 here, giving Z and full intervals
        # [1, 1] that excluded the true distance.
        self.assertEqual(ledger.sector["X"], Interval(2, 2))
        self.assertEqual(ledger.sector["Z"], Interval(1, None))
        self.assertEqual(ledger.full, Interval(1, 2))

    def test_the_x_seam_endpoints_contain_the_oracle_distances(self):
        # The glued child is a [[4, 1, 2]] code. The seam X check on all four
        # qubits anticommutes with every weight-one Z logical of either factor
        # ({0}, {1}, {2}, {3}), so no minimum-weight factor Z logical survives
        # (OPERATIONAL_SEMANTICS.md §4.33(ii)) although the certificate's move
        # words are equal, and d_Z = 2 > min(d_A, d_B) = 1. The transported
        # intervals are sound: each contains the oracle value.
        child, ledger = self.glue(("X", [0, 1, 2, 3]))
        for qubit in (0, 1, 2, 3):
            with self.assertRaises(NoDerivation):
                validate_witness(child, "Z", (qubit,), 1)
        exact = exact_distances(child)
        self.assertEqual((exact["X"], exact["Z"], exact["d"]), (2, 2, 2))
        for side in ("X", "Z"):
            self.assertTrue(contains(ledger.sector[side], exact[side]), side)
        self.assertTrue(contains(ledger.full, exact["d"]))
        # Witness search in the child closes the Z interval at the oracle
        # value: a weight-two Z logical exists and validates there.
        support = coset_witness(child, "Z")
        self.assertEqual(len(support), exact["Z"])
        ledger.record_witness(child, "Z", support, source="coset search")
        self.assertEqual(min(w["value"] for w in ledger.witnesses["Z"]), exact["Z"])

    def test_the_certificate_alone_sets_no_z_upper_endpoint(self):
        # Exact factor ledgers ([1, 1] in Z) with no factor Z witness
        # recorded. The Z seam on {1, 2} keeps the weight-one Z logical {0}
        # alive, so d_Z = 1 in the child, but nothing validated in the child
        # says so: the Z upper endpoint stays +inf instead of being taken from
        # the certificate's equal move words.
        left_ledger = DistanceLedger(Interval(1, 1),
                                     {"X": Interval(2, 2), "Z": Interval(1, 1)})
        right_ledger = DistanceLedger(Interval(1, 1),
                                      {"X": Interval(2, 2), "Z": Interval(1, 1)})
        operation = {"op": "E-GLUE", "right_state": self.right,
                     "seam_checks": [("Z", [1, 2])], "seam_certificate": CERTIFICATE}
        child = apply_operation(self.left, operation)
        operation["right_ledger"] = right_ledger
        ledger = left_ledger.propagate(operation, child)
        self.assertEqual(ledger.sector["Z"], Interval(1, None))
        self.assertEqual(ledger.full, Interval(1, None))
        self.assertEqual(exact_distances(child)["Z"], 1)
        condition = [c for c in ledger.conditions
                     if c.get("cell") == "E-GLUE seam certificate"]
        self.assertEqual(len(condition), 1)
        self.assertFalse(condition[0]["sets_endpoint"])

    def test_a_z_seam_keeps_the_z_witnesses_and_drops_the_x_witnesses(self):
        child, ledger = self.glue(("Z", [1, 2]))
        self.assertEqual(sorted(w["support"] for w in ledger.witnesses["Z"]), [[0], [2]])
        self.assertEqual(ledger.witnesses["X"], [])
        for witness in ledger.witnesses["Z"]:
            validate_witness(child, "Z", tuple(witness["support"]), witness["value"])
        self.assertEqual(ledger.sector["X"], Interval(2, None))
        self.assertEqual(ledger.sector["Z"], Interval(1, 1))

    def test_a_surviving_minimum_z_witness_closes_the_z_interval_without_the_claim(self):
        # Both factors carry Z interval [1, +inf) and a weight-1 Z witness;
        # the certificate sets no endpoint in any case (§2e). The lower bound
        # min(1, 1) = 1 is sound by §4.31, the
        # witness {0} is still a Z logical of the glued child, and the two
        # together give d_Z = 1 for this instance: the instance-wise equality.
        child, ledger = self.glue(("Z", [1, 2]), z_upper=None)
        self.assertEqual(ledger.sector["Z"], Interval(1, 1))
        self.assertEqual(ledger.full, Interval(1, 1))
        self.assertIn([0], [w["support"] for w in ledger.witnesses["Z"]])
        validate_witness(child, "Z", (0,), 1)

    def test_without_a_child_state_no_witness_is_carried(self):
        left_ledger = ledger_for(self.left)
        right_ledger = ledger_for(self.right)
        merged = left_ledger.glue(right_ledger, seam_certificate=CERTIFICATE)
        self.assertEqual(merged.witnesses, {"X": [], "Z": []})
        # With no child state nothing can be revalidated, so every upper
        # endpoint is +inf (unknown); before 2026-12-05 the certificate set
        # the Z and full upper endpoints to min(1, 1) = 1 on this path.
        self.assertEqual(merged.sector["X"], Interval(2, None))
        self.assertEqual(merged.sector["Z"], Interval(1, None))
        self.assertEqual(merged.full, Interval(1, None))

    def test_a_seam_row_equal_to_a_factor_witness_absorbs_it(self):
        # A seam Z check on {0} alone is admissible (it commutes with every X
        # row, there are none, and lies outside the Z span). It becomes a
        # glued row, so the factor's Z witness {0} is now a stabilizer and is
        # dropped, while the other factor's Z witness {2} survives. Of the X
        # witnesses, {0, 1} meets the new Z row {0} in one qubit and is
        # dropped; {2, 3} is disjoint from it and survives.
        child, ledger = self.glue(("Z", [0]))
        self.assertEqual([w["support"] for w in ledger.witnesses["Z"]], [[2]])
        self.assertEqual([w["support"] for w in ledger.witnesses["X"]], [[2, 3]])
        validate_witness(child, "X", (2, 3), 2)
        self.assertEqual(ledger.sector["Z"], Interval(1, 1))
        self.assertEqual(ledger.sector["X"], Interval(2, 2))


class GlueEndpointSoundnessTests(unittest.TestCase):
    """Random small glues: the transported endpoints contain the oracle
    distances, and the Z upper endpoint reaches min(d_A, d_B) exactly when a
    minimum-weight factor Z logical survives (§4.33(ii))."""

    def test_transported_endpoints_contain_the_oracle_distances(self):
        rng = random.Random(20261205)
        checked = 0
        old_rule_excluded = 0
        closed_by_survivor = 0
        for _ in range(1200):
            size_a = rng.randint(2, 4)
            size_b = rng.randint(2, 4)
            labels_a = list(range(size_a))
            labels_b = list(range(size_a, size_a + size_b))
            left = random_css(rng, labels_a, "ab")
            right = random_css(rng, labels_b, "cd")
            if (minimum_witnesses(left, "Z")[0] is None
                    or minimum_witnesses(right, "Z")[0] is None):
                continue
            seams = random_seams(rng, left, right, rng.randint(1, 3))
            if not seams:
                continue
            operation = {"op": "E-GLUE", "right_state": right,
                         "seam_checks": seams, "seam_certificate": CERTIFICATE}
            child = apply_operation(left, operation)
            exact = exact_distances(child)
            if exact["Z"] is None:
                continue
            left_ledger = exact_ledger(left)
            right_ledger = exact_ledger(right)
            operation["right_ledger"] = right_ledger
            ledger = left_ledger.propagate(operation, child)
            for side in ("X", "Z"):
                self.assertTrue(contains(ledger.sector[side], exact[side]),
                                (side, seams, ledger.sector[side], exact[side]))
            self.assertTrue(contains(ledger.full, exact["d"]),
                            (seams, ledger.full, exact["d"]))
            factor_min = min(left_ledger.sector["Z"].upper,
                             right_ledger.sector["Z"].upper)
            # Every minimum-weight factor Z logical is carried, and survival
            # depends only on the class (§4.33, Claim 2 step 1), so the Z
            # interval closes at the factor minimum iff the oracle says the
            # equality holds.
            self.assertEqual(ledger.sector["Z"].upper == factor_min,
                             exact["Z"] == factor_min, seams)
            if exact["Z"] == factor_min:
                closed_by_survivor += 1
            else:
                # The pre-2026-12-05 rule set the Z upper endpoint to the
                # factor minimum here, below the true distance.
                old_rule_excluded += 1
            checked += 1
        self.assertGreater(checked, 100)
        self.assertGreater(closed_by_survivor, 0)
        self.assertGreater(old_rule_excluded, 0)


class LiftGlueWitnessesTests(unittest.TestCase):
    def setUp(self):
        self.left = factor((0, 1), "b1")
        self.right = factor((2, 3), "b2")

    def test_lift_glue_witnesses_filters_anticommuting_and_stabilizer_absorbed(self):
        # X seam check {0, 1, 2, 3} commutes with X witnesses {0, 1}, {2, 3}
        # and anticommutes with Z witnesses {0}, {2}.
        lifted = lift_glue_witnesses(
            self.left, self.right, seam_checks=[("X", [0, 1, 2, 3])]
        )
        self.assertEqual([w["support"] for w in lifted["X"]], [[0, 1], [2, 3]])
        self.assertEqual(lifted["Z"], [])
        child = apply_operation(
            self.left,
            {"op": "E-GLUE", "right_state": self.right,
             "seam_checks": [("X", [0, 1, 2, 3])]},
        )
        for w in lifted["X"]:
            validate_witness(child, "X", tuple(w["support"]), w["value"])

        # Z seam check {0} absorbs Z witness {0} into stabilizer span and
        # anticommutes with X witness {0, 1}, leaving Z:{2}, {3} and X:{2, 3}.
        lifted_z = lift_glue_witnesses(
            self.left, self.right, seam_checks=[("Z", [0])]
        )
        self.assertEqual([w["support"] for w in lifted_z["Z"]], [[2], [3]])
        self.assertEqual([w["support"] for w in lifted_z["X"]], [[2, 3]])

    def test_lift_glue_witnesses_never_elevates_lower_bounds_and_tightens_upper(self):
        left_ledger = DistanceLedger(
            Interval(0, None), {"X": Interval(0, None), "Z": Interval(0, None)}
        )
        right_ledger = DistanceLedger(
            Interval(0, None), {"X": Interval(0, None), "Z": Interval(0, None)}
        )
        seam = ("Z", [1, 2])
        operation = {
            "op": "E-GLUE",
            "right_state": self.right,
            "seam_checks": [seam],
            "seam_certificate": CERTIFICATE,
            "right_ledger": right_ledger,
            "lift_witnesses": True,
        }
        child = apply_operation(self.left, operation)
        propagated = left_ledger.propagate(
            operation, child, parent_state=self.left
        )
        # Lower endpoints stay 0 (uncertified); Z upper tightens to 1 via lifted witness.
        self.assertEqual(propagated.full.lower, 0)
        self.assertEqual(propagated.sector["X"].lower, 0)
        self.assertEqual(propagated.sector["Z"].lower, 0)
        self.assertEqual(propagated.sector["Z"].upper, 1)
        self.assertEqual(propagated.full.upper, 1)
        for w in propagated.witnesses["Z"]:
            validate_witness(child, "Z", tuple(w["support"]), w["value"])


if __name__ == "__main__":
    unittest.main()
