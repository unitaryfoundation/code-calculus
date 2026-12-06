"""The exact `E-PEEL` cell of spec/OPERATIONAL_SEMANTICS.md §4.61.

When e_q lies in the span of the displayed rows of the selected sector, a peel
at q preserves k, both sector distances, and the full distance, and the ledger
carries every interval unchanged. The premise is a rank test on the display;
nothing is supplied. The checks below compare the ledger with the exhaustive
oracle on small states; agreement is evidence, not proof.
"""

import json
import os
import sys
import unittest
from pathlib import Path

HERE = os.path.dirname(os.path.abspath(__file__))
EXP = os.path.join(HERE, "experiments")
for path in (EXP, HERE):
    if path not in sys.path:
        sys.path.insert(0, path)

import disentangling_peel as dp  # noqa: E402
from machine.oracle import exact_distances  # noqa: E402
from machine.priced_calculus import (  # noqa: E402
    CodeState,
    DistanceLedger,
    Interval,
    NoDerivation,
    Row,
    peel_unit_in_span,
)


def exact_ledger(state):
    ex = exact_distances(state)
    return DistanceLedger(
        Interval(ex["d"], ex["d"]),
        {"X": Interval(ex["X"], ex["X"]), "Z": Interval(ex["Z"], ex["Z"])},
        witnesses={},
    )


def unique_touch_state():
    """Q={0,1,2,3}; X rows {0,1,2}, {1,2}; Z row {1,2,3}. e_0 is the sum of the
    two X rows, and only {0,1,2} contains qubit 0, so the peel applies with no
    rebase. (d_X, d_Z) = (2, 1)."""
    return CodeState(
        (0, 1, 2, 3),
        (Row("a1", "X", (0, 1, 2)), Row("a2", "X", (1, 2)), Row("b1", "Z", (1, 2, 3))),
        frozenset(("a1", "a2", "b1")),
    )


def shared_touch_state():
    """Q={0,...,5}; X rows {0,1,2}, {0,3}, {0,1,2,3}; Z rows {1,2,4}, {4,5}.
    e_0 is the sum of the three X rows, and qubit 0 is in all of them, so the
    peel needs `P-REBASE` first. (d_X, d_Z) = (3, 1)."""
    return CodeState(
        (0, 1, 2, 3, 4, 5),
        (Row("a1", "X", (0, 1, 2)), Row("a2", "X", (0, 3)),
         Row("a3", "X", (0, 1, 2, 3)),
         Row("b1", "Z", (1, 2, 4)), Row("b2", "Z", (4, 5))),
        frozenset(("a1", "a2", "a3", "b1", "b2")),
    )


def witness_of_4_28():
    return CodeState(
        (0, 1, 2),
        (Row("a1", "X", (0, 1)), Row("b1", "Z", (0, 1, 2))),
        frozenset(("a1", "b1")),
    )


class ExactPeelCellTests(unittest.TestCase):
    def peel(self, state, qubit, sector, row_id, ledger=None, hypothesis=None,
             parent_state="same"):
        ledger = ledger or exact_ledger(state)
        child = state.peel(qubit, sector, row_id)
        out = ledger.propagate(
            {"op": "E-PEEL", "qubit": qubit, "sector": sector, "row_id": row_id},
            child, hypothesis=hypothesis,
            parent_state=state if parent_state == "same" else parent_state)
        return child, out

    def test_direct_peel_carries_every_interval(self):
        state = unique_touch_state()
        self.assertTrue(peel_unit_in_span(state, 0, "X"))
        child, out = self.peel(state, 0, "X", "a1")
        ex, ex_child = exact_distances(state), exact_distances(child)
        self.assertEqual((ex_child["X"], ex_child["Z"], ex_child["d"]),
                         (ex["X"], ex["Z"], ex["d"]))
        self.assertEqual(child.k(), state.k())
        self.assertEqual(out.sector["X"], Interval(ex["X"], ex["X"]))
        self.assertEqual(out.sector["Z"], Interval(ex["Z"], ex["Z"]))
        self.assertEqual(out.full, Interval(ex["d"], ex["d"]))
        self.assertTrue(any(c["cell"] == "E-PEEL unit in span" for c in out.conditions))

    def test_unpriced_rule_would_have_lost_the_bounds(self):
        # Without the parent state the cell cannot read its premise, and the
        # unpriced §4.28 rule applies: the selected upper endpoint resets and
        # the opposite lower drops by one. Sound, and strictly weaker.
        state = unique_touch_state()
        child, out = self.peel(state, 0, "X", "a1", parent_state=None)
        self.assertEqual(out.sector["X"].upper, None)
        self.assertEqual(out.sector["Z"].lower, 0)  # exact value 1
        self.assertFalse(any(c["cell"] == "E-PEEL unit in span" for c in out.conditions))

    def test_rebase_then_peel_carries_every_interval(self):
        state = shared_touch_state()
        self.assertTrue(peel_unit_in_span(state, 0, "X"))
        with self.assertRaises(NoDerivation):
            state.peel(0, "X", "a1")  # unique touch fails before the rebase
        rebased, child, operations = dp.disentangling_peel(state, 0, "X")
        ledger = exact_ledger(state)
        ledger = ledger.propagate(operations[0], rebased, parent_state=state)
        ledger = ledger.propagate(operations[1], child, parent_state=rebased)
        ex, ex_child = exact_distances(state), exact_distances(child)
        self.assertEqual((ex_child["X"], ex_child["Z"], ex_child["d"]),
                         (ex["X"], ex["Z"], ex["d"]))
        self.assertEqual(ledger.full, Interval(ex["d"], ex["d"]))
        self.assertEqual(ledger.sector["X"], Interval(ex["X"], ex["X"]))
        self.assertEqual(ledger.sector["Z"], Interval(ex["Z"], ex["Z"]))
        # Every surviving X row is a parent row with qubit 0 removed, and the
        # Z rows are untouched: no row gains weight.
        parent_x = [set(r.support) - {0} for r in state.sector_rows("X")]
        for row in child.sector_rows("X"):
            self.assertIn(set(row.support), parent_x)
        self.assertEqual(sorted(r.support for r in child.sector_rows("Z")),
                         sorted(r.support for r in state.sector_rows("Z")))

    def test_peel_price_is_refused_under_the_premise(self):
        state = unique_touch_state()
        with self.assertRaises(NoDerivation):
            self.peel(state, 0, "X", "a1",
                      hypothesis={"peel_price": {"w_avoid": 1, "evidence": "test"}})

    def test_without_the_premise_the_old_rule_applies(self):
        # §4.28's witness: e_2 is not in the Z span, and the peel moves
        # (d_X, d_Z) from (2, 1) to (1, 2). The exact carry would be unsound.
        state = witness_of_4_28()
        self.assertFalse(peel_unit_in_span(state, 2, "Z"))
        child, out = self.peel(state, 2, "Z", "b1")
        ex_child = exact_distances(child)
        self.assertEqual((ex_child["X"], ex_child["Z"]), (1, 2))
        self.assertFalse(any(c["cell"] == "E-PEEL unit in span" for c in out.conditions))
        self.assertEqual(out.sector["X"], Interval(1, 2))

    def test_graft_is_inapplicable_under_the_premise(self):
        # The premise forces every Z row to avoid q, and E-GRAFT needs a Z row
        # through q: the cell has no E-GRAFT instance.
        state = shared_touch_state()
        with self.assertRaises(NoDerivation):
            state.graft(0, "X", ["a1", "a2", "a3"])

    def test_rebase_matrix_is_none_without_the_premise(self):
        self.assertIsNone(dp.disentangle_rebase_matrix(witness_of_4_28(), 2, "Z"))


class ExperimentTests(unittest.TestCase):
    def test_random_instances(self):
        import random
        rng = random.Random(797)
        unit = dp.check_unit_regime(rng, 120)
        self.assertGreater(unit["instances"], 50)
        self.assertEqual(unit["graft_refused"], unit["instances"])
        pair = dp.check_pair_regime(rng, 40)
        self.assertGreater(pair["instances"], 10)

    def test_pair_regime_can_lower_the_distance(self):
        # |S| = 2 keeps k and row weights but not the distance: S = {0, 2} is
        # the sum of the last two X rows, and d falls from 2 to 1.
        xs = [{0, 2, 3, 4}, {0, 1, 2, 4}, {1, 4}]
        zs = [{0, 1, 2, 3, 4}]
        parent, before = dp._distances_from_sets(range(5), xs, zs)
        child_x, child_z = dp.two_step_composite(xs, zs, 0, 2)
        child, after = dp._distances_from_sets(
            [1, 2, 3, 4], [r for r, _ in child_x], [r for r, _ in child_z])
        self.assertEqual(child.k(), parent.k())
        self.assertEqual((before["d"], after["d"]), (2, 1))
        for row, source in child_x:
            self.assertLessEqual(len(row), len(xs[source]))
        for row, source in child_z:
            self.assertLessEqual(len(row), len(zs[source]))


@unittest.skipUnless(
    os.environ.get("QLDPC_CHALLENGE_DIR")
    and (Path(os.environ["QLDPC_CHALLENGE_DIR"]) / "codes" / "957-105-4.json").exists(),
    "QLDPC_CHALLENGE_DIR has no codes/ checkout",
)
class ChallengeInstanceTests(unittest.TestCase):
    def test_944_reduction_is_not_in_the_unit_regime(self):
        # No qubit of [[957,105,4]] (or of the reduced [[944,105,4]]) has e_q
        # in either sector's row space, so the 13 reductions of
        # the development note on that entry all used |S| >= 2 and are not priced by §4.61.
        root = Path(os.environ["QLDPC_CHALLENGE_DIR"])
        for name in ("957-105-4.json", "944-105-4.json"):
            document = json.loads((root / "codes" / name).read_text())
            state = CodeState.from_challenge(document)
            for sector in ("X", "Z"):
                self.assertFalse(any(peel_unit_in_span(state, q, sector)
                                     for q in state.Q), (name, sector))


if __name__ == "__main__":
    unittest.main()
