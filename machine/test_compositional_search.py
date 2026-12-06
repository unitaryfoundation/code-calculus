"""Tests for multi-parent compositional search."""

import unittest

from machine.constructors import (
    hypergraph_product,
    structural_profile,
)
from machine.intervals import DistanceLedger
from machine.layout import layout_is_honest
from machine.layout_provider import provide_layout
from machine.planner import (
    COMPOSITIONAL_OPERATIONS,
    compositional_search,
    tanner_connected,
)
from machine.state import CodeState, Malformed, Row


def _rep_code(n, sector="Z", offset=0):
    """Connected n-qubit repetition code on qubits offset..offset+n-1."""
    rows = tuple(
        Row("b%d" % (offset + i + 1), sector, (offset + i, offset + i + 1))
        for i in range(n - 1)
    )
    qs = tuple(range(offset, offset + n))
    return CodeState(qs, rows, frozenset(r.id for r in rows))


def _four_qubit_css_code(offset=0):
    """[[4, 2, 2]] CSS code on qubits offset..offset+3."""
    qs = tuple(range(offset, offset + 4))
    rows = (
        Row("b%d" % (offset + 1), "X", qs),
        Row("b%d" % (offset + 2), "Z", qs),
    )
    return CodeState(qs, rows, frozenset(r.id for r in rows))


class CompositionalSearchTests(unittest.TestCase):
    def test_tanner_connected_distinguishes_connected_and_disconnected(self):
        c = _rep_code(3)
        self.assertTrue(tanner_connected(c))

        left = _rep_code(2, offset=0)
        right = _rep_code(2, offset=10)
        dsum = CodeState.direct_sum(left, right)
        self.assertFalse(tanner_connected(dsum))
        self.assertFalse(structural_profile(dsum)["connected"])

    def test_product_and_concat_search_produce_connected_candidates(self):
        c1 = _rep_code(3, sector="Z")
        c2 = _four_qubit_css_code()
        pool = [
            (c1, DistanceLedger.for_constructed(c1)),
            (c2, DistanceLedger.for_constructed(c2)),
        ]
        res = compositional_search(pool, operations=("A-PRODUCT", "A-CONCAT"))
        ops = {cand["operation"]["op"] for cand in res["candidates"]}
        self.assertIn("A-PRODUCT", ops)
        self.assertIn("A-CONCAT", ops)
        for cand in res["candidates"]:
            self.assertTrue(cand["connected"])
            self.assertTrue(cand["tanner_connected"])
            self.assertGreater(cand["k"], 0)

    def test_pullback_and_pushout_search(self):
        c1 = _rep_code(3, sector="Z")
        c2 = _rep_code(2, sector="Z")
        pool = [
            (c1, DistanceLedger.for_constructed(c1)),
            (c2, DistanceLedger.for_constructed(c2)),
        ]
        res = compositional_search(pool, operations=("A-PULLBACK", "A-PUSHOUT"))
        ops = {cand["operation"]["op"] for cand in res["candidates"]}
        self.assertIn("A-PULLBACK", ops)
        self.assertIn("A-PUSHOUT", ops)
        for cand in res["candidates"]:
            self.assertTrue(cand["connected"])
            self.assertTrue(cand["tanner_connected"])

    def test_pushout_prefilter_records_refusals_not_errors(self):
        # Every qubit of [[4,2,2]] lies in an X row and a Z row, so any
        # one-qubit identification with it makes rows anticommute.
        rep = _rep_code(3, sector="Z")
        c422 = _four_qubit_css_code()
        pool = [(rep, DistanceLedger.for_constructed(rep)),
                (c422, DistanceLedger.for_constructed(c422))]
        res = compositional_search(pool, operations=("A-PUSHOUT",))
        self.assertEqual(res["candidates"], [])
        self.assertEqual(res["stats"]["errors"], 0)
        self.assertEqual([f["reason"] for f in res["filtered"]],
                         ["no_sector_compatible_qubit"])

        # A caller's subcode with a morphism whose pushout anticommutes.
        bare = CodeState((0,), (), frozenset())
        res = compositional_search(pool, operations=("A-PUSHOUT",),
                                   subcodes=[bare])
        self.assertEqual(res["stats"]["errors"], 0)
        self.assertEqual([f["reason"] for f in res["filtered"]],
                         ["pushout_rows_anticommute"])

        # A caller's subcode with no CSS morphism into [[4,2,2]].
        x1 = CodeState((0,), (Row("s1", "X", (0,)),), frozenset({"s1"}))
        res = compositional_search(pool, operations=("A-PUSHOUT",),
                                   subcodes=[x1])
        self.assertEqual([f["reason"] for f in res["filtered"]],
                         ["no_css_morphism"])

    def test_pushout_default_subcode_finds_a_compatible_qubit(self):
        # Qubit 0 of each parent lies in both sectors, so the identification
        # Q[0] -> Q[0] is refused; qubit 2 of each lies in Z rows only.
        def code(offset):
            qs = tuple(range(offset, offset + 4))
            rows = (Row("b%d" % (offset + 1), "X", (offset, offset + 1)),
                    Row("b%d" % (offset + 2), "Z", qs))
            return CodeState(qs, rows, frozenset(r.id for r in rows))

        left, right = code(0), code(10)
        pool = [(left, DistanceLedger.for_constructed(left)),
                (right, DistanceLedger.for_constructed(right))]
        res = compositional_search(pool, operations=("A-PUSHOUT",))
        self.assertEqual(len(res["candidates"]), 1)
        cand = res["candidates"][0]
        self.assertEqual((cand["psi1"], cand["psi2"]), ({0: 2}, {0: 12}))
        self.assertEqual(cand["n"], 7)
        self.assertTrue(cand["tanner_connected"])

    def test_e_glue_search_with_certificate_and_composed_layout(self):
        left = _rep_code(3, sector="Z", offset=0)
        right = _rep_code(3, sector="Z", offset=10)
        lb_left = {
            "X": {"value": 1, "source": "test"},
            "Z": {"value": 3, "source": "test"},
            "full": {"value": 1, "source": "test"},
        }
        lb_right = {
            "X": {"value": 1, "source": "test"},
            "Z": {"value": 3, "source": "test"},
            "full": {"value": 1, "source": "test"},
        }
        pool = [
            {
                "state": left,
                "ledger": DistanceLedger.for_constructed(left, lower_bounds=lb_left),
                "layout": provide_layout(left),
            },
            {
                "state": right,
                "ledger": DistanceLedger.for_constructed(right, lower_bounds=lb_right),
                "layout": provide_layout(right),
            },
        ]
        cert = {"move_word_A": "U", "move_word_B": "U", "evidence": "test_seam"}
        res = compositional_search(
            pool,
            operations=("E-GLUE",),
            seam_certificate=lambda _l, _r, _seams: cert,
            compose_layout=True,
        )
        self.assertEqual(len(res["candidates"]), 1)
        cand = res["candidates"][0]
        self.assertEqual(cand["operation"]["op"], "E-GLUE")
        self.assertTrue(cand["connected"])
        self.assertTrue(cand["tanner_connected"])
        self.assertIn("layout", cand)
        self.assertTrue(layout_is_honest(cand["layout"]["coordinates"], cand["layout"]["layers"]))

    def test_e_glue_without_certificate_is_filtered_and_422_seams_synthesized(self):
        left = _four_qubit_css_code(offset=0)
        right = _four_qubit_css_code(offset=10)
        pool = [
            (left, DistanceLedger.for_constructed(left)),
            (right, DistanceLedger.for_constructed(right)),
        ]
        res = compositional_search(pool, operations=("E-GLUE",))
        self.assertEqual(len(res["candidates"]), 0)
        self.assertTrue(any(f["reason"] == "seam_certificate_missing" for f in res["filtered"]))

        with self.assertRaises(Malformed):
            compositional_search(pool, operations=("E-GLUE",), seam_certificate={"not": "callable"})

    def test_e_glue_relabels_overlapping_namespaces(self):
        # Both parents use the labels 0..2 and the row ids b1, b2, as every
        # seeded code does; the pair used to be skipped with no record.
        left = _rep_code(3, sector="Z")
        right = _rep_code(3, sector="Z")
        lb = {
            "X": {"value": 1, "source": "test"},
            "Z": {"value": 3, "source": "test"},
            "full": {"value": 1, "source": "test"},
        }
        pool = [
            {"state": left,
             "ledger": DistanceLedger.for_constructed(left, lower_bounds=lb),
             "layout": provide_layout(left)},
            {"state": right,
             "ledger": DistanceLedger.for_constructed(right, lower_bounds=lb),
             "layout": provide_layout(right)},
        ]
        seen = []

        def cert(left_s, right_s, seams):
            seen.append((left_s, right_s))
            return {"move_word_A": "U", "move_word_B": "U", "evidence": "test_seam"}

        res = compositional_search(pool, operations=("E-GLUE",),
                                   seam_certificate=cert)
        self.assertEqual(len(res["candidates"]), 1)
        cand = res["candidates"][0]
        self.assertEqual(cand["operation"]["op"], "E-GLUE")
        self.assertEqual(cand["sigma"], {0: 3, 1: 4, 2: 5})
        self.assertEqual(cand["n"], 6)
        # The certificate callable saw the renamed right parent.
        self.assertTrue(set(seen[0][0].Q).isdisjoint(seen[0][1].Q))
        self.assertTrue(set(seen[0][0].used).isdisjoint(seen[0][1].used))
        # The right layout was renamed with the state and composed.
        self.assertIn("layout", cand)
        self.assertEqual(sorted(cand["layout"]["qubits"]), list(range(6)))
        self.assertTrue(layout_is_honest(cand["layout"]["coordinates"],
                                         cand["layout"]["layers"]))

        res = compositional_search(pool, operations=("E-GLUE",))
        self.assertEqual(res["candidates"], [])
        missing = [f for f in res["filtered"]
                   if f["reason"] == "seam_certificate_missing"]
        self.assertEqual(len(missing), 1)
        self.assertEqual(missing[0]["sigma"], {0: 3, 1: 4, 2: 5})

    def test_e_glue_skipped_pairs_leave_a_record(self):
        left = _rep_code(3, sector="Z")
        right = _rep_code(3, sector="Z")
        pool = [(left, DistanceLedger.for_constructed(left)),
                (right, DistanceLedger.for_constructed(right))]
        res = compositional_search(pool, operations=("E-GLUE",),
                                   seam_checks=lambda _l, _r: [])
        self.assertEqual([f["reason"] for f in res["filtered"]],
                         ["no_seam_checks"])
        res = compositional_search(pool, operations=("E-GLUE",),
                                   seam_checks=[("Z", (0, 1))])
        self.assertEqual([f["reason"] for f in res["filtered"]],
                         ["static_seam_checks_overlapping_namespaces"])

    def test_disconnected_and_trivial_compositions_are_filtered(self):
        # Product of two Z-only repetition codes has X-disconnected or trivial structure?
        # Even simpler: direct product of a 1-check 2-qubit code with itself or a code with k=0.
        # A 2-qubit code with both X(0,1) and Z(0,1) has n=2, r_X=1, r_Z=1 => k=0 (trivial!).
        bell = CodeState(
            (0, 1),
            (Row("b1", "X", (0, 1)), Row("b2", "Z", (0, 1))),
            frozenset({"b1", "b2"}),
        )
        pool = [(bell, DistanceLedger.for_constructed(bell))]
        res = compositional_search(pool, operations=("A-PRODUCT",))
        self.assertEqual(len(res["candidates"]), 0)
        self.assertGreater(res["stats"]["filtered_trivial"] + res["stats"]["filtered_disconnected"], 0)

        res_unfiltered = compositional_search(
            pool,
            operations=("A-PRODUCT",),
            include_disconnected=True,
            include_trivial=True,
        )
        self.assertGreater(len(res_unfiltered["candidates"]), 0)

    def test_all_five_operations_and_validation(self):
        self.assertEqual(
            COMPOSITIONAL_OPERATIONS,
            ("A-PRODUCT", "A-CONCAT", "A-PULLBACK", "A-PUSHOUT", "E-GLUE"),
        )
        c = _rep_code(3)
        with self.assertRaises(Malformed):
            compositional_search([(c, DistanceLedger.for_constructed(c))], operations=("NO-SUCH-OP",))
        with self.assertRaises(Malformed):
            compositional_search(["not-an-entry"])


if __name__ == "__main__":
    unittest.main()


class SkippedPairsAreRecordedTests(unittest.TestCase):
    """Every pair `compositional_search` visits leaves a candidate or a
    `filtered` record: an inapplicable pair is a recorded refusal, not a
    silent skip."""

    def setUp(self):
        from machine.seeder import _four_two_two, _steane_seven
        no_logical = CodeState((0, 1), (Row("a1", "X", (0, 1)),
                                         Row("b1", "Z", (0, 1))),
                               frozenset({"a1", "b1"}))
        no_logical.validate()
        self.assertEqual(no_logical.k(), 0)
        states = [_four_two_two(), _steane_seven(), no_logical]
        self.pool = [(s, DistanceLedger.for_constructed(s)) for s in states]

    def _entries(self, result, op):
        cands = [c for c in result["candidates"] if c["operation"]["op"] == op]
        filt = [f for f in result["filtered"] if f["operation"]["op"] == op]
        return cands, filt

    def test_every_concat_pair_is_accounted_for(self):
        result = compositional_search(self.pool, operations=("A-CONCAT",))
        cands, filt = self._entries(result, "A-CONCAT")
        self.assertEqual(len(cands) + len(filt), len(self.pool) ** 2)
        reasons = {f["reason"] for f in filt}
        # The k = 0 inner has no level data; Steane (n = 7) cannot be cut
        # into blocks of the [[4,2,2]] inner's k_in = 2.
        self.assertIn("inner_level_unavailable", reasons)
        self.assertIn("k_in_does_not_divide_outer", reasons)
        odd = [f for f in filt if f["reason"] == "k_in_does_not_divide_outer"]
        self.assertTrue(all(f["k_in"] == 2 and f["outer_n"] % 2 for f in odd))
        self.assertEqual(result["stats"]["filtered_incompatible"],
                         sum(1 for f in filt if f["reason"] in (
                             "inner_level_unavailable",
                             "k_in_does_not_divide_outer")))

    def test_every_default_pullback_pair_is_accounted_for(self):
        # This code has no CSS morphism to the default one-qubit interface.
        rigid = CodeState((0, 1, 2), (Row("a1", "X", (0, 2)),
                                      Row("a2", "X", (1, 2)),
                                      Row("b1", "Z", (0, 1, 2))),
                          frozenset({"a1", "a2", "b1"}))
        rigid.validate()
        pool = self.pool + [(rigid, DistanceLedger.for_constructed(rigid))]
        result = compositional_search(pool, operations=("A-PULLBACK",))
        cands, filt = self._entries(result, "A-PULLBACK")
        n = len(pool)
        self.assertEqual(len(cands) + len(filt), n * (n + 1) // 2)
        missing = [f for f in filt if f["reason"] == "no_css_morphism"]
        self.assertTrue(missing)
        for f in missing:
            self.assertTrue(f["missing"])
            self.assertTrue(set(f["missing"]) <= {"left", "right"})
        self.assertEqual(result["stats"]["filtered_incompatible"],
                         len(missing))
