"""Parent-pool lower bounds as ledger endpoints."""

import io
import json
import os
import tempfile
import unittest
import warnings
from contextlib import redirect_stdout

from machine.intervals import (
    DistanceLedger,
    challenge_lower_bound,
    uncertified_bound_reason,
)
from machine.parent_pool import (
    bound_refusal,
    ledger_from_record,
    load_pool,
    lower_bound_coverage,
    main,
    record_gap,
    record_tier,
    select_parents,
)
from machine.planner import lower_bound_transport, plan, run_campaign
from machine.priced_calculus import CodeState, Malformed, run_sequence

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
FIXTURE = os.path.join(ROOT, "machine", "fixtures", "qldpc_10_2_3_b.json")
POOL = os.path.join(ROOT, "machine", "fixtures", "qldpc_parent_pool.json")
SOURCE = ("`distance.lower_bound` of the document "
          "(tier `exact`, slug `10-2-3-b`)")
SEARCH = {"budget": 64, "max_weight": 3}


def _entry():
    with open(FIXTURE) as handle:
        return json.load(handle)


def _record(tier="exact", lower_bound=3, slug="10-2-3-b"):
    record = _entry()
    record["slug"] = slug
    if tier is not None:
        record["distance"]["tier"] = tier
    record["distance"]["lower_bound"] = lower_bound
    return record


class ChallengeLowerBoundTests(unittest.TestCase):

    def test_entry_without_a_bound_has_none(self):
        self.assertIsNone(challenge_lower_bound(_entry()))
        self.assertIsNone(challenge_lower_bound(_record("upper_bound", None)))

    def test_the_source_says_what_was_read(self):
        carried = challenge_lower_bound(_record("exact", 3))
        self.assertEqual(carried, {"value": 3, "tier": "exact",
                                   "source": SOURCE})
        self.assertNotIn("certs/", carried["source"])
        self.assertEqual(
            challenge_lower_bound(_record("lower_bounded", 2,
                                          slug=None))["source"],
            "`distance.lower_bound` of the document (tier `lower_bounded`)")

    def test_an_uncertified_bound_is_ignored_with_a_reason(self):
        for tier in (None, "upper_bound", "screened"):
            for value in (1, 2, 4, "3"):
                record = _record(tier, value)
                self.assertIsNone(challenge_lower_bound(record), msg=tier)
                self.assertIn("ignored", uncertified_bound_reason(record))

    def test_nothing_is_refused_when_nothing_is_stated(self):
        for record in (_entry(), _record(None, 0),
                       _record("upper_bound", None), _record("exact", 3),
                       _record("lower_bounded", 2)):
            self.assertIsNone(uncertified_bound_reason(record))

    def test_a_certified_tier_needs_a_nonnegative_integer(self):
        for tier in ("exact", "lower_bounded"):
            for value in (None, True, 2.0, "3", -1):
                with self.assertRaises(Malformed, msg=(tier, value)):
                    challenge_lower_bound(_record(tier, value))

    def test_an_exact_record_needs_the_bound_to_equal_d(self):
        for value in (0, 2, 4):
            with self.assertRaises(Malformed, msg=value):
                challenge_lower_bound(_record("exact", value))
        without_d = _record("exact", 3)
        del without_d["distance"]["d"]
        with self.assertRaises(Malformed):
            challenge_lower_bound(without_d)


class LedgerInitialisationTests(unittest.TestCase):

    def test_exact_record_pins_the_interval_and_both_sectors(self):
        state, ledger = ledger_from_record(_record("exact", 3))
        as_json = ledger.as_json()
        self.assertEqual(as_json["d"], {"lower": 3, "upper": 3})
        self.assertEqual(as_json["d_X"]["lower"], 3)
        self.assertEqual(as_json["d_Z"]["lower"], 3)
        self.assertEqual(ledger.conditions, [{
            "cell": "input lower bound", "property": "d", "source": SOURCE}])
        self.assertEqual(ledger.decide(3), "certify")

    def test_lower_bounded_record_raises_the_lower_endpoint(self):
        _, ledger = ledger_from_record(_record("lower_bounded", 2))
        self.assertEqual((ledger.full.lower, ledger.full.upper), (2, 3))

    def test_no_bound_keeps_the_default_of_zero_not_one(self):
        _, ledger = ledger_from_record(_record("upper_bound", None))
        self.assertEqual(ledger.full.lower, 0)
        self.assertEqual(ledger.conditions, [])

    def test_an_uncertified_bound_does_not_make_the_parent_unloadable(self):
        for record in (_record("upper_bound", 1), _record(None, 2),
                       _record("screened", 4)):
            _, ledger = ledger_from_record(record)
            self.assertEqual(ledger.full.lower, 0)
            self.assertEqual(ledger.conditions, [])

    def test_reading_the_document_bound_is_opt_in(self):
        record = _record("exact", 3)
        state = CodeState.from_challenge(record)
        default = DistanceLedger.from_challenge(state, record)
        self.assertEqual(default.full.lower, 0)
        self.assertEqual(default.conditions, [])
        self.assertEqual(default.decide(3), "re-measure")
        asked = DistanceLedger.from_challenge(state, record,
                                              document_lower_bound=True)
        self.assertEqual(asked.decide(3), "certify")

    def test_by_default_the_document_fields_are_not_read(self):
        # Inputs that loaded before this reading existed still load, including
        # one that would be malformed when read.
        for record in (_record(None, 2), _record("exact", 2),
                       _record("lower_bounded", 4)):
            state = CodeState.from_challenge(record)
            ledger = DistanceLedger.from_challenge(state, record)
            self.assertEqual(ledger.full.lower, 0)

    def test_run_sequence_does_not_read_the_document_bound(self):
        for record in (_record("exact", 3), _record(None, 2)):
            _, ledger, trace = run_sequence(record, [{"op": "C-SKIP"}],
                                            target=3)
            self.assertEqual(ledger.full.lower, 0)
            self.assertEqual(ledger.conditions, [])
            self.assertEqual(trace[0]["verdict"], "re-measure")

    def test_explicit_and_document_bounds_combine_by_max(self):
        record = _record("lower_bounded", 2)
        state = CodeState.from_challenge(record)
        higher = DistanceLedger.from_challenge(
            state, record, {"d": {"value": 3, "source": "own SAT run"}},
            document_lower_bound=True)
        self.assertEqual(higher.full.lower, 3)
        self.assertEqual([c["source"] for c in higher.conditions],
                         ["own SAT run"])
        lower = DistanceLedger.from_challenge(
            state, record, {"d": {"value": 1, "source": "weak run"}},
            document_lower_bound=True)
        self.assertEqual(lower.full.lower, 2)
        self.assertEqual(len(lower.conditions), 2)

    def test_a_bound_above_the_witnesses_is_malformed(self):
        with self.assertRaises(Malformed):
            ledger_from_record(_record("lower_bounded", 4))

    def test_a_malformed_exact_record_does_not_load(self):
        for value in (2, None):
            with self.assertRaises(Malformed, msg=value):
                ledger_from_record(_record("exact", value))

    def test_plain_board_entries_are_unchanged(self):
        entry = _entry()
        state = CodeState.from_challenge(entry)
        self.assertEqual(
            DistanceLedger.from_challenge(state, entry).as_json(),
            DistanceLedger.from_challenge(
                state, entry, document_lower_bound=True).as_json())

    def test_non_css_record_is_refused(self):
        record = _record()
        record["code_type"] = "stabilizer"
        with self.assertRaises(Malformed):
            ledger_from_record(record)


class ExportedManifestTests(unittest.TestCase):
    """One record of each tier, as qldpc-challenge's
    ``research/kit/parent_pool.py`` exported it."""

    def setUp(self):
        self.records = {record_tier(r): r for r in load_pool(POOL)}

    def test_one_record_per_tier_with_the_exporter_s_fields(self):
        self.assertEqual(sorted(self.records),
                         ["exact", "lower_bounded", "upper_bound"])
        for tier, record in self.records.items():
            distance = record["distance"]
            self.assertEqual(distance["tier"], tier)
            self.assertIn("lower_bound", distance)
            self.assertEqual(distance["d"], record["d"])
        exact = self.records["exact"]["distance"]
        self.assertEqual(exact["lower_bound"], exact["d"])
        bounded = self.records["lower_bounded"]["distance"]
        self.assertTrue(2 <= bounded["lower_bound"] <= bounded["d"])
        self.assertIsNone(
            self.records["upper_bound"]["distance"]["lower_bound"])

    def test_each_record_loads_with_its_tier_s_lower_endpoint(self):
        for tier, record in self.records.items():
            _, ledger = ledger_from_record(record)
            expected = record["distance"]["lower_bound"] or 0
            self.assertEqual(ledger.full.lower, expected, msg=tier)
            self.assertEqual(
                [c["source"] for c in ledger.conditions],
                [] if not expected else
                ["`distance.lower_bound` of the document (tier `%s`, "
                 "slug `%s`)" % (tier, record["slug"])])

    def test_coverage_of_the_export(self):
        report = lower_bound_coverage(POOL, check_ledgers=True)
        self.assertEqual(report["tiers"], {"exact": 1, "lower_bounded": 1,
                                           "upper_only": 1})
        self.assertEqual(report["refused"], [])
        self.assertEqual(report["malformed"], [])
        self.assertEqual(report["ledger_failures"], [])
        self.assertEqual(len(select_parents(POOL)), 3)


class TransportTests(unittest.TestCase):
    """Each step says what it did to the parent's certified bound, and the
    bound's source travels with every child."""

    def setUp(self):
        self.state, self.ledger = ledger_from_record(_record("exact", 3))

    def test_a_step_that_keeps_the_bound_is_unchanged(self):
        child = self.ledger.propagate({"op": "C-SKIP"}, self.state)
        transport = lower_bound_transport(self.ledger, child)
        self.assertEqual(transport["d"],
                         {"parent": 3, "child": 3, "change": "unchanged"})

    def test_every_planned_child_records_its_transport(self):
        with warnings.catch_warnings():
            warnings.simplefilter("ignore")
            children = plan(self.state, self.ledger, 2, support_search=SEARCH,
                            structural=False, reduce_by_domination=False)
        self.assertTrue(children)
        changes = set()
        source = self.ledger.conditions[0]
        for child in children:
            transport = child["lower_transport"]
            self.assertEqual(transport["d"]["parent"], 3)
            self.assertEqual(transport["d"]["child"],
                             child["ledger"].full.lower)
            changes.add((child["operation"]["op"], transport["d"]["change"]))
            # The certificate's input condition is never dropped.
            self.assertIn(source, child["ledger"].conditions)
        # An unpriced deletion takes the bound to 0, by the spec's rule.
        self.assertIn(("C-DELETE-CHECK", "lowered"), changes)

    def test_labels_only_compare_the_two_endpoints(self):
        def ledger(lower):
            record = _record("lower_bounded", lower)
            return ledger_from_record(record)[1]

        cases = {(1, 1): "unchanged", (0, 0): "unchanged",
                 (1, 2): "raised", (2, 1): "lowered", (1, 0): "lowered"}
        for (before, after), label in cases.items():
            got = lower_bound_transport(ledger(before), ledger(after))
            self.assertEqual(got["d"], {"parent": before, "child": after,
                                        "change": label})

    def test_campaign_records_carry_the_transport(self):
        history = run_campaign(self.state, self.ledger, 2, steps=1,
                               support_search=SEARCH)
        chosen = [r for r in history if r.get("slug")]
        self.assertTrue(chosen)
        self.assertEqual(chosen[0]["lower_transport"]["d"]["parent"], 3)
        json.dumps(history)


class SelectionTests(unittest.TestCase):

    def _pool(self):
        exact = _record("exact", 3, slug="a")
        bounded = _record("lower_bounded", 2, slug="b")
        upper = _record("upper_bound", None, slug="c")
        other = _record("exact", 3, slug="d")
        other["code_type"] = "stabilizer"
        return {"schema_version": 1, "count": 4,
                "parents": [upper, bounded, exact, other]}

    def test_filters(self):
        pool = self._pool()
        slugs = lambda rs: [r["slug"] for r in rs]  # noqa: E731
        self.assertEqual(slugs(select_parents(pool)), ["c", "b", "a"])
        self.assertEqual(slugs(select_parents(pool, tiers=["exact"])), ["a"])
        self.assertEqual(slugs(select_parents(pool, min_lower_bound=3)), ["a"])
        self.assertEqual(slugs(select_parents(pool, max_gap=1)), ["b", "a"])
        self.assertEqual(slugs(select_parents(pool, max_gap=0)), ["a"])
        self.assertEqual(slugs(select_parents(pool, code_types=None)),
                         ["c", "b", "a", "d"])
        self.assertEqual(slugs(select_parents(pool, order="gap")),
                         ["a", "b", "c"])

    def test_gap(self):
        self.assertEqual(record_gap(_record("lower_bounded", 2)), 1)
        self.assertIsNone(record_gap(_record("upper_bound", None)))

    def test_bad_arguments(self):
        with self.assertRaises(Malformed):
            select_parents(self._pool(), tiers=["certified"])
        with self.assertRaises(Malformed):
            select_parents(self._pool(), order="n")
        with self.assertRaises(Malformed):
            load_pool({"records": []})

    def test_an_ignored_bound_counts_as_no_bound_under_every_filter(self):
        refused = _record("upper_bound", 1, slug="r")
        slugs = lambda rs: [r["slug"] for r in rs]  # noqa: E731
        self.assertEqual(slugs(select_parents([refused])), ["r"])
        self.assertEqual(
            slugs(select_parents([refused], tiers=["upper_bound"])), ["r"])
        self.assertEqual(slugs(select_parents([refused], order="gap")), ["r"])
        self.assertEqual(select_parents([refused], min_lower_bound=0), [])
        self.assertEqual(select_parents([refused], max_gap=10), [])
        for record in select_parents([refused]):
            ledger_from_record(record)

    FILTERS = ({}, {"tiers": ["exact", "lower_bounded", "upper_bound"]},
               {"min_lower_bound": 1}, {"max_gap": 5}, {"order": "gap"},
               {"code_types": None}, {"n_max": 100})

    def test_a_refused_bound_is_left_out_under_every_filter(self):
        malformed = _record("exact", 2, slug="m")
        missing = _record("lower_bounded", None, slug="n")
        too_high = _record("lower_bounded", 4, slug="h")
        foreign = _record("exact", 2, slug="f")
        foreign["code_type"] = "stabilizer"
        pool = [malformed, missing, too_high, foreign]
        for record in pool[:3]:
            self.assertIsNotNone(bound_refusal(record))
            with self.assertRaises(Malformed, msg=record["slug"]):
                ledger_from_record(record)
        for filters in self.FILTERS:
            self.assertEqual(select_parents(pool, **filters), [], msg=filters)

    def test_a_failure_unrelated_to_the_bound_reaches_the_caller(self):
        # Selection builds no ledger: such a record is returned by every
        # filter its declared fields pass, and loading it raises.
        bad_k = _record("exact", 3, slug="k")
        bad_k["k"] = 3
        self.assertIsNone(bound_refusal(bad_k))
        for filters in self.FILTERS:
            self.assertEqual(select_parents([bad_k], **filters), [bad_k],
                             msg=filters)
        with self.assertRaises(Malformed):
            ledger_from_record(bad_k)
        report = lower_bound_coverage([bad_k], check_ledgers=True)
        self.assertEqual([r["slug"] for r in report["ledger_failures"]], ["k"])

    def test_selected_records_load(self):
        for record in select_parents(self._pool(), tiers=["exact",
                                                          "lower_bounded"]):
            ledger_from_record(record)


class CoverageTests(unittest.TestCase):

    def test_report(self):
        ignored = _record(None, 2, slug="ignored")
        too_high = _record("lower_bounded", 4, slug="high")
        short = _record("exact", 2, slug="short")
        missing = _record("exact", None, slug="missing")
        pool = [_record("exact", 3, slug="a"),
                _record("lower_bounded", 2, slug="b"),
                _record("upper_bound", None, slug="c"), ignored, too_high,
                short, missing]
        report = lower_bound_coverage(pool, check_ledgers=True)
        self.assertEqual(report["count"], 7)
        self.assertEqual(report["tiers"], {"exact": 1, "lower_bounded": 2,
                                           "upper_only": 2})
        self.assertEqual(sum(report["tiers"].values())
                         + len(report["malformed"]), report["count"])
        self.assertEqual(report["gaps"], {"-1": 1, "0": 1, "1": 1})
        self.assertEqual([r["slug"] for r in report["refused"]], ["ignored"])
        self.assertEqual([r["slug"] for r in report["malformed"]],
                         ["short", "missing"])
        self.assertEqual([r["slug"] for r in report["ledger_failures"]],
                         ["high", "short", "missing"])
        self.assertNotIn("ledger_failures", lower_bound_coverage(pool))

    def test_cli(self):
        with tempfile.TemporaryDirectory() as root:
            path = os.path.join(root, "parents.json")
            with open(path, "w") as handle:
                json.dump({"parents": [_record()]}, handle)
            out = io.StringIO()
            with redirect_stdout(out):
                self.assertEqual(main([path]), 0)
        self.assertEqual(json.loads(out.getvalue())["tiers"]["exact"], 1)


if __name__ == "__main__":
    unittest.main()
