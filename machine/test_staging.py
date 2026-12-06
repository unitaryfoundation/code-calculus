"""Tests for candidate staging, `machine/staging.py`."""

import itertools
import json
import os
import tempfile
import time
import unittest

from machine.certificates import build_sector_lower_bound_certificate
from machine.intervals import DistanceLedger, Interval, validate_witness
from machine.oracle import exact_distances
from machine.staging import (
    certify_candidate,
    fingerprint,
    stage_candidates,
    staging_report,
)
from machine.state import CodeState, Malformed, NoDerivation

HAMMING = [[3, 4, 5, 6], [1, 2, 5, 6], [0, 2, 4, 6]]
# The Steane code with its Z sector under another generating set: the third
# row is replaced by its sum with the first. Every basis of the Hamming row
# space is a qubit permutation of every other, so only the joint (X, Z)
# presentation tells the two apart.
HAMMING_REGENERATED = [[3, 4, 5, 6], [1, 2, 5, 6], [0, 2, 3, 5]]
LIGHT = [0, 1, 2]      # a weight-3 logical of the Steane code
HEAVY = list(range(7))  # the weight-7 logical


def steane_document(z_rows=HAMMING, witness=LIGHT, relabel=None):
    relabel = relabel or list(range(7))
    rows = [sorted(relabel[q] for q in row) for row in HAMMING]
    z_rows = [sorted(relabel[q] for q in row) for row in z_rows]
    witness = sorted(relabel[q] for q in witness)
    return {
        "schema_version": "0.5",
        "name": "[[7,1,3]] test",
        "code_type": "CSS",
        "n": 7,
        "k": 1,
        "checks": {"X": rows, "Z": z_rows},
        "distance": {
            "d": len(witness),
            "X": {"value": len(witness), "witness": witness},
            "Z": {"value": len(witness), "witness": list(witness)},
        },
    }


def candidate(document, slug=None, claimed=None):
    state = CodeState.from_challenge(document)
    ledger = DistanceLedger.from_challenge(state, document)
    out = {"state": state, "ledger": ledger, "document": document}
    if slug is not None:
        out["slug"] = slug
    if claimed is not None:
        out["claimed"] = claimed
    return out


def lightest_logical(state, sector):
    for weight in range(1, len(state.Q) + 1):
        for support in itertools.combinations(state.Q, weight):
            try:
                validate_witness(state, sector, support, weight)
            except NoDerivation:
                continue
            return list(support)
    return None


def oracle_certifier(state, sector, time_limit=None):
    """A test certifier: the exhaustive oracle, with a checked certificate."""
    d = exact_distances(state)[sector]
    return {
        "witness": lightest_logical(state, sector),
        "certificate": build_sector_lower_bound_certificate(state, sector, d),
        "source": "test oracle",
    }


class FingerprintTests(unittest.TestCase):

    def test_invariant_under_relabeling_and_row_order(self):
        base = steane_document()
        relabeled = steane_document(relabel=[6, 0, 5, 1, 4, 2, 3])
        relabeled["checks"]["X"].reverse()
        self.assertEqual(fingerprint(base), fingerprint(relabeled))
        self.assertEqual(fingerprint(base),
                         fingerprint(CodeState.from_challenge(base)))

    def test_another_generating_set_is_another_fingerprint(self):
        # One-sided by design: equal fingerprints mean equal up to a qubit
        # permutation; unequal ones do not mean inequivalent codes.
        self.assertNotEqual(
            fingerprint(steane_document()),
            fingerprint(steane_document(z_rows=HAMMING_REGENERATED)))

    def test_malformed_document_is_refused(self):
        document = steane_document()
        document["k"] = 2
        with self.assertRaises(Malformed):
            fingerprint(document)


class CollisionTests(unittest.TestCase):

    def test_same_parameters_distinct_fingerprints_are_suffixed(self):
        report = staging_report([
            candidate(steane_document()),
            candidate(steane_document(z_rows=HAMMING_REGENERATED)),
        ])
        self.assertEqual(len(report["groups"]), 1)
        group = report["groups"][0]
        self.assertEqual((group["n"], group["k"], group["d"], group["w"]),
                         (7, 1, 3, 4))
        self.assertEqual(group["distinct_fingerprints"], 2)
        slugs = sorted(c["slug"] for c in report["candidates"])
        self.assertEqual(slugs, ["7-1-3", "7-1-3-b"])
        self.assertEqual(report["colliding_slugs"], ["7-1-3"])

    def test_naming_does_not_depend_on_input_order(self):
        first = candidate(steane_document())
        second = candidate(steane_document(z_rows=HAMMING_REGENERATED))
        forward = staging_report([first, second])
        backward = staging_report([second, first])
        name = {c["fingerprint"]: c["slug"] for c in forward["candidates"]}
        self.assertEqual(
            name, {c["fingerprint"]: c["slug"] for c in backward["candidates"]})

    def test_duplicate_of_existing_entry_is_not_staged(self):
        with tempfile.TemporaryDirectory() as root:
            with open(os.path.join(root, "7-1-3.json"), "w") as handle:
                json.dump(steane_document(), handle)
            permuted = steane_document(relabel=[6, 0, 5, 1, 4, 2, 3])
            report = stage_candidates([candidate(permuted)], root)
            (out,) = report["candidates"]
            self.assertEqual(out["outcome"], "duplicate")
            self.assertEqual(out["duplicate_of"], "7-1-3")
            self.assertFalse(out["written"])
            self.assertEqual(os.listdir(root), ["7-1-3.json"])

    def test_batch_duplicates_stage_once(self):
        report = staging_report([
            candidate(steane_document()),
            candidate(steane_document(relabel=[6, 0, 5, 1, 4, 2, 3])),
        ])
        outcomes = sorted(c["outcome"] for c in report["candidates"])
        self.assertEqual(outcomes, ["duplicate", "staged"])

    def test_rerun_against_the_same_directory_never_overwrites(self):
        with tempfile.TemporaryDirectory() as root:
            first = stage_candidates([candidate(steane_document())], root)
            self.assertEqual(first["candidates"][0]["slug"], "7-1-3")
            second = stage_candidates(
                [candidate(steane_document(z_rows=HAMMING_REGENERATED))], root)
            self.assertEqual(second["candidates"][0]["slug"], "7-1-3-b")
            self.assertEqual(sorted(os.listdir(root)),
                             ["7-1-3-b.json", "7-1-3.json"])
            with open(os.path.join(root, "7-1-3.json")) as handle:
                self.assertEqual(json.load(handle)["checks"]["Z"], HAMMING)

    def test_explicit_taken_slug_needs_the_overwrite_flag(self):
        regenerated = steane_document(z_rows=HAMMING_REGENERATED)
        with tempfile.TemporaryDirectory() as root:
            stage_candidates([candidate(steane_document())], root)
            refused = stage_candidates(
                [candidate(regenerated, slug="7-1-3")], root)
            out = refused["candidates"][0]
            self.assertEqual((out["outcome"], out["reason"]),
                             ("refused", "slug-taken"))
            self.assertIn("7-1-3", refused["colliding_slugs"])
            forced = stage_candidates(
                [candidate(regenerated, slug="7-1-3")], root, overwrite=True)
            out = forced["candidates"][0]
            self.assertTrue(out["overwrites"] and out["written"])
            with open(os.path.join(root, "7-1-3.json")) as handle:
                self.assertEqual(json.load(handle)["checks"]["Z"],
                                 HAMMING_REGENERATED)

    def test_a_file_that_appeared_after_the_plan_is_not_clobbered(self):
        with tempfile.TemporaryDirectory() as root:
            path = os.path.join(root, "7-1-3.json")
            with open(path, "w") as handle:
                handle.write("{}\n")
            # The plan is made against an empty listing, so it chooses the
            # base slug; the exclusive create still refuses the write.
            report = stage_candidates([candidate(steane_document())], root,
                                      existing=[])
            out = report["candidates"][0]
            self.assertEqual((out["outcome"], out["reason"]),
                             ("refused", "file-exists"))
            with open(path) as handle:
                self.assertEqual(handle.read(), "{}\n")

    def test_candidate_without_finite_upper_endpoint_is_refused(self):
        state = CodeState.from_challenge(steane_document())
        ledger = DistanceLedger(Interval(0, None),
                                {"X": Interval(0, None), "Z": Interval(0, None)})
        with self.assertRaises(Malformed):
            staging_report([{"state": state, "ledger": ledger}])


class CertificationTests(unittest.TestCase):

    def test_inflated_claim_is_refuted_by_a_validated_witness(self):
        inflated = candidate(steane_document(witness=HEAVY))
        before = inflated["ledger"].as_json()
        ledger, record = certify_candidate(
            inflated["state"], inflated["ledger"], oracle_certifier)
        self.assertEqual(record["claimed"], 7)
        self.assertEqual(record["outcome"], "refuted")
        self.assertEqual((ledger.full.lower, ledger.full.upper), (3, 3))
        self.assertTrue(record["exact"])
        self.assertEqual(inflated["ledger"].as_json(), before)

    def test_correct_claim_is_certified_exact(self):
        entry = candidate(steane_document())
        ledger, record = certify_candidate(
            entry["state"], entry["ledger"], oracle_certifier, time_limit=30)
        self.assertEqual(record["outcome"], "certified")
        self.assertEqual(record["after"]["d"], {"lower": 3, "upper": 3})
        cells = {(c["cell"], c["property"]) for c in ledger.conditions}
        self.assertEqual(cells, {("checked lower-bound certificate", "X"),
                                 ("checked lower-bound certificate", "Z")})

    def test_sourced_bare_lower_bound_is_an_input(self):
        entry = candidate(steane_document())

        def certifier(state, sector, time_limit=None):
            return {"lower": 2, "source": "external solver run 17"}

        ledger, record = certify_candidate(entry["state"], entry["ledger"],
                                           certifier)
        self.assertEqual(record["outcome"], "open")
        self.assertEqual((ledger.full.lower, ledger.full.upper), (2, 3))
        self.assertIn({"cell": "input lower bound", "property": "X",
                       "source": "external solver run 17"}, ledger.conditions)

    def test_unsourced_lower_bound_is_rejected(self):
        entry = candidate(steane_document())
        ledger, record = certify_candidate(
            entry["state"], entry["ledger"],
            lambda state, sector, time_limit=None: {"lower": 3})
        self.assertEqual(record["outcome"], "inconsistent")
        self.assertEqual(ledger.full.lower, 0)

    def test_contradicting_lower_bound_leaves_the_ledger_unchanged(self):
        entry = candidate(steane_document())
        ledger, record = certify_candidate(
            entry["state"], entry["ledger"],
            lambda state, sector, time_limit=None:
                {"lower": 5, "source": "a wrong solver"})
        self.assertEqual(record["outcome"], "inconsistent")
        self.assertEqual(ledger.as_json(), entry["ledger"].as_json())

    def test_certificate_for_another_state_is_rejected(self):
        entry = candidate(steane_document())
        other = CodeState.from_challenge(
            steane_document(z_rows=HAMMING_REGENERATED))

        def certifier(state, sector, time_limit=None):
            return {"certificate": build_sector_lower_bound_certificate(
                other, sector, 3), "source": "mismatched"}

        _, record = certify_candidate(entry["state"], entry["ledger"],
                                      certifier)
        self.assertEqual(record["outcome"], "inconsistent")

    def test_invalid_witness_is_rejected(self):
        entry = candidate(steane_document())
        _, record = certify_candidate(
            entry["state"], entry["ledger"],
            lambda state, sector, time_limit=None:
                {"witness": [0, 1], "source": "bogus"})
        self.assertEqual(record["outcome"], "inconsistent")

    def test_time_limit_is_enforced(self):
        entry = candidate(steane_document())

        def slow(state, sector, time_limit=None):
            time.sleep(2)
            return {"lower": 3, "source": "too late"}

        started = time.monotonic()
        ledger, record = certify_candidate(entry["state"], entry["ledger"],
                                           slow, time_limit=0.05)
        self.assertLess(time.monotonic() - started, 1.5)
        self.assertEqual(record["sectors"]["X"]["status"], "timeout")
        self.assertEqual(record["outcome"], "open")
        self.assertEqual(ledger.as_json(), entry["ledger"].as_json())

    def test_certifier_error_is_recorded(self):
        entry = candidate(steane_document())

        def broken(state, sector, time_limit=None):
            raise RuntimeError("solver crashed")

        _, record = certify_candidate(entry["state"], entry["ledger"], broken)
        self.assertEqual(record["sectors"]["Z"]["status"], "error")
        self.assertEqual(record["outcome"], "open")

    def test_bad_time_limit_is_malformed(self):
        entry = candidate(steane_document())
        with self.assertRaises(Malformed):
            certify_candidate(entry["state"], entry["ledger"],
                              oracle_certifier, time_limit=0)

    def test_staging_drops_refuted_candidates_and_keeps_certified_ones(self):
        with tempfile.TemporaryDirectory() as root:
            report = stage_candidates(
                [candidate(steane_document(witness=HEAVY)),
                 candidate(steane_document(z_rows=HAMMING_REGENERATED))],
                root, certifier=oracle_certifier, time_limit=30)
            by_index = {c["index"]: c for c in report["candidates"]}
            self.assertEqual(by_index[0]["outcome"], "refuted")
            self.assertFalse(by_index[0]["written"])
            self.assertEqual(by_index[0]["certification"]["outcome"],
                             "refuted")
            self.assertEqual(by_index[1]["outcome"], "staged")
            self.assertEqual(by_index[1]["certification"]["outcome"],
                             "certified")
            self.assertEqual(os.listdir(root), ["7-1-3.json"])
            self.assertIn("ledger", by_index[1])
            self.assertEqual(by_index[1]["ledger"]["d"],
                             {"lower": 3, "upper": 3})


class ReviewRegressionTests(unittest.TestCase):
    """The cases of a review of candidate staging (2026-11-28)."""

    def test_bare_lower_never_certifies_an_inflated_claim(self):
        inflated = candidate(steane_document(witness=HEAVY))
        ledger, record = certify_candidate(
            inflated["state"], inflated["ledger"],
            lambda state, sector, time_limit=None:
                {"lower": 7, "source": "trust me"})
        self.assertEqual(record["outcome"], "open")
        self.assertFalse(record["exact"])
        self.assertEqual(record["lower_basis"], "input")
        # The input still moves the endpoint, as a conditional input.
        self.assertEqual(ledger.full.lower, 7)

    def test_bare_lower_is_not_staged_as_certified(self):
        with tempfile.TemporaryDirectory() as root:
            report = stage_candidates(
                [candidate(steane_document(witness=HEAVY))], root,
                certifier=lambda state, sector, time_limit=None:
                    {"lower": 7, "source": "trust me"})
            out = report["candidates"][0]
            self.assertEqual(out["certification"]["outcome"], "open")
            self.assertFalse(out["certification"]["exact"])

    def test_one_certificate_and_one_bare_lower_is_not_certified(self):
        entry = candidate(steane_document())

        def mixed(state, sector, time_limit=None):
            if sector == "X":
                return oracle_certifier(state, sector)
            return {"lower": 3, "source": "unchecked"}

        _, record = certify_candidate(entry["state"], entry["ledger"], mixed)
        self.assertEqual(record["outcome"], "open")
        self.assertFalse(record["exact"])

    def test_overwrite_flag_never_shares_a_file_within_a_batch(self):
        regenerated = steane_document(z_rows=HAMMING_REGENERATED)
        with tempfile.TemporaryDirectory() as root:
            report = stage_candidates(
                [candidate(steane_document(), slug="mine"),
                 candidate(regenerated, slug="mine")],
                root, overwrite=True)
            outcomes = sorted((c["outcome"], c.get("reason"))
                              for c in report["candidates"])
            self.assertEqual(outcomes, [("refused", "slug-taken"),
                                        ("staged", None)])
            self.assertEqual(os.listdir(root), ["mine.json"])

    def test_explicit_slug_is_reserved_before_auto_naming(self):
        # The auto-named candidate would take "7-1-3" first in sorted order;
        # the explicit request still wins it, whatever the input order.
        for order in (0, 1):
            batch = [candidate(steane_document()),
                     candidate(steane_document(z_rows=HAMMING_REGENERATED),
                               slug="7-1-3")]
            if order:
                batch.reverse()
            report = staging_report(batch)
            by_fp = {c["fingerprint"]: c for c in report["candidates"]}
            explicit = by_fp[fingerprint(
                steane_document(z_rows=HAMMING_REGENERATED))]
            self.assertEqual((explicit["outcome"], explicit["slug"]),
                             ("staged", "7-1-3"))

    def test_document_of_another_code_is_refused(self):
        entry = candidate(steane_document())
        wrong = steane_document(z_rows=HAMMING_REGENERATED)
        wrong["distance"]["d"] = 99
        entry["document"] = wrong
        with tempfile.TemporaryDirectory() as root:
            report = stage_candidates([entry], root)
            out = report["candidates"][0]
            self.assertEqual((out["outcome"], out["reason"]),
                             ("refused", "document-mismatch"))
            self.assertFalse(out["written"])
            self.assertEqual(os.listdir(root), [])

    def test_document_reporting_another_distance_is_refused(self):
        entry = candidate(steane_document())
        entry["document"] = dict(entry["document"],
                                 distance=dict(entry["document"]["distance"],
                                               d=4))
        out = staging_report([entry])["candidates"][0]
        self.assertEqual(out["reason"], "document-mismatch")
        self.assertIn("d = 4", out["mismatch"])

    def test_entry_with_a_redundant_row_is_matched(self):
        redundant = steane_document()
        # The sum of the first two Hamming rows, listed as a fourth X check.
        redundant["checks"]["X"] = HAMMING + [
            sorted({3, 4, 5, 6} ^ {1, 2, 5, 6})]
        report = staging_report([candidate(redundant)],
                                existing=[("7-1-3", redundant)])
        out = report["candidates"][0]
        self.assertEqual((out["outcome"], out["duplicate_of"]),
                         ("duplicate", "7-1-3"))

    def test_batch_is_validated_before_any_certifier_runs(self):
        calls = []

        def counting(state, sector, time_limit=None):
            calls.append(sector)
            return None

        bad = candidate(steane_document(), slug="../escape")
        with self.assertRaises(Malformed):
            stage_candidates([candidate(steane_document()), bad],
                             certifier=counting)
        self.assertEqual(calls, [])

    def test_failed_write_leaves_no_file(self):
        entry = candidate(steane_document())
        entry["document"] = dict(entry["document"], extra={1, 2})
        with tempfile.TemporaryDirectory() as root:
            with self.assertRaises(TypeError):
                stage_candidates([entry], root)
            self.assertEqual(os.listdir(root), [])


if __name__ == "__main__":
    unittest.main()
