"""Tests for the deterministic constructor parameter-space seeder."""

import ast
import unittest
from pathlib import Path

from machine.constructors import ADMITTED_CONSTRUCTORS, LEDGER_INPUT_KEYS
from machine.decision_router import DecisionRouter, FixedAllocationBaseline
from machine.intervals import Interval
from machine.seeder import seed_constructor_specs, seed_discovery_loop, seed_parents


def _dummy_verifier(_state):
    return {"passes": None, "distance": None, "witnesses": None, "source": "test"}


class SeederTests(unittest.TestCase):
    def test_covers_all_23_admitted_constructors(self):
        parents = seed_parents(seed=20261203, limit_per_constructor=1, include_cells=True)
        seen = [p["constructor"] for p in parents]
        self.assertEqual(seen, list(ADMITTED_CONSTRUCTORS))
        for p in parents:
            p["state"].validate()
            self.assertEqual(p["n"], p["state"].n())
            self.assertEqual(p["k"], p["state"].k())
            self.assertIsNotNone(p["ledger"])

    def test_determinism_for_fixed_seed(self):
        p1 = seed_parents(seed=17, limit_per_constructor=2, include_cells=True)
        p2 = seed_parents(seed=17, limit_per_constructor=2, include_cells=True)
        self.assertEqual(len(p1), len(p2))
        for a, b in zip(p1, p2):
            self.assertEqual(a["constructor"], b["constructor"])
            self.assertEqual(a["state"], b["state"])
            self.assertEqual(a["ledger"].full, b["ledger"].full)

    def test_unpriced_constructors_start_at_zero_to_inf(self):
        # include_cells defaults to False so constructed ledgers start at [0, +inf).
        parents = seed_parents(seed=5, limit_per_constructor=1)
        for p in parents:
            self.assertFalse(any(k in p["spec"] for k in LEDGER_INPUT_KEYS))
            if p["k"] > 0:
                self.assertEqual(p["ledger"].full, Interval(0, None), p["constructor"])

    def test_sourced_cells_attached_when_requested(self):
        cell_constructors = ("L-HGP", "L-NESTED-CSS", "A-CONCAT", "A-DOUBLE")
        parents = seed_parents(
            constructors=cell_constructors,
            seed=0,
            limit_per_constructor=1,
            include_cells=True,
        )
        for p in parents:
            self.assertGreater(p["ledger"].full.lower, 0, p["constructor"])
            self.assertTrue(p["ledger"].conditions, p["constructor"])
            self.assertNotIn("seeder:", p["spec"]["constructor_cell"]["source"])

    def test_a_product_never_fabricates_display_certificate(self):
        parents = seed_parents(
            constructors=("A-PRODUCT",),
            seed=0,
            limit_per_constructor=2,
            include_cells=True,
        )
        for p in parents:
            self.assertNotIn("constructor_cell", p["spec"])
            self.assertEqual(p["ledger"].full, Interval(0, None))

    def test_seed_discovery_loop_integration(self):
        model = FixedAllocationBaseline()
        router = DecisionRouter({model.name: model}, default=model.name)
        runs = seed_discovery_loop(
            router,
            target=2,
            budget=2,
            verifier=_dummy_verifier,
            constructors=("L-HGP", "L-GROUP-ALGEBRA", "L-BRUHAT", "L-MONOMIAL", "L-BOOTSTRAP"),
            seed=99,
            limit_per_constructor=1,
        )
        self.assertEqual(len(runs), 5)
        for run in runs:
            self.assertIn("candidates", run["step_result"].export)

    def test_seeder_does_not_import_oracle(self):
        tree = ast.parse(Path("machine/seeder.py").read_text())
        for node in ast.walk(tree):
            if isinstance(node, ast.Import):
                for alias in node.names:
                    self.assertNotIn("oracle", alias.name)
            elif isinstance(node, ast.ImportFrom):
                self.assertNotIn("oracle", node.module or "")


SAMPLED = ("L-BRUHAT", "L-BOOTSTRAP", "L-SHEAF", "L-CLIFFORD-IMAGE",
           "A-QUOTIENT")


class SampledSeederTests(unittest.TestCase):
    """The five seeders that began as fixed presets now sample past them."""

    LIMIT = 8

    def test_presets_first_then_samples_up_to_limit(self):
        for name in SAMPLED:
            with self.subTest(constructor=name):
                presets = seed_constructor_specs(
                    constructors=[name], seed=3, limit_per_constructor=1)
                specs = seed_constructor_specs(
                    constructors=[name], seed=3,
                    limit_per_constructor=self.LIMIT)
                self.assertEqual(len(specs), self.LIMIT)
                self.assertEqual(repr(specs[0]), repr(presets[0]))
                self.assertEqual(len({repr(s) for s in specs}), self.LIMIT)

    def test_sampled_parents_construct_with_logical_qubits(self):
        for name in SAMPLED:
            with self.subTest(constructor=name):
                parents = seed_parents(constructors=[name], seed=11,
                                       limit_per_constructor=self.LIMIT)
                for parent in parents[3:]:  # past every preset list
                    parent["state"].validate()
                    self.assertGreater(parent["k"], 0)

    def test_samples_depend_on_the_seed(self):
        for name in SAMPLED:
            with self.subTest(constructor=name):
                a = seed_constructor_specs(constructors=[name], seed=1,
                                           limit_per_constructor=self.LIMIT)
                b = seed_constructor_specs(constructors=[name], seed=2,
                                           limit_per_constructor=self.LIMIT)
                self.assertNotEqual([repr(s) for s in a],
                                    [repr(s) for s in b])


    def test_quotient_samples_are_distinct_groups(self):
        # (dx, dy) and its inverse generate one group; listing its elements
        # in a canonical order keeps it from being sampled twice.
        specs = seed_constructor_specs(constructors=["A-QUOTIENT"], seed=1,
                                       limit_per_constructor=12)
        groups = [frozenset(tuple(sorted(perm.items())) for perm in spec["action"])
                  for spec in specs]
        self.assertEqual(len(set(groups)), len(groups))
