"""Controls for rank arithmetic, four-leaf fibers and the Lean audit gate."""

import subprocess
import sys
import unittest
from fractions import Fraction
from itertools import combinations
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from lean.build import ENDPOINTS, audit_output, compile_order
from src.check_vwc_bounds import lc_slack, uni_slack


class BoundsTests(unittest.TestCase):
    def test_signs_at_boundary(self):
        self.assertEqual(lc_slack(35, 17), -1224)
        self.assertEqual(lc_slack(35, 18), -306)
        self.assertEqual(uni_slack(36, 21), 0)
        self.assertEqual(uni_slack(37, 22), -24)
        self.assertGreater(uni_slack(36, 20), 0)
        self.assertGreater(uni_slack(36, 22), 0)

    def test_four_leaf_counts_from_edges(self):
        # Pair (0,1) is the center with four leaf pairs. An outside neighbor
        # blocking vertex 0 can only remove selections in the "yes" group.
        edges = {(i, i + 1) for i in range(0, 10, 2)} | {(0, i) for i in (2, 4, 6, 8)}
        ratios = []
        for z in range(6):
            selections = [
                s
                for s in combinations(range(10), z)
                if all(a not in s or b not in s for a, b in edges)
            ]
            yes = sum(0 in s for s in selections)
            no = len(selections) - yes
            if not z:
                self.assertEqual((yes, no), (0, 1))
                continue
            ratios.append(Fraction(no, yes))
            self.assertGreaterEqual(no, 8 * yes)
        self.assertEqual(ratios, [9, 8, Fraction(28, 3), 12, 16])

    def test_optimized_checker_rejects_skipped_assertions(self):
        check = subprocess.run(
            [sys.executable, "-B", "-O", "src/check_vwc_bounds.py"],
            cwd=ROOT,
            check=False,
            capture_output=True,
            text=True,
        )
        self.assertNotEqual(check.returncode, 0)
        self.assertIn("Requires Python assertions", check.stderr)


class AuditTests(unittest.TestCase):
    def test_import_graph(self):
        modules = {p.stem: p for p in (ROOT / "lean").glob("VWC*.lean")}
        self.assertEqual(len(modules), 57)
        order = compile_order({**modules, "Audit": ROOT / "lean/Audit.lean"})
        self.assertLess(order.index("VWCConvolutionHall"), order.index("Audit"))

    def test_reject_unexpected_axioms(self):
        for extra in ("sorryAx", "Lean.ofReduceBool", "Assumed.bound"):
            with self.subTest(extra=extra), self.assertRaisesRegex(ValueError, "Unapproved"):
                audit_output(f"'result' depends on axioms: [propext, {extra}]")

    def test_require_all_endpoint_reports(self):
        reports = [
            f"'{n}' depends on axioms: [propext, Classical.choice, Quot.sound]"
            for n in sorted(ENDPOINTS)
        ]
        audit_output("\n".join(reports), final=True)
        for i in range(len(reports)):
            with self.subTest(i=i), self.assertRaisesRegex(ValueError, "endpoint set"):
                audit_output("\n".join(reports[:i] + reports[i + 1 :]), final=True)
