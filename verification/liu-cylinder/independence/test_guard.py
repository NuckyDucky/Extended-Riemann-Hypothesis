"""Small regression cases for the boundary between zeta identities and line hypotheses."""
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))
import verify as v

ROOT = "FieldTarget.CylinderThesis.Ellipse.Corners.Census.extra_direction"
VALUE = "riemannZeta"
OWNER = "Mathlib.NumberTheory.LSeries.RiemannZeta"


def rows():
    return {ROOT: ("HelixSeries", "theorem", ["shared"]),
            "shared": ("HelixSeries", "definition", [VALUE]),
            VALUE: (OWNER, "definition", [])}


class Checks(unittest.TestCase):
    def check(self, graph, roots=(ROOT,)):
        return v.walk(graph, list(roots), {"HelixSeries"})

    def test_value(self):
        self.assertEqual(self.check(rows())["zetaDependencies"], {ROOT: [VALUE]})

    def test_shared_dependency_cannot_leak(self):
        graph = rows()
        graph["other"] = ("HelixSeries", "theorem", ["shared"])
        with self.assertRaisesRegex(ValueError, "other"):
            self.check(graph, (ROOT, "other"))

    def test_unreviewed_even_in_mathlib(self):
        for name in ("RiemannHypothesis", "riemannZeta_new", "tensor", "spectral"):
            with self.subTest(name=name):
                graph = rows()
                graph[VALUE][2].append(name)
                graph[name] = (OWNER, "theorem", [])
                with self.assertRaisesRegex(ValueError, "Review required"):
                    self.check(graph)

    def test_unfamiliar_axiom_or_historical_import(self):
        for module, kind in (("OAI.Example", "theorem"), ("Mathlib", "axiom")):
            graph = rows()
            graph[VALUE][2].append("unexpected")
            graph["unexpected"] = (module, kind, [])
            with self.assertRaisesRegex(ValueError, "Review required"):
                self.check(graph)

    def test_changed_kind_or_owner(self):
        for module, kind in ((OWNER, "axiom"), ("HelixSeries", "definition")):
            graph = rows()
            graph[VALUE] = (module, kind, [])
            with self.assertRaisesRegex(ValueError, "owner or kind"):
                self.check(graph)

    def test_missing_or_extra_fact(self):
        for name in ("analyticOn_riemannZeta", None):
            graph = rows()
            if name:
                graph[VALUE][2].append(name)
                graph[name] = (OWNER, "theorem", [])
            else:
                graph["shared"][2].clear()
            with self.assertRaisesRegex(ValueError, "Changed zeta dependencies"):
                self.check(graph)

    def test_graph_checks_changes_invisible_to_counts(self):
        # Both modules and both dependencies are already reachable. Neither
        # owner is a known zeta fact, so the old counts and alerts stay equal.
        a = "FieldTarget.CylinderThesis.Ellipse.Spin.Weave.complete"
        b = "FieldTarget.CylinderThesis.TurnPulse.sublinear"
        graph = {
            a: ("HelixComplete", "theorem", ["helper"]),
            b: ("TurnLink", "theorem", []),
            "helper": ("HelixComplete", "definition", [b]),
        }
        def baseline(data):
            return v.walk(data, [a, b], {"HelixComplete", "TurnLink"})

        expected = v.graph_digest(graph)
        self.assertEqual(v.check_graph(graph, expected), expected)
        for name, changed in (
            (a, ("TurnLink", "theorem", ["helper"])),
            (a, ("HelixComplete", "theorem", ["helper", b])),
            ("helper", ("HelixComplete", "opaque", [b])),
        ):
            with self.subTest(changed=changed):
                altered = {**graph, name: changed}
                self.assertEqual(baseline(altered), baseline(graph))
                with self.assertRaisesRegex(ValueError, "Dependency graph changed"):
                    v.check_graph(altered, expected)

    def test_order_and_duplicate_edges(self):
        graph = rows()
        graph[ROOT][2].append(VALUE)
        expected = v.graph_digest(graph)
        graph[ROOT][2].reverse()
        self.assertEqual(v.check_graph(dict(reversed(graph.items())), expected), expected)
        graph[ROOT][2].append(VALUE)
        with self.assertRaisesRegex(ValueError, "Duplicate dependency"):
            v.check_graph(graph, expected)

    def test_actual_no_axioms_message(self):
        log = (v.HERE / "statements.txt").read_text(encoding="utf-8")
        roots = v.lines(v.HERE / "claims.txt")
        exact = "does not depend on any axioms"
        self.assertIn(exact, log)
        v.statements(log, roots)
        for altered in ("", "depends on axioms: []", "depends on axioms: [sorryAx]",
                        exact + " depends on axioms: [sorryAx]"):
            with self.assertRaises(ValueError):
                v.statements(log.replace(exact, altered, 1), roots)


if __name__ == "__main__":
    unittest.main()
