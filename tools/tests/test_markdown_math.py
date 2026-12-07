"""Positive and negative controls for GitHub proof Markdown math rendering."""
import unittest
from tools import check_markdown_math as math_check


class GitHubMathSyntax(unittest.TestCase):
    def test_rejects_blocked_operator_both_forms(self):
        for source in (
            r"\operatorname{lcm}(1,n)",
            r"\operatorname{sgn}g",
            r"\operatorname{disc}(L)",
            r"\operatorname*{Res}_{s=1}",
            r"\DeclareMathOperator{\trace}{tr}",
        ):
            with self.subTest(source=source):
                self.assertIsNotNone(math_check.BLOCKED.search(source))

    def test_allows_mathematically_equivalent_roman_names(self):
        for source in (
            r"\mathrm{lcm}(1,n)",
            r"\mathrm{sgn}\thinspace g",
            r"\mathrm{disc}(L)",
            r"\mathop{\mathrm{Res}}\limits_{s=1}",
            r"\mathrm{Re}\thinspace w",
        ):
            with self.subTest(source=source):
                self.assertIsNone(math_check.BLOCKED.search(source))

    def test_rejects_only_math_macro_name(self):
        self.assertIsNone(math_check.BLOCKED.search(r"\operatornamedifferent"))
        self.assertIsNone(math_check.BLOCKED.search(r"\someoperatorname"))
        self.assertIsNotNone(math_check.BLOCKED.search(r"\operatorname{Foo}"))


if __name__ == "__main__":
    unittest.main()
