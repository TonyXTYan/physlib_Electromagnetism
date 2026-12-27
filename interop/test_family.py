"""Run with python3 -B interop/test_family.py from the repository root."""

from contextlib import redirect_stdout
from io import StringIO
import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

if __package__:
    from . import family
else:
    import family


def pin(name, **fields):
    return {"name": name, "type": "git", "url": f"https://example.org/{name}",
            "rev": "a" * 40, **fields}


class FamilyTest(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)
        self.a, self.b, *_ = sorted(family.REQUIRED)
        for folder in family.REQUIRED:
            self.write(folder)

    def write(self, folder, *extra, project=None, lean="leanprover/lean4:v4.36.0"):
        path = self.root / folder
        path.mkdir(exist_ok=True)
        (path / "lean-toolchain").write_text(lean + "\n")
        manifest = {"name": project or folder, "packages": [pin("Physlib"), pin("mathlib"), *extra]}
        (path / "lake-manifest.json").write_text(json.dumps(manifest))

    def test_optional_and_inherited_pins(self):
        self.write(self.a, pin("TauCeti", inherited=True, inputRev="main"))
        self.write(self.b, pin("TauCeti", url="https://example.org/TauCeti.git"))
        with redirect_stdout(StringIO()) as output:
            family.check(self.root)
        self.assertIn("3 compatible Git pins", output.getvalue())

    def test_conflicting_pins_in_new_sibling(self):
        self.write(self.a, pin("TauCeti"))
        for change in ({"rev": "b" * 40}, {"url": "https://example.org/fork"}, {"subDir": "src"}):
            self.write("physlib_New", pin("TauCeti", **change))
            with self.subTest(change=change), self.assertRaisesRegex(ValueError, "incompatible.*TauCeti"):
                family.check(self.root)

    def test_missing_or_unresolved_pins(self):
        for change in ({"rev": None}, {"rev": "main"}, {"url": ""}, {"type": "path"}):
            self.write(self.a, pin("other", **change))
            with self.subTest(change=change), self.assertRaisesRegex(ValueError, "resolved Git pin"):
                family.check(self.root)
        manifest = self.root / self.a / "lake-manifest.json"
        manifest.write_text(json.dumps({"name": self.a, "packages": [pin("Physlib")]}))
        with self.assertRaisesRegex(ValueError, "lacks mathlib"):
            family.check(self.root)

    def test_toolchain_and_missing_checkout(self):
        self.write(self.b, lean="leanprover/lean4:v4.35.0")
        with self.assertRaisesRegex(ValueError, "lean-toolchain"):
            family.check(self.root)
        (self.root / self.b).rename(self.root / "other")
        with self.assertRaisesRegex(ValueError, "missing checkouts"):
            family.check(self.root)

    def test_duplicate_packages(self):
        self.write(self.a, pin("Physlib"))
        with self.assertRaisesRegex(ValueError, "duplicate package"):
            family.check(self.root)
        self.write(self.a, project=self.b)
        with self.assertRaisesRegex(ValueError, "duplicates"):
            family.check(self.root)

    def test_cycle_uses_package_names(self):
        self.write(self.a, pin("B"), project="A")
        self.write(self.b, pin("A"), project="B")
        with self.assertRaisesRegex(ValueError, "dependency cycle"):
            family.check(self.root)

    def test_checkout_drift_is_a_warning(self):
        self.write(self.a, pin(self.b))
        with patch.object(family, "checkout_head", return_value="b" * 40), redirect_stdout(StringIO()) as output:
            family.check(self.root)
        self.assertIn(f"warning: {self.a} pins {self.b}", output.getvalue())
        self.assertNotIn(str(self.root), output.getvalue())


if __name__ == "__main__":
    unittest.main()
