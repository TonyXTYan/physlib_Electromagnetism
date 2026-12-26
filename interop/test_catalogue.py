import contextlib
import io
import unittest
from unittest.mock import patch

if __package__:
    from . import catalogue
else:
    import catalogue


class CatalogueTests(unittest.TestCase):
    def test_search_by_topic_and_project(self):
        with contextlib.redirect_stdout(io.StringIO()) as output:
            catalogue.search(catalogue.catalogue(), ["AtLaS", "flux"])
        self.assertIn("coulomb_centered_sphere_flux", output.getvalue())
        self.assertNotIn("TauCeti.newtonianKernel_three", output.getvalue())

    def test_axiom_checks_do_not_pass_vacuously(self):
        header = "name\tkind\tmodule\tline\taxioms\n"
        adapter = "local\ttheorem\tBridge\t1\tpropext\n"
        theorem = "ext\ttheorem\tExternal\t1\tQuot.sound\n"
        rows = [{"name": "ext", "module": "External", "evidence": "probe"}]
        for result, message in [
            (theorem, "no bridge"),
            (adapter, "missing imports"),
            (adapter + theorem.replace("External", "Other"), "wrong origin"),
            (adapter.replace("propext", "sorryAx") + theorem, "forbidden axioms"),
            (adapter + theorem.replace("Quot.sound", "custom"), "forbidden axioms"),
        ]:
            with self.subTest(message=message), patch.object(catalogue.subprocess, "check_output",
                    return_value=header + result), contextlib.redirect_stdout(io.StringIO()):
                with self.assertRaisesRegex(ValueError, message):
                    catalogue.check_axioms(rows, "Bridge", {})

    def test_licence_change_blocks_probe(self):
        with patch.object(catalogue.subprocess, "check_output", return_value=b"0" * 40):
            with self.assertRaisesRegex(ValueError, "review again"):
                catalogue.validate_source("tau", catalogue.PROJECTS["tau"], [], ".")
