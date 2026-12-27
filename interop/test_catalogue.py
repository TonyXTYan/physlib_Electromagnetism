import contextlib
import io
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

if __package__:
    from . import catalogue
else:
    import catalogue


class CatalogueTests(unittest.TestCase):
    def test_search_sibling_links(self):
        rows = catalogue.catalogue() + catalogue.bridges()
        self.assertEqual(len(rows), len({r["name"] for r in rows}))
        with contextlib.redirect_stdout(io.StringIO()) as output:
            catalogue.search(rows, ["doppler", "boost_observables"])
        self.assertIn("PhysLibRelativity.SR.PlaneWave.boost_observables", output.getvalue())
        self.assertRegex(output.getvalue(),
                         r"physlib_Relativity/blob/[0-9a-f]{40}/PhysLibRelativity/SR/PlaneWave.lean#L\d+")

    def test_combined_manifest(self):
        # Exercise the committed consumer lock without needing sibling clones in CI.
        projects = {key: p["repo"].split("/")[-1] for key, p in catalogue.LIBRARIES.items()
                    if key not in {"Physlib", "mathlib"}}
        projects["PhyslibElectromagnetism"] = catalogue.HOST.name
        data = (catalogue.COMBINED / "lake-manifest.json").read_bytes()
        external = {key: (url, subdir, rev) for key, (url, rev, subdir) in catalogue.pins(data).items()
                    if key not in projects}
        with patch.object(catalogue.family, "check", return_value=(projects, external)), \
                patch.object(catalogue.family, "checkout_head", side_effect=lambda p: external[p.name][2]):
            paths, _ = catalogue.combined_paths()
            self.assertEqual(paths["PhyslibElectromagnetism"], catalogue.HOST)
            url, subdir, _ = external["mathlib"]
            external["mathlib"] = (url, subdir, "0" * 40)
            with self.assertRaisesRegex(ValueError, "mathlib: combined pin mismatch"):
                catalogue.combined_paths()

    def test_module_collision(self):
        with tempfile.TemporaryDirectory() as tmp:
            paths = {k: Path(tmp) / k for k in ("A", "B")}
            for root in paths.values():
                file = root / ".lake/build/lib/lean/Optics/Wave.olean"
                file.parent.mkdir(parents=True)
                file.touch()
            with self.assertRaisesRegex(ValueError, "belongs to both A and B"):
                catalogue.check_module_owners(paths)

    def test_combined_audit_checks_each_result(self):
        rows = [{"name": "ext", "module": "External", "evidence": "import"}]
        data = ("name\tkind\tmodule\tline\taxioms\n"
                "ext\ttheorem\tExternal\t1\tpropext\n"
                "PhyslibInterop.gap_ordinary\ttheorem\tCombined\t1\tQuot.sound\n")
        with patch.object(catalogue.subprocess, "check_output", return_value=data), \
                contextlib.redirect_stdout(io.StringIO()):
            with self.assertRaisesRegex(ValueError, "missing combined results"):
                catalogue.check_axioms(rows, "Combined", {})

    def test_audit_cannot_shadow_a_theorem(self):
        row = {"name": "ext", "module": "External", "evidence": "import"}
        with self.assertRaisesRegex(ValueError, "duplicate theorem"):
            catalogue.check_axioms([row, dict(row, module="Other")], "Combined", {})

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
