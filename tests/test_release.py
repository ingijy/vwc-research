"""Reproduce the acceptance regressions identified in the review of the first archive."""

import hashlib
import itertools
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))
from phase_polynomials import failures, valley_ends


class ReleaseTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.project = Path(tmp.name) / "research_vwc"
        # Start with the actual release payload, even inside a developer checkout.
        manifest = ROOT / "SHA256SUMS"
        self.project.mkdir()
        shutil.copyfile(manifest, self.project / manifest.name)
        for row in manifest.read_text(encoding="utf-8").splitlines():
            relative = row.split("  ", 1)[1]
            target = self.project / relative
            target.parent.mkdir(exist_ok=True, parents=True)
            shutil.copyfile(ROOT / relative, target)

    def refresh_checksums(self):
        manifest = self.project / "SHA256SUMS"
        paths = sorted(p for p in self.project.rglob("*") if p.is_file() and p != manifest)
        lines = [hashlib.sha256(p.read_bytes()).hexdigest() + "  " + p.relative_to(self.project).as_posix()
                 for p in paths]
        manifest.write_text("\n".join(lines) + "\n", encoding="utf-8")

    def rejected(self, message, *entry):
        command = entry or ("verify.py",)
        p = subprocess.run([sys.executable, "-B", *command], cwd=self.project,
                           capture_output=True, text=True, encoding="utf-8")
        self.assertNotEqual(p.returncode, 0, p.stdout)
        self.assertIn(message, p.stderr)

    def test_valid_release(self):
        p = subprocess.run([sys.executable, "-B", "verify.py"], cwd=self.project,
                           capture_output=True, text=True, encoding="utf-8")
        self.assertEqual(p.returncode, 0, p.stderr)
        self.assertIn("PASS: both witness claims", p.stdout)

    def test_unimodal_graph_in_nonunimodal_slot(self):
        data = self.project / "data"
        for source in (data / "witness_lc").iterdir():
            shutil.copyfile(source, data / "witness_unimodal" / source.name)
        self.refresh_checksums()
        self.rejected("required nonunimodality is absent")
        self.rejected("release unimodality claim", "src/verify_edges.py", "data/witness_unimodal")

    def test_nonunimodal_graph_in_log_concavity_slot(self):
        data = self.project / "data"
        for source in (data / "witness_unimodal").iterdir():
            shutil.copyfile(source, data / "witness_lc" / source.name)
        self.refresh_checksums()
        self.rejected("manuscript target differs")
        self.rejected("release log-concavity claim", "src/verify_edges.py", "data/witness_lc")

    def test_stale_summary_and_missing_field(self):
        relative = "data/witness_lc"
        certfile = self.project / relative / "certificate.json"
        original = json.loads(certfile.read_bytes())
        changed = dict(original)
        changed["local"] = dict(original["local"], lc_defect=0)
        certfile.write_text(json.dumps(changed), encoding="utf-8")
        self.refresh_checksums()
        self.rejected("certificate differs at local")
        self.rejected("certificate differs at local", "src/verify_edges.py", relative)
        for key in ("order", "edges", "alpha", "global_maxima", "unimodal_allowing_plateaus"):
            with self.subTest(key=key):
                changed = dict(original)
                del changed[key]
                certfile.write_text(json.dumps(changed), encoding="utf-8")
                self.rejected("missing certificate field", "src/verify_edges.py", relative)

    def test_missing_manifest(self):
        (self.project / "SHA256SUMS").unlink()
        self.rejected("Missing SHA256SUMS")

    def test_missing_or_unlisted_file(self):
        note = self.project / "notes/experiments.md"
        note.rename(note.with_suffix(".copy"))
        self.rejected("Manifest file set differs")

    def test_duplicate_manifest_line(self):
        manifest = self.project / "SHA256SUMS"
        text = manifest.read_text(encoding="utf-8")
        manifest.write_text(text + text.splitlines()[0] + "\n", encoding="utf-8")
        self.rejected("Duplicate manifest entry")

    def test_stale_digest(self):
        note = self.project / "notes/experiments.md"
        note.write_bytes(note.read_bytes() + b"\n")
        self.rejected("Hash mismatch")

    def test_incorrect_manuscript_margin(self):
        source = self.project / "report/witness_values.tex"
        text = source.read_text(encoding="utf-8").replace("496{,}250", "496{,}249")
        source.write_text(text, encoding="utf-8")
        self.refresh_checksums()
        self.rejected("Paper differs at LcFloor")

    def test_construction_spec_and_edges_disagree(self):
        path = self.project / "data/witness_lc/specification.json"
        spec = json.loads(path.read_bytes())
        spec["a"] += 1
        path.write_text(json.dumps(spec, indent=2) + "\n", encoding="utf-8")
        self.refresh_checksums()
        self.rejected("Construction differs at data/witness_lc/specification.json")


class UnimodalityTests(unittest.TestCase):
    def test_strict_and_flat_valleys_have_distinct_meanings(self):
        self.assertEqual(failures([1, 5, 4, 4, 5])[1], [])
        self.assertEqual(valley_ends([1, 5, 4, 4, 5]), [3])
        self.assertEqual(valley_ends([1, 5, 4, 6, 3, 3, 5]), [2, 5])
        self.assertEqual(valley_ends([1, 4, 4, 3, 3]), [])

    def test_against_definition_at_every_possible_peak(self):
        for length in range(1, 7):
            for s in itertools.product((1, 2, 3), repeat=length):
                unimodal = any(all(s[j] <= s[j+1] for j in range(k))
                               and all(s[j] >= s[j+1] for j in range(k, length-1))
                               for k in range(length))
                self.assertEqual(not valley_ends(s), unimodal, s)


if __name__ == "__main__":
    unittest.main()
