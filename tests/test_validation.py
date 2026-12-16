"""Archive and witness regression tests. Run with python3 -m unittest discover -s tests."""
import json
import shutil
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

from experiments.archive import RESULTS, read
from experiments.check import check_run
from experiments.counterexample import __main__ as replay


class WitnessTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.data = Path(tmp.name)
        for name in ("c1.csv", "c2.csv"):
            shutil.copy(replay.DATA / name, self.data)
        self.enterContext(patch.object(replay, "DATA", self.data))

    def test_published_cases(self):
        self.assertEqual([row["design"] for row in replay.traffic_cases(False)], ["c6c5a82dad"])
        self.assertEqual(len(replay.traffic_cases(True)), 7)
        self.assertEqual(len(replay.upset_cases()), 40)

    def test_missing_or_duplicate_winner(self):
        path = self.data / "c1.csv"
        lines = path.read_text().splitlines(keepends=True)
        winner, = [line for line in lines if line.startswith("c6c5a82dad,")]
        for rows in (lines[:1], [line for line in lines if line != winner], lines + [winner]):
            path.write_text("".join(rows))
            with self.assertRaisesRegex(ValueError, "C1 witness"):
                replay.traffic_cases(False)

    def test_duplicate_replaces_intermediate_design(self):
        path = self.data / "c1.csv"
        rows = path.read_text().splitlines(keepends=True)
        rows[1] = rows[2]
        path.write_text("".join(rows))
        with self.assertRaisesRegex(ValueError, "C1 witness"):
            replay.traffic_cases(True)

    def test_duplicate_upset_with_different_source_label(self):
        path = self.data / "c2.csv"
        rows = path.read_text().splitlines(keepends=True)
        rows[1] = rows[2].rsplit(",", 1)[0] + ",1218\n"
        path.write_text("".join(rows))
        with self.assertRaisesRegex(ValueError, "Duplicate C2"):
            replay.upset_cases()


class ArchiveTests(unittest.TestCase):
    def copy_run(self, contract):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        return shutil.copytree(RESULTS / contract / "simulation", Path(tmp.name) / contract / "simulation")

    def test_empty_or_modified_verilog(self):
        run = self.copy_run("c1")
        rtl = run / "designs/c6c5a82dad/design.v"
        for content in (b"", rtl.read_bytes() + b"\n"):
            rtl.write_bytes(content)
            with self.assertRaisesRegex(ValueError, "design.v: SHA-256 mismatch"):
                check_run(run)

    def test_missing_required_checks(self):
        run = self.copy_run("c2")
        path = run / "designs/858902c2ac/metrics.json"
        original = read(path)["testbench"]["checks"]
        for missing in (set(original), {"phases"}, {"upsets"}):
            metrics = read(path)
            metrics["testbench"]["checks"] = {k: v for k, v in original.items() if k not in missing}
            path.write_text(json.dumps(metrics))
            with self.assertRaisesRegex(ValueError, "expected checks"):
                check_run(run)
