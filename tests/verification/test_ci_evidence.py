"""Regression tests for publishing only complete, current-build proof records."""
from contextlib import contextmanager
from copy import deepcopy
from pathlib import Path
import json
import sys
import tempfile
import unittest

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
sys.path.insert(0, str(HERE.parent / "runner"))
from ci_evidence import checked, PROFILES
from ci_replay import LEAVES, NATIVE_SYSTEM, nested, symbol, winsock
from check_x86_llvm_binding import linked_asm
from tick_tables import table


class Evidence(unittest.TestCase):
    def test_nested_replay_order(self):
        order = [symbol(key) for key in LEAVES]
        for caller, spec in nested.CALLEES.items():
            children = [spec] if isinstance(spec[0], str) else spec
            for child, _ in children:
                self.assertLess(order.index(child), order.index(caller), (child, caller))


    @contextmanager
    def changed(self, change, isa="arm64"):
        path = self.directory / f"equal-{isa}.json"
        data = path.read_bytes()
        report = json.loads(data)
        change(report)
        path.write_text(json.dumps(report))
        try:
            yield
        finally:
            path.write_bytes(data)

    def verify(self):
        return checked(self.directory, self.build, *self.identity)

    def test_current_run(self):
        valid = self.verify()
        expected = {(symbol(n), isa) for n in LEAVES for isa in PROFILES
                    if n not in NATIVE_SYSTEM or isa != "riscv64"}
        self.assertEqual(valid, expected)
        for n in LEAVES:
            f = symbol(n)
            self.assertIn((f, "arm64"), valid)
            self.assertIn((f, "x86_64"), valid)
            if n in NATIVE_SYSTEM:
                self.assertNotIn((f, "riscv64"), valid)
                self.assertEqual(table(f, {}, valid).count("✅"), 2)
            else:
                self.assertIn((f, "riscv64"), valid)
                self.assertEqual(table(f, {}, valid).count("✅"), 3)
        self.assertNotIn("✅", table("quic_frames_out", {}, valid))

    def test_reject_wrong_native_binding(self):
        for name in (*winsock.SERVICES, "ShellFcntl"):
            def wrong_import(data):
                record, = [r for r in data["records"] if r["function"] == symbol(name)]
                record["placement"]["api"] = "different"

            with self.changed(wrong_import), self.assertRaises(ValueError):
                self.verify()

    def test_reject_wrong_udp_binding(self):
        for system in ("linux", "macos", "windows"):
            for function, adapter in (("quic_shell_send", 0), ("quic_shell_receive", 1)):
                for index, field in ((adapter, "target"), (adapter, "resume"), (1 - adapter, "service")):
                    def wrong_edge(data):
                        record, = [r for r in data["records"]
                                   if r["function"] == function and r["os"] == system]
                        record["placement"]["services"][index][field] = "0x0"

                    with self.changed(wrong_edge), self.assertRaises(ValueError):
                        self.verify()

    def test_reject_wrong_bind_edges(self):
        for system, index in (("linux", 4), ("macos", 1), ("macos", 2), ("windows", 0),
                              ("windows", 3), ("windows", 10), ("windows", 11)):
            for field in ("service", "target", "site", "resume"):
                def wrong_edge(data):
                    record, = [r for r in data["records"]
                               if r["function"] == "quic_shell_bind" and r["os"] == system]
                    record["placement"]["services"][index][field] = "0x0"

                with self.changed(wrong_edge), self.assertRaises(ValueError):
                    self.verify()

    def test_reject_wrong_wait_binding(self):
        for system in ("linux", "macos", "windows"):
            def wrong_time(data):
                record, = [r for r in data["records"]
                           if r["function"] == "quic_shell_wait" and r["os"] == system]
                record["placement"]["services"][-1]["service"] = "wrong"

            with self.changed(wrong_time), self.assertRaises(ValueError):
                self.verify()

        def wrong_counter(data):
            record, = [r for r in data["records"]
                       if r["function"] == "quic_shell_wait" and r["os"] == "windows"]
            record["placement"]["services"][0]["target"] = "0x0"

        with self.changed(wrong_counter), self.assertRaises(ValueError):
            self.verify()

    def test_reject_wrong_time_binding(self):
        for system in ("linux", "macos", "windows"):
            def wrong_time(data):
                record, = [r for r in data["records"]
                           if r["function"] == "quic_shell_clock" and r["os"] == system]
                record["placement"]["services"][-1]["service"] = "wrong"

            with self.changed(wrong_time), self.assertRaises(ValueError):
                self.verify()

        def wrong_counter(data):
            record, = [r for r in data["records"]
                       if r["function"] == "quic_shell_clock" and r["os"] == "windows"]
            record["placement"]["services"][0]["target"] = "0x0"

        with self.changed(wrong_counter), self.assertRaises(ValueError):
            self.verify()

    def test_reject_wrong_shutdown_binding(self):
        for system in ("linux", "macos", "windows"):
            def wrong_close(data):
                record, = [r for r in data["records"]
                           if r["function"] == "quic_shell_close" and r["os"] == system]
                record["placement"]["natives"][0]["api"] = "wrong"

            with self.changed(wrong_close), self.assertRaises(ValueError):
                self.verify()

    def test_reject_wrong_clock_binding(self):
        for change in (lambda n: n.reverse(), lambda n: n.pop(),
                       lambda n: n[1].update(import_slot=n[0]["import_slot"]),
                       lambda n: n[0].update(api="WS2_32.dll!QueryPerformanceCounter")):
            def wrong_clock(data):
                record, = [r for r in data["records"] if r["function"] == symbol("ShellNow")]
                change(record["placement"]["natives"])

            with self.changed(wrong_clock), self.assertRaises(ValueError):
                self.verify()

    def test_reject_stale_or_incomplete(self):
        for change in (
            lambda data: data.update(source="wrong-commit"),
            lambda data: data.update(run="stale"),
            lambda data: data.update(attempt="stale"),
            lambda data: data.update(review="not-reviewed"),
            lambda data: data["records"].pop(),
            lambda data: data["records"].append(deepcopy(data["records"][0])),
            lambda data: data["records"][0].update(proof="scoped"),
            lambda data: data["records"][0].update(theorem="other_target"),
            lambda data: data["records"][0].update(expected="different"),
            lambda data: data["records"][0].update(artifact_sha256="0" * 64),
            lambda data: data["records"][0].update(os="wrong-platform"),
        ):
            with self.changed(change), self.assertRaises(ValueError):
                self.verify()

    def test_shell_boundary(self):
        for isa in PROFILES:
            for key in ("boundary", "artifact_sha256"):
                def change(data):
                    records = data["records"]
                    row = next(r for r in records if r["function"] == "quic_shell_sockaddr")
                    core = next(r for r in records if r["function"] == "quic_action" and r["os"] == row["os"])
                    row[key] = core[key]
                with self.subTest(isa=isa, key=key), self.changed(change, isa), self.assertRaises(ValueError):
                    self.verify()

    def test_nested_returns(self):
        for isa in PROFILES:
            for symbol in ("quic_stream_handle", "quic_der_sig_put", "quic_der_sig_get"):
                def change(data):
                    row = next(r for r in data["records"] if r["function"] == symbol)
                    row["placement"]["nested"][-1]["continuation_bytes"] = "00"
                with self.subTest(isa=isa, symbol=symbol), self.changed(change, isa), self.assertRaises(ValueError):
                    self.verify()

    def test_transcript_callee(self):
        for isa in PROFILES:
            for key in ("leaf_sha256", "branch", "return"):
                def change(data):
                    row = next(r for r in data["records"] if r["function"] == "quic_append_in")
                    placement = row["placement"]
                    if key == "leaf_sha256":
                        placement[key] = "0" * 64
                    elif key == "branch":
                        placement["nested"]["bytes"] = "00"
                    else:
                        placement["calls"][0]["continuation"] = "0x0"
                with self.subTest(isa=isa, key=key), self.changed(change, isa), self.assertRaises(ValueError):
                    self.verify()

    def test_comparison_callee(self):
        for key in ("target", "site", "bytes"):
            def change(data):
                row = next(r for r in data["records"] if r["function"] == "quic_cid_is")
                row["placement"]["tail"][key] = "00"
            with self.changed(change), self.assertRaises(ValueError):
                self.verify()

    def test_connection_tail(self):
        for isa in PROFILES:
            for symbol in ("quic_conn_close", "quic_conn_drain"):
                def change(data):
                    row = next(r for r in data["records"] if r["function"] == symbol)
                    row["placement"]["tail"]["bytes"] = "00"
                with self.changed(change, isa), self.assertRaises(ValueError):
                    self.verify()

    def test_receiver_helpers(self):
        for isa in PROFILES:
            for name in ("quic_range_insert", "quic_range_remove"):
                def change(data):
                    row = next(r for r in data["records"] if r["function"] == "quic_recv_pn")
                    row["placement"]["nested"][name]["calls"][0]["continuation_bytes"] = "00"
                with self.changed(change, isa), self.assertRaises(ValueError):
                    self.verify()

    def test_drain_image_by_os(self):
        def change(data):
            rows = {r["os"]: r for r in data["records"] if r["function"] == "quic_conn_drain"}
            linux = rows["linux"]
            linux["image_sha256"] = linux["placement"]["image_sha256"] = rows["macos"]["image_sha256"]
        with self.changed(change, "x86_64"), self.assertRaises(ValueError):
            self.verify()

    def test_timer_callee(self):
        for isa in PROFILES:
            for symbol in ("quic_close_timer", "quic_idle_reset", "quic_phase_start"):
                for field in ("site", "bytes", "continuation", "continuation_bytes", "pto_entry", "pto_image_sha256"):
                    def change(data):
                        timer = next(r for r in data["records"] if r["function"] == symbol)
                        binding = timer["placement"]
                        (binding if field.startswith("pto_") else binding["nested"])[field] = "00"
                    with self.subTest(isa=isa, function=symbol, field=field), self.changed(change, isa), self.assertRaises(ValueError):
                        self.verify()

    def test_admission_callee(self):
        for isa in PROFILES:
            for key in ("site", "caller", "bytes", "displacement", "continuation", "continuation_bytes",
                        "ring_entry", "ring_sha256"):
                def change(data):
                    gate = next(r for r in data["records"] if r["function"] == "quic_may_elicit")
                    placement = gate["placement"]
                    (placement if key.startswith("ring_") else placement["ring_call"])[key] = "00"
                with self.subTest(isa=isa, key=key), self.changed(change, isa), self.assertRaises(ValueError):
                    self.verify()

    def test_rv64_registration(self):
        for change in (
            lambda data: data["records"].pop(),
            lambda data: data["modules"].pop("Models.RISCV64Platform"),
            lambda data: data["modules"].pop("Models.RISCV64Dispatch"),
            lambda data: data["records"][0].update(os="windows"),
            lambda data: data["records"][0].update(isa="arm64"),
            lambda data: data["records"][0].update(image_sha256="0" * 64),
        ):
            with self.changed(change, "riscv64"), self.assertRaises(ValueError):
                self.verify()

    def test_short_branch_target(self):
        entry = dict(offset=4, bytes="7209", asm="jb {target} <quic_rd8+0xf>")
        self.assertEqual(linked_asm(entry, "quic_rd8", 0x120, {15}), "jb 0x12f <quic_rd8+0xf>")
        for changes in (dict(bytes="7309"), dict(bytes="720a"), dict(offset=5),
                        dict(asm="jb {target} <quic_rd8+0xe>")):
            with self.assertRaises(ValueError):
                linked_asm(dict(entry, **changes), "quic_rd8", 0x120, {15, 16})
        with self.assertRaises(ValueError):
            linked_asm(entry, "quic_rd8", 0x120, {14, 16})

    def test_vector_cells_are_separate(self):
        results = {(o, i): {"quic_put16"} for i in ("x86_64", "arm64", "riscv64")
                   for o in ("linux", "windows", "macos")}
        text = table("quic_put16", results, set())
        self.assertEqual(text.count("✅"), 7)
        self.assertIn("| RISC-V | ✅ |  |  |  |", text)
        self.assertNotIn("✅", table("quic_put24", results, set()))


if __name__ == "__main__":
    source, build = map(Path, sys.argv[1:])
    with tempfile.TemporaryDirectory() as temp:
        Evidence.directory = Path(temp)
        Evidence.build = build
        for isa in PROFILES:
            name = f"equal-{isa}.json"
            data = (source / name).read_bytes()
            (Evidence.directory / name).write_bytes(data)
        report = json.loads(data)
        Evidence.identity = tuple(report[k] for k in ("source", "review", "run", "attempt"))
        unittest.main(argv=[sys.argv[0]])
