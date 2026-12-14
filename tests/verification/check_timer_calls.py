"""Export timer image data from the expected statements and bind the checked PTO call."""
import ast

import check_close_timer_baseline as timer
import check_idle_reset_linked as idle
from ci_modules import digest, require

SYMBOLS = {"quic_close_timer", "quic_idle_reset"}
PTO = "quic_pto_period"
FORMATS = {"linux": "ELF", "macos": "Mach-O", "windows": "PE"}


def extract(job, expected, prefix, isa):
    suffix, _, pto_image, _, retire = timer.MODELS[isa]
    leaf = f"Quic.PTOPeriodUncapped.{suffix}"
    leaf_bytes = (f"{leaf}.{pto_image}" if isa != "arm64" else
                  f"({leaf}.words.flatMap fun w => [0, 8, 16, 24].map fun n => UInt8.ofNat ((w >>> n).toNat))")
    src = job.out / "TimerRegistration.lean"
    lines = [f"import {expected}", f'#eval IO.FS.writeBinFile "TimerPTO.bin" ⟨({leaf_bytes}).toArray⟩']
    targets = {k: v for k, v in timer.PROFILES.items() if k.endswith("-" + isa)}
    close = prefix.split(".")[1] == "CloseTimer"
    for target, profile in targets.items():
        model = f"{prefix}.model" if isa == "riscv64" else f"({prefix}.model .{profile})"
        lines.append(f'#eval IO.FS.writeBinFile "{target}.timer" ⟨{model}.image.toArray⟩')
        if close:
            value = (f"let s := Quic.CloseTimer.Linked.sites .{profile}; "
                     f"(s.timer.toNat, (Quic.CloseTimer.Registered.incoming .{profile}).map "
                     f"(fun c => (c.distance, c.branch.map UInt8.toNat)), "
                     f"s.call.toNat, s.continuation.toNat, s.pto.toNat, ({retire}), "
                     f"(Quic.CloseTimer.Registered.fetchTail .{profile}).map UInt8.toNat)")
        else:
            value = (f"let p := Quic.PTOPeriodUncapped.Linked.Profile.{profile}; "
                     "let base := Quic.IdleReset.Linked.entry p; "
                     "(base.toNat, (base - Quic.IdleReset.Linked.ptoDistance p).toNat, "
                     "(base + Quic.IdleReset.Linked.ptoContinuationOffset p).toNat, "
                     "(Quic.IdleReset.Linked.incoming p).map (fun c => "
                     "(c.offset, c.callBytes.map UInt8.toNat, c.continuationBytes.map UInt8.toNat)), "
                     f"{model}.image.map UInt8.toNat)")
        lines.append(f'#eval IO.FS.writeFile "{target}.txt" (reprStr ({value}))')
    src.write_text("\n".join(lines) + "\n")
    job.run("lean", src)
    model = job.out / f"linux-{isa}.timer"
    for target in targets:
        require(digest(model) == digest(job.out / f"{target}.timer"), f"timer bytes differ for {target}")
    return (model, job.out / "TimerPTO.bin", close,
            {k: ast.literal_eval((job.out / f"{k}.txt").read_text()) for k in targets})


def check(args, manifest, image, leaf, close, registrations):
    placements = {}
    for target, info in manifest["artifacts"].items():
        path = args.artifact_root / info["path"]
        registration = registrations[target]
        if close:
            row = timer.check(args.objdump, path, target, image.read_bytes(), leaf.read_bytes(),
                              digest(leaf), registration, tails=True)
        else:
            row = idle.check(args.objdump, path, target, registration, leaf)
        row.update(image_sha256=digest(image), format=FORMATS[target.split("-")[0]])
        placements[target] = row
    return placements


def check_callee(entry, callee):
    require(callee["function"] == PTO and callee["proof"] == "equal", "wrong timer callee")
    for key in ("os", "isa", "boundary", "source_commit", "artifact_sha256"):
        require(entry[key] == callee[key], f"timer callee differs at {key}")
    binding = entry["placement"]
    require(binding["pto_entry"] == callee["linked_entry"] and
            binding["pto_image_sha256"] == callee["image_sha256"], "PTO implementation differs")
    edges = [edge for edge in callee["placement"]["calls"] if edge["caller"] == entry["function"]]
    require(edges == [binding["nested"]], "wrong PTO branch or continuation")
