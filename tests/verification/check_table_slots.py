"""Compare slot conversions to the linked calls, fetches and return sequences."""
import ast

import check_conn_at_linked as conn_at
import check_conn_index_linked as conn_index
import check_stream_at_linked as stream_at
import check_stream_index_linked as stream_index
from ci_modules import digest, require

CHECKS = {"ConnAt": conn_at, "ConnIndex": conn_index, "StreamAt": stream_at, "StreamIndex": stream_index}


def extract(job, expected, prefix, isa):
    name = prefix.split(".")[1]
    targets = {k: v for k, v in conn_at.PROFILES.items() if k.endswith("-" + isa)}
    lines = [f"import {expected}", f"open Quic.{name}.Registered Quic.Put24.Contract"]
    setup = ", s.setup.map UInt8.toNat" if name == "StreamIndex" else ""
    retire = "((trace p ⟨0, 0, 0, 0, 0, 0⟩).map fun item => item.1.toNat)" if name.endswith("Index") else         "(fetchSites p).map Prod.fst"
    padding = "(fetchPadding p).map UInt8.toNat" if name != "StreamAt" else "([] : List Nat)"
    prologue = "(setup p).map UInt8.toNat" if name == "ConnIndex" else "([] : List Nat)"
    for target, profile in targets.items():
        lines.append(f'#eval IO.FS.writeBinFile "{target}.slot" ⟨(image .{profile}).toArray⟩')
        lines.append(f'#eval IO.FS.writeFile "{target}.sites" (reprStr (let p := Profile.{profile}; '
                     '((linkedEntry p).toNat, (incoming p).map (fun s => '
                     f'(s.offset, s.call.map UInt8.toNat, s.continuation.map UInt8.toNat{setup})), '
                     f'{retire}, fetchSites p, {padding}, {prologue})))')
    src = job.out / "SlotRegistration.lean"
    src.write_text("\n".join(lines) + "\n")
    job.run("lean", src)
    model = job.out / f"linux-{isa}.slot"
    for target in targets:
        require(digest(model) == digest(job.out / f"{target}.slot"), f"different slot image on {target}")
    return model, name, {t: ast.literal_eval((job.out / f"{t}.sites").read_text()) for t in targets}


def check(args, manifest, model, name, registrations):
    placements = {}
    for target, info in manifest["artifacts"].items():
        entry, incoming, retire, fetch, pad, setup = registrations[target]
        extra = [] if name == "StreamAt" else [bytes(pad)]
        if name == "ConnIndex":
            extra.append(bytes(setup))
        placements[target] = CHECKS[name].check(args.objdump, args.artifact_root / info["path"], target,
                                                model.read_bytes(), digest(model), entry, incoming,
                                                retire, fetch, *extra)
    return placements
