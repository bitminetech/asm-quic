# `quic_conn_find` linked development evidence

The [function requirements](../reference/connections.md#function-quic_conn_find)
and [Lean reference](../../lean/Reference/QuicConnFind.lean) define a lookup
of the local eight-byte connection ID. A successful call writes a
node-relative slot offset or zero on a miss.

The linked routines take separate pointers for wire bytes, length, the node
and the output word. The x86-64 routine uses an eight-byte return frame.
The ARM64 and RV64GC routines return through their link registers. Each
profile has five direct call sites in `quic_on_datagram`.

| ISA | Linked profiles | Registered Lean statements |
|---|---|---|
| x86-64 | Linux, Windows, macOS | [Statement](../../lean/Expected/QuicConnFindX86.lean) |
| ARM64 | Linux, Windows, macOS | [Statement](../../lean/Expected/QuicConnFindARM64.lean) |
| RV64GC | Linux | [Statement](../../lean/Expected/QuicConnFindRV.lean) |

The [linked-image checker](../../tests/verification/check_conn_find_linked.py)
compares each runner with the sealed registration, including the decoded
instruction boundaries, direct branch destinations, caller argument setup and
continuation bytes. It checks executable region mappings and relocations.
RV64GC includes two padding bytes in its final aligned fetch.

The [focused runner](../../tests/verification/quic_conn_find_vectors.c)
passed 589,832 cases per profile on Linux x86-64, Linux ARM64, Linux RV64GC
and native macOS ARM64. Those profiles also passed the full runner suites.
The [Lean vector runner](../../tests/runner/lean/QuicConnFindVectors.lean)
passed the same 589,832 logical cases under Lean 4.29.1.

## Recorded inputs and outputs

| Artifact | Version or SHA-256 |
|---|---|
| Assembly and immediate callers | `a2fc6692a60ed533deb109febb07b783a746599e` |
| Seven-runner manifest | `8725ba918736df72c8f70490849213bbdacf7689c21cb050fce6c16e0228744b` |
| Independent linked development report | `965c25257cc01ebe651d23ebc24bb51a515dbf389fc1d01fe27da3ce45764844` |
| Linked-image checker output | `9073c0643be312046db691cd962a7d0f3593e7bd5d78e8a6e277d8d5b37dd5dd` |
| Independent reference closure | `1073ea4c3d771f945325f980d2b72799fc24921a3dbd6a0dfaec1c9c67b47fd8` |
| x86-64 statement closure | `48948e4a55ea925f0308994362e9dae4a0d67186ad73193e9e610f23d3fc7b14` |
| ARM64 statement closure | `cf94a72d592e59ccdd3d8b6ef4c41323198818d2536a3a0dfc38c97ac90e6ec6` |
| RV64GC statement closure | `bfea64ec73a4a4ba9251cf1098e699c9ef134f3069833afe9cf003e96ef35f42` |
| Focused C fixture | `68b6e894dd0baf329565b5f72139b3b6db5aaba688f4eaae6479ba131b3b619a` |
| Lean vector runner output | `baadcb8627989c9851545883ba40f557dc0402f71019a8b6dfdb1f05c4b9a27a` |

## Checked equality theorems

The x86-64 and ARM64 modules each prove `linux_equal`, `windows_equal`
and `macos_equal`. The RV64GC module proves `linux_equal` through Sail
instruction fetch, decode and retirement. All seven use the registered
`Baseline.Equal` types. The source checks and clean kernel replays used
Lean 4.29.1. Each run built
the corresponding sealed expected source closure before checking the
candidate from fresh source. `CheckScoped` verified exact statement
identity and the transitive axiom set (`propext`, `Classical.choice` and
`Quot.sound`).

| ISA | Candidate source checked | Fresh replay log SHA-256 |
|---|---|---|
| [x86-64](../../lean/Proofs/QuicConnFindX86.lean) | `9bbe568bfffda20cd00f6927010f3ebe519bc563` | `007f5397191aea51d8bfcb74c25798857a0cca13f1617b6eb1a3377b86c89b2e` |
| [ARM64](../../lean/Proofs/QuicConnFindARM64.lean) | `a1cc594e9e5a182d83314184cb4fb49f6547499c` | `8e43e89fa89164e21980de1fe748d254b45992c4bb83538506cbeec212803244` |
| [RV64GC](../../lean/Proofs/QuicConnFindRV.lean) | `ed8e4b85b410b0f03a432b9aaf5ad5181163318c` | `150d71a6a05a3ef7d8845f158fa1a6a8be7bb169c6d0129e3ed18db0be666952` |
