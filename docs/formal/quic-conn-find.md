# `quic_conn_find` linked development evidence

The [function requirements](../reference/connections.md#function-quic_conn_find)
and [Lean reference](../../lean/Reference/QuicConnFind.lean) define a lookup
of the local eight-byte connection ID. A successful call writes a
node-relative slot offset or zero on a miss.

The linked routines take four eight-byte-aligned buffer bases for the
staged ID, length, node and output. Only a length of eight requires an
accessible ID extent. The x86-64 routine uses an eight-byte return frame.
The ARM64 and RV64GC routines return through their link registers.

Each profile has five direct call sites in `quic_on_datagram`. Each site
passes a dedicated stack slot for the ID. The receiver checks the parsed
wire extent before staging. The lookup handoff reads the packet ID only
when its length is eight. The x86-64 handoff uses an unaligned-safe eight-byte
load. ARM64 and RV64GC copy with byte loads and stores. The length word, ID
buffer and output word are separate stack regions. The linked caller unwind
records cover the enlarged stack frames in all seven profiles.

| ISA | Linked profiles | Registered Lean statements |
|---|---|---|
| x86-64 | Linux, Windows, macOS | [Statement](../../lean/Expected/QuicConnFindX86.lean) |
| ARM64 | Linux, Windows, macOS | [Statement](../../lean/Expected/QuicConnFindARM64.lean) |
| RV64GC | Linux | [Statement](../../lean/Expected/QuicConnFindRV.lean) |

The [linked-image checker](../../tests/verification/check_conn_find_linked.py)
compares each runner with the sealed registration, including the decoded
instruction boundaries, direct branch destinations, the 32 instructions
preceding each call and its first continuation instruction. It checks
executable region mappings and relocations.
RV64GC includes two padding bytes in its final aligned fetch. The checker
uses the `expected-oleans` directory from a scoped replay as its
`LEAN_PATH`, the pinned runner manifest and the LLVM decoder recorded
in that manifest.

The [focused runner](../../tests/verification/quic_conn_find_vectors.c)
passed 589,832 cases per profile on Linux x86-64, Linux ARM64, Linux RV64GC
and native macOS ARM64. Those profiles also passed the full runner suites.
The focused vectors also passed on all seven isolated linked images.
The [Lean vector runner](../../tests/runner/lean/QuicConnFindVectors.lean)
passed the same 589,832 logical cases under Lean 4.29.1.

## Recorded inputs and outputs

| Artifact | Version or SHA-256 |
|---|---|
| Assembly and immediate callers | `350a0a54b450a2e49025bf6b194d36ac478641df` |
| Seven-runner manifest | `3290bed6ffe463acb983ec43cc55078ba6aeba27aedd703355b7abff54290396` |
| Independent linked development report | `1fd64a9cc2d81afbd6e66e24462d9ba39f36e5e7305fc4600883211b7823e11f` |
| Independent linked staging report | `515e42d590ac3e750fd7eaedde21c6b55420c21092f3f28951916cc5df99f2c9` |
| Linked-image checker output | `9360f477ba707a2001847e3e390f8e003e26dfaf72974ea720004920845005a4` |
| Independent reference closure | `1073ea4c3d771f945325f980d2b72799fc24921a3dbd6a0dfaec1c9c67b47fd8` |
| Registered statement source | `e945d2d3ecdc49f5e82c87d1411e4e23bc106cea` |
| x86-64 statement closure | `bf2417f6adcedf711178cecc02f5d3a903d63174e0f3ce5fed04621cc3158e46` |
| ARM64 statement closure | `c59775641cc32eea2c2dd85b19be673613612a18f265217bc80d8a14a20d364f` |
| RV64GC statement closure | `338ee35b8506115368a8e596e24b95264f3d7a3e4affafebaa44532bdececd59` |
| Focused C fixture | `dbd98d5f3d055f32523290d102839baa60b5fae55132b7ba1cc994888b2d1e93` |
| Isolated image vector log | `ab1cf77e9c4f608faedd4aeae225dc617a767ff82dce3fdf3917015c3b3b135c` |
| Lean vector runner output | `baadcb8627989c9851545883ba40f557dc0402f71019a8b6dfdb1f05c4b9a27a` |

## Checked equality theorems

The x86-64 and ARM64 modules each prove `linux_equal`, `windows_equal`
and `macos_equal`. The RV64GC module proves `linux_equal` through Sail
instruction fetch, decode and retirement. All seven use the registered
`Baseline.Equal` types. The source checks and clean kernel replays used
Lean 4.29.1. The [replay script](../../tests/verification/replay_conn_find_scoped.sh)
rebuilds the corresponding sealed expected source closure before checking
the candidate from fresh source. `CheckScoped` verified exact statement
identity and the transitive axiom set (`propext`, `Classical.choice` and
`Quot.sound`).

| Proof module | Candidate source | Fresh replay log SHA-256 |
|---|---|---|
| [x86-64](../../lean/Proofs/QuicConnFindX86.lean) | `e945d2d3ecdc49f5e82c87d1411e4e23bc106cea` | `71287ee9abacf6f90e0ace7668c01dfb36dc9bc2694a5a5f898e1a47513769d4` |
| [ARM64](../../lean/Proofs/QuicConnFindARM64.lean) | `17fc8455de0c838858600319d9b2ea3c0b522a81` | `7350a3eefb055026494d03ce0ce2e197f113b688272f47c24e7ed2ec47347d57` |
| [RV64GC](../../lean/Proofs/QuicConnFindRV.lean) | `e945d2d3ecdc49f5e82c87d1411e4e23bc106cea` | `0ef4ff11eded72d683d26fe803316ae50d7416961e8234149b81b4aa7f4bbd43` |
