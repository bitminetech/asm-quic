# ALPN membership verification

`quic_alpn_libp2p(p, available, found)` takes a readable byte span, an aligned
pointer to its independently supplied little-endian u64 extent, and an aligned
pointer to a disjoint little-endian u64 result. It returns status zero and
writes one exactly when the complete extension data encodes a valid ALPN
list containing `libp2p`. It writes zero for an invalid list or a valid list
without that name. ClientHello can contain multiple offers. The
EncryptedExtensions caller requires a nine-byte extension, which a
successful match fixes to the single selected name.
[Function contract](../reference/tls.md#function-quic_alpn_libp2p)

The reference runs the pinned ETHLIB `decodePayload .alpn` over the whole
extension and tests the decoded list for membership. The universal
`Quic.AlpnLibp2p.reference_correct` theorem proves agreement with the
independent length-prefixed scanner. This includes zero-length and
truncated names, an incorrect vector extent, and malformed suffixes after
a matching name.
[ETHLIB decoder](https://github.com/ethereum/EthLib/blob/c8ebfeda63e6603abb6e4db4531f2888bc6b49ec/EthLib/Networking/Quic/Tls/Extensions.lean)
[Reference](../../lean/Reference/QuicAlpnLibp2p.lean)
[Reference theorem](../../lean/Proofs/QuicAlpnLibp2pReference.lean)

| ISA | Theorems under `Quic.AlpnLibp2p` | Expected type | Fetched execution proof |
| --- | --- | --- | --- |
| ARM64 | `ARM64.linux_equal`, `ARM64.macos_equal`, `ARM64.windows_equal` | [ARM64](../../lean/Expected/QuicAlpnLibp2pARM64Baseline.lean) | [Proof](../../lean/Proofs/QuicAlpnLibp2pARM64Baseline.lean) |
| x86-64 | `X86_64.linux_equal`, `X86_64.macos_equal`, `X86_64.windows_equal` | [x86-64](../../lean/Expected/QuicAlpnLibp2pX86_64Baseline.lean) | [Proof](../../lean/Proofs/QuicAlpnLibp2pX86_64Baseline.lean) |
| RV64GC | `RISCV64.linux_equal` | [RV64GC](../../lean/Expected/QuicAlpnLibp2pRISCV64Baseline.lean) | [Proof](../../lean/Proofs/QuicAlpnLibp2pRISCV64Baseline.lean) |

The theorems establish the full `Quic.Baseline.Equal` contract. They cover
the status and result, memory and ABI frames, fetch and memory access
bounds, termination, public observations, and absence of external actions.
The public input is the address geometry, return continuation, accessible
extent and extension bytes. Machine state outside that input can vary
subject to the entry lease. ARM64 uses the permission-aware ISA model.
x86-64 uses the executable flat-memory ISA model and the stack return word.
RV64GC uses Sail fetch and execution with guest-anchored permissions, live
mapped reads and a protected physical footprint. Its output grant also
rules out physical synonyms outside the eight-byte result, so the store
preserves both the input lease and the framed guest memory.

## Linked executables

The seven runners at assembly revision
`b1ecfee386b6f88a5bb0b08e6c63de234b899dfd` each contain two calls into the leaf,
one from `quic_on_ee` and one from `quic_on_client_hello`. The leaf contains
zero calls. The checker verifies the artifact and image digests, decoded
instruction boundaries, internal branches, incoming sites, both argument
setups, direct targets and return continuations. The RV64GC proof maps
two bytes after the 150-byte symbol for the last compressed instruction's
maximum-width fetch. The checker verifies those bytes (`13 00`) through the
ELF load segment.
[Linked checker](../../tests/verification/check_alpn_libp2p_linked.py)

| Runner | Entry | EncryptedExtensions call | ClientHello call | Symbol bytes |
| --- | --- | --- | --- | ---: |
| linux-arm64 | `0x24f320` | `0x24f290` | `0x250550` | 200 |
| linux-riscv64 | `0x543f0` | `0x5437e` | `0x55120` | 150 |
| linux-x86_64 | `0x23eef0` | `0x23ee71` | `0x240325` | 144 |
| macos-arm64 | `0x100010010` | `0x10000ff80` | `0x100011240` | 200 |
| macos-x86_64 | `0x100010630` | `0x1000105b1` | `0x100011a65` | 144 |
| windows-arm64 | `0x1400192c0` | `0x140019230` | `0x14001a4f0` | 200 |
| windows-x86_64 | `0x14001ab00` | `0x14001aa81` | `0x14001bf35` | 144 |

## Replay and vectors

The replay takes the ISA, evidence root and pinned Lean 4.29.1 bin directory.
It rebuilds the sealed candidate-free expected closure and the eight
ETHLIB modules, then builds the candidate. It checks the candidate theorem
types against the sealed types, restricts their axioms to `propext`,
`Quot.sound` and `Classical.choice`, and runs `leanchecker --fresh` on the
proof root. All seven statement and axiom checks passed, and fresh kernel
replay passed on all three ISA roots. The executable linked checker takes
the evidence root and the manifest-pinned LLVM objdump.
[Scoped replay](../../tests/verification/replay_alpn_libp2p_scoped.sh)

The Lean reference passed 68,369 focused byte-list cases. They cover every
16-bit header value, substitutions for each byte of the singleton encoding,
both positions of the matching name in a two-name list, invalid trailing
names and maximum extension extents. The focused native harness checks these
classes at eight alignments and verifies output canaries, preservation of
inputs and the status word. It passed 546,952 cases on each runnable
profile and against ELF harnesses of the seven extracted linked images.
Four integrated runner suites and two loop rounds passed.
[Lean fixture](../../tests/runner/lean/QuicAlpnLibp2pVectors.lean)

| Evidence-root path | SHA-256 |
| --- | --- |
| `trusted/alpn-libp2p-reference-77edc0c/source.tar` | `a77a3f7ba5bc5ced4e79c1297d3064db5622e1ffedf490581f94f37ae76efe89` |
| `trusted/sigalgs-ok-ethlib-c8ebfed/source.tar` | `5ea1425a21e547d0890a922d917569e8412ca367f3f6a35ea8d28f59b8904473` |
| `trusted/alpn-libp2p-expected-a7ce2be/source.tar` | `76d687f4a6e0a2740435466e2df57cef139648848c2341c12d4234b2fd004a2e` |
| `trusted/alpn-libp2p-expected-12c3aef/source.tar` | `492d11b58f0bd6e6570a7293924f9fdbd3b826fd5341c79def2184093fac2be5` |
| `trusted/artifacts-b1ecfee/runners.json` | `073d8d57f79fd040d0264c9aa9fa80690569897d75425c0e0aaf1009fc1962fc` |
| `integration/quic-alpn-libp2p-linked-b1ecfee.json` | `7cdd69b44651400cba9a926ed7015eb67b6b58b5f690916a411b237ee3cf38e4` |
| `quic-alpn-libp2p-agent/replaysrc/arm64.log` | `a50a7369465883db0631a8020346994b0b9772bc723c88d6f66f51e0aaae67af` |
| `quic-alpn-libp2p-agent/replaysrc/x86_64.log` | `4daadae0f00993e936b0229944df288d4c4b3d2f16351b373a2abb7224c82312` |
| `quic-alpn-libp2p-agent/replaysrc/riscv64.log` | `5a580ea28da7971073d2e6d6b6131c765d36ba3a0658cc769a4e7af448f3c489` |
| `quic-alpn-libp2p-agent/linkedcheck/linked.log` | `5a2169ac2d40786482daef94299020249f82917fdd208227e88b15c326abe6f7` |
| `quic-alpn-libp2p-agent/sixcheck/vectors.log` | `3fcdcf880214bdc5d8ac2288b1d649c21b7691362962bf60330e2ad376ed469a` |
| `integration/focused-images-b1ecfee/quic_alpn_libp2p.log` | `19e36ce4c2ec2796b7870b1ae4b2ff9c590b05c26f393d1fd618180c5e8bbb5a` |
| `quic-alpn-libp2p-agent/focused-b1ecfee/vectors.c` | `8440b06276687b2dbebe3f3612c1c959f8b1fab82156162b98c832e8f3ffa358` |
