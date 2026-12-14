# ALPN membership verification

`quic_alpn_libp2p(p, available, found)` takes a readable byte span, a pointer
to its independently supplied little-endian u64 extent, and a pointer to
a disjoint little-endian u64 result. All three bases are eight-byte aligned.
It returns status zero and writes one exactly when the extension encodes a valid ALPN
list containing `libp2p`. It writes zero for an invalid list or a valid list
without that name. ClientHello can contain multiple offers. The
EncryptedExtensions caller requires a nine-byte extension, which a
successful match fixes to the single selected name.

Both callers bound the extension length by the remaining TLS message before
forming its end address. They copy precisely that span from CRYPTO receive
storage to the existing, separate `SC_TLS` workspace. The ClientHello path
checks the 4080-byte CRYPTO receive capacity before copying. The
EncryptedExtensions path copies only the nine-byte singleton candidate.
The assembly layout checks that the TLS workspace is aligned and large enough.
The callers reuse their existing length and result slots.
[Scratch layout](../../include/state.inc)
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

## Current linked verification

The [CI checker](../../tests/verification/check_alpn_baseline.py) extracts
the registered image, entry, both call addresses and instruction offsets
from the reviewed Lean modules. It compares the complete instruction bytes
and internal branch destinations with the linked image. At each of the
two callers it checks the 32 instructions before the call, the encoded
destination and the return continuation. File mappings and relocation
checks cover those intervals and the leaf, including the final two RV64GC
fetch bytes. The loader supplies the same mapped image and a common slide.
The external caller supplies the aligned extents, stable inputs, exclusive
output, ABI and return continuation. The target platform supplies ordinary
memory, ISA features and the public timing environment. The caller controls
when the public message is processed and how it uses the decision.

The registered `equal` statements have names `LinuxExpected`,
`MacosExpected` and `WindowsExpected` in the corresponding theorem
namespaces above. Linux is the sole RV64GC target.

## Historical linked executables

The seven runners at assembly revision
`9d0dccf806858d745a6e432c00c4039941c31887` each contain two calls into the leaf,
one from `quic_on_ee` and one from `quic_on_client_hello`. The leaf contains
zero calls. The checker verifies the artifact and image digests, decoded
instruction boundaries, internal branches, incoming sites, the 32 instructions
preceding each call, direct targets and return continuations. The RV64GC proof
maps two bytes after the 150-byte symbol for the last compressed instruction's
maximum-width fetch. The checker verifies those bytes (`13 00`) through the
ELF load segment.
[Linked checker](../../tests/verification/check_alpn_libp2p_linked.py)

| Runner | Entry | EncryptedExtensions call | ClientHello call | Symbol bytes |
| --- | --- | --- | --- | ---: |
| linux-arm64 | `0x24f2e0` | `0x24f258` | `0x25063c` | 200 |
| linux-riscv64 | `0x543e0` | `0x54366` | `0x55208` | 150 |
| linux-x86_64 | `0x23f0c0` | `0x23f034` | `0x240620` | 144 |
| macos-arm64 | `0x100010190` | `0x100010108` | `0x1000114ec` | 200 |
| macos-x86_64 | `0x100010a40` | `0x1000109b4` | `0x100011fa0` | 144 |
| windows-arm64 | `0x140019440` | `0x1400193b8` | `0x14001a79c` | 200 |
| windows-x86_64 | `0x14001af10` | `0x14001ae84` | `0x14001c470` | 144 |

## Replay and vectors

The replay takes the ISA, evidence root and pinned Lean 4.29.1 bin directory.
It rebuilds the sealed candidate-free expected closure and the eight
ETHLIB modules, then builds the candidate. The frozen ETHLIB sources are
checked against the pinned checkout. Two proof-lemma names in
`EthLib/Base/Bytes.lean` use their Lean 4.29.1 equivalents. The replay checks
the candidate theorem types against the sealed types and restricts their axioms to `propext`,
`Quot.sound` and `Classical.choice`, and runs `leanchecker --fresh` on the
proof root. All seven statement and axiom checks passed, and fresh kernel
replay passed on all three ISA roots. The executable linked checker takes
the evidence root and the manifest-pinned LLVM objdump.
[Scoped replay](../../tests/verification/replay_alpn_libp2p_scoped.sh)

The Lean reference passed 68,369 focused byte-list cases. They cover every
16-bit header value, substitutions for each byte of the singleton encoding,
both positions of the matching name in a two-name list, invalid trailing
names and maximum extension extents. The focused native harness checks these
classes from eight wire offsets, stages each span at an aligned base, and
verifies the status, input preservation and canaries around the input and
output. It passed 546,952 cases on each runnable profile and on the seven
extracted linked bodies.
The TLS reader fixtures passed on all three Linux ISAs. Four integrated
runner suites passed.
[Lean fixture](../../tests/runner/lean/QuicAlpnLibp2pVectors.lean)

| Evidence-root path | SHA-256 |
| --- | --- |
| `trusted/alpn-libp2p-reference-77edc0c/source.tar` | `a77a3f7ba5bc5ced4e79c1297d3064db5622e1ffedf490581f94f37ae76efe89` |
| `trusted/sigalgs-ok-ethlib-c8ebfed/source.tar` | `5ea1425a21e547d0890a922d917569e8412ca367f3f6a35ea8d28f59b8904473` |
| `trusted/alpn-libp2p-aligned-arm64-edf40e4/source.tar` | `fab8a8c1aeb3ffd0de45c68bdde1ff29b7975dc09f9cae0685dea9cb0909fb32` |
| `trusted/alpn-libp2p-aligned-x86_64-edf40e4/source.tar` | `20c8eefa49eedd874abd3d8bb88cca952eb39c0733038cd6306949b3be4b4888` |
| `trusted/alpn-libp2p-aligned-riscv64-edf40e4/source.tar` | `2553d7ef32eded513f45269d34586be17aa11b6a15e811fc33d00f3dd81085cd` |
| `trusted/artifacts-9d0dccf/runners.json` | `f0fa87ac573120662dd9d666cf07132e3b685859db2f9c4c57a68fe8cdeb2b3b` |
| `integration/quic-alpn-libp2p-staging-linked-9d0dccf.json` | `fabdbf61ed44fd6ef0456a0f9c5bd552429e1d5a7c10b154660d2d503a6219e1` |
| `quic-alpn-libp2p-aligned-agent/arm64.log` | `3db62c38702ad4309a7ee5e662484f8ac95767bd6a6fe85b267bd187cf12dd20` |
| `quic-alpn-libp2p-aligned-agent/x86_64.log` | `c5094948102779edbf0457029aca433362deaf5a643239d17181fd983415cd9d` |
| `quic-alpn-libp2p-aligned-agent/riscv64.log` | `a5ea9f30e4b32cce3adff0616bdf0edcb3501e6ab38df506cf8eb8eacf89cdba` |
| `quic-alpn-libp2p-aligned-agent/direct.log` | `107b0ed9394f78c9be40962c466cc2e45696ccd9b11e63601a4e42dca3a0cd4b` |
| `quic-alpn-libp2p-aligned-agent/linked.log` | `5a2169ac2d40786482daef94299020249f82917fdd208227e88b15c326abe6f7` |
| `integration/focused-images-9d0dccf/quic_alpn_libp2p.log` | `19e36ce4c2ec2796b7870b1ae4b2ff9c590b05c26f393d1fd618180c5e8bbb5a` |
| `tests/runner/alpn_libp2p_image_vectors.c` | `1d50ae47b0c52930332bd0291f23ea5e8409e04412120c7894639f102e113bec` |
