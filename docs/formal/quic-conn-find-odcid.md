# `quic_conn_find_odcid` linked development evidence

[The callable requirements](../reference/connections.md#function-quic_conn_find_odcid)
and [Lean reference](../../lean/Reference/QuicConnFindODCID.lean) define a scan
of the node’s connection slots in increasing order. The result is the first
live server handshake slot with the matching original ID, socket and address,
or zero. A query extent below 32 bytes returns status 1 and leaves the output
word intact.

The datagram path stages the validated wire ID in 32 aligned bytes and
supplies its accessible extent separately. The leaf writes a node-relative
offset. The caller reconstructs a native address only for a nonzero offset.
Each linked profile has one call from `quic_on_datagram`. The leaf has no
outbound calls and uses only the eight-byte return-address slot on x86-64.
ARM64 and RV64GC return through the link register.

| ISA | Linked profiles | Expected equality statements |
|---|---|---|
| x86-64 | Linux, macOS, Windows | [x86-64 statements](../../lean/Expected/QuicConnFindODCIDX86.lean) |
| ARM64 | Linux, macOS, Windows | [ARM64 statements](../../lean/Expected/QuicConnFindODCIDARM64.lean) |
| RV64GC | Linux | [RV64GC statement](../../lean/Expected/QuicConnFindODCIDRV.lean) |

The [linked image registration](../../lean/Expected/QuicConnFindODCIDImages.lean)
records the entry address and instruction bytes, the inbound call,
and the caller setup and return windows. The trace admits the address and
width of each access, the short or malformed classification, and the first
failed comparison per visited slot. It accesses no cryptographic key or
secret slot fields. The platform timing contract is value-independent for
the reached instruction and ordinary RAM access classes.

The [focused fixture](../../tests/verification/quic_conn_find_odcid_vectors.c)
passed on the three Linux profiles and native macOS ARM64, which also
passed the full runner suites. The independent image vectors tested 124,252
cases for each of the seven exact function images in Linux ELF runners.
The [reference vectors](../../tests/runner/lean/QuicConnFindODCIDVectors.lean)
passed with Lean 4.29.1. The reference uses EthLib's little-endian reader
from `c8ebfeda63e6603abb6e4db4531f2888bc6b49ec`.

| Recorded input or report | Version or SHA-256 |
|---|---|
| Linked source | `d7ceae16a0836e2297a6e7e1e8985b5dc8ddac41` |
| ABI and reference closure | `3aa09650feb8dbd53d0e5a26be37c4d8c26df72fe6ca4cf6e929660b2314cf6e` |
| Seven-runner manifest | `e3e6d2fdd21b5e9a04bf0e68c484036cdfcd8264d1f438bc8501e341a3f25591` |
| [Exact-image checker](../../tests/verification/check_conn_find_odcid_linked.py) report | `08fd422ca2487c0a90c38950bbbf75c1223abf6d95093bfa75c3af614043491d` |
| Independent linked audit | `0531ed857112804f21b7f422ef56f4c8b8af7bb65bd4a2204dd8a417d4711759` |
| Independent expected closure | `2d9c3627c13124a4f7856f7b80b599701c9434f49a02cfec7be3d76f4d9b102a` |
| Focused C fixture | `bebd58381e928dd1c254ba74fd30a343bb483c55ea7a3637a228ee772fdb1188` |
| Independent image vector report | `578701c3c0debb492cee8e0fa25a44be5b7b189f6743e42f7886c6f6adf7bfa1` |

The equality statements remain proof obligations. The checked ARM64
modules establish instruction decoding, fetched execution of the entry
stages, the complete status-1 path, and the common status-0 output and
return suffix.
