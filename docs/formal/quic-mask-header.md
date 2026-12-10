# QUIC header masking verification

`quic_mask_header` takes three aligned eight-byte buffers. The writable state
contains the first byte of the packet, four candidate packet-number bytes and
three bytes of padding. The width input is a little-endian integer from 1 to 4.
The mask input holds the five header-protection bytes. Every permitted call
returns `QUIC_OK`. The output changes only byte zero and the first `width`
bytes of the packet-number window. The first-byte high bit selects the four-bit
long-header or five-bit short-header rule.

The Lean contract applies EthLib's pinned `maskByte` and `applyMask` terms to
the gathered bytes at packet-number offset 1 in the staged layout. The
extraction retains the `Fin 4` alias from the pinned `Packet.lean` because the
full import reaches an incompatible `EthLib.Base.Bytes` module. The proof
of the packed representation covers all four widths and every state and mask
word. [EthLib Protection.lean at c8ebfeda](https://github.com/ethereum/EthLib/blob/c8ebfeda63e6603abb6e4db4531f2888bc6b49ec/EthLib/Networking/Quic/Protection.lean)
and [RFC 9001 §5.4.1](https://www.rfc-editor.org/rfc/rfc9001#section-5.4.1).

The fixed architectural trace retires 17 instructions per ISA. It contains
three eight-byte argument reads and one eight-byte state write, plus the
return-address read on x86-64. Paired executions may differ in all eight bytes
of each input. The equality hypothesis fixes the ABI addresses, loaded code
and return control context. This covers value-independent control flow and
memory addresses at the leaf boundary, including a confidential packet-number
width. Hardware timing, speculation and the full packet-protection caller
chain remain deployment obligations under
[RFC 9001 §9.5](https://www.rfc-editor.org/rfc/rfc9001#section-9.5).

## Caller handoff

`quic_seal` receives a nonempty header, a width at most the header length, and a
packet extent of `header_len + payload_len + 16`. Its caller establishes
`width + payload_len ≥ 4`. The packet sample ends at
`header_len - width + 20 ≤ header_len + payload_len + 16`. The entire
four-byte window precedes the sample. In `quic_unprotect`, the first read
occurs after the public extent tests `total ≥ 20` and
`pn_offset ≤ total - 20`. Those subtraction-based tests also bound the
four-byte window without an offset-addition overflow. A rejected receive
sample leaves the packet unchanged.

Both callers reuse aligned work bytes 3368–3383 for the staged window and
width while the nonce slot is dead. The 16-byte mask starts at work byte 3384.
The callers scatter four bytes and then byte zero. Inactive bytes in the
packet-number window keep their previous ciphertext values. Scattering byte
zero last gives its first-byte rule priority if a caller supplies offset zero
for a malformed packet.

On transmit, the sample and gather/scatter addresses still depend on the
send-side width when `quic_seal` derives the offset from the header length. On
receive, the handoff uses the offset from the clear header and a fixed
gather/scatter width. Subsequent `quic_open` code still uses the recovered width
to read the truncated packet number and locate the ciphertext, and accepts
or rejects the packet through AEAD. Caller-chain confidentiality through
authentication and packet publication remains open. The headroom and
non-overlap rules are in the [callable contract](../reference/packet-protection.md#function-quic_mask_header).

## Linked development images

The source is `9687bc0f09a36cf53945afbb04f01d306ab51259` with the pinned crypto
dependency `6df4597fa0c3584d5eef4f89cbc647797316853d`. The sealed development-runner
manifest SHA-256 is `229ad823000537fdb6ab9fb78c793131e50dc0482525945e2f8523e4c48dae21`.
The linked-image check hashes each runner against the manifest, checks every
reached instruction and confirms the targets of both direct calls. These are
preferred linked addresses before any loader slide.

| Target | Leaf | Seal call | Unprotect call |
|---|---:|---:|---:|
| Linux x86-64 | `0x238590` | `0x238713` | `0x2387ee` |
| macOS x86-64 | `0x100009c20` | `0x100009da3` | `0x100009e7e` |
| Windows x86-64 | `0x140013f10` | `0x140014093` | `0x14001416e` |
| Linux ARM64 | `0x248770` | `0x2488f8` | `0x2489f8` |
| macOS ARM64 | `0x100009450` | `0x1000095d8` | `0x1000096d8` |
| Windows ARM64 | `0x140012340` | `0x1400124c8` | `0x1400125c8` |
| Linux RISC-V | `0x4e710` | `0x4e884` | `0x4e992` |

| Exact leaf image | Bytes | SHA-256 |
|---|---:|---|
| x86-64 | 55 | `1346eae901dfb5d5d86da7760f313ff30f9c9fa8c6eb68e428297d6244650f05` |
| ARM64 | 68 | `094d7a7afe6c6bd3e7d11e24ae35e36d8662a110968fd0e6797c932c7a4f1b67` |
| RISC-V | 56 | `b737a644aa0d07900dd7e493dfb8b7cb6e0a31b99a99b0c17fb7334aa1e21b0c` |

The ARM64 proof fetches and decodes the exact instruction words through the
pinned semantics and checks the memory permissions and frame. The x86-64
proof uses a scoped decoder and the pinned instruction-step semantics. The RISC-V
proof uses pinned Sail fetches, validates the reached compressed instruction
expansions and assumes stable grants for ordinary mapped RAM. It includes
the full fetched retirement path through `ret` and the physical state-word
patch. Linking assumptions cover the loading of the named instruction image
and the ABI entry conditions, including scratch ownership and disjointness.

The fresh Lean 4.29.1 replay imported the independently compiled Expected
archive with SHA-256
`0b6ce9a22447e314305429661ff1223376cd8546684be9039fcece722eb73021`.
It checked the declaration providers and matched each ISA theorem and the
combined seven-profile theorem against their Expected statements. All four
axiom audits reported `propext`, `Classical.choice` and `Quot.sound`.

The three Linux development targets each passed 262,144 independent focused
cases covering four widths, every first byte and every mask seed. Standard
runners passed the RFC 9001 and generated packet vectors, two further vector
files, 12 scenarios and ABI/stack checks on Linux x86-64, Linux ARM64,
Linux RISC-V and macOS ARM64. The host lacks a runtime for the macOS x86-64
runner and for the two Windows runners. Official toolchains, runtime jobs,
any accepted performance envelope and deployment verification remain open.
