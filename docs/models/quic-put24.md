# `quic_put24` model boundaries

The three ISA developments use the pinned EthLib big-endian reference. Their
`EqualExpected` statements are scoped machine contracts, not by themselves a
claim that a particular executable, loader, or hardware satisfies every
assumption. Independent expected sources, dependency closures, theorem replay,
actual linked bytes, and the applicable target environment must all be checked
before a target is marked verified. The [baseline registration](../formal/quic-put24.md) records
the target-qualified statements and fresh replay against the seven `158ad9f`
runners. The scoped evidence below records the earlier development checks.

## x86-64

The x86 model uses the pinned x86lean instruction semantics and its
program-indexed execution driver. The typed program is a candidate mapping of
24 instruction bytes to ten instructions. x86lean has no general byte decoder;
a separately pinned LLVM decoder and reviewed byte-to-constructor mapping are
needed at that trust boundary. The model's memory is total: valid, aligned,
disjoint and file-backed buffers, permissions, executable mapping, and the
return stack are caller/loader obligations, not results of the total-memory
semantics. The internal helper convention uses RDI and RSI; each supported
OS caller must establish that convention and preserve its own required ABI.

The checked observation refinement reads PCs and address registers from actual
program-prefix states. It does not prove that hardware timing or speculative
behavior is represented by that architectural projection.

## RISC-V 64

The RISC-V development uses the pinned Sail instruction handlers, Sail fetch
and decoders, and a fail-closed dispatcher for the eight helper instructions.
The dispatcher is a named model boundary: its correspondence to the matching
cases of Sail's full dispatch must be independently extracted and audited. It
is not established merely by the candidate's restricted dispatcher itself.

The entry contract fixes the user-mode extension/control profile and requires
ordinary initial read, write and executable-fetch grants. The named
`StableOrdinaryRAM` platform contract transports grants when non-scratch
controls and the protected physical footprint agree. The platform must
establish stable translation and permissions, no concurrent interference,
ordinary RAM behavior, and physical separation of the three output bytes
from code, input, page tables, and all other protected bytes; disjoint virtual
addresses do not rule out physical aliases. The final compressed return fetch
may access a four-byte granule: the mapping must provide readable executable
coverage for the granule, but its two bytes following the return are not
required to equal padding.

The replay establishes eight successful retired modeled instructions and
connects the resulting physical bytes to EthLib. Its PC and data-address
projection comes from actual modeled prefix states. The model-to-hardware
observation and timing relation, including speculative execution, remains an
external target assumption.

## AArch64 and linked artifacts

The AArch64 proof requires the stated executable and data mapping, permissions,
image separation, and ABI conditions. Its fixed instruction/address projection
is architectural; physical timing and loader behavior are not consequences of
the Lean model.

A pinned static checker has compared the helper's image and relevant relocation
ranges in the seven linked **development** runners. The Mach-O check relies on
pinned LLVM's dyld-table decoding and uses an externally pinned image length;
PE/COFF and Mach-O symbols do not establish a source-language function size on
their own. These checks do not establish runtime page mappings, image integrity
after loading, caller preconditions, or official CI results. Fresh x86 and
RISC-V theorem replays used frozen expected closures and a trusted theorem/type
checker, but were development replays without the production isolation wrapper.
The RISC-V imported oleans were taken from an existing cache whose source
identities were compared to pinned upstream sources, without a fresh package
rebuild.

## RISC-V dispatch boundary

The selected dispatch below executes Sail's own handlers after Sail fetch and
instruction decoding; every other constructor or operand combination fails
closed. Offsets are relative to the 26-byte image. The correspondence column
is the candidate's explicit mapping, not an independently proved equivalence
with the complete Sail dispatcher.

| Offset | Encoding | Decoded operation | Sail handler and arguments |
| --- | --- | --- | --- |
| 0 | `6110` | compressed load | `execute_LOAD 0 x10 x12 false 8` |
| 2 | `01065293` | shift right 16 | `execute_SHIFTIOP 16 x12 x5 SRLI` |
| 6 | `00558023` | byte store | `execute_STORE 0 x5 x11 1` |
| 10 | `00865293` | shift right 8 | `execute_SHIFTIOP 8 x12 x5 SRLI` |
| 14 | `005580a3` | byte store | `execute_STORE 1 x5 x11 1` |
| 18 | `00c58123` | byte store | `execute_STORE 2 x12 x11 1` |
| 22 | `4501` | compressed load immediate | `execute_ITYPE 0 x0 x10 ADDI` |
| 24 | `8082` | compressed return | `execute_JALR 0 x1 x0` |

The entry profile fixes `misa = 0x800000000014112d`, `senvcfg = 0`,
`menvcfg = 0`, user privilege and the modeled control conditions including
MPRV being clear. The external platform must establish the initial instruction
fetch and data access grants, aligned and nonwrapping buffers, a valid aligned
return address, ordinary memory, protected page tables and stable translations.
In particular, the three distinct physical output bytes must not alias the
input, instruction image or other protected physical footprint. Transport of
read, write and fetch grants across register updates and disjoint writes is an
explicit `StableOrdinaryRAM` assumption, rather than a generic theorem about
arbitrary Sail platforms. There must be no concurrent modification of protected
memory or mappings during the call.

## Development evidence by target

The following checks concern linked development runners built from `c7c38a9`
with LLVM 23.1.5 and the development dependencies. They compare the exact
symbol image and relevant relocation ranges against externally frozen inputs;
they are static artifact checks, not seven operating-system executions or
seven complete section 8 verification claims.

| Target | Static linked-image check | Remaining loader and caller boundary |
| --- | --- | --- |
| Linux x86-64 | Passed | ELF mappings, runtime binding and internal RDI/RSI convention |
| Linux AArch64 | Passed | ELF mappings, runtime binding and AArch64 caller convention |
| Linux RISC-V 64 | Passed | ELF mappings, runtime binding, RISC-V caller and ordinary-RAM contract |
| Windows x86-64 | Passed | PE mapping/base relocation and caller adaptation to internal RDI/RSI convention |
| Windows AArch64 | Passed | PE mapping/base relocation and AArch64 caller convention |
| macOS x86-64 | Passed | Mach-O/dyld mapping, rebasing and binding; internal RDI/RSI convention |
| macOS AArch64 | Passed | Mach-O/dyld mapping, rebasing and binding; AArch64 caller convention |

For each row, the caller and loader or an independently checked adapter must
establish valid readable input and writable output extents, alignment,
separation, return state and required register preservation. They must also
establish that the loaded code has the checked bytes and executable permission,
that data permissions and translations remain valid, and that no concurrent
writer changes the image or protected data during execution. Static file
permissions and relocation records do not establish actual runtime mappings,
resolver effects, dynamic-library bindings or instruction-cache visibility.
Windows x86-64 callers additionally have to preserve the OS-required
nonvolatile registers while using the helper's internal convention. The macOS
checker uses pinned LLVM dyld-table decoding and rejects unsupported chained
fixups; PE and Mach-O use the independently pinned image length.

The seven-check log has SHA-256
`8533ce711b274c1f644849db175b2cd8084e9c850bc4afdacdd8927927253573`;
the external runner identity manifest has SHA-256
`435893edbda732d29ca00cef26ec7f054fd9b768be20b0a078f8c123c08f8607`.
The pinned checker source archive has SHA-256
`daea8e0fbc1f406951623eab18581fbe783a205cb15689b583063d855accbca6`.
The externally frozen expected images have SHA-256
`0ced6de932f1c25da0b188d5a690d7f1cb810a9680d56ea00bd7db4abe4df4cb`
(x86-64), `33f3be93b6d83f3f7fee9f89be03cbbb29ef03bf88aed1b405c3e6f8863970c8`
(AArch64), and `0c45f08586605b5dc52a820da47a6bbac87b117c3a455e513c9c8fc11a06ce76`
(RISC-V 64).

The ARM64 development replay and the separately compiled x86-64 and RISC-V
candidate replays checked their types against independently frozen expected
closures; their axiom audits reported only `propext`, `Classical.choice` and
`Quot.sound`. The x86-64 and RISC-V replays were not run in the production
isolation wrapper. Existing imported oleans were reused: in particular, RISC-V
cached module sources were compared with the pinned upstream sources, but that
comparison does not establish that the cached oleans were freshly built from
them. A fresh pinned import build and its provenance, independent Sail dispatch
correspondence audit, runtime loader/caller obligations, and official CI
registration, replay and exact-artifact checks remain open. Accordingly these
results do not mark any target verified under section 8; the generated status
must only be restored by the required target-specific checks.
