# `quic_put24` model boundaries

The three ISA developments use the pinned EthLib big-endian reference. Their
`EqualExpected` statements are scoped machine contracts, not by themselves a
claim that a particular executable, loader, or hardware satisfies every
assumption. Independent expected sources, dependency closures, theorem replay,
actual linked bytes, and the applicable target environment must all be checked
before a target is marked verified.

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
