# `quic_nonce` reference and development boundary

The [target-qualified development baseline](../formal/quic-nonce.md) records
the later seven-profile replay and linked caller evidence. The scoped checks
below formed the fetched execution basis for that work.

The [nonce reference](../../lean/Reference/QuicNonce.lean) preserves the full
unsigned 64-bit input range of the existing internal ABI. It uses the formula
from the pinned [EthLib nonce definition](https://github.com/ethereum/EthLib/blob/c8ebfeda63e6603abb6e4db4531f2888bc6b49ec/EthLib/Networking/Quic/Protection.lean)
at commit `c8ebfeda63e6603abb6e4db4531f2888bc6b49ec`. The SHA-256 of
`EthLib/Networking/Quic/Protection.lean` is
`2e5968b118ce86fd963c27c8e36182eef60e809973fd2ee60cf91d6cd943427f`.
The pinned module's crypto import closure fails under Lean 4.29.1 in
`EthLib/Base/Bytes.lean` because `dite_eq_left` and `dite_eq_right` are
unavailable. The nonce body itself uses only the unchanged pinned `Varint`
type and Lean's `Vector`, `UInt8` and `Nat`. The SHA-256 of the imported
`EthLib/Networking/Quic/Varint.lean` is
`cf57a2e482e5c9de160293623e8cfdb555f37e9ac769cfe32c9bf4622cfa1636`.

The local `Pinned.nonce` reproduces the exact source term of `Protection.nonce`
and uses the same `PacketNumber := Varint` alias. The source extraction is
reviewed against the pinned file. The checked `agreesWithPinned` theorem
equates the full-width adapter to this term throughout its protocol domain
`number < 2^62`. Outside that domain, the adapter applies the same formula to
all 64 bits, as required by the existing helper. The output adapter appends
four zero bytes to the 12-byte protocol nonce.

## ARM64 development replay

[The expected statement](../../lean/Expected/QuicNonceARM64.lean) specifies
execution of 12 fetched instructions in the pinned ARM64 model. The caller
and loader establish aligned valid extents, writable-output ownership,
immutable code mapping, the link register, and the core ABI stack alignment.
The caller keeps inputs stable and synchronizes any shared output.

The trace includes every decoded instruction address, three reads from the
two inputs, three writes to the output, and a return to the link address.
The loads read IV bytes 16–27 and the packet-number word. The stores
initialize every output byte and preserve all bytes outside the output.
The decoder and evaluator replay covers all reachable code and exhibits
no calls, resource changes, OS operations or deferred work. No path
returns a non-zero status, publishes an action or crosses an external
commit boundary. The result and frame establish the permitted disclosure.
Branches, access addresses, status and padding are independent of the IV.

The proof is architectural. On Arm targets with DIT enabled, the
architectural data-independent timing guarantee applies to the instructions
listed for that mode. Establishing the actual timing profile, including
the operand-independent behavior of operations outside that guarantee and
the absence of value-dependent memory effects, is a deployment obligation.
The loader and caller establish the runtime feature state, fixed-access
conditions and confidentiality of the output. [Arm DIT register](https://support.arm.com/documentation/ddi0601/latest/AArch64-Registers/DIT--Data-Independent-Timing).
[Arm STR operational information](https://support.arm.com/documentation/ddi0602/2025-03/Base-Instructions/STR--immediate---Store-register--immediate--).

Fresh candidate replay at `df615cc01b4ce1b101463ce926e9e76cacb6816c` checked
`Quic.Nonce.ARM64.equal` against the frozen expected type. Axioms are limited
to `propext`, `Classical.choice` and `Quot.sound`. Expected source archive
SHA-256 `a26e1ee9c4aca2599cedf9e6a23da12c17da2ba8497d11192e4fae6a9cc78610`
and expected-only olean archive SHA-256
`be4ba2dac87a27cfea44aa7562dc3e810b69f1d3cf972bd5663e7f66920203a2`.
The reference audit checked the RFC 9001 client Initial nonce at packet
number 2 and the adapter at packet number `0xffeeddccbbaa9988`.

## x86-64 fetched execution

The x86-64 proof evaluates all 14 decoded instructions from the entry
address with the scoped decoder and pinned x86-64 instruction semantics.
It observes three input reads, three destination writes and the return
address read from the stack. The proof covers status, saved registers,
stack restoration, the memory frame, prior destination independence and
the fixed fetch and access sequence. The modeled execution performs no
calls, resource operations or deferred work.

Fresh replay at `06ca5a3d3a0c558ca0f1d640acfffaad455c8886` checked
`Quic.Nonce.X86_64.equal` against the independently frozen expected type
and the extracted 46-byte symbol image. The axiom whitelist is
`propext`, `Classical.choice` and `Quot.sound`. The expected source
archive SHA-256 is
`1192b027421eb0da50fcdfac173eed1c81067944a5e727a5a043bd473a10411b`.
The expected-only olean archive SHA-256 is
`399ca78e51dd1565473a8d75f47f03306563d0034ba8d58e8198d6ee796fbca2`.

For Intel processors, the applicable operand-independent timing profile
depends on the instruction and feature state. Hardware profile selection
and implementation of operand-independent timing for memory and any
operation outside that profile remain deployment obligations.
[Intel instruction table](https://www.intel.com/content/www/us/en/developer/articles/technical/software-security-guidance/resources/data-operand-independent-timing-instructions.html).
[Intel deployment guidance](https://www.intel.com/content/www/us/en/developer/articles/technical/software-security-guidance/best-practices/data-operand-independent-timing-isa-guidance.html).

## RISC-V fetched execution

The RISC-V proof uses the pinned Sail fetch and decoder and the pinned
instruction effects. Compressed instructions use their corresponding
base instruction semantics. The 58-byte linked image has 19 instruction
sites. The verified path retires 82 instructions, with eight iterations
controlled by the public byte index and shift count. Three input reads
and three initial destination writes precede the loop. Each iteration reads
one initialized destination byte, combines it with the corresponding
packet-number byte, then writes it back to the same address. The proof
derives the individual fetch addresses and all load and store addresses from
the executed states. The final return follows the caller's link register.

The ordinary RAM model assumes stable translation and access permissions,
and excludes memory-mapped I/O and translation effects that alter the
protected memory or controls. Output ownership and synchronization are
caller preconditions. The executed path contains no call, fence, OS
operation or transfer of resource obligations. It needs no pending-work,
cancellation or shared-memory ordering proof beyond those entry conditions.
The proof preserves the covered controls and nonvolatile registers, writes
the required complete output, and leaves every physical byte outside the
output unchanged.

RISC-V Zkt covers the specified integer and compressed arithmetic
instructions. Loads, stores and conditional branches are outside that
guarantee. Here the branch operands and addresses are public. A deployment
must establish the feature state and that secret data values in loads and
stores cannot change its timing observations.
[RISC-V Zkt](https://docs.riscv.org/reference/isa/v20240411/unpriv/scalar-crypto.html#crypto_scalar_zkt).

Fresh replay at `583462693b7fe993f9f6bc9975736b4abc5890e2` checked
`Quic.Nonce.RISCV64.equal` against the independently frozen expected type
and the independently extracted 58-byte symbol image. Axioms are limited
to `propext`, `Classical.choice` and `Quot.sound`.
The independently frozen expected source archive SHA-256 is
`3c8e118d9218ec7662a653d1c7dfa1811508768b13066e846e8c03581f2c7395`.
The expected-only olean archive SHA-256 is
`eae647481da4a26d50c0258d03dac6c599b6bc8b96c373b4eefaaa31adee6cf2`.

## Linked development profiles

The seven runners were built from
`897e1670bdf0e98a779eeb9d429fd972271a0145` with asm-crypto
`6df4597fa0c3584d5eef4f89cbc647797316853d`. The external manifest SHA-256 is
`1adbae8fc40186bd4faf30ccf63afd8c080a507debcf7174e2cc7a3695693a67`.
The independently extracted code images have these SHA-256 values.

| ISA | Reachable image bytes | SHA-256 |
|---|---:|---|
| x86-64 | 46 | `7793b5ea7dfb2e462a9c814f0b246087aabf4c15e63ccb60683e0e790ade5d02` |
| ARM64 | 48 | `5dde7f8b4361e24db004ceacbec1def5e383f2779fabaef560c3c388ba5b3bd2` |
| RISC-V | 58 | `ea2b02528ccaa702cfec491299b1e3710855db80f4d5c9c3c6cddf05d4739e0d` |

The pinned [linked-leaf checker](../../tests/verification/check_linked_leaf.py)
matched every target's leaf bytes, executable mapping and supported relocation
tables against the manifest and its pinned LLVM objdump. It passed on x86-64
and ARM64 for Linux, Windows and macOS, and on RISC-V for Linux. On Linux
each integrated runner passed 6 RFC 9001 vector cases, 1747 generated packet
cases, and the `handshake` and `key_update` scenarios. Each also passed the
runner's callable ABI and stack checks. ARM64 and RISC-V Linux runs used QEMU.
The Windows and macOS checks examined linked artifacts.

Official CI statement comparison, axiom audit, kernel replay, and built-code
checks for shipped target artifacts remain pending. Deployment loader identity,
access permissions and target timing assumptions remain explicit environment
obligations. This scoped proof covers only the nonce helper.
