# `quic_stream_credit` linked development evidence

The [function requirements](../reference/streams.md#function-quic_stream_credit)
define the half-window receive-credit policy. The [Lean reference](../../lean/Reference/QuicStreamCredit.lean)
uses the pinned ETHLIB QUIC integer bound. Its [reference theorem](../../lean/Proofs/QuicStreamCreditReference.lean)
establishes monotonic credit, representable limits, flag publication and closed
stream behavior. The [arithmetic bridge](../../lean/Proofs/QuicStreamCreditArithmetic.lean)
proves the unsigned machine arithmetic gives the same threshold and limit.

The immediate caller `quic_stream_tell` passes pointers to the configuration,
connection and stream. The function returns status zero. The seven development
images have one direct caller each and zero nested calls. The x86-64
routine uses an eight-byte return frame. ARM64 and RV64GC use link registers.
The RV64GC image includes two padding bytes fetched with its final compressed
return.

| ISA | Registered profiles | Registered Lean statements |
|---|---|---|
| x86-64 | Linux, Windows, macOS | [Statement](../../lean/Expected/QuicStreamCreditX86_64Baseline.lean) |
| ARM64 | Linux, Windows, macOS | [Statement](../../lean/Expected/QuicStreamCreditARM64Baseline.lean) |
| RV64GC | Linux | [Statement](../../lean/Expected/QuicStreamCreditRISCV64Baseline.lean) |

The [direct C fixture](../../tests/verification/quic_stream_credit_vectors.c)
passed 12 cases on Linux x86-64, Linux ARM64, Linux RV64GC and macOS ARM64.
It checks every byte of the configuration, connection and stream, including
guard words around the buffers. An expanded grid passed 360,000 additional
cases on the same profiles. The broad runner and 256 KiB echo tests also
passed on those profiles. The [Lean vector runner](../../tests/runner/lean/QuicStreamCreditVectors.lean)
passed the 12 direct cases.

## Checked equality

The [ARM64 theorem module](../../lean/Proofs/QuicStreamCreditARM64Equal.lean)
and [x86-64 theorem module](../../lean/Proofs/QuicStreamCreditX86_64Equal.lean)
each prove `linux_equal`, `macos_equal` and `windows_equal` against the registered
full baseline. The proof fetches and decodes each instruction from current
memory, establishes the result and frame, and derives the accessed addresses
from the executed instructions. Trace and modeled instruction cost depend
on the public fields and addresses identified in the function requirements.

The [fresh replay script](../../tests/verification/replay_stream_credit_scoped.sh)
rebuilds the independently sealed expected closure using Lean 4.29.1, compares
the theorem types and audits the transitive axiom set using `CheckScoped`,
runs `leanchecker --fresh`, and compares the Lean model bytes with each
linked ARM64 and x86-64 image. The exact reference theorem uses `propext` and `Quot.sound`.
The ARM64 and x86-64 theorems additionally use `Classical.choice`.

Static evidence relies on pinned linker and extraction tooling and on the
loader's recorded image and uniform slide. The models rely on the stated
memory permissions, separation and ABI entry conditions. Architectural
trace equality assumes a cost for each observed instruction and access
under a fixed public runtime environment.

## Recorded inputs and outputs

| Artifact | Version or SHA-256 |
|---|---|
| Reference commit | `18c372588c6233b36a0e9187ff290a3e7805a557` |
| Assembly and immediate caller commit | `4f59fa12ea4be89e7c1024fe56de56fb18ea32dd` |
| Seven-runner manifest | `c1326c8e1586ed3ab3c417c64f108a5cee3a78c9c409f43b09f254b3c5d094eb` |
| Linked development audit | `663f5bd34a618b3ae624529982597c24c4cc9020112341420ec7b62f7a7c320d` |
| Independent reference closure | `cc2b1f4e636ed269c565c112b78a8d680b671a39dd3b9690cf2ba52a109f93c8` |
| Independent ARM64 closure | `a3554abd321ec5c0499ce095c25cfe6e35aea71fb2cfa0b362725836655e2f3d` |
| Independent x86-64 closure | `d0f6179770aeb8c4735ea403896a1bb673cddb2d9861cd9ab98c675f7809f5ee` |
| Independent RV64GC closure | `bd8b6910fa0495f0e5e21515d2ffc130b6446b4e7887b2ef173a8846559fcbb5` |
| ARM64 proof source checked | `17725e2a73856e92a9d6c8e01dacd867e6468c54` |
| x86-64 proof source checked | `52f0a02ae6e6e927965a6957aa59625a4181b67f` |
| Direct C fixture | `536fcafe1aa7fe8192c69b3427a3621fa3b583f4f4618430cf3db81f76c0279e` |
| Expanded grid fixture | `c91f96811df02dfde11ef2fb9fa5a655a5986424126fc83a566dfdfaee3f8665` |
| Direct Lean fixture | `56af6389455914c2ef5f2cc1265cdeefdbfe645704331b09cc2009212fa3dd29` |
