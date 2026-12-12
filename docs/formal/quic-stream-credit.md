# `quic_stream_credit` linked development evidence

The [function requirements](../reference/streams.md#function-quic_stream_credit)
define the half-window receive-credit policy. The [Lean reference](../../lean/Reference/QuicStreamCredit.lean)
uses the pinned ETHLIB QUIC integer bound. Its [reference theorem](../../lean/Proofs/QuicStreamCreditReference.lean)
establishes monotonic credit, representable limits, flag publication and closed
stream behavior. The [arithmetic bridge](../../lean/Proofs/QuicStreamCreditArithmetic.lean)
proves the unsigned machine arithmetic gives the same threshold and limit.

The immediate caller `quic_stream_tell` passes pointers to the configuration,
connection and stream. The function returns status zero. The seven development
images each identify `quic_stream_tell` as the sole direct caller and
contain zero nested calls. The Windows ARM64 image contains two call sites
in that caller. The x86-64 routine uses an eight-byte return frame. ARM64
and RV64GC use link registers. The RV64GC model binds the 136-byte symbol
and two trailing padding bytes.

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
full baseline. The [RV64GC theorem module](../../lean/Proofs/QuicStreamCreditRISCV64Equal.lean)
proves `linux_equal` against its registered full baseline. The proof fetches and decodes each instruction from current
memory, establishes the result and frame, and derives the accessed addresses
from the executed instructions. Trace and modeled instruction cost depend
on the public fields and addresses identified in the function requirements.

The [fresh replay script](../../tests/verification/replay_stream_credit_scoped.sh)
rebuilds the independently sealed expected closure using Lean 4.29.1, compares
the theorem types and audits the transitive axiom set using `CheckScoped`,
runs `leanchecker --fresh`, and compares the Lean model bytes with each
linked image. The exact reference theorem uses `propext` and `Quot.sound`.
All seven machine theorems additionally use `Classical.choice`.

Static evidence relies on pinned linker and extraction tooling and on the
loader's recorded image and uniform slide. The models rely on the stated
memory permissions, separation and ABI entry conditions. The RV64GC proof
uses per-invocation grants for ordinary user RAM. Its protected frame covers
the physical bytes needed for fetch and translation. A data-read grant
requires the current word to retain its entry bytes until its final read.
Writable words are outside the protected footprint, and the proof shows how
the executed stores change those bytes while preserving the frame. Architectural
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
| Independent RV64GC closure | `e62089256a1deefbddd50bd5a313104730f358726a64cc776636552c98ef23e7` |
| ARM64 proof source checked | `17725e2a73856e92a9d6c8e01dacd867e6468c54` |
| x86-64 proof source checked | `52f0a02ae6e6e927965a6957aa59625a4181b67f` |
| RV64GC proof source checked | `bb86e6405f6f0799108d432537e8f8229c5e5fde` |
| Direct C fixture | `536fcafe1aa7fe8192c69b3427a3621fa3b583f4f4618430cf3db81f76c0279e` |
| Expanded grid fixture | `c91f96811df02dfde11ef2fb9fa5a655a5986424126fc83a566dfdfaee3f8665` |
| Direct Lean fixture | `56af6389455914c2ef5f2cc1265cdeefdbfe645704331b09cc2009212fa3dd29` |
