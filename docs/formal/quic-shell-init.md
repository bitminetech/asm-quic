# Initializing a shell context

The [reference](../../lean/Reference/QuicShellInit.lean) uses the
[internal shell requirements](../reference/shell.md#function-quic_shell_init)
and [layout](../../include/quic.inc). This is a library allocation format
outside ETHLIB's QUIC wire and TLS models. The header and count occupy
eight bytes each. Four 40-byte socket records bring the minimum to 176 bytes.
For a shorter extent the status is 1 and the context is unchanged. Otherwise
the status is 0 and exactly the count word is cleared. The header and
inactive slots retain their original bytes.

The [contract](../../lean/Expected/QuicShellInitContract.lean) quantifies
over executions through the first arrival at the calling continuation.
The ISA proofs establish existence, determinism, status, memory frame,
ABI restoration and the precise instruction and data trace on both paths.

| Profile | Expected statements | Proofs |
|---|---|---|
| [ARM64](../../lean/Expected/QuicShellInitARM64Baseline.lean) | LinuxExpected, MacosExpected, WindowsExpected | [linux_equal, macos_equal, windows_equal](../../lean/Proofs/QuicShellInitARM64Equal.lean) |
| [x86-64](../../lean/Expected/QuicShellInitX86_64Baseline.lean) | LinuxExpected, MacosExpected, WindowsExpected | [linux_equal, macos_equal, windows_equal](../../lean/Proofs/QuicShellInitX86_64Equal.lean) |
| [RV64](../../lean/Expected/QuicShellInitRISCV64Baseline.lean) | LinuxExpected | [linux_equal](../../lean/Proofs/QuicShellInitRISCV64Equal.lean) |

The L2 caller supplies an aligned context with at least eight readable
bytes, an independently known extent matching the header and exclusive
write access to the count on success. It owns no live socket or pending
operation in this storage. The caller establishes the core ABI including
a valid return address and aligned stack. Stack usage is eight bytes on
x86-64 for the return address, 96 on ARM64 and 112 on RV64. The environment
supplies stable ordinary memory, code, permissions and stack backing,
without conflicting accesses, callbacks, DMA or aliases. RV64 uses the
physical memory frame. Its grants require ordinary translation, protected
page tables and disjoint physical stack and count storage. Stack reads
depend on the words actually saved. Its fetch bounds include the aligned
four-byte fetch granules for compressed instructions.

The loader preserves placement under the admitted slide.
[Extraction](../../tests/verification/check_shell_leaves.py) and
[linked comparison](../../tests/verification/check_registered_leaves.py)
use pinned LLVM and the executable range readers to check the whole image,
the call from `make_node` in the loop executable, its setup and continuation
on each target. The caller remains responsible for the entry conditions.
The function calls no other function, makes no OS request and acquires no
resource.

The extent, code and context addresses, stack and continuation are public.
The result reveals whether the context fits. Equal public inputs give
equal trace costs under value-independent instruction and ordinary RAM
costs at fixed machine history. This excludes speculative and cache effects.
The longest path retires 36 instructions on RV64, 22 on ARM64 and six
on x86-64. The [Linux vectors](../../tests/runner/shell_init_vectors.c)
exercise sizes 8 through 272 with 16 fill patterns and check every byte
including guards.
