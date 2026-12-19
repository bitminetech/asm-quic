import Expected.QuicOnLossTimerRISCV64Platform
import Expected.QuicRingTidyRVFull

noncomputable section
namespace Quic.OnLossTimer.RISCV64
open Quic.HeapFree.RISCV64 (reg)
open Quic.RISCV64.LinuxRAM

def tidyCall (a : Invocation) (s : RAMMachine) : RingTidy.RISCV64.Call :=
  ⟨mapping a s,s,a.b.child .tidy,reg s .x10,reg s .x11,
    a.physical (reg s .x10 + 8),a.physical (reg s .x10 + 16),reg s .x1⟩

end Quic.OnLossTimer.RISCV64
