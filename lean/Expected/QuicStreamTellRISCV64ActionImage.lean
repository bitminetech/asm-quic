import Expected.QuicStreamTellActionSpan
import Expected.QuicStreamTellRISCV64ActionCall

noncomputable section
namespace Quic.StreamTell.RISCV64
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.StreamTell.Registered

structure ActionImage (a : Invocation) : Prop where
  span : ActionSpan .linuxRV a.b Action.RISCV64.image
  aligned : (a.b.child .action).toNat % 4 = 0
  protectedCode : ∀ v, (actionCode a.b Action.RISCV64.image).Contains v →
    a.footprint (a.physical v).toNat
  fetch : ∀ s, PlatformFrame a s → ∀ j ∈ Action.RISCV64.offsets,
    InitialFetchGranules (mapping a s) s (Action.Registered.address (a.b.child .action) j)
      (Action.RISCV64.halfword j) (Action.RISCV64.halfword (j+2))

end Quic.StreamTell.RISCV64
