import Expected.QuicHeapAllocRegion
import Expected.QuicOnAckRISCV64Platform
import Init.Data.BitVec.Bitblast

noncomputable section
namespace Quic.OnAck.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.OnAck.Registered

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

abbrev buffers (a : Invocation) := a.b

def duringCall (r : Register) :=
  volatileReg r ∨
    r ∈ [.x1, .x2, .x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23, .x24, .x25, .x26, .x27]

structure CallFrame (a : Invocation) (s : RAMMachine) (origin : RAMMachine := a.initial) : Prop where
  regs : ∀ r, ¬ duringCall r → a.initial.regs.get? r = s.regs.get? r
  ram : ∀ i, a.footprint i → a.initial.mem[i]? = s.mem[i]?
  retains : RetainsRAM a.initial s
  present : ∀ r ∈ [.x12,.x13,.x14,.x15,.x16,.x17,.x8,.x9,.x18,.x19,.x20,.x21,.x22,.x23,.x24,.x25,.x26,.x27],
    (origin.regs.get? r).isSome → (s.regs.get? r).isSome

variable {origin : RAMMachine}

variable {a : Invocation} {s t : RAMMachine}

end Quic.OnAck.RISCV64
