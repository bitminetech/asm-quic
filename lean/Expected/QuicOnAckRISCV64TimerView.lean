import Expected.QuicOnAckCost
import Expected.QuicOnAckPeerCheck
import Expected.QuicOnAckRISCV64ABI
import Expected.QuicOnAckRISCV64Invoke
import Expected.QuicOnAckRISCV64SpaceCall
import Expected.QuicOnAckRISCV64TimerEnv
import Expected.QuicOnAckRISCV64TimerRun

noncomputable section
namespace Quic.OnAck.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.OnAck.Registered
open Quic.RISCV64.WordRAM

set_option maxRecDepth 25000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {s t : RAMMachine}

structure TimerStart (a : Invocation) (s : RAMMachine) : Prop where
  writes : CallFrame a s s
  present : ∀ q ∈ [Register.x18,.x19,.x20], (s.regs.get? q).isSome
  oldConn : HasWord s 9 a.b.connection
  pc : s.regs.get? .PC = some (a.b.child .timer)
  link : s.regs.get? .x1 = some (resume a.b .timer)
  sp : s.regs.get? .x2 = some (childSP .linuxRV a.b)
  conn : s.regs.get? .x10 = some a.b.connection
  now : s.regs.get? .x11 = some (a.b.clock)

end Quic.OnAck.RISCV64
