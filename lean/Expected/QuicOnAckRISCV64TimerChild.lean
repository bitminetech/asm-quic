import Expected.QuicCloseTimerRISCV64Suffix
import Expected.QuicOnAckRISCV64TimerCall
import Expected.QuicPTOPeriodUncappedReference
import Expected.QuicSetLossTimerRFCRISCV64CreditAdd
import Expected.QuicSetLossTimerRFCRISCV64CreditCarry
import Expected.QuicSetLossTimerRFCRISCV64CreditFactor
import Expected.QuicSetLossTimerRFCRISCV64CreditMask
import Expected.QuicSetLossTimerRFCRISCV64CreditRxAddress
import Expected.QuicSetLossTimerRFCRISCV64CreditTxAddress
import Expected.QuicSetLossTimerRFCRISCV64ProbePointer

noncomputable section
namespace Quic.OnAck.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.Put24.Contract (Load)
open Quic.OnAck.Registered
open Quic.RISCV64.WordRAM

set_option maxRecDepth 25000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine}

variable {u : TimerPlacement a.calls}

structure TimerResult (h : TimerStart a s) (e : Loaded l a) (u : TimerPlacement a.calls)
    (m : Bytes) (es : List TimerEvent) (t : RAMMachine) : Prop where
  run : TimerRun (a.b.child .timer) (resume a.b .timer) s es t
  bound : es.length ≤ 390
  pc : t.regs.get? .PC = some (resume a.b .timer)
  status : t.regs.get? .x10 = some 0
  abi : SetLossTimer.RFC9002.RISCV64.Abi (timerCall h e u) t
  output : SetLossTimer.RFC9002.RISCV64.Output (timerCall h e u) t
    (SetLossTimer.RFC9002.reference (timers a.b m)).2
  access : (SetLossTimer.RFC9002.RISCV64.registered .linux).permitted (timerCall h e u) es
  plan : (SetLossTimer.RFC9002.RISCV64.registered .linux).scheduled (timerCall h e u) es

end Quic.OnAck.RISCV64
