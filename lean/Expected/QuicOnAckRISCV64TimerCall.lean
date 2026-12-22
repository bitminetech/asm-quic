import Expected.QuicOnAckRISCV64TimerLease

noncomputable section
namespace Quic.OnAck.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Put24.Contract (Load)
open Quic.OnAck.Registered
open Quic.RISCV64.WordRAM

set_option maxRecDepth 25000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine}

variable {u : TimerPlacement a.calls}

def timerCall (_h : TimerStart a s) (e : Loaded l a) (u : TimerPlacement a.calls) :
    SetLossTimer.RFC9002.RISCV64.Invocation .linux where
  load := u.load
  cpu := s
  conn := a.b.connection
  clock := a.b.clock
  stack := (childSP .linuxRV (buffers a))
  mapping := mapping a s
  physical := a.physical
  lease := timerMemory e

end Quic.OnAck.RISCV64
