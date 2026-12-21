import Expected.QuicStreamTellMachine
import Expected.QuicStreamTellRISCV64AllCalls
import Expected.QuicStreamTellRISCV64ABI

noncomputable section
namespace Quic.StreamTell.RISCV64
open Quic.RISCV64.LinuxRAM
open Quic.HeapFree.RISCV64 (mappedBytesView)
open Quic.Baseline (Equal)
open Quic.StreamTell.Registered
open Quic.Put24.Contract (Load)

structure Guest where
  invocation : Invocation
  inner : Load .linuxRV
  deps : Dependencies .linuxRV
  images : Images invocation inner deps
  input : Inputs invocation.b (mappedBytesView invocation.physical invocation.initial) invocation.queue invocation.tx

def contracts : Prop :=
  Quic.Room.RISCV64.LinuxExpected ∧
    Quic.Action.RISCV64.LinuxExpected ∧
    Quic.ConnHandle.RISCV64.LinuxExpected ∧
    Quic.StreamHandle.RISCV64.LinuxExpected ∧
    Quic.Copy.RISCV64.LinuxExpected ∧
    Quic.HeapFree.RISCV64.LinuxExpected ∧
    Quic.StreamCredit.RISCV64.LinuxExpected ∧
    Quic.StreamFree.RISCV64.LinuxExpected

def registered : Machine .linuxRV where
  Guest := Guest
  CPU := RAMMachine
  buffers g := g.invocation.b
  calls g := g.invocation.calls
  inner g := g.inner
  deps g := g.deps
  queue g := g.invocation.queue
  tx g := g.invocation.tx
  topology g := g.input.topology
  initial g := g.invocation.initial
  memory g s := mappedBytesView g.invocation.physical s
  loaded l g := Loaded l g.invocation
  returned g := First engine .linuxRV g.invocation.b (allCalls g.invocation g.inner g.deps) g.invocation.initial
  checked g es := Route engine .linuxRV g.invocation.b (allCalls g.invocation g.inner g.deps) es g.invocation.initial
  status s := s.regs.get? .x10
  abi g := restores g.invocation
  callees := contracts

def LinuxExpected : Prop := Equal (requirements registered)

end Quic.StreamTell.RISCV64
