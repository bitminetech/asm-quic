import Expected.QuicConnTellMachine
import Expected.QuicStreamTellRISCV64Machine
import Expected.QuicConnTellRISCV64AllCalls
import Expected.QuicConnTellRISCV64ABI

noncomputable section
namespace Quic.ConnTell.RISCV64
open Quic.RISCV64.LinuxRAM
open Quic.HeapFree.RISCV64 (mappedBytesView)
open Quic.Baseline (Equal)
open Quic.ConnTell.Registered
open Quic.Put24.Contract (Load)

structure Guest where
  invocation : Invocation
  links : VisitLinks .linuxRV
  images : Images invocation links
  input : Inputs invocation.b (mappedBytesView invocation.physical invocation.initial) invocation.slots invocation.tx

def contracts : Prop :=
  Quic.Room.RISCV64.LinuxExpected ∧
    Quic.Action.RISCV64.LinuxExpected ∧
    Quic.ConnHandle.RISCV64.LinuxExpected ∧
    Quic.StreamAt.RISCV64.LinuxExpected ∧
    Quic.Copy.RISCV64.LinuxExpected ∧
    Quic.StreamTell.RISCV64.LinuxExpected

def registered : Machine .linuxRV where
  Guest := Guest
  CPU := RAMMachine
  buffers g := g.invocation.b
  calls g := g.invocation.calls
  links g := g.links
  slots g := g.invocation.slots
  tx g := g.invocation.tx
  topology g := g.input.topology
  initial g := g.invocation.initial
  memory g s := mappedBytesView g.invocation.physical s
  loaded l g := Loaded l g.invocation
  returned g := First engine .linuxRV g.invocation.b (allCalls g.invocation g.links) g.invocation.initial
  checked g es := Route engine .linuxRV g.invocation.b (allCalls g.invocation g.links) es g.invocation.initial
  status s := s.regs.get? .x10
  abi g := restores g.invocation
  callees := contracts

def LinuxExpected : Prop := Equal (requirements registered)

end Quic.ConnTell.RISCV64
