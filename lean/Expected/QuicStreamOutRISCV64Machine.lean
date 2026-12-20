import Expected.QuicRangesRemoveRISCV64Baseline
import Expected.QuicStreamOutMachine
import Expected.QuicStreamOutRISCV64Images
import Expected.QuicStreamOutRISCV64ABI

noncomputable section
namespace Quic.StreamOut.RISCV64
open LeanRV64D Quic.RISCV64.LinuxRAM
open Quic.Baseline (Equal)
open Quic.StreamOut.Registered
open Quic.Put24.Contract (Load)

structure Guest where
  invocation : Invocation
  ring : Load .linuxRV
  layout : WriterMap .linuxRV
  images : Images invocation layout ring

def contracts : Prop :=
  Quic.MayElicit.RVImage.LinuxExpected ∧ Quic.Vput.RISCV64.LinuxExpected ∧
      Quic.StreamIndex.RISCV64.LinuxExpected ∧ Quic.StreamRef.RISCV64.LinuxExpected ∧
      Quic.RangesRemove.RISCV64.LinuxExpected ∧ Quic.Elicit.RISCV64.LinuxExpected ∧
      Quic.StreamFrame.RISCV64.LinuxExpected

def registered : Machine .linuxRV where
  Guest := Guest
  CPU := RAMMachine
  Put := PutLog
  Record := StreamRef.RISCV64.Event
  Remove := RangesRemove.RISCV64.Event
  Add := AddRef.RISCV64.Event
  buffers g := g.invocation.b
  calls g := g.invocation.calls
  ring g := g.ring
  layout g := g.layout
  publicHeader g := g.invocation.publicHeader
  initial g := g.invocation.initial
  memory g s := Quic.HeapFree.RISCV64.mappedBytesView g.invocation.physical s
  loaded l g := Loaded l g.invocation
  returned g := First engine .linuxRV g.invocation.b (children g.images) g.invocation.initial
  checked g es := Route engine .linuxRV g.invocation.b (children g.images) es g.invocation.initial
  status s := s.regs.get? .x10
  abi g := restores g.invocation
  callees := contracts

def LinuxExpected : Prop := Equal (requirements registered)

end Quic.StreamOut.RISCV64
