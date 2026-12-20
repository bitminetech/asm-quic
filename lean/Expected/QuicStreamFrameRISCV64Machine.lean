import Expected.QuicStreamFrameMachine
import Expected.QuicStreamFrameRISCV64Images
import Expected.QuicStreamFrameRISCV64ABI

noncomputable section
namespace Quic.StreamFrame.RISCV64
open LeanRV64D Quic.RISCV64.LinuxRAM
open Quic.Baseline (Equal)
open Quic.StreamFrame.Registered
open Quic.Put24.Contract (Load)

structure Guest where
  invocation : Invocation
  ring : Load .linuxRV
  images : Images invocation ring

def contracts : Prop :=
  Quic.MayElicit.RVImage.LinuxExpected ∧ Quic.Vput.RISCV64.LinuxExpected ∧
      Quic.Vput2.RISCV64Entry.LinuxExpected ∧ Quic.StreamRead.RISCV64.LinuxExpected ∧
      Quic.AddRef.RISCV64.LinuxExpected ∧ Quic.Elicit.RISCV64.LinuxExpected

def registered : Machine .linuxRV where
  Guest := Guest
  CPU := RAMMachine
  Put := PutLog
  Add := AddRef.RISCV64.Event
  buffers g := g.invocation.b
  calls g := g.invocation.calls
  ring g := g.ring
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

end Quic.StreamFrame.RISCV64
