import Expected.QuicSpaceRV
import Expected.QuicZeroRISCV64Baseline
import Expected.QuicVputRISCV64Baseline
import Expected.QuicFramesOutRISCV64Machine
import Expected.QuicPacketBuildMachine
import Expected.QuicPacketBuildRISCV64Images

noncomputable section
namespace Quic.PacketBuild.RISCV64
open LeanRV64D Quic.RISCV64.LinuxRAM
open Quic.Baseline (Equal)
open Quic.PacketBuild.Registered
open Quic.Put24.Contract (Load)

structure Guest where
  invocation : Invocation
  layout : FrameMap .linuxRV
  images : Images invocation layout

def contracts : Prop :=
  Quic.Space.RISCV64.LinuxExpected ∧ Quic.Zero.RISCV64.LinuxExpected ∧
      Quic.Vput.RISCV64.LinuxExpected ∧ Quic.FramesOut.RISCV64.LinuxExpected

def registered : Machine .linuxRV where
  Guest := Guest
  CPU := RAMMachine
  Log := FullLog
  charge := fullCharge .linuxRV
  schedule g := streamSchedule g.invocation
  buffers g := g.invocation.b
  calls g := g.invocation.calls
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

end Quic.PacketBuild.RISCV64
