import Expected.QuicSpaceX86
import Expected.QuicZeroX86Baseline
import Expected.QuicVputX86_64Baseline
import Expected.QuicFramesOutX86Machine
import Expected.QuicPacketBuildMachine
import Expected.QuicPacketBuildX86Images

noncomputable section
namespace Quic.PacketBuild.X86_64
open X86
open Quic.Baseline (Equal)
open Quic.PacketBuild.Registered
open Quic.Put24.Contract (Load)

structure Guest (os : OS) where
  invocation : Invocation os
  layout : FrameMap os.profile
  images : Images invocation layout

def contracts (os : OS) : Prop :=
  match os with
  | .linux => Quic.Space.X86_64.LinuxExpected ∧ Quic.Zero.X86_64.LinuxExpected ∧
      Quic.Vput.X86_64.LinuxExpected ∧ Quic.FramesOut.X86_64.LinuxExpected
  | .windows => Quic.Space.X86_64.WindowsExpected ∧ Quic.Zero.X86_64.WindowsExpected ∧
      Quic.Vput.X86_64.WindowsExpected ∧ Quic.FramesOut.X86_64.WindowsExpected
  | .macos => Quic.Space.X86_64.MacosExpected ∧ Quic.Zero.X86_64.MacosExpected ∧
      Quic.Vput.X86_64.MacosExpected ∧ Quic.FramesOut.X86_64.MacosExpected

def registered (os : OS) : Machine os.profile where
  Guest := Guest os
  CPU := Cpu
  Log := FullLog
  charge := fullCharge os.profile
  schedule g := streamSchedule g.invocation
  buffers g := g.invocation.b
  calls g := g.invocation.calls
  layout g := g.layout
  publicHeader g := g.invocation.publicHeader
  initial g := g.invocation.initial
  memory _ s := bytes s.mem
  loaded l g := Loaded l g.invocation
  returned g := First engine os.profile g.invocation.b (children g.images) g.invocation.initial
  checked g es := Route engine os.profile g.invocation.b (children g.images) es g.invocation.initial
  status s := some s.regs.rax
  abi g := restores g.invocation
  callees := contracts os

def LinuxExpected : Prop := Equal (requirements (registered .linux))
def WindowsExpected : Prop := Equal (requirements (registered .windows))
def MacosExpected : Prop := Equal (requirements (registered .macos))

end Quic.PacketBuild.X86_64
