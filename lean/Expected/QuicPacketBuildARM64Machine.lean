import Expected.QuicSpaceARM64
import Expected.QuicZeroARM64Baseline
import Expected.QuicVputARM64Baseline
import Expected.QuicFramesOutARM64Machine
import Expected.QuicPacketBuildMachine
import Expected.QuicPacketBuildARM64Images

noncomputable section
namespace Quic.PacketBuild.ARM64
open Quic.Baseline (Equal)
open Quic.PacketBuild.Registered
open Quic.Put24.Contract (Load)

structure Guest (os : OS) where
  invocation : Invocation os
  layout : FrameMap os.profile
  images : Images invocation layout

def contracts (os : OS) : Prop :=
  match os with
  | .linux => Quic.Space.ARM64.LinuxExpected ∧ Quic.Zero.ARM64.LinuxExpected ∧
      Quic.Vput.ARM64.LinuxExpected ∧ Quic.FramesOut.ARM64.LinuxExpected
  | .windows => Quic.Space.ARM64.WindowsExpected ∧ Quic.Zero.ARM64.WindowsExpected ∧
      Quic.Vput.ARM64.WindowsExpected ∧ Quic.FramesOut.ARM64.WindowsExpected
  | .macos => Quic.Space.ARM64.MacosExpected ∧ Quic.Zero.ARM64.MacosExpected ∧
      Quic.Vput.ARM64.MacosExpected ∧ Quic.FramesOut.ARM64.MacosExpected

def registered (os : OS) : Machine os.profile where
  Guest := Guest os
  CPU := Arm64.State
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
  status s := some (reg s 0)
  abi g := restores g.invocation
  callees := contracts os

def LinuxExpected : Prop := Equal (requirements (registered .linux))
def WindowsExpected : Prop := Equal (requirements (registered .windows))
def MacosExpected : Prop := Equal (requirements (registered .macos))

end Quic.PacketBuild.ARM64
