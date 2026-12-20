import Expected.QuicStreamOutARM64Machine
import Expected.QuicAppFramesMachine
import Expected.QuicAppFramesARM64Images
import Expected.QuicAppFramesARM64ABI

noncomputable section
namespace Quic.AppFrames.ARM64
open Quic.Baseline (Equal)
open Quic.AppFrames.Registered
open Quic.Put24.Contract (Load)

structure Guest (os : OS) where
  invocation : Invocation os
  ring : Load os.profile
  layout : WriterMap os.profile
  images : Images invocation layout ring

def contracts (os : OS) : Prop :=
  match os with
  | .linux => Quic.MayElicit.ARM64Frame.LinuxExpected ∧ Quic.Vput.ARM64.LinuxExpected ∧
      Quic.StreamAt.ARM64.LinuxExpected ∧ Quic.AddRef.ARM64.LinuxExpected ∧
      Quic.Elicit.ARM64.LinuxExpected ∧
      Quic.StreamOut.ARM64.LinuxExpected
  | .windows => Quic.MayElicit.ARM64Frame.WindowsExpected ∧ Quic.Vput.ARM64.WindowsExpected ∧
      Quic.StreamAt.ARM64.WindowsExpected ∧ Quic.AddRef.ARM64.WindowsExpected ∧
      Quic.Elicit.ARM64.WindowsExpected ∧
      Quic.StreamOut.ARM64.WindowsExpected
  | .macos => Quic.MayElicit.ARM64Frame.MacosExpected ∧ Quic.Vput.ARM64.MacosExpected ∧
      Quic.StreamAt.ARM64.MacosExpected ∧ Quic.AddRef.ARM64.MacosExpected ∧
      Quic.Elicit.ARM64.MacosExpected ∧
      Quic.StreamOut.ARM64.MacosExpected

def registered (os : OS) : Machine os.profile where
  Guest := Guest os
  CPU := Arm64.State
  Put := PutLog
  Record := StreamRef.ARM64.Event
  Remove := RangesRemove.ARM64.Event
  Add := AddRef.ARM64.Event
  buffers g := g.invocation.b
  calls g := g.invocation.calls
  ring g := g.ring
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

end Quic.AppFrames.ARM64
