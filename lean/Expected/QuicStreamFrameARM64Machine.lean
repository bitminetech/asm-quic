import Expected.QuicStreamFrameMachine
import Expected.QuicStreamFrameARM64Images
import Expected.QuicStreamFrameARM64ABI

noncomputable section
namespace Quic.StreamFrame.ARM64
open Quic.Baseline (Equal)
open Quic.StreamFrame.Registered
open Quic.Put24.Contract (Load)

structure Guest (os : OS) where
  invocation : Invocation os
  ring : Load os.profile
  images : Images invocation ring

def contracts (os : OS) : Prop :=
  match os with
  | .linux => Quic.MayElicit.ARM64Frame.LinuxExpected ∧ Quic.Vput.ARM64.LinuxExpected ∧
      Quic.Vput2.ARM64.LinuxExpected ∧ Quic.StreamRead.ARM64.LinuxExpected ∧
      Quic.AddRef.ARM64.LinuxExpected ∧ Quic.Elicit.ARM64.LinuxExpected
  | .windows => Quic.MayElicit.ARM64Frame.WindowsExpected ∧ Quic.Vput.ARM64.WindowsExpected ∧
      Quic.Vput2.ARM64.WindowsExpected ∧ Quic.StreamRead.ARM64.WindowsExpected ∧
      Quic.AddRef.ARM64.WindowsExpected ∧ Quic.Elicit.ARM64.WindowsExpected
  | .macos => Quic.MayElicit.ARM64Frame.MacosExpected ∧ Quic.Vput.ARM64.MacosExpected ∧
      Quic.Vput2.ARM64.MacosExpected ∧ Quic.StreamRead.ARM64.MacosExpected ∧
      Quic.AddRef.ARM64.MacosExpected ∧ Quic.Elicit.ARM64.MacosExpected

def registered (os : OS) : Machine os.profile where
  Guest := Guest os
  CPU := Arm64.State
  Put := PutLog
  Add := AddRef.ARM64.Event
  buffers g := g.invocation.b
  calls g := g.invocation.calls
  ring g := g.ring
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

end Quic.StreamFrame.ARM64
