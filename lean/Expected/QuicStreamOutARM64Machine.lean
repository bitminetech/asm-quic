import Expected.QuicRangesRemoveARM64Baseline
import Expected.QuicStreamOutMachine
import Expected.QuicStreamOutARM64Images
import Expected.QuicStreamOutARM64ABI

noncomputable section
namespace Quic.StreamOut.ARM64
open Quic.Baseline (Equal)
open Quic.StreamOut.Registered
open Quic.Put24.Contract (Load)

structure Guest (os : OS) where
  invocation : Invocation os
  ring : Load os.profile
  layout : WriterMap os.profile
  images : Images invocation layout ring

def contracts (os : OS) : Prop :=
  match os with
  | .linux => Quic.MayElicit.ARM64Frame.LinuxExpected ∧ Quic.Vput.ARM64.LinuxExpected ∧
      Quic.StreamIndex.ARM64.LinuxExpected ∧ Quic.StreamRef.ARM64.LinuxExpected ∧
      Quic.RangesRemove.ARM64.LinuxExpected ∧ Quic.Elicit.ARM64.LinuxExpected ∧
      Quic.StreamFrame.ARM64.LinuxExpected
  | .windows => Quic.MayElicit.ARM64Frame.WindowsExpected ∧ Quic.Vput.ARM64.WindowsExpected ∧
      Quic.StreamIndex.ARM64.WindowsExpected ∧ Quic.StreamRef.ARM64.WindowsExpected ∧
      Quic.RangesRemove.ARM64.WindowsExpected ∧ Quic.Elicit.ARM64.WindowsExpected ∧
      Quic.StreamFrame.ARM64.WindowsExpected
  | .macos => Quic.MayElicit.ARM64Frame.MacosExpected ∧ Quic.Vput.ARM64.MacosExpected ∧
      Quic.StreamIndex.ARM64.MacosExpected ∧ Quic.StreamRef.ARM64.MacosExpected ∧
      Quic.RangesRemove.ARM64.MacosExpected ∧ Quic.Elicit.ARM64.MacosExpected ∧
      Quic.StreamFrame.ARM64.MacosExpected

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

end Quic.StreamOut.ARM64
