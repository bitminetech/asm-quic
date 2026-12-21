import Expected.QuicConnTellMachine
import Expected.QuicStreamTellARM64Machine
import Expected.QuicConnTellARM64AllCalls
import Expected.QuicConnTellARM64ABI

noncomputable section
namespace Quic.ConnTell.ARM64

open Quic.Baseline (Equal)
open Quic.ConnTell.Registered
open Quic.Put24.Contract (Load)

structure Guest (os : OS) where
  invocation : Invocation os
  links : VisitLinks os.profile
  images : Images invocation links
  input : Inputs invocation.b (bytes invocation.initial.mem) invocation.slots invocation.tx

def contracts (os : OS) : Prop :=
  match os with
  | .linux =>
    Quic.Room.ARM64.LinuxExpected ∧
    Quic.Action.ARM64.LinuxExpected ∧
    Quic.ConnHandle.ARM64.LinuxExpected ∧
    Quic.StreamAt.ARM64.LinuxExpected ∧
    Quic.Copy.ARM64.LinuxExpected ∧
    Quic.StreamTell.ARM64.LinuxExpected
  | .windows =>
    Quic.Room.ARM64.WindowsExpected ∧
    Quic.Action.ARM64.WindowsExpected ∧
    Quic.ConnHandle.ARM64.WindowsExpected ∧
    Quic.StreamAt.ARM64.WindowsExpected ∧
    Quic.Copy.ARM64.WindowsExpected ∧
    Quic.StreamTell.ARM64.WindowsExpected
  | .macos =>
    Quic.Room.ARM64.MacosExpected ∧
    Quic.Action.ARM64.MacosExpected ∧
    Quic.ConnHandle.ARM64.MacosExpected ∧
    Quic.StreamAt.ARM64.MacosExpected ∧
    Quic.Copy.ARM64.MacosExpected ∧
    Quic.StreamTell.ARM64.MacosExpected

def registered (os : OS) : Machine os.profile where
  Guest := Guest os
  CPU := Arm64.State
  buffers g := g.invocation.b
  calls g := g.invocation.calls
  links g := g.links
  slots g := g.invocation.slots
  tx g := g.invocation.tx
  topology g := g.input.topology
  initial g := g.invocation.initial
  memory _ s := bytes s.mem
  loaded l g := Loaded l g.invocation
  returned g := First engine os.profile g.invocation.b (allCalls g.invocation g.links) g.invocation.initial
  checked g es := Route engine os.profile g.invocation.b (allCalls g.invocation g.links) es g.invocation.initial
  status s := some (reg s 0)
  abi g := restores g.invocation
  callees := contracts os

def LinuxExpected : Prop := Equal (requirements (registered .linux))
def WindowsExpected : Prop := Equal (requirements (registered .windows))
def MacosExpected : Prop := Equal (requirements (registered .macos))

end Quic.ConnTell.ARM64
