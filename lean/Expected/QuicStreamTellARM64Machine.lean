import Expected.QuicStreamTellMachine
import Expected.QuicStreamTellARM64AllCalls
import Expected.QuicStreamTellARM64ABI

noncomputable section
namespace Quic.StreamTell.ARM64

open Quic.Baseline (Equal)
open Quic.StreamTell.Registered
open Quic.Put24.Contract (Load)

structure Guest (os : OS) where
  invocation : Invocation os
  inner : Load os.profile
  deps : Dependencies os.profile
  images : Images invocation inner deps
  input : Inputs invocation.b (bytes invocation.initial.mem) invocation.queue invocation.tx

def contracts (os : OS) : Prop :=
  match os with
  | .linux =>
    Quic.Room.ARM64.LinuxExpected ∧
    Quic.Action.ARM64.LinuxExpected ∧
    Quic.ConnHandle.ARM64.LinuxExpected ∧
    Quic.StreamHandle.ARM64.LinuxExpected ∧
    Quic.Copy.ARM64.LinuxExpected ∧
    Quic.HeapFree.ARM64.LinuxExpected ∧
    Quic.StreamCredit.ARM64.LinuxExpected ∧
    Quic.StreamFree.ARM64.LinuxExpected
  | .windows =>
    Quic.Room.ARM64.WindowsExpected ∧
    Quic.Action.ARM64.WindowsExpected ∧
    Quic.ConnHandle.ARM64.WindowsExpected ∧
    Quic.StreamHandle.ARM64.WindowsExpected ∧
    Quic.Copy.ARM64.WindowsExpected ∧
    Quic.HeapFree.ARM64.WindowsExpected ∧
    Quic.StreamCredit.ARM64.WindowsExpected ∧
    Quic.StreamFree.ARM64.WindowsExpected
  | .macos =>
    Quic.Room.ARM64.MacosExpected ∧
    Quic.Action.ARM64.MacosExpected ∧
    Quic.ConnHandle.ARM64.MacosExpected ∧
    Quic.StreamHandle.ARM64.MacosExpected ∧
    Quic.Copy.ARM64.MacosExpected ∧
    Quic.HeapFree.ARM64.MacosExpected ∧
    Quic.StreamCredit.ARM64.MacosExpected ∧
    Quic.StreamFree.ARM64.MacosExpected

def registered (os : OS) : Machine os.profile where
  Guest := Guest os
  CPU := Arm64.State
  buffers g := g.invocation.b
  calls g := g.invocation.calls
  inner g := g.inner
  deps g := g.deps
  queue g := g.invocation.queue
  tx g := g.invocation.tx
  topology g := g.input.topology
  initial g := g.invocation.initial
  memory _ s := bytes s.mem
  loaded l g := Loaded l g.invocation
  returned g := First engine os.profile g.invocation.b (allCalls g.invocation g.inner g.deps) g.invocation.initial
  checked g es := Route engine os.profile g.invocation.b (allCalls g.invocation g.inner g.deps) es g.invocation.initial
  status s := some (reg s 0)
  abi g := restores g.invocation
  callees := contracts os

def LinuxExpected : Prop := Equal (requirements (registered .linux))
def WindowsExpected : Prop := Equal (requirements (registered .windows))
def MacosExpected : Prop := Equal (requirements (registered .macos))

end Quic.StreamTell.ARM64
