import Expected.QuicStreamTellMachine
import Expected.QuicStreamTellX86AllCalls
import Expected.QuicStreamTellX86ABI

noncomputable section
namespace Quic.StreamTell.X86_64
open X86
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
    Quic.Room.X86_64.LinuxExpected ∧
    Quic.Action.X86_64.LinuxExpected ∧
    Quic.ConnHandle.X86_64.LinuxExpected ∧
    Quic.StreamHandle.X86_64.LinuxExpected ∧
    Quic.Copy.X86_64.LinuxExpected ∧
    Quic.HeapFree.X86_64.LinuxExpected ∧
    Quic.StreamCredit.X86_64.LinuxExpected ∧
    Quic.StreamFree.X86_64.LinuxExpected
  | .windows =>
    Quic.Room.X86_64.WindowsExpected ∧
    Quic.Action.X86_64.WindowsExpected ∧
    Quic.ConnHandle.X86_64.WindowsExpected ∧
    Quic.StreamHandle.X86_64.WindowsExpected ∧
    Quic.Copy.X86_64.WindowsExpected ∧
    Quic.HeapFree.X86_64.WindowsExpected ∧
    Quic.StreamCredit.X86_64.WindowsExpected ∧
    Quic.StreamFree.X86_64.WindowsExpected
  | .macos =>
    Quic.Room.X86_64.MacosExpected ∧
    Quic.Action.X86_64.MacosExpected ∧
    Quic.ConnHandle.X86_64.MacosExpected ∧
    Quic.StreamHandle.X86_64.MacosExpected ∧
    Quic.Copy.X86_64.MacosExpected ∧
    Quic.HeapFree.X86_64.MacosExpected ∧
    Quic.StreamCredit.X86_64.MacosExpected ∧
    Quic.StreamFree.X86_64.MacosExpected

def registered (os : OS) : Machine os.profile where
  Guest := Guest os
  CPU := Cpu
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
  status s := some s.regs.rax
  abi g := restores g.invocation
  callees := contracts os

def LinuxExpected : Prop := Equal (requirements (registered .linux))
def WindowsExpected : Prop := Equal (requirements (registered .windows))
def MacosExpected : Prop := Equal (requirements (registered .macos))

end Quic.StreamTell.X86_64
