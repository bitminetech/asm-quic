import Expected.QuicConnTellMachine
import Expected.QuicStreamTellX86Machine
import Expected.QuicConnTellX86AllCalls
import Expected.QuicConnTellX86ABI

noncomputable section
namespace Quic.ConnTell.X86_64
open X86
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
    Quic.Room.X86_64.LinuxExpected ∧
    Quic.Action.X86_64.LinuxExpected ∧
    Quic.ConnHandle.X86_64.LinuxExpected ∧
    Quic.StreamAt.X86_64.LinuxExpected ∧
    Quic.Copy.X86_64.LinuxExpected ∧
    Quic.StreamTell.X86_64.LinuxExpected
  | .windows =>
    Quic.Room.X86_64.WindowsExpected ∧
    Quic.Action.X86_64.WindowsExpected ∧
    Quic.ConnHandle.X86_64.WindowsExpected ∧
    Quic.StreamAt.X86_64.WindowsExpected ∧
    Quic.Copy.X86_64.WindowsExpected ∧
    Quic.StreamTell.X86_64.WindowsExpected
  | .macos =>
    Quic.Room.X86_64.MacosExpected ∧
    Quic.Action.X86_64.MacosExpected ∧
    Quic.ConnHandle.X86_64.MacosExpected ∧
    Quic.StreamAt.X86_64.MacosExpected ∧
    Quic.Copy.X86_64.MacosExpected ∧
    Quic.StreamTell.X86_64.MacosExpected

def registered (os : OS) : Machine os.profile where
  Guest := Guest os
  CPU := Cpu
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
  status s := some s.regs.rax
  abi g := restores g.invocation
  callees := contracts os

def LinuxExpected : Prop := Equal (requirements (registered .linux))
def WindowsExpected : Prop := Equal (requirements (registered .windows))
def MacosExpected : Prop := Equal (requirements (registered .macos))

end Quic.ConnTell.X86_64
