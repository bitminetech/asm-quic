import Expected.QuicStreamFrameMachine
import Expected.QuicStreamFrameX86Images
import Expected.QuicStreamFrameX86ABI

noncomputable section
namespace Quic.StreamFrame.X86_64
open X86
open Quic.Baseline (Equal)
open Quic.StreamFrame.Registered
open Quic.Put24.Contract (Load)

structure Guest (os : OS) where
  invocation : Invocation os
  ring : Load os.profile
  images : Images invocation ring

def contracts (os : OS) : Prop :=
  match os with
  | .linux => Quic.MayElicit.X86Frame.LinuxExpected ∧ Quic.Vput.X86_64.LinuxExpected ∧
      Quic.Vput2.X86_64.LinuxExpected ∧ Quic.StreamRead.X86_64.LinuxExpected ∧
      Quic.AddRef.X86_64.LinuxExpected ∧ Quic.Elicit.X86_64.LinuxExpected
  | .windows => Quic.MayElicit.X86Frame.WindowsExpected ∧ Quic.Vput.X86_64.WindowsExpected ∧
      Quic.Vput2.X86_64.WindowsExpected ∧ Quic.StreamRead.X86_64.WindowsExpected ∧
      Quic.AddRef.X86_64.WindowsExpected ∧ Quic.Elicit.X86_64.WindowsExpected
  | .macos => Quic.MayElicit.X86Frame.MacosExpected ∧ Quic.Vput.X86_64.MacosExpected ∧
      Quic.Vput2.X86_64.MacosExpected ∧ Quic.StreamRead.X86_64.MacosExpected ∧
      Quic.AddRef.X86_64.MacosExpected ∧ Quic.Elicit.X86_64.MacosExpected

def registered (os : OS) : Machine os.profile where
  Guest := Guest os
  CPU := Cpu
  Put := PutLog
  Add := AddRef.X86_64.Event
  buffers g := g.invocation.b
  calls g := g.invocation.calls
  ring g := g.ring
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

end Quic.StreamFrame.X86_64
