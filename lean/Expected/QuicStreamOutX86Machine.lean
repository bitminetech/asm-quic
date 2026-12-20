import Expected.QuicRangesRemoveX86Baseline
import Expected.QuicStreamOutMachine
import Expected.QuicStreamOutX86Images
import Expected.QuicStreamOutX86ABI

noncomputable section
namespace Quic.StreamOut.X86_64
open X86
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
  | .linux => Quic.MayElicit.X86Frame.LinuxExpected ∧ Quic.Vput.X86_64.LinuxExpected ∧
      Quic.StreamIndex.X86_64.LinuxExpected ∧ Quic.StreamRef.X86_64.LinuxExpected ∧
      Quic.RangesRemove.X86_64.LinuxExpected ∧ Quic.Elicit.X86_64.LinuxExpected ∧
      Quic.StreamFrame.X86_64.LinuxExpected
  | .windows => Quic.MayElicit.X86Frame.WindowsExpected ∧ Quic.Vput.X86_64.WindowsExpected ∧
      Quic.StreamIndex.X86_64.WindowsExpected ∧ Quic.StreamRef.X86_64.WindowsExpected ∧
      Quic.RangesRemove.X86_64.WindowsExpected ∧ Quic.Elicit.X86_64.WindowsExpected ∧
      Quic.StreamFrame.X86_64.WindowsExpected
  | .macos => Quic.MayElicit.X86Frame.MacosExpected ∧ Quic.Vput.X86_64.MacosExpected ∧
      Quic.StreamIndex.X86_64.MacosExpected ∧ Quic.StreamRef.X86_64.MacosExpected ∧
      Quic.RangesRemove.X86_64.MacosExpected ∧ Quic.Elicit.X86_64.MacosExpected ∧
      Quic.StreamFrame.X86_64.MacosExpected

def registered (os : OS) : Machine os.profile where
  Guest := Guest os
  CPU := Cpu
  Put := PutLog
  Record := StreamRef.X86_64.Event
  Remove := RangesRemove.X86_64.Event
  Add := AddRef.X86_64.Event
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
  status s := some s.regs.rax
  abi g := restores g.invocation
  callees := contracts os

def LinuxExpected : Prop := Equal (requirements (registered .linux))
def WindowsExpected : Prop := Equal (requirements (registered .windows))
def MacosExpected : Prop := Equal (requirements (registered .macos))

end Quic.StreamOut.X86_64
