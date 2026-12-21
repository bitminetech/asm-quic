import Expected.QuicOnAckMachine
import Expected.QuicOnAckX86AllCalls
import Expected.QuicRingTidyX86Registered

noncomputable section
namespace Quic.OnAck.X86_64
open Quic.Baseline (Equal)
open Quic.OnAck.Registered
open X86

structure Guest (os : OS) where
  call : Invocation os
  gone : GoneEnv call
  detect : DetectEnv call
  batch : Batch
  loss : DetectLoss.Expected.Input

def contracts (os : OS) : Prop :=
  match os with
  | .linux =>
    Space.X86_64.LinuxExpected ∧
    RecordAt.X86_64.LinuxExpected ∧
    RecordGone.X86_64.LinuxExpected ∧
    RTTSample.X86_64.LinuxExpected ∧
    DetectLoss.Machine.X86_64.LinuxExpected ∧
    CCAckedRFC.X86_64.LinuxExpected ∧
    RingTidy.Registered.LinuxX86Expected ∧
    SetLossTimer.RFC9002.X86_64.LinuxBaseline
  | .windows =>
    Space.X86_64.WindowsExpected ∧
    RecordAt.X86_64.WindowsExpected ∧
    RecordGone.X86_64.WindowsExpected ∧
    RTTSample.X86_64.WindowsExpected ∧
    DetectLoss.Machine.X86_64.WindowsExpected ∧
    CCAckedRFC.X86_64.WindowsExpected ∧
    RingTidy.Registered.WindowsX86Expected ∧
    SetLossTimer.RFC9002.X86_64.WindowsBaseline
  | .macos =>
    Space.X86_64.MacosExpected ∧
    RecordAt.X86_64.MacosExpected ∧
    RecordGone.X86_64.MacosExpected ∧
    RTTSample.X86_64.MacosExpected ∧
    DetectLoss.Machine.X86_64.MacosExpected ∧
    CCAckedRFC.X86_64.MacosExpected ∧
    RingTidy.Registered.MacosX86Expected ∧
    SetLossTimer.RFC9002.X86_64.MacosBaseline

def registered (os : OS) : Machine os.profile where
  Guest := Guest os
  CPU := Cpu
  Trace := Trace
  buffers g := g.call.b
  batch g := g.batch
  detector g := g.loss
  initial g := g.call.initial
  memory _ s := bytes s.mem
  loaded l g := Loaded l g.call ∧ Nonempty (Code g.call) ∧
    g.batch.Valid os.profile g.call.b (bytes g.call.initial.mem) g.loss
  returned g := First engine os.profile g.call.b (children g.call g.gone g.detect) g.call.initial
  checked g es := Route engine os.profile g.call.b (children g.call g.gone g.detect) es g.call.initial
  count := cost charge
  status s := some s.regs.rax
  abi g := restores g.call
  callees := contracts os

def LinuxExpected : Prop := Equal (requirements (registered .linux))
def WindowsExpected : Prop := Equal (requirements (registered .windows))
def MacosExpected : Prop := Equal (requirements (registered .macos))

end Quic.OnAck.X86_64
