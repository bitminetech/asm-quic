import Expected.QuicOnAckMachine
import Expected.QuicOnAckARM64AllCalls
import Expected.QuicRingTidyARM64Registered

noncomputable section
namespace Quic.OnAck.ARM64
open Quic.Baseline (Equal)
open Quic.OnAck.Registered
open Arm64

structure Guest (os : OS) where
  call : Invocation os
  gone : GoneEnv call
  detect : DetectEnv call
  batch : Batch
  loss : DetectLoss.Expected.Input

def contracts (os : OS) : Prop :=
  match os with
  | .linux =>
    Space.ARM64.LinuxExpected ∧
    RecordAt.ARM64.LinuxExpected ∧
    RecordGone.ARM64.LinuxExpected ∧
    RTTSample.ARM64.LinuxExpected ∧
    DetectLoss.Machine.ARM64.LinuxExpected ∧
    CCAckedRFC.ARM64.LinuxExpected ∧
    RingTidy.Registered.LinuxArm64Expected ∧
    SetLossTimer.RFC9002.ARM64.LinuxBaseline
  | .windows =>
    Space.ARM64.WindowsExpected ∧
    RecordAt.ARM64.WindowsExpected ∧
    RecordGone.ARM64.WindowsExpected ∧
    RTTSample.ARM64.WindowsExpected ∧
    DetectLoss.Machine.ARM64.WindowsExpected ∧
    CCAckedRFC.ARM64.WindowsExpected ∧
    RingTidy.Registered.WindowsArm64Expected ∧
    SetLossTimer.RFC9002.ARM64.WindowsBaseline
  | .macos =>
    Space.ARM64.MacosExpected ∧
    RecordAt.ARM64.MacosExpected ∧
    RecordGone.ARM64.MacosExpected ∧
    RTTSample.ARM64.MacosExpected ∧
    DetectLoss.Machine.ARM64.MacosExpected ∧
    CCAckedRFC.ARM64.MacosExpected ∧
    RingTidy.Registered.MacosArm64Expected ∧
    SetLossTimer.RFC9002.ARM64.MacosBaseline

def registered (os : OS) : Machine os.profile where
  Guest := Guest os
  CPU := Arm64.State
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
  status s := some (reg s 0)
  abi g := restores g.call
  callees := contracts os

def LinuxExpected : Prop := Equal (requirements (registered .linux))
def WindowsExpected : Prop := Equal (requirements (registered .windows))
def MacosExpected : Prop := Equal (requirements (registered .macos))

end Quic.OnAck.ARM64
