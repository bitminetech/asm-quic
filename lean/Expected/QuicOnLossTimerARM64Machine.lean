import Expected.QuicSpaceARM64
import Expected.QuicDetectLossARM64
import Expected.QuicRingTidyARM64Registered
import Expected.QuicSetLossTimerRFCARM64Baseline
import Expected.QuicPTOPeriodUncappedARM64Baseline
import Expected.QuicCryptoUnackedARM64Baseline
import Expected.QuicOnLossTimerMachine
import Expected.QuicOnLossTimerARM64Children

noncomputable section
namespace Quic.OnLossTimer.ARM64

open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.OnLossTimer.Registered

def contracts (os : OS) : Prop :=
  match os with
  | .linux =>
    Space.ARM64.LinuxExpected ∧
    DetectLoss.Machine.ARM64.LinuxExpected ∧
    RingTidy.Registered.LinuxArm64Expected ∧
    SetLossTimer.RFC9002.ARM64.LinuxBaseline ∧
    PTOPeriodUncapped.ARM64.LinuxBaseline ∧
    CryptoUnacked.ARM64.LinuxExpected
  | .windows =>
    Space.ARM64.WindowsExpected ∧
    DetectLoss.Machine.ARM64.WindowsExpected ∧
    RingTidy.Registered.WindowsArm64Expected ∧
    SetLossTimer.RFC9002.ARM64.WindowsBaseline ∧
    PTOPeriodUncapped.ARM64.WindowsBaseline ∧
    CryptoUnacked.ARM64.WindowsExpected
  | .macos =>
    Space.ARM64.MacosExpected ∧
    DetectLoss.Machine.ARM64.MacosExpected ∧
    RingTidy.Registered.MacosArm64Expected ∧
    SetLossTimer.RFC9002.ARM64.MacosBaseline ∧
    PTOPeriodUncapped.ARM64.MacosBaseline ∧
    CryptoUnacked.ARM64.MacosExpected

def registered (os : OS) : Machine os.profile where
  Guest := Guest os
  State := State
  Log := CallLog
  buffers g := g.call.b
  initial g := g.call.initial
  memory _ s := bytes s.mem
  work g := g.job
  loaded := Admitted
  returned g := First engine os.profile g.call.b (children g.call g.env) g.call.initial
  checked g es := Route engine os.profile g.call.b (children g.call g.env) es g.call.initial
  count := charge
  status s := some (reg s 0)
  abi g := restores g.call
  key g := rewindKey g.call
  callees := contracts os

def LinuxExpected : Prop := Equal (requirements (registered .linux))
def WindowsExpected : Prop := Equal (requirements (registered .windows))
def MacosExpected : Prop := Equal (requirements (registered .macos))

end Quic.OnLossTimer.ARM64
