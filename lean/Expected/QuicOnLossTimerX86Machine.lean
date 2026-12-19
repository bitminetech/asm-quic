import Expected.QuicSpaceX86
import Expected.QuicDetectLossX86
import Expected.QuicRingTidyX86Registered
import Expected.QuicSetLossTimerRFCX86_64Baseline
import Expected.QuicPTOPeriodUncappedX86_64Baseline
import Expected.QuicCryptoUnackedX86_64Baseline
import Expected.QuicOnLossTimerMachine
import Expected.QuicOnLossTimerX86Children

noncomputable section
namespace Quic.OnLossTimer.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.OnLossTimer.Registered

def contracts (os : OS) : Prop :=
  match os with
  | .linux =>
    Space.X86_64.LinuxExpected ∧
    DetectLoss.Machine.X86_64.LinuxExpected ∧
    RingTidy.Registered.LinuxX86Expected ∧
    SetLossTimer.RFC9002.X86_64.LinuxBaseline ∧
    PTOPeriodUncapped.X86_64.LinuxBaseline ∧
    CryptoUnacked.X86_64.LinuxExpected
  | .windows =>
    Space.X86_64.WindowsExpected ∧
    DetectLoss.Machine.X86_64.WindowsExpected ∧
    RingTidy.Registered.WindowsX86Expected ∧
    SetLossTimer.RFC9002.X86_64.WindowsBaseline ∧
    PTOPeriodUncapped.X86_64.WindowsBaseline ∧
    CryptoUnacked.X86_64.WindowsExpected
  | .macos =>
    Space.X86_64.MacosExpected ∧
    DetectLoss.Machine.X86_64.MacosExpected ∧
    RingTidy.Registered.MacosX86Expected ∧
    SetLossTimer.RFC9002.X86_64.MacosBaseline ∧
    PTOPeriodUncapped.X86_64.MacosBaseline ∧
    CryptoUnacked.X86_64.MacosExpected

def registered (os : OS) : Machine os.profile where
  Guest := Guest os
  State := Cpu
  Log := CallLog
  buffers g := g.call.b
  initial g := g.call.initial
  memory _ s := bytes s.mem
  work g := g.job
  loaded := Admitted
  returned g := First engine os.profile g.call.b (children g.call g.env) g.call.initial
  checked g es := Route engine os.profile g.call.b (children g.call g.env) es g.call.initial
  count := charge
  status s := some s.regs.rax
  abi g := restores g.call
  key g := rewindKey g.call
  callees := contracts os

def LinuxExpected : Prop := Equal (requirements (registered .linux))
def WindowsExpected : Prop := Equal (requirements (registered .windows))
def MacosExpected : Prop := Equal (requirements (registered .macos))

end Quic.OnLossTimer.X86_64
