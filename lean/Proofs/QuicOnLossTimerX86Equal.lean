import Proofs.QuicOnLossTimerX86Privacy
import Proofs.QuicOnLossTimerClaim
import Expected.QuicOnLossTimerX86Machine
import Proofs.QuicRingTidyX86Registered
import Proofs.QuicOnLossTimerWords

namespace Quic.OnLossTimer.X86_64

open X86
open Quic.Baseline Quic.OnLossTimer.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 650000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

open Quic.SetLossTimer (Space spaceBase unset)
variable {pc : Nat} {i : Address} {best : Option Space} {q : Space}


theorem childProofs (os : OS) : contracts os := by
  cases os with
  | linux =>
    exact ⟨Space.X86_64.linux_equal,
      DetectLoss.Machine.X86_64.linux_equal,
      RingTidy.Registered.linuxX86_equal,
      SetLossTimer.RFC9002.X86_64.linux_baseline_equal,
      PTOPeriodUncapped.X86_64.linux_baseline_equal,
      CryptoUnacked.X86_64.linux_equal⟩
  | windows =>
    exact ⟨Space.X86_64.windows_equal,
      DetectLoss.Machine.X86_64.windows_equal,
      RingTidy.Registered.windowsX86_equal,
      SetLossTimer.RFC9002.X86_64.windows_baseline_equal,
      PTOPeriodUncapped.X86_64.windows_baseline_equal,
      CryptoUnacked.X86_64.windows_equal⟩
  | macos =>
    exact ⟨Space.X86_64.macos_equal,
      DetectLoss.Machine.X86_64.macos_equal,
      RingTidy.Registered.macosX86_equal,
      SetLossTimer.RFC9002.X86_64.macos_baseline_equal,
      PTOPeriodUncapped.X86_64.macos_baseline_equal,
      CryptoUnacked.X86_64.macos_equal⟩

theorem finished {g : Guest os} (e : Admitted load g)
    (h : (registered os).returned g t) :
    ∃ es, Completed g.call g.env g.job es t := by
  obtain ⟨es,u,c⟩ := executeHandler e.1 g.env e.2
  have eq := (c.returned e.1).2 t h
  exact ⟨es,eq ▸ c⟩

theorem baseline (os : OS) : Equal (requirements (registered os)) := by
  apply Registered.implements _ (childProofs os)
  · intro l g e
    have e : Admitted l g := e
    obtain ⟨es,t,c⟩ := executeHandler e.1 g.env e.2
    exact ⟨t,c.returned e.1⟩
  · intro l g t e run
    have e : Admitted l g := e
    obtain ⟨es,c⟩ := finished e run
    exact ⟨e.1.geometry,e.2,es,c.walk,c.history.bounded⟩
  · intro l g t e run
    obtain ⟨es,c⟩ := finished e run
    obtain ⟨_,done⟩ := c.saved
    exact ⟨congrArg some done.status,c.reported,done.abi,done.frame.outside⟩
  · intro l g t k h u e run f run' visible
    have e : Admitted l g := e
    have f : Admitted k h := f
    obtain ⟨es,c⟩ := finished e run
    obtain ⟨fs,d⟩ := finished f run'
    exact ⟨es,fs,c.walk,d.walk,History.sameTrace visible.1 e.1 f.1 c.history d.history visible.2⟩

theorem linux_equal : LinuxExpected := baseline .linux
theorem windows_equal : WindowsExpected := baseline .windows
theorem macos_equal : MacosExpected := baseline .macos

end Quic.OnLossTimer.X86_64
