import Proofs.QuicRecordSentX86CopyOut
import Proofs.QuicRecordSentX86CopyUnique
import Proofs.QuicRecordAtX86Baseline
import Proofs.QuicCopyX86Baseline
import Proofs.QuicSpaceX86
import Proofs.QuicSetLossTimerRFCX86_64Baseline

namespace Quic.RecordSent.X86_64

open X86
open Quic.Baseline Quic.RecordSent.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

theorem coverage_checked (os : OS) : coverage os := by
  cases os with
  | linux => exact ⟨Quic.RecordAt.X86_64.linux_equal,
      Quic.Space.X86_64.linux_equal,
      Quic.Copy.X86_64.linux_equal,
      Quic.SetLossTimer.RFC9002.X86_64.linux_baseline_equal⟩
  | windows => exact ⟨Quic.RecordAt.X86_64.windows_equal,
      Quic.Space.X86_64.windows_equal,
      Quic.Copy.X86_64.windows_equal,
      Quic.SetLossTimer.RFC9002.X86_64.windows_baseline_equal⟩
  | macos => exact ⟨Quic.RecordAt.X86_64.macos_equal,
      Quic.Space.X86_64.macos_equal,
      Quic.Copy.X86_64.macos_equal,
      Quic.SetLossTimer.RFC9002.X86_64.macos_baseline_equal⟩

theorem copy_route {es} (pc : engine.pc s = some a.b.copy)
    (w : copyWitness a s t es) :
    Route engine os.profile a.b (children a) [.copy es] s t := by
  have run : transition a .copy s t := ⟨w.choose, w.choose_spec.1⟩
  exact .call .copy pc run ⟨coverage_checked os, w⟩ (fun _ => copyUnique run)

end Quic.RecordSent.X86_64
