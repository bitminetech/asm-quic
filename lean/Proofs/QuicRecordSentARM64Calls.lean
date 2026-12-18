import Proofs.QuicRecordSentARM64CopyOut
import Proofs.QuicRecordSentARM64CopyUnique
import Proofs.QuicRecordAtARM64Baseline
import Proofs.QuicCopyARM64Baseline
import Proofs.QuicSpaceARM64
import Proofs.QuicSetLossTimerRFCARM64Baseline

namespace Quic.RecordSent.ARM64

open Arm64
open Quic.Baseline Quic.RecordSent.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

theorem coverage_checked (os : OS) : coverage os := by
  cases os with
  | linux => exact ⟨Quic.RecordAt.ARM64.linux_equal,
      Quic.Space.ARM64.linux_equal,
      Quic.Copy.ARM64.linux_equal,
      Quic.SetLossTimer.RFC9002.ARM64.linux_baseline_equal⟩
  | windows => exact ⟨Quic.RecordAt.ARM64.windows_equal,
      Quic.Space.ARM64.windows_equal,
      Quic.Copy.ARM64.windows_equal,
      Quic.SetLossTimer.RFC9002.ARM64.windows_baseline_equal⟩
  | macos => exact ⟨Quic.RecordAt.ARM64.macos_equal,
      Quic.Space.ARM64.macos_equal,
      Quic.Copy.ARM64.macos_equal,
      Quic.SetLossTimer.RFC9002.ARM64.macos_baseline_equal⟩

theorem copy_route {es} (pc : engine.pc s = some a.b.copy)
    (w : copyWitness a s t es) :
    Route engine os.profile a.b (children a) [.copy es] s t := by
  have run : transition a .copy s t := ⟨w.choose, w.choose_spec.1⟩
  exact .call .copy pc run ⟨coverage_checked os, w⟩ (fun _ => copyUnique run)

end Quic.RecordSent.ARM64
