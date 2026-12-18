import Proofs.QuicRecordSentRISCV64CopyOut
import Proofs.QuicRecordSentRISCV64CopyUnique
import Proofs.QuicRecordAtRVBaseline
import Proofs.QuicCopyRISCV64Baseline
import Proofs.QuicSpaceRV
import Proofs.QuicSetLossTimerRFCRISCV64Baseline

noncomputable section
namespace Quic.RecordSent.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.RecordSent.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

theorem coverage_checked : coverage :=
  ⟨Quic.RecordAt.RISCV64.linux_equal,
      Quic.Space.RISCV64.linux_equal,
      Quic.Copy.RISCV64.linux_equal,
      Quic.SetLossTimer.RFC9002.RISCV64.linux_baseline_equal⟩

theorem copy_route {es} (pc : engine.pc s = some a.b.copy)
    (w : copyWitness a s t es) :
    Route engine .linuxRV a.b (children a) [.copy es] s t := by
  have run : transition a .copy s t := ⟨w.choose, w.choose_spec.1⟩
  exact .call .copy pc run ⟨coverage_checked, w⟩ (fun _ => copyUnique run)

end Quic.RecordSent.RISCV64
