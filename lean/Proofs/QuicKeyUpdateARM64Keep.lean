import Proofs.QuicTPWriteARM64Access
import Proofs.QuicMessageHashARM64Keep
import Proofs.QuicKeyUpdateARM64Prefix
namespace Quic.KeyUpdate.ARM64
open Arm64 Quic.Baseline
open Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)
open Quic.KeyUpdate.Registered
open Quic.MessageHash

set_option maxRecDepth 20000
set_option maxHeartbeats 1500000
variable {base delta a p : Address} {s t u : State}


open Crypto.ARM64.Imported (InstructionObservation)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.TPWrite.ARM64.Access (Retained instruction keep)

theorem Path.keeps {log} (h : Path base s log t) : Retained s.mem t.mem := by
  induction h with
  | done => exact keep _
  | @next k i s t tail _ _ _ _ _ ih =>
    exact MemoryFrame.trans (instruction s i) ih

end Quic.KeyUpdate.ARM64
