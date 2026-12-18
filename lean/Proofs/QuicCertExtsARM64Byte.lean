import Proofs.QuicCertExtsSample
import Proofs.QuicCertExtsARM64Seed

namespace Quic.CertExts.ARM64

open Arm64
open Quic.Baseline Quic.CertExts.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}



theorem sourceByte (e : Loaded load a) {i : Nat} {v : UInt8}
    (sample : Sample a.b (original a) i v)
    (bank : Bank a (bytes s.mem)) :
    s.mem.read8 (inputAt a.b i) = v.toBitVec := by
  have val := congrArg UInt8.toBitVec (sample.read e.geometry bank.view)
  simpa [bytes,Quic.HeapFree.ARM64.bytes,(inputAt a.b i).isLt] using val

end Quic.CertExts.ARM64
