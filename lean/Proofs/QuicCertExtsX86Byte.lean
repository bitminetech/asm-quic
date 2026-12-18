import Proofs.QuicCertExtsSample
import Proofs.QuicCertExtsX86Seed

namespace Quic.CertExts.X86_64

open X86
open Quic.Baseline Quic.CertExts.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}



theorem sourceByte (e : Loaded load a) {i : Nat} {v : UInt8}
    (sample : Sample a.b (original a) i v)
    (bank : Bank a (bytes s.mem)) :
    s.mem.read (inputAt a.b i) = v.toBitVec := by
  have val := congrArg UInt8.toBitVec (sample.read e.geometry bank.view)
  simpa [bytes,Quic.HeapFree.X86_64.bytes,(inputAt a.b i).isLt] using val

end Quic.CertExts.X86_64
