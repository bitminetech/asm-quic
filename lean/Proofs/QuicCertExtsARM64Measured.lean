import Proofs.QuicCertExtsARM64Pair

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



structure Measured (a : Invocation os) (s : State) (off pos width stop n : Nat) : Prop where
  ready : Ready a s off (pos+width) n
  limit : reg s 22 = BitVec.ofNat 64 stop
  first : reg s 25 = BitVec.ofNat 64 pos
  widthWord : reg s 26 = BitVec.ofNat 64 width


end Quic.CertExts.ARM64
