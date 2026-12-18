import Proofs.QuicOnStreamFramePacked
import Proofs.QuicOnStreamFrameARM64Clip

namespace Quic.OnStreamFrame.ARM64

open Arm64
open Quic.Baseline Quic.OnStreamFrame.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

structure PackedState (a : Invocation os) (m : Bytes) (s : State) : Prop where
  base : Epilogue a m s
  pc : s.pc = (buffers a).entry + 176
  state : reg s 19 = a.b.state
  output : reg s 22 = a.b.output
  payload : reg s 21 = a.b.data
  slot : wordAt (bytes s.mem) (a.b.output+8) = selected a.input
  args : Packed a.input os.profile (bytes s.mem)


end Quic.OnStreamFrame.ARM64
