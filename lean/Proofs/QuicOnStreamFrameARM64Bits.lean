import Proofs.QuicOnStreamFrameARM64Test
import Proofs.QuicOnStreamFrameFields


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

structure Guarded (a : Invocation os) (s : State) (off : Nat) : Prop where
  base : Epilogue a (bytes s.mem) s
  pc : s.pc = (buffers a).entry + BitVec.ofNat 64 off
  status : reg s 0 = 0
  state : reg s 19 = a.b.state
  output : reg s 22 = a.b.output
  inputAddr : reg s 20 = a.b.request
  payload : reg s 21 = a.b.data
  offset : reg s 23 = first a.input
  stop : reg s 24 = Registered.stop a.input
  slot : reg s 25 = selected a.input
  ptr : reg s 26 = pointer a.input

def afterGuard (a : Invocation os) :=
  if already a.input then 208 else 96

end Quic.OnStreamFrame.ARM64
