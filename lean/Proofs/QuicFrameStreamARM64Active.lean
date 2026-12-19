import Proofs.QuicFrameStreamARM64Record

namespace Quic.FrameStream.ARM64

open Arm64
open Quic.Baseline Quic.FrameStream.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}


structure Active (a : Invocation os) (xs : List Address) (k : Address) (s : State) : Prop where
  base : Epilogue a (original a) s
  words : Records os.profile a.b (bytes s.mem) xs
  state : reg s 19 = a.b.state
  packet : reg s 20 = a.b.packet
  output : reg s 21 = a.b.output
  kind : reg s 22 = BitVec.ofNat 64 a.input.q.kind
  stop : reg s 1 = BitVec.ofNat 64 a.input.q.stop
  src : reg s 0 = a.b.packet
  ptr : reg s 2 = (buffers a).args os.profile + BitVec.ofNat 64 (8*xs.length)
  mask : reg s 10 = k

structure Reading (a : Invocation os) (xs : List Address) (k : Address) (i : Nat) (s : State) : Prop where
  fixed : Active a xs k s
  cursor : reg s 9 = BitVec.ofNat 64 i

structure Produced (a : Invocation os) (xs : List Address) (k : Address) (i : Nat)
    (v : Address) (s : State) : Prop where
  reading : Reading a xs k i s
  result : reg s 6 = v

structure Accumulating (a : Invocation os) (xs : List Address) (k : Address) (i endAt : Nat)
    (v : Address) (s : State) : Prop where
  partialValue : Produced a xs k i v s
  bound : reg s 4 = BitVec.ofNat 64 endAt

variable {xs : List Address} {k v : Address} {i : Nat}

end Quic.FrameStream.ARM64
