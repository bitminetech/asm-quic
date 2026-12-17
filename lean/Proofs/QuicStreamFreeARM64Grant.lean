import Proofs.QuicStreamFreeARM64Borrow
import Proofs.QuicStreamFreeARM64Fetch
import Proofs.QuicStreamFreeARM64Bound
import Proofs.QuicStreamAdvanceARM64Memory
import Proofs.QuicStreamFreeFence

namespace Quic.StreamFree.ARM64

open Arm64
open Quic.Baseline Quic.StreamFree.Registered
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

variable {v : Address}

theorem lookup_read (e : Loaded load a) (f : Framed a s)
    (t : Borrow os.profile (buffers a) (inputCell (buffers a)) (outputCell (buffers a)) v) :
    s.mem.canRead v 8 = true :=
  f.read e _ _ (t.read.imp_right Or.inr)

end Quic.StreamFree.ARM64
