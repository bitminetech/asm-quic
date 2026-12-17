import Proofs.QuicStreamFreeARM64Transfer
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

variable {m : Bytes} {rx : Bool} {off : Nat}

theorem park (c : Control a m s)
    (arg0 : reg s 0 = (buffers a).state) (arg1 : reg s 1 = releaseCell (buffers a))
    (offset : readLE (bytes s.mem) (releaseCell (buffers a)).toNat 8 = off)
    (ret : s.pc + 4 = (heapArgs (buffers a) rx).continuation)
    (dest : Address) (target : dest = (buffers a).heapEntry) :
    Parked a {s with regs := s.regs.write 30 (s.pc+4), pc := dest} rx off m :=
  ⟨⟨c.frame,offset,target,c.live,arg0,arg1,c.sp,ret⟩,c.view,c.spill,c.vector,c.thread,c.fpsr,
    c.reserved,c.state,c.stream,c.conn⟩

end Quic.StreamFree.ARM64
